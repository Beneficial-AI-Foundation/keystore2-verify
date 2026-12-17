import Keystore2Verify.Specs.Defs.LegacyBlob
import Keystore2Verify.Proofs.KeyParameter.Param
import Keystore2Verify.Proofs.LegacyBlob.BlobValue
import Keystore2Verify.Proofs.LegacyBlob.MakeChrFilename

/-!
# Spec theorems for `keystore2::legacy_blob::LegacyBlobLoader::read_characteristics_file`

`read_characteristics_file` reads the characteristics file of a key and returns its key
parameters as `LegacyKeyCharacteristics`. An absent file gives an empty `Cache`; a file gives a
`File` or a `Cache`, decrypted with the super key when it is encrypted; a corrupted, locked or
unreadable file is an error.

Source: "keystore2/src/legacy_blob.rs"
-/

namespace keystore2.legacy_blob.LegacyBlobLoader
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.LegacyBlob
open Keystore2Verify.ExternalsMore (AnyWalkedCtxSpec)
open android_system_keystore2.aidl.android.system.keystore2.ResponseCode.ResponseCode
open android_hardware_security_keymint.aidl.android.hardware.security.keymint.SecurityLevel
open keystore2.core.iter.traits.iterator.Iterator.map renaming default → mapDefault

/-! `owning_user` returns `user` for `uid`, the prefix and the alias hold the texts `tp` and `ta`,
and `read_characteristics_file` reads the file `<root>/user_<user>/.<uid>_chr_<encoded
prefix_alias>` (`chrFileBytes`) with `read_generic_blob`, whose contract relates its outcome to the
partial observation `file` of those bytes: the statement pins the exact outcome `fr` at that path
(`some`), and nothing is said about other paths. The path is built by the external functions of
`PathSpecs` with the contract for `encode_alias`, and twice its bytes are at most `isize::MAX`
bytes (idealisation I5). The blob read is then passed to `decrypt_if_required` and its value to
`read_key_parameters`, each with its contract; `walks` observes whether the cause chain of an error
can be walked: the contracts give it for the errors they return, and the `context` assumptions for
an `anyhow::Error` (`AnyWalkedCtxSpec`, `AnyDetailCtxSpec`) keep the root cause of such an error; a
super key is keystore2's `SuperKey` (`SuperKeyArc`); `read_characteristics_file` and
`decrypt_if_required` borrow the optional super key (`&Option<Arc<dyn AesGcm>>`,
legacy_blob.rs:633, 696), so neither drops the `Arc`. A list of `n` parameters is collected into a
vector, which grows by doubling from 4 elements of `sz` bytes each; above `isize::MAX` bytes Rust
panics with a capacity overflow, which the model does not represent (idealisation I5). The reader
contracts and their callers require the 64-bit AArch64 extraction target (`h64`,
EXTRACTION.md:49-52). -/

private lemma utf8Bytes_append' (a b : String) :
    Keystore2Verify.ExternalsMore.utf8Bytes (a ++ b) =
      Keystore2Verify.ExternalsMore.utf8Bytes a ++ Keystore2Verify.ExternalsMore.utf8Bytes b := by
  unfold Keystore2Verify.ExternalsMore.utf8Bytes
  simp [String.toByteArray_append]

private lemma userPath_ok (pview : std.path.Path → List Std.U8)
    (view : std.path.PathBuf → List Std.U8) (hps : PathSpecs pview view)
    (self : legacy_blob.LegacyBlobLoader) (user : utils.AndroidUserId)
    (hlen : 2 * (userDirBytes (view self.path) user).length ≤ Std.Isize.max) :
    ∃ r, make_user_path_name self user = ok r ∧ view r = userDirBytes (view self.path) user := by
  obtain ⟨hclone, hpushS, -, -, -, hto, hpstr, hsderef, hts⟩ := hps
  obtain ⟨q, hq, hvq⟩ := hclone self.path
  have hd := hto (toStr "user_") "user_" (by decide +kernel)
  have hdec := hts.2.1 user
  have hsz : Std.Isize.max ≤ Std.Usize.max := by
    rcases System.Platform.numBits_eq with h | h <;>
      simp [Isize.max, Usize.max, Isize.numBits, Usize.numBits, h]
  have hl : (Keystore2Verify.ExternalsMore.utf8Bytes
      (Keystore2Verify.ExternalsMore.decimal user.val)).length ≤ Std.Usize.max := by
    have h1 : (utf8Bytes ("user_" ++ Keystore2Verify.ExternalsMore.decimal user.val)).length ≤
        (userDirBytes (view self.path) user).length := by
      unfold userDirBytes pathPush
      split_ifs <;> simp
      omega
    have h2 := utf8Bytes_append' "user_" (Keystore2Verify.ExternalsMore.decimal user.val)
    have h3 := congrArg List.length h2
    simp only [List.length_append] at h3
    change (Keystore2Verify.ExternalsMore.utf8Bytes _).length ≤ _ at h1
    omega
  obtain ⟨t, ht, htv⟩ := hsderef _ hl
  have hp := hpstr "user_" (Keystore2Verify.ExternalsMore.decimal user.val) t htv.symm
  obtain ⟨r, hr, hvr⟩ := hpushS q ("user_" ++ Keystore2Verify.ExternalsMore.decimal user.val)
  refine ⟨r, ?_, by rw [hvr, hvq]; rfl⟩
  unfold make_user_path_name
  simp only [hq, hd, hdec, ht, hp, hr, bind_ok]

private lemma pathPush_len (base s : List Std.U8) : s.length ≤ (pathPush base s).length := by
  unfold pathPush
  split_ifs <;> simp
  omega

private lemma pathPush_len' (base s : List Std.U8) (h : s.head? ≠ some 47#u8) :
    base.length ≤ (pathPush base s).length := by
  unfold pathPush
  simp only [h, ↓reduceIte]
  split_ifs <;> simp

private lemma hszM : Std.Isize.max ≤ Std.Usize.max := by
  rcases System.Platform.numBits_eq with h | h <;>
    simp [Isize.max, Usize.max, Isize.numBits, Usize.numBits, h]

private lemma enc_len (bs : List Std.U8) : bs.length ≤ (encodeAlias bs).length := by
  induction bs with
  | nil => simp [encodeAlias]
  | cons b bs ih =>
    have h : encodeAlias (b :: bs) = encodeByte b ++ encodeAlias bs := by
      simp [encodeAlias]
    rw [h, List.length_append]
    have : 1 ≤ (encodeByte b).length := by
      unfold encodeByte; split_ifs <;> simp
    simp only [List.length_cons]
    omega

private lemma dot_head (t : String) (u : List Std.U8) :
    (Keystore2Verify.ExternalsMore.utf8Bytes ("." ++ t) ++ u).head? ≠ some 47#u8 := by
  have hdot : Keystore2Verify.ExternalsMore.utf8Bytes "." = [46#u8] := by decide +kernel
  rw [utf8Bytes_append', hdot]
  simp

private lemma chrPath_ok (pview : std.path.Path → List Std.U8)
    (view : std.path.PathBuf → List Std.U8) (hps : PathSpecs pview view)
    (henc : EncodeAliasContract) (self : legacy_blob.LegacyBlobLoader) (uid : utils.AppUid)
    (al pre : Str) (ta tp : String) (hal : utf8Bytes ta = al.val)
    (hpre : utf8Bytes tp = pre.val)
    (user : utils.AndroidUserId) (hu : utils.AppUid.owning_user uid = ok user)
    (hlen : 2 * (chrFileBytes (view self.path) user uid pre.val al.val).length ≤
      Std.Isize.max) :
    ∃ pb, make_chr_filename self uid al pre = ok pb ∧
      view pb = chrFileBytes (view self.path) user uid pre.val al.val := by
  have hsz := hszM
  have hs : (utf8Bytes ("." ++ Keystore2Verify.ExternalsMore.decimal uid.val ++ "_chr_") ++
      encodeAlias (pre.val ++ utf8Bytes "_" ++ al.val)).head? ≠ some 47#u8 := by
    rw [String.append_assoc]
    exact dot_head _ _
  have hlenD : (Keystore2Verify.ExternalsMore.utf8Bytes
      (Keystore2Verify.ExternalsMore.decimal uid.val)).length ≤
      (chrFileBytes (view self.path) user uid pre.val al.val).length := by
    have := pathPush_len (userDirBytes (view self.path) user)
      (utf8Bytes ("." ++ Keystore2Verify.ExternalsMore.decimal uid.val ++ "_chr_") ++
        encodeAlias (pre.val ++ utf8Bytes "_" ++ al.val))
    have h4 : (utf8Bytes ("." ++ Keystore2Verify.ExternalsMore.decimal uid.val ++ "_chr_")).length =
        (utf8Bytes ("." ++ Keystore2Verify.ExternalsMore.decimal uid.val)).length +
          (utf8Bytes "_chr_").length :=
      (congrArg List.length (utf8Bytes_append' _ _)).trans List.length_append
    have h5 : (utf8Bytes ("." ++ Keystore2Verify.ExternalsMore.decimal uid.val)).length =
        (utf8Bytes ".").length +
          (Keystore2Verify.ExternalsMore.utf8Bytes
            (Keystore2Verify.ExternalsMore.decimal uid.val)).length :=
      (congrArg List.length (utf8Bytes_append' _ _)).trans List.length_append
    simp only [List.length_append] at this
    unfold chrFileBytes
    omega
  have hlenU : 2 * (userDirBytes (view self.path) user).length ≤ Std.Isize.max := by
    have := pathPush_len' (userDirBytes (view self.path) user) _ hs
    unfold chrFileBytes at hlen
    omega
  have hlenE : (encodeAlias (pre.val ++ utf8Bytes "_" ++ al.val)).length ≤
      (chrFileBytes (view self.path) user uid pre.val al.val).length := by
    have := pathPush_len (userDirBytes (view self.path) user)
      (utf8Bytes ("." ++ Keystore2Verify.ExternalsMore.decimal uid.val ++ "_chr_") ++
        encodeAlias (pre.val ++ utf8Bytes "_" ++ al.val))
    unfold chrFileBytes
    simp only [List.length_append] at this ⊢
    omega
  obtain ⟨path, hpath, hvpath⟩ := userPath_ok pview view hps self user hlenU
  obtain ⟨-, hpushS, -, -, -, hto, hpstr, hsderef, hts⟩ := hps
  have hpre' : Keystore2Verify.ExternalsMore.utf8Bytes tp = pre.val := hpre
  have hal' : Keystore2Verify.ExternalsMore.utf8Bytes ta = al.val := hal
  have h1 := hto pre tp hpre
  have h2 := hpstr tp "_" (toStr "_") (by decide +kernel)
  have h3 := hpstr (tp ++ "_") ta al hal
  have hv3 : Keystore2Verify.ExternalsMore.utf8Bytes (tp ++ "_" ++ ta) =
      pre.val ++ utf8Bytes "_" ++ al.val := by
    rw [utf8Bytes_append', utf8Bytes_append', hpre', hal']
  have hl3 := enc_len (pre.val ++ utf8Bytes "_" ++ al.val)
  obtain ⟨s, hs3, hsv⟩ := hsderef (tp ++ "_" ++ ta) (by rw [hv3]; omega)
  have hsv' : s.val = pre.val ++ utf8Bytes "_" ++ al.val := hsv.trans hv3
  obtain ⟨enc, hen, hencv⟩ := henc s (by rw [hsv']; omega)
  have hencv' : Keystore2Verify.ExternalsMore.utf8Bytes enc =
      encodeAlias (pre.val ++ utf8Bytes "_" ++ al.val) := hencv.trans (by rw [hsv'])
  have h0 := hto (toStr ".") "." (by decide +kernel)
  have h4 := hts.2.2.1 uid
  obtain ⟨s2, hs2, hs2v⟩ := hsderef (Keystore2Verify.ExternalsMore.decimal uid.val) (by omega)
  have h5 := hpstr "." (Keystore2Verify.ExternalsMore.decimal uid.val) s2 hs2v.symm
  have h6 := hpstr ("." ++ Keystore2Verify.ExternalsMore.decimal uid.val) "_chr_"
    (toStr "_chr_") (by decide +kernel)
  obtain ⟨s1, hs1, hs1v⟩ := hsderef enc (by rw [hencv']; omega)
  have h7 := hpstr ("." ++ Keystore2Verify.ExternalsMore.decimal uid.val ++ "_chr_") enc s1
    hs1v.symm
  obtain ⟨r, hr, hvr⟩ := hpushS path
    ("." ++ Keystore2Verify.ExternalsMore.decimal uid.val ++ "_chr_" ++ enc)
  have hfin : Keystore2Verify.ExternalsMore.utf8Bytes
      ("." ++ Keystore2Verify.ExternalsMore.decimal uid.val ++ "_chr_" ++ enc) =
      utf8Bytes ("." ++ Keystore2Verify.ExternalsMore.decimal uid.val ++ "_chr_") ++
        encodeAlias (pre.val ++ utf8Bytes "_" ++ al.val) := by
    rw [utf8Bytes_append', hencv']
  refine ⟨r, ?_, ?_⟩
  · unfold make_chr_filename
    simp only [hu, h1, h2, h3, hs3, hen, hpath, h0, h4, hs2, h5, h6, hs1, h7, hr, bind_ok]
  · rw [hvr, hvpath]
    unfold chrFileBytes
    exact congrArg _ hfin

private lemma mkVec64 (h64 : System.Platform.numBits = 64) (l : List Std.U8)
    (hl : l.length ≤ 2 ^ 32) : ∃ v : alloc.vec.Vec Std.U8, v.val = l := by
  have hmax : l.length ≤ Std.Usize.max := by
    simp [Usize.max, Usize.numBits, h64]
    omega
  refine ⟨.from l hmax, ?_⟩
  simp only [alloc.vec.Vec.from, Slice.from, alloc.vec.Vec.val, Slice.val]
  clear hl hmax
  induction l with
  | nil => rfl
  | cons a xs ih => simp [Data.ListN.ListN.fromList, Data.ListN.ListN.toList, ih]

private lemma blobByte_le (bs : List Std.U8) (i : Nat) : blobByte bs i ≤ 255 := by
  unfold blobByte
  scalar_tac

private lemma blobLength_le (bs : List Std.U8) : blobLength bs ≤ 2 ^ 32 := by
  unfold blobLength
  have h36 := blobByte_le bs 36
  have h37 := blobByte_le bs 37
  have h38 := blobByte_le bs 38
  have h39 := blobByte_le bs 39
  omega

private lemma classify_bytes (h64 : System.Platform.numBits = 64) (bs : List Std.U8) :
    BlobBadLen bs ∨ BlobCorrupted bs ∨ BlobKmPlain bs ∨
      (BlobHeaderOk bs ∧ ∃ v', BlobValueOf bs v') := by
  by_cases hlen : bs.length < 40
  · exact Or.inl (Or.inl hlen)
  · by_cases hver : blobByte bs 0 = 3
    · by_cases hplen : bs.length < 40 + blobLength bs
      · exact Or.inl (Or.inr ⟨hver, by omega, hplen⟩)
      · have hhdr : BlobHeaderOk bs := ⟨by omega, hver, by omega⟩
        obtain ⟨d, hd⟩ := mkVec64 h64 (blobPayload bs) (by
          unfold blobPayload
          have := blobLength_le bs
          have : ((bs.drop 40).take (blobLength bs)).length ≤ blobLength bs := List.length_take_le _ _
          omega)
        obtain ⟨iv, hiv⟩ := mkVec64 h64 (blobIv bs) (by
          unfold blobIv
          have : ((bs.drop 4).take 16).length ≤ 16 := List.length_take_le _ _
          omega)
        obtain ⟨tag, htag⟩ := mkVec64 h64 (blobTag bs) (by
          unfold blobTag
          have : ((bs.drop 20).take 16).length ≤ 16 := List.length_take_le _ _
          omega)
        by_cases ht1 : blobByte bs 1 = 1
        · cases henc : blobEncrypted bs
          · exact Or.inr (Or.inr (Or.inr ⟨hhdr, .Generic d, ht1, henc, hd⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨hhdr, .EncryptedGeneric iv tag d, ht1, henc, hiv, htag, hd⟩))
        · by_cases ht2 : blobByte bs 1 = 2
          · cases hsalt : blobSalt bs with
            | none => exact Or.inr (Or.inl (Or.inr ⟨hhdr, Or.inl ⟨Or.inl ht2, hsalt⟩⟩))
            | some sl =>
              have hsl : sl.length ≤ 16 := by
                unfold blobSalt at hsalt
                split_ifs at hsalt
                injection hsalt with hsalt
                rw [← hsalt, List.length_drop]
                omega
              obtain ⟨sv, hsv⟩ := mkVec64 h64 sl (by omega)
              exact Or.inr (Or.inr (Or.inr ⟨hhdr, .PwEncrypted iv tag d sv 16#usize,
                Or.inl ⟨ht2, rfl⟩, by rw [hsalt, hsv], hiv, htag, hd⟩))
          · by_cases ht4 : blobByte bs 1 = 4
            · cases henc : blobEncrypted bs
              · exact Or.inr (Or.inr (Or.inl ⟨hhdr, ht4, henc⟩))
              · exact Or.inr (Or.inr (Or.inr ⟨hhdr, .Encrypted iv tag d, ht4, henc, hiv, htag, hd⟩))
            · by_cases ht5 : blobByte bs 1 = 5
              · cases henc : blobEncrypted bs
                · exact Or.inr (Or.inr (Or.inr ⟨hhdr, .Characteristics d, ht5, henc, hd⟩))
                · exact Or.inr (Or.inr (Or.inr ⟨hhdr, .EncryptedCharacteristics iv tag d, ht5, henc, hiv, htag, hd⟩))
              · by_cases ht6 : blobByte bs 1 = 6
                · exact Or.inr (Or.inr (Or.inr ⟨hhdr, .CharacteristicsCache d, ht6, hd⟩))
                · by_cases ht7 : blobByte bs 1 = 7
                  · cases hsalt : blobSalt bs with
                    | none => exact Or.inr (Or.inl (Or.inr ⟨hhdr, Or.inl ⟨Or.inr ht7, hsalt⟩⟩))
                    | some sl =>
                      have hsl : sl.length ≤ 16 := by
                        unfold blobSalt at hsalt
                        split_ifs at hsalt
                        injection hsalt with hsalt
                        rw [← hsalt, List.length_drop]
                        omega
                      obtain ⟨sv, hsv⟩ := mkVec64 h64 sl (by omega)
                      exact Or.inr (Or.inr (Or.inr ⟨hhdr, .PwEncrypted iv tag d sv 32#usize,
                        Or.inr ⟨ht7, rfl⟩, by rw [hsalt, hsv], hiv, htag, hd⟩))
                  · exact Or.inr (Or.inl (Or.inr ⟨hhdr, Or.inr (by simp [ht1, ht2, ht4, ht5, ht6, ht7])⟩))
    · exact Or.inr (Or.inl (Or.inl ⟨by omega, hver⟩))

private lemma blob_value_not_corrupted {bs : List Std.U8} {v : legacy_blob.BlobValue}
    (hv : BlobValueOf bs v) (hcor : BlobCorrupted bs) (hhdr : BlobHeaderOk bs) : False := by
  rcases hcor with ⟨_, hne⟩ | ⟨_, (⟨h27, hs⟩ | hnotin)⟩
  · exact hne hhdr.2.1
  · cases v with
    | Generic _ | EncryptedGeneric _ _ _ | Characteristics _ | EncryptedCharacteristics _ _ _
    | CharacteristicsCache _ | Encrypted _ _ _ =>
      simp only [BlobValueOf] at hv
      rcases hv with ⟨h1, _⟩
      rcases h27 with h2 | h7 <;> omega
    | PwEncrypted _ _ _ _ _ =>
      simp only [BlobValueOf] at hv
      rcases hv with ⟨_, hsalt, _⟩
      rw [hs] at hsalt; cases hsalt
    | Decrypted _ => exact hv
  · cases v with
    | Generic _ | EncryptedGeneric _ _ _ | Characteristics _ | EncryptedCharacteristics _ _ _
    | CharacteristicsCache _ | Encrypted _ _ _ =>
      simp only [BlobValueOf] at hv
      rcases hv with ⟨h1, _⟩
      exact hnotin (by simp [h1])
    | PwEncrypted _ _ _ _ _ =>
      simp only [BlobValueOf] at hv
      rcases hv with ⟨h2 | h7, _⟩
      · exact hnotin (by simp [h2.1])
      · exact hnotin (by simp [h7.1])
    | Decrypted _ => exact hv

private lemma blob_value_not_kmplain {bs : List Std.U8} {v : legacy_blob.BlobValue}
    (hv : BlobValueOf bs v) (hkm : BlobKmPlain bs) : False := by
  rcases hkm with ⟨_, h4, henc⟩
  cases v with
  | Generic _ | EncryptedGeneric _ _ _ | Characteristics _ | EncryptedCharacteristics _ _ _
  | CharacteristicsCache _ =>
    simp only [BlobValueOf] at hv
    rcases hv with ⟨h1, _⟩
    omega
  | PwEncrypted _ _ _ _ _ =>
    simp only [BlobValueOf] at hv
    rcases hv with ⟨h2 | h7, _⟩ <;> omega
  | Encrypted _ _ _ =>
    simp only [BlobValueOf] at hv
    rcases hv with ⟨_, he, _⟩
    rw [henc] at he; cases he
  | Decrypted _ => exact hv

private lemma chain_iterToList (viewChain : ParamChain → List key_parameter.KeyParameter)
    (hnext : ChainNextSpec viewChain) :
    ∀ (l : List key_parameter.KeyParameter) (c : ParamChain)
      (acc : List key_parameter.KeyParameter),
      viewChain c = l →
      alloc.vec.FromIteratorVec.iterToList
        (core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator hwFlatIter swMapIter)
        c acc = ok (acc.reverse ++ l)
  | [], c, acc, hl => by
    obtain ⟨o, c', hc', hnil, _⟩ := hnext c
    obtain ⟨rfl, _⟩ := hnil hl
    rw [alloc.vec.FromIteratorVec.iterToList]
    simp [core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator, hc']
  | x :: xs, c, acc, hl => by
    obtain ⟨o, c', hc', _, hcons⟩ := hnext c
    obtain ⟨rfl, hrest⟩ := hcons x xs hl
    rw [alloc.vec.FromIteratorVec.iterToList]
    simp only [core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator, hc', bind_ok]
    have ih := chain_iterToList viewChain hnext xs c' (x :: acc) hrest
    simpa [List.reverse_cons, List.append_assoc] using ih

private lemma chain_collect_ok (viewChain : ParamChain → List key_parameter.KeyParameter)
    (hnext : ChainNextSpec viewChain) (c : ParamChain) (sz : Std.Usize) (hsz0 : 0 < sz.val)
    (hcap : max 4 (2 * (viewChain c).length) * sz.val ≤ Std.Isize.max) :
    ∃ params : alloc.vec.Vec key_parameter.KeyParameter,
      core.iter.traits.iterator.Iterator.collect.default
        (core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator hwFlatIter swMapIter)
        (core.iter.traits.collect.FromIteratorVec key_parameter.KeyParameter) c = ok params ∧
      params.val = viewChain c := by
  have hlen : (viewChain c).length ≤ Std.Usize.max := by
    have hsz := hszM
    have h1 : (viewChain c).length ≤ max 4 (2 * (viewChain c).length) := by omega
    have h2 : max 4 (2 * (viewChain c).length) * 1 ≤ max 4 (2 * (viewChain c).length) * sz.val :=
      Nat.mul_le_mul_left _ hsz0
    omega
  have hit := chain_iterToList viewChain hnext (viewChain c) c [] rfl
  simp only [List.reverse_nil, List.nil_append] at hit
  refine ⟨.from (viewChain c) hlen, ?_, ?_⟩
  · simp [core.iter.traits.iterator.Iterator.collect.default,
      alloc.vec.FromIteratorVec.from_iter,
      core.iter.traits.collect.IntoIterator.Blanket.into_iter, hit, hlen]
  · simp only [alloc.vec.Vec.from, Slice.from, alloc.vec.Vec.val, Slice.val]
    generalize viewChain c = l
    induction l with
    | nil => rfl
    | cons a xs ih => simp [Data.ListN.ListN.fromList, Data.ListN.ListN.toList, ih]

private lemma build_sw_map (viewHw : HwMap → List key_parameter.KeyParameter)
    (viewSw : SwMap → List key_parameter.KeyParameter) (viewOpt : HwOpt → List HwMap)
    (viewFlat : HwFlat → List key_parameter.KeyParameter)
    (viewChain : ParamChain → List key_parameter.KeyParameter) (sz : Std.Usize)
    (sw : List key_parameter.KeyParameterValue) (n : Nat)
    (hb : KeyParamsBuildContract viewHw viewSw viewOpt viewFlat viewChain sz sw n)
    (val : alloc.vec.Vec key_parameter.KeyParameterValue) (hval : val.val = sw) :
    ∃ sw_list, mapDefault kpvIterInst swFnMut val () = ok sw_list ∧
      viewSw sw_list = sw.map (fun x => mkKeyParameter x 100#i32) := by
  obtain ⟨hmapSw, _, _, _, _, hne, hempty, _⟩ := hb
  cases sw with
  | nil =>
    obtain ⟨m, hm, hvm⟩ := hempty rfl val hval
    exact ⟨m, hm, by simpa using hvm⟩
  | cons x xs =>
    have hks := hne (by simp)
    have hfn : ∀ a, swFnMut.call_mut () a = ok (mkKeyParameter a 100#i32, ()) := by
      intro a
      have h : SecurityLevel.KEYSTORE = ok 100#i32 := hks
      simp [read_characteristics_file.closure_1.Insts.CoreOpsFunctionFnMutTupleKeyParameterValueKeyParameter.call_mut,
        h, key_parameter.KeyParameter.new, mkKeyParameter]
    obtain ⟨m, hm, hvm⟩ := hmapSw val () (fun a => mkKeyParameter a 100#i32) hfn
    dsimp at hvm
    exact ⟨m, hm, by rw [hvm, hval]⟩

private lemma rcf_read_err (self : legacy_blob.LegacyBlobLoader) (uid : utils.AppUid)
    (pre al : Str) (hw_sec_level : SecurityLevel)
    (super_key : Option (alloc.sync.Arc (Dyn (fun (_dyn : Type) => utils.AesGcm _dyn))))
    (pb : std.path.PathBuf) (pp : std.path.Path)
    (hpb : make_chr_filename self uid al pre = ok pb)
    (hpp : std.path.PathBuf.Insts.CoreOpsDerefDerefPath.deref pb = ok pp)
    (hmsg : MessageSpecs) (root : anyhow.Error → ErrRoot) (walks : anyhow.Error → Prop)
    (hctx : AnyWalkedCtxSpec walks root (Option legacy_blob.Blob))
    (e : anyhow.Error) (hr : read_generic_blob pp = ok (.Err e)) (hw : walks e) :
    ∃ e', read_characteristics_file self uid pre al hw_sec_level super_key = ok (.Err e') ∧
      root e' = root e := by
  obtain ⟨a, ha⟩ := hmsg.2 (toStr "keystore2/src/legacy_blob.rs:699")
  obtain ⟨s, hs⟩ := hmsg.1 a
  obtain ⟨e', he', hroot⟩ := hctx.2 e s hw
  refine ⟨e', ?_, hroot⟩
  unfold read_characteristics_file
  simp [hpb, hpp, hr, ha, hs, core.hint.must_use, he',
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from]

private lemma rcf_decrypt_err (self : legacy_blob.LegacyBlobLoader) (uid : utils.AppUid)
    (pre al : Str) (hw_sec_level : SecurityLevel)
    (super_key : Option (alloc.sync.Arc (Dyn (fun (_dyn : Type) => utils.AesGcm _dyn))))
    (pb : std.path.PathBuf) (pp : std.path.Path) (blob : legacy_blob.Blob)
    (hpb : make_chr_filename self uid al pre = ok pb)
    (hpp : std.path.PathBuf.Insts.CoreOpsDerefDerefPath.deref pb = ok pp)
    (hmsg : MessageSpecs) (root : anyhow.Error → ErrRoot) (walks : anyhow.Error → Prop)
    (hctx : AnyWalkedCtxSpec walks root (Option legacy_blob.Blob))
    (hctxB : AnyWalkedCtxSpec walks root legacy_blob.Blob)
    (hr : read_generic_blob pp = ok (.Ok (some blob)))
    (e : anyhow.Error) (hdec : decrypt_if_required super_key blob = ok (.Err e)) (hw : walks e) :
    ∃ e', read_characteristics_file self uid pre al hw_sec_level super_key = ok (.Err e') ∧
      root e' = root e := by
  obtain ⟨a, ha⟩ := hmsg.2 (toStr "keystore2/src/legacy_blob.rs:699")
  obtain ⟨s, hs⟩ := hmsg.1 a
  have hc := hctx.1 (Or.inl rfl) (some blob) s
  obtain ⟨a1, ha1⟩ := hmsg.2 (toStr "keystore2/src/legacy_blob.rs:707: Trying to decrypt blob.")
  obtain ⟨s1, hs1⟩ := hmsg.1 a1
  obtain ⟨e', he', hroot⟩ := hctxB.2 e s1 hw
  refine ⟨e', ?_, hroot⟩
  unfold read_characteristics_file
  simp [hpb, hpp, hr, ha, hs, core.hint.must_use, hc, hdec, ha1, hs1, he',
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from]

private lemma rcf_decrypt_err_detail (self : legacy_blob.LegacyBlobLoader) (uid : utils.AppUid)
    (pre al : Str) (hw_sec_level : SecurityLevel)
    (super_key : Option (alloc.sync.Arc (Dyn (fun (_dyn : Type) => utils.AesGcm _dyn))))
    (pb : std.path.PathBuf) (pp : std.path.Path) (blob : legacy_blob.Blob)
    (hpb : make_chr_filename self uid al pre = ok pb)
    (hpp : std.path.PathBuf.Insts.CoreOpsDerefDerefPath.deref pb = ok pp)
    (hmsg : MessageSpecs) (root : anyhow.Error → ErrRoot)
    (detail : anyhow.Error → ExternalsMore.ErrDetail) (walks : anyhow.Error → Prop)
    (hctx : AnyWalkedCtxSpec walks root (Option legacy_blob.Blob))
    (hctxB : AnyWalkedCtxSpec walks root legacy_blob.Blob)
    (hdctx : AnyDetailCtxSpec walks detail legacy_blob.Blob)
    (hr : read_generic_blob pp = ok (.Ok (some blob)))
    (e : anyhow.Error) (hdec : decrypt_if_required super_key blob = ok (.Err e)) (hw : walks e) :
    ∃ e', read_characteristics_file self uid pre al hw_sec_level super_key = ok (.Err e') ∧
      root e' = root e ∧ detail e' = detail e := by
  obtain ⟨a, ha⟩ := hmsg.2 (toStr "keystore2/src/legacy_blob.rs:699")
  obtain ⟨s, hs⟩ := hmsg.1 a
  have hc := hctx.1 (Or.inl rfl) (some blob) s
  obtain ⟨a1, ha1⟩ := hmsg.2 (toStr "keystore2/src/legacy_blob.rs:707: Trying to decrypt blob.")
  obtain ⟨s1, hs1⟩ := hmsg.1 a1
  obtain ⟨e', he', hroot⟩ := hctxB.2 e s1 hw
  obtain ⟨e'', he'', hdet⟩ := hdctx.2 e s1 hw
  have heq : core.result.Result.Err e' = core.result.Result.Err e'' :=
    Result.ok_injective (he'.symm.trans he'')
  injection heq with heq
  subst heq
  refine ⟨e', ?_, hroot, hdet⟩
  unfold read_characteristics_file
  simp [hpb, hpp, hr, ha, hs, core.hint.must_use, hc, hdec, ha1, hs1, he',
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from]

private lemma rcf_not_char_err (self : legacy_blob.LegacyBlobLoader) (uid : utils.AppUid)
    (pre al : Str) (hw_sec_level : SecurityLevel)
    (super_key : Option (alloc.sync.Arc (Dyn (fun (_dyn : Type) => utils.AesGcm _dyn))))
    (pb : std.path.PathBuf) (pp : std.path.Path) (blob val1 : legacy_blob.Blob)
    (hpb : make_chr_filename self uid al pre = ok pb)
    (hpp : std.path.PathBuf.Insts.CoreOpsDerefDerefPath.deref pb = ok pp)
    (hmsg : MessageSpecs) (root : anyhow.Error → ErrRoot) (walks : anyhow.Error → Prop)
    (hctx : AnyWalkedCtxSpec walks root (Option legacy_blob.Blob))
    (hctxB : AnyWalkedCtxSpec walks root legacy_blob.Blob)
    (hks : KsErrCtxSpec root legacy_blob.LegacyKeyCharacteristics)
    (hvc : ValueCorruptedSpec)
    (hr : read_generic_blob pp = ok (.Ok (some blob)))
    (hdec : decrypt_if_required super_key blob = ok (.Ok val1))
    (hval : (∃ d, val1.value = .Generic d) ∨ (∃ z, val1.value = .Decrypted z)) :
    ∃ e', read_characteristics_file self uid pre al hw_sec_level super_key = ok (.Err e') ∧
      root e' = ErrRoot.ks (error.Error.Rc 8#i32) := by
  obtain ⟨a, ha⟩ := hmsg.2 (toStr "keystore2/src/legacy_blob.rs:699")
  obtain ⟨s, hs⟩ := hmsg.1 a
  have hc := hctx.1 (Or.inl rfl) (some blob) s
  obtain ⟨a1, ha1⟩ := hmsg.2 (toStr "keystore2/src/legacy_blob.rs:707: Trying to decrypt blob.")
  obtain ⟨s1, hs1⟩ := hmsg.1 a1
  have hc1 := hctxB.1 (Or.inl rfl) val1 s1
  have hvc' : VALUE_CORRUPTED = ok 8#i32 := hvc
  obtain ⟨a2, ha2⟩ := hmsg.2 (toStr "keystore2/src/legacy_blob.rs:714: Characteristics file does not hold key characteristics.")
  obtain ⟨s2, hs2⟩ := hmsg.1 a2
  obtain ⟨e', he', hroot⟩ := hks.2 (error.Error.Rc 8#i32) s2
  refine ⟨e', ?_, hroot⟩
  rcases hval with ⟨d, hval⟩ | ⟨z, hval⟩
  · unfold read_characteristics_file
    simp [hpb, hpp, hr, ha, hs, core.hint.must_use, hc, hdec, ha1, hs1, hc1,
      core.result.Result.Insts.CoreOpsTry.branch, legacy_blob.Blob.impl.value, hval,
      hvc', ha2, hs2, he']
  · unfold read_characteristics_file
    simp [hpb, hpp, hr, ha, hs, core.hint.must_use, hc, hdec, ha1, hs1, hc1,
      core.result.Result.Insts.CoreOpsTry.branch, legacy_blob.Blob.impl.value, hval,
      hvc', ha2, hs2, he']

private lemma rcf_char_file_ok (self : legacy_blob.LegacyBlobLoader) (uid : utils.AppUid)
    (pre al : Str) (hw_sec_level : SecurityLevel)
    (super_key : Option (alloc.sync.Arc (Dyn (fun (_dyn : Type) => utils.AesGcm _dyn))))
    (pb : std.path.PathBuf) (pp : std.path.Path) (blob val1 : legacy_blob.Blob)
    (data : alloc.vec.Vec Std.U8)
    (hpb : make_chr_filename self uid al pre = ok pb)
    (hpp : std.path.PathBuf.Insts.CoreOpsDerefDerefPath.deref pb = ok pp)
    (hmsg : MessageSpecs) (root : anyhow.Error → ErrRoot) (walks : anyhow.Error → Prop)
    (hctx : AnyWalkedCtxSpec walks root (Option legacy_blob.Blob))
    (hctxB : AnyWalkedCtxSpec walks root legacy_blob.Blob)
    (hr : read_generic_blob pp = ok (.Ok (some blob)))
    (hdec : decrypt_if_required super_key blob = ok (.Ok val1))
    (hval : val1.value = .Characteristics data)
    (viewHw : HwMap → List key_parameter.KeyParameter)
    (viewSw : SwMap → List key_parameter.KeyParameter) (viewOpt : HwOpt → List HwMap)
    (viewFlat : HwFlat → List key_parameter.KeyParameter)
    (viewChain : ParamChain → List key_parameter.KeyParameter) (sz : Std.Usize)
    (hcd : CharacteristicsDecodeContract root walks viewHw viewSw viewOpt viewFlat viewChain sz
      data.val) :
    ∃ result, read_characteristics_file self uid pre al hw_sec_level super_key = ok result ∧
      CharacteristicsFileDecoded root data.val result := by
  obtain ⟨a, ha⟩ := hmsg.2 (toStr "keystore2/src/legacy_blob.rs:699")
  obtain ⟨s, hs⟩ := hmsg.1 a
  have hc := hctx.1 (Or.inl rfl) (some blob) s
  obtain ⟨a1, ha1⟩ := hmsg.2 (toStr "keystore2/src/legacy_blob.rs:707: Trying to decrypt blob.")
  obtain ⟨s1, hs1⟩ := hmsg.1 a1
  have hc1 := hctxB.1 (Or.inl rfl) val1 s1
  obtain ⟨a2, ha2⟩ := hmsg.2 (toStr "keystore2/src/legacy_blob.rs:731")
  obtain ⟨s2, hs2⟩ := hmsg.1 a2
  obtain ⟨hrkp, hctxP, hcor_rc, hframe_ok⟩ := hcd
  have hstream : alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice Std.U8) data () =
      ok data.slice := by
    simp [alloc.vec.Vec.index, core.slice.index.SliceIndexRangeFullSlice.index]
  have hsval : data.slice.val = data.val := rfl
  cases hfp : frameParams data.val with
  | short =>
    obtain ⟨e, rest, hrkp_e, _, hroot_e, hwalk_e⟩ := hrkp.2.1 data.slice (by rw [hsval]; exact hfp)
    obtain ⟨e', he', hroot'⟩ := hctxP.2 e s2 hwalk_e
    refine ⟨.Err e', ?_, ?_⟩
    · unfold read_characteristics_file
      simp [hpb, hpp, hr, ha, hs, core.hint.must_use, hc, hdec, ha1, hs1, hc1,
        core.result.Result.Insts.CoreOpsTry.branch, legacy_blob.Blob.impl.value, hval,
        hstream, hrkp_e, ha2, hs2, he',
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    · refine ⟨fun f hf => (by rw [hfp] at hf; cases hf), fun c hc_fail => ?_⟩
      rcases hc_fail with ⟨_, rfl⟩ | ⟨⟨_, h⟩ | ⟨_, h, _⟩, _⟩
      · exact ⟨e', rfl, hroot'.trans hroot_e⟩
      · rw [hfp] at h; cases h
      · rw [hfp] at h; cases h
  | corrupted consumed =>
    obtain ⟨rc, hrc⟩ := hcor_rc (Or.inl ⟨consumed, hfp⟩)
    obtain ⟨e, rest, hrkp_e, _, hroot_e, hwalk_e⟩ :=
      hrkp.2.2 data.slice consumed (by rw [hsval]; exact hfp) rc hrc
    obtain ⟨e', he', hroot'⟩ := hctxP.2 e s2 hwalk_e
    refine ⟨.Err e', ?_, ?_⟩
    · unfold read_characteristics_file
      simp [hpb, hpp, hr, ha, hs, core.hint.must_use, hc, hdec, ha1, hs1, hc1,
        core.result.Result.Insts.CoreOpsTry.branch, legacy_blob.Blob.impl.value, hval,
        hstream, hrkp_e, ha2, hs2, he',
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    · refine ⟨fun f hf => (by rw [hfp] at hf; cases hf), fun c hc_fail => ?_⟩
      rcases hc_fail with ⟨h1 | ⟨_, h1, _⟩, _⟩ | ⟨_, rc', hrc', rfl⟩
      · rw [hfp] at h1; cases h1
      · rw [hfp] at h1; cases h1
      · obtain rfl := Result.ok_injective (hrc.symm.trans hrc')
        exact ⟨e', rfl, hroot'.trans hroot_e⟩
  | ok f =>
    obtain ⟨hno_ov, hbuild⟩ := hframe_ok f hfp
    obtain ⟨r4, rest, hrkp_r, _, hdec_ok, hdec_oth, hdec_cor⟩ :=
      hrkp.1 data.slice f (by rw [hsval]; exact hfp) hno_ov
    cases hde : decodeElems f.indirect f.count f.elements with
    | overflow => exact False.elim (hno_ov hde)
    | other =>
      obtain ⟨e, rfl, hroot_e, hwalk_e⟩ := hdec_oth hde
      obtain ⟨e', he', hroot'⟩ := hctxP.2 e s2 hwalk_e
      refine ⟨.Err e', ?_, ?_⟩
      · unfold read_characteristics_file
        simp [hpb, hpp, hr, ha, hs, core.hint.must_use, hc, hdec, ha1, hs1, hc1,
          core.result.Result.Insts.CoreOpsTry.branch, legacy_blob.Blob.impl.value, hval,
          hstream, hrkp_r, ha2, hs2, he',
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
      · refine ⟨fun f' hf' vals hvals => ?_, fun c hc_fail => ?_⟩
        · rw [hfp] at hf'; cases hf'; rw [hde] at hvals; cases hvals
        · rcases hc_fail with ⟨_, rfl⟩ | ⟨⟨_, h⟩ | ⟨f', h, hcor_e⟩, _⟩
          · exact ⟨e', rfl, hroot'.trans hroot_e⟩
          · rw [hfp] at h; cases h
          · rw [hfp] at h; cases h; rw [hde] at hcor_e; cases hcor_e
    | corrupted =>
      obtain ⟨rc, hrc⟩ := hcor_rc (Or.inr ⟨f, hfp, hde⟩)
      obtain ⟨e, rfl, hroot_e, hwalk_e⟩ := hdec_cor hde rc hrc
      obtain ⟨e', he', hroot'⟩ := hctxP.2 e s2 hwalk_e
      refine ⟨.Err e', ?_, ?_⟩
      · unfold read_characteristics_file
        simp [hpb, hpp, hr, ha, hs, core.hint.must_use, hc, hdec, ha1, hs1, hc1,
          core.result.Result.Insts.CoreOpsTry.branch, legacy_blob.Blob.impl.value, hval,
          hstream, hrkp_r, ha2, hs2, he',
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
      · refine ⟨fun f' hf' vals hvals => ?_, fun c hc_fail => ?_⟩
        · rw [hfp] at hf'; cases hf'; rw [hde] at hvals; cases hvals
        · rcases hc_fail with ⟨h1 | ⟨f', h1, hoth⟩, _⟩ | ⟨_, rc', hrc', rfl⟩
          · rw [hfp] at h1; cases h1
          · rw [hfp] at h1; cases h1; rw [hde] at hoth; cases hoth
          · obtain rfl := Result.ok_injective (hrc.symm.trans hrc')
            exact ⟨e', rfl, hroot'.trans hroot_e⟩
    | ok vals =>
      obtain ⟨v2, rfl, hv2⟩ := hdec_ok vals hde
      have hc2 := hctxP.1 (Or.inl rfl) v2 s2
      have hkb := hbuild vals hde
      obtain ⟨sw_list, hsw_map, hsw_view⟩ :=
        build_sw_map viewHw viewSw viewOpt viewFlat viewChain sz vals vals.length hkb v2 hv2
      obtain ⟨_, hopt_it, hflat, hchain, hchnext, _, _, _, hsz0, hcap⟩ := hkb
      obtain ⟨ii1, hii1, hopt_view⟩ := hopt_it none
      obtain ⟨fl, hfl, hfl_view⟩ := hflat ii1
      obtain ⟨ch, hch, hch_view⟩ := hchain fl sw_list
      have hch_eq : viewChain ch = vals.map (fun x => mkKeyParameter x 100#i32) := by
        rw [hch_view, hfl_view, hopt_view, hsw_view]
        simp
      obtain ⟨params, hcol, hparams_val⟩ := chain_collect_ok viewChain hchnext ch sz hsz0 (by
        rw [hch_eq, List.length_map]; exact hcap)
      refine ⟨.Ok (.File params), ?_, ?_⟩
      · unfold read_characteristics_file
        simp [hpb, hpp, hr, ha, hs, core.hint.must_use, hc, hdec, ha1, hs1, hc1,
          core.result.Result.Insts.CoreOpsTry.branch, legacy_blob.Blob.impl.value, hval,
          hstream, hrkp_r, ha2, hs2, hc2, alloc.vec.IntoIteratorVec.into_iter]
        erw [Std.bind_ok, hsw_map, Std.bind_ok, hii1, Std.bind_ok, hfl, Std.bind_ok, hch,
          Std.bind_ok, hcol, Std.bind_ok]
      · refine ⟨fun f' hf' vals' hvals' => ?_, fun c hc_fail => ?_⟩
        · rw [hfp] at hf'; cases hf'; rw [hde] at hvals'; cases hvals'
          exact ⟨params, rfl, hparams_val.trans hch_eq⟩
        · rcases hc_fail with ⟨h1 | ⟨f', h1, hoth⟩, _⟩ | ⟨⟨_, h1⟩ | ⟨f', h1, hcor_e⟩, _⟩
          · rw [hfp] at h1; cases h1
          · rw [hfp] at h1; cases h1; rw [hde] at hoth; cases hoth
          · rw [hfp] at h1; cases h1
          · rw [hfp] at h1; cases h1; rw [hde] at hcor_e; cases hcor_e

private lemma rcf_char_cache_ok (self : legacy_blob.LegacyBlobLoader) (uid : utils.AppUid)
    (pre al : Str) (hw_sec_level : SecurityLevel)
    (super_key : Option (alloc.sync.Arc (Dyn (fun (_dyn : Type) => utils.AesGcm _dyn))))
    (pb : std.path.PathBuf) (pp : std.path.Path) (blob val1 : legacy_blob.Blob)
    (data : alloc.vec.Vec Std.U8)
    (hpb : make_chr_filename self uid al pre = ok pb)
    (hpp : std.path.PathBuf.Insts.CoreOpsDerefDerefPath.deref pb = ok pp)
    (hmsg : MessageSpecs) (root : anyhow.Error → ErrRoot) (walks : anyhow.Error → Prop)
    (hctx : AnyWalkedCtxSpec walks root (Option legacy_blob.Blob))
    (hctxB : AnyWalkedCtxSpec walks root legacy_blob.Blob)
    (hr : read_generic_blob pp = ok (.Ok (some blob)))
    (hdec : decrypt_if_required super_key blob = ok (.Ok val1))
    (hval : val1.value = .CharacteristicsCache data)
    (viewHw : HwMap → List key_parameter.KeyParameter)
    (viewSw : SwMap → List key_parameter.KeyParameter) (viewOpt : HwOpt → List HwMap)
    (viewFlat : HwFlat → List key_parameter.KeyParameter)
    (viewChain : ParamChain → List key_parameter.KeyParameter) (sz : Std.Usize)
    (hcd : CharacteristicsCacheDecodeContract root walks viewHw viewSw viewOpt viewFlat viewChain sz
      data.val) :
    ∃ result, read_characteristics_file self uid pre al hw_sec_level super_key = ok result ∧
      CharacteristicsCacheDecoded root hw_sec_level data.val result := by
  obtain ⟨a, ha⟩ := hmsg.2 (toStr "keystore2/src/legacy_blob.rs:699")
  obtain ⟨s, hs⟩ := hmsg.1 a
  have hc := hctx.1 (Or.inl rfl) (some blob) s
  obtain ⟨a1, ha1⟩ := hmsg.2 (toStr "keystore2/src/legacy_blob.rs:707: Trying to decrypt blob.")
  obtain ⟨s1, hs1⟩ := hmsg.1 a1
  have hc1 := hctxB.1 (Or.inl rfl) val1 s1
  obtain ⟨a2, ha2⟩ := hmsg.2 (toStr "keystore2/src/legacy_blob.rs:723")
  obtain ⟨s2, hs2⟩ := hmsg.1 a2
  obtain ⟨a3, ha3⟩ := hmsg.2 (toStr "keystore2/src/legacy_blob.rs:731")
  obtain ⟨s3, hs3⟩ := hmsg.1 a3
  obtain ⟨hrkp, hctxP, hcor_rc1, hframe1_ok⟩ := hcd
  have hstream : alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice Std.U8) data () =
      ok data.slice := by
    simp [alloc.vec.Vec.index, core.slice.index.SliceIndexRangeFullSlice.index]
  have hsval : data.slice.val = data.val := rfl
  cases hfp1 : frameParams data.val with
  | short =>
    obtain ⟨e, rest, hrkp_e, _, hroot_e, hwalk_e⟩ := hrkp.2.1 data.slice (by rw [hsval]; exact hfp1)
    obtain ⟨e', he', hroot'⟩ := hctxP.2 e s2 hwalk_e
    refine ⟨.Err e', ?_, ?_⟩
    · unfold read_characteristics_file
      simp [hpb, hpp, hr, ha, hs, core.hint.must_use, hc, hdec, ha1, hs1, hc1,
        core.result.Result.Insts.CoreOpsTry.branch, legacy_blob.Blob.impl.value, hval,
        hstream, hrkp_e, ha2, hs2, he',
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    · refine ⟨fun f1 hf1 => (by rw [hfp1] at hf1; cases hf1), fun c hc_fail => ?_⟩
      rcases hc_fail with ⟨_, rfl⟩ | ⟨⟨_, h⟩ | ⟨_, h, _⟩, _⟩
      · exact ⟨e', rfl, hroot'.trans hroot_e⟩
      · rw [hfp1] at h; cases h
      · rw [hfp1] at h; cases h
  | corrupted consumed =>
    obtain ⟨rc, hrc⟩ := hcor_rc1 (Or.inl ⟨consumed, hfp1⟩)
    obtain ⟨e, rest, hrkp_e, _, hroot_e, hwalk_e⟩ :=
      hrkp.2.2 data.slice consumed (by rw [hsval]; exact hfp1) rc hrc
    obtain ⟨e', he', hroot'⟩ := hctxP.2 e s2 hwalk_e
    refine ⟨.Err e', ?_, ?_⟩
    · unfold read_characteristics_file
      simp [hpb, hpp, hr, ha, hs, core.hint.must_use, hc, hdec, ha1, hs1, hc1,
        core.result.Result.Insts.CoreOpsTry.branch, legacy_blob.Blob.impl.value, hval,
        hstream, hrkp_e, ha2, hs2, he',
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    · refine ⟨fun f1 hf1 => (by rw [hfp1] at hf1; cases hf1), fun c hc_fail => ?_⟩
      rcases hc_fail with ⟨h1 | ⟨_, h1, _⟩, _⟩ | ⟨_, rc', hrc', rfl⟩
      · rw [hfp1] at h1; cases h1
      · rw [hfp1] at h1; cases h1
      · obtain rfl := Result.ok_injective (hrc.symm.trans hrc')
        exact ⟨e', rfl, hroot'.trans hroot_e⟩
  | ok f1 =>
    obtain ⟨hno_ov1, hhw_cont⟩ := hframe1_ok f1 hfp1
    obtain ⟨r4, stream1, hrkp1, hstream1_val, hdec1_ok, hdec1_oth, hdec1_cor⟩ :=
      hrkp.1 data.slice f1 (by rw [hsval]; exact hfp1) hno_ov1
    cases hde1 : decodeElems f1.indirect f1.count f1.elements with
    | overflow => exact False.elim (hno_ov1 hde1)
    | other =>
      obtain ⟨e, rfl, hroot_e, hwalk_e⟩ := hdec1_oth hde1
      obtain ⟨e', he', hroot'⟩ := hctxP.2 e s2 hwalk_e
      refine ⟨.Err e', ?_, ?_⟩
      · unfold read_characteristics_file
        simp [hpb, hpp, hr, ha, hs, core.hint.must_use, hc, hdec, ha1, hs1, hc1,
          core.result.Result.Insts.CoreOpsTry.branch, legacy_blob.Blob.impl.value, hval,
          hstream, hrkp1, ha2, hs2, he',
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
      · refine ⟨fun f1' hf1' hwl' hhwl' => ?_, fun c hc_fail => ?_⟩
        · rw [hfp1] at hf1'; cases hf1'; rw [hde1] at hhwl'; cases hhwl'
        · rcases hc_fail with ⟨_, rfl⟩ | ⟨⟨_, h⟩ | ⟨f1', h, hcor_e⟩, _⟩
          · exact ⟨e', rfl, hroot'.trans hroot_e⟩
          · rw [hfp1] at h; cases h
          · rw [hfp1] at h; cases h; rw [hde1] at hcor_e; cases hcor_e
    | corrupted =>
      obtain ⟨rc, hrc⟩ := hcor_rc1 (Or.inr ⟨f1, hfp1, hde1⟩)
      obtain ⟨e, rfl, hroot_e, hwalk_e⟩ := hdec1_cor hde1 rc hrc
      obtain ⟨e', he', hroot'⟩ := hctxP.2 e s2 hwalk_e
      refine ⟨.Err e', ?_, ?_⟩
      · unfold read_characteristics_file
        simp [hpb, hpp, hr, ha, hs, core.hint.must_use, hc, hdec, ha1, hs1, hc1,
          core.result.Result.Insts.CoreOpsTry.branch, legacy_blob.Blob.impl.value, hval,
          hstream, hrkp1, ha2, hs2, he',
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
      · refine ⟨fun f1' hf1' hwl' hhwl' => ?_, fun c hc_fail => ?_⟩
        · rw [hfp1] at hf1'; cases hf1'; rw [hde1] at hhwl'; cases hhwl'
        · rcases hc_fail with ⟨h1 | ⟨f1', h1, hoth⟩, _⟩ | ⟨_, rc', hrc', rfl⟩
          · rw [hfp1] at h1; cases h1
          · rw [hfp1] at h1; cases h1; rw [hde1] at hoth; cases hoth
          · obtain rfl := Result.ok_injective (hrc.symm.trans hrc')
            exact ⟨e', rfl, hroot'.trans hroot_e⟩
    | ok hwl =>
      obtain ⟨v2, rfl, hv2⟩ := hdec1_ok hwl hde1
      have hc2 := hctxP.1 (Or.inl rfl) v2 s2
      obtain ⟨hmapHw, hcor_rc2, hframe2_ok⟩ := hhw_cont hwl hde1
      have hhw_fn : ∀ x, hwFnMut.call_mut hw_sec_level x =
          ok (mkKeyParameter x hw_sec_level, hw_sec_level) := by
        intro x
        simp [read_characteristics_file.closure.Insts.CoreOpsFunctionFnMutTupleKeyParameterValueKeyParameter.call_mut,
          key_parameter.KeyParameter.new, mkKeyParameter]
      obtain ⟨m, hm_map, hm_view⟩ :=
        hmapHw v2 hw_sec_level (fun x => mkKeyParameter x hw_sec_level) hhw_fn
      dsimp at hm_view
      have hnot_fail1 : ∀ c, ¬ ParamsFail data.val c := by
        intro c hc_fail
        rcases hc_fail with ⟨h1 | ⟨f1', h1, hoth⟩, _⟩ | ⟨⟨_, h1⟩ | ⟨f1', h1, hcor_e⟩, _⟩
        · rw [hfp1] at h1; cases h1
        · rw [hfp1] at h1; cases h1; rw [hde1] at hoth; cases hoth
        · rw [hfp1] at h1; cases h1
        · rw [hfp1] at h1; cases h1; rw [hde1] at hcor_e; cases hcor_e
      cases hfp2 : frameParams f1.rest with
      | short =>
        obtain ⟨e, _, hrkp2_e, _, hroot_e, hwalk_e⟩ :=
          hrkp.2.1 stream1 (by rw [hstream1_val]; exact hfp2)
        obtain ⟨e', he', hroot'⟩ := hctxP.2 e s3 hwalk_e
        refine ⟨.Err e', ?_, ?_⟩
        · unfold read_characteristics_file
          simp [hpb, hpp, hr, ha, hs, core.hint.must_use, hc, hdec, ha1, hs1, hc1,
            core.result.Result.Insts.CoreOpsTry.branch, legacy_blob.Blob.impl.value, hval,
            hstream, hrkp1, ha2, hs2, hc2, alloc.vec.IntoIteratorVec.into_iter]
          erw [Std.bind_ok, hm_map, Std.bind_ok]
          simp [hrkp2_e, ha3, hs3, he',
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from]
        · refine ⟨fun f1' hf1' hwl' hhwl' => ?_, fun c hc_f => False.elim (hnot_fail1 c hc_f)⟩
          rw [hfp1] at hf1'; cases hf1'; rw [hde1] at hhwl'; cases hhwl'
          refine ⟨fun f2 hf2 => (by rw [hfp2] at hf2; cases hf2), fun c hc_fail => ?_⟩
          rcases hc_fail with ⟨_, rfl⟩ | ⟨⟨_, h⟩ | ⟨_, h, _⟩, _⟩
          · exact ⟨e', rfl, hroot'.trans hroot_e⟩
          · rw [hfp2] at h; cases h
          · rw [hfp2] at h; cases h
      | corrupted consumed =>
        obtain ⟨rc, hrc⟩ := hcor_rc2 (Or.inl ⟨consumed, hfp2⟩)
        obtain ⟨e, _, hrkp2_e, _, hroot_e, hwalk_e⟩ :=
          hrkp.2.2 stream1 consumed (by rw [hstream1_val]; exact hfp2) rc hrc
        obtain ⟨e', he', hroot'⟩ := hctxP.2 e s3 hwalk_e
        refine ⟨.Err e', ?_, ?_⟩
        · unfold read_characteristics_file
          simp [hpb, hpp, hr, ha, hs, core.hint.must_use, hc, hdec, ha1, hs1, hc1,
            core.result.Result.Insts.CoreOpsTry.branch, legacy_blob.Blob.impl.value, hval,
            hstream, hrkp1, ha2, hs2, hc2, alloc.vec.IntoIteratorVec.into_iter]
          erw [Std.bind_ok, hm_map, Std.bind_ok]
          simp [hrkp2_e, ha3, hs3, he',
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from]
        · refine ⟨fun f1' hf1' hwl' hhwl' => ?_, fun c hc_f => False.elim (hnot_fail1 c hc_f)⟩
          rw [hfp1] at hf1'; cases hf1'; rw [hde1] at hhwl'; cases hhwl'
          refine ⟨fun f2 hf2 => (by rw [hfp2] at hf2; cases hf2), fun c hc_fail => ?_⟩
          rcases hc_fail with ⟨h1 | ⟨_, h1, _⟩, _⟩ | ⟨_, rc', hrc', rfl⟩
          · rw [hfp2] at h1; cases h1
          · rw [hfp2] at h1; cases h1
          · obtain rfl := Result.ok_injective (hrc.symm.trans hrc')
            exact ⟨e', rfl, hroot'.trans hroot_e⟩
      | ok f2 =>
        obtain ⟨hno_ov2, hbuild2⟩ := hframe2_ok f2 hfp2
        obtain ⟨r6, _, hrkp2, _, hdec2_ok, hdec2_oth, hdec2_cor⟩ :=
          hrkp.1 stream1 f2 (by rw [hstream1_val]; exact hfp2) hno_ov2
        cases hde2 : decodeElems f2.indirect f2.count f2.elements with
        | overflow => exact False.elim (hno_ov2 hde2)
        | other =>
          obtain ⟨e, rfl, hroot_e, hwalk_e⟩ := hdec2_oth hde2
          obtain ⟨e', he', hroot'⟩ := hctxP.2 e s3 hwalk_e
          refine ⟨.Err e', ?_, ?_⟩
          · unfold read_characteristics_file
            simp [hpb, hpp, hr, ha, hs, core.hint.must_use, hc, hdec, ha1, hs1, hc1,
              core.result.Result.Insts.CoreOpsTry.branch, legacy_blob.Blob.impl.value, hval,
              hstream, hrkp1, ha2, hs2, hc2, alloc.vec.IntoIteratorVec.into_iter]
            erw [Std.bind_ok, hm_map, Std.bind_ok]
            simp [hrkp2, ha3, hs3, he',
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from]
          · refine ⟨fun f1' hf1' hwl' hhwl' => ?_, fun c hc_f => False.elim (hnot_fail1 c hc_f)⟩
            rw [hfp1] at hf1'; cases hf1'; rw [hde1] at hhwl'; cases hhwl'
            refine ⟨fun f2' hf2' swl' hswl' => ?_, fun c hc_fail => ?_⟩
            · rw [hfp2] at hf2'; cases hf2'; rw [hde2] at hswl'; cases hswl'
            · rcases hc_fail with ⟨_, rfl⟩ | ⟨⟨_, h⟩ | ⟨f2', h, hcor_e⟩, _⟩
              · exact ⟨e', rfl, hroot'.trans hroot_e⟩
              · rw [hfp2] at h; cases h
              · rw [hfp2] at h; cases h; rw [hde2] at hcor_e; cases hcor_e
        | corrupted =>
          obtain ⟨rc, hrc⟩ := hcor_rc2 (Or.inr ⟨f2, hfp2, hde2⟩)
          obtain ⟨e, rfl, hroot_e, hwalk_e⟩ := hdec2_cor hde2 rc hrc
          obtain ⟨e', he', hroot'⟩ := hctxP.2 e s3 hwalk_e
          refine ⟨.Err e', ?_, ?_⟩
          · unfold read_characteristics_file
            simp [hpb, hpp, hr, ha, hs, core.hint.must_use, hc, hdec, ha1, hs1, hc1,
              core.result.Result.Insts.CoreOpsTry.branch, legacy_blob.Blob.impl.value, hval,
              hstream, hrkp1, ha2, hs2, hc2, alloc.vec.IntoIteratorVec.into_iter]
            erw [Std.bind_ok, hm_map, Std.bind_ok]
            simp [hrkp2, ha3, hs3, he',
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from]
          · refine ⟨fun f1' hf1' hwl' hhwl' => ?_, fun c hc_f => False.elim (hnot_fail1 c hc_f)⟩
            rw [hfp1] at hf1'; cases hf1'; rw [hde1] at hhwl'; cases hhwl'
            refine ⟨fun f2' hf2' swl' hswl' => ?_, fun c hc_fail => ?_⟩
            · rw [hfp2] at hf2'; cases hf2'; rw [hde2] at hswl'; cases hswl'
            · rcases hc_fail with ⟨h1 | ⟨f2', h1, hoth⟩, _⟩ | ⟨_, rc', hrc', rfl⟩
              · rw [hfp2] at h1; cases h1
              · rw [hfp2] at h1; cases h1; rw [hde2] at hoth; cases hoth
              · obtain rfl := Result.ok_injective (hrc.symm.trans hrc')
                exact ⟨e', rfl, hroot'.trans hroot_e⟩
        | ok swl =>
          obtain ⟨v3, rfl, hv3⟩ := hdec2_ok swl hde2
          have hc3 := hctxP.1 (Or.inl rfl) v3 s3
          have hkb := hbuild2 swl hde2
          obtain ⟨sw_list, hsw_map, hsw_view⟩ :=
            build_sw_map viewHw viewSw viewOpt viewFlat viewChain sz swl (hwl.length + swl.length)
              hkb v3 hv3
          obtain ⟨_, hopt_it, hflat, hchain, hchnext, _, _, _, hsz0, hcap⟩ := hkb
          obtain ⟨ii2, hii2, hopt_view⟩ := hopt_it (some m)
          obtain ⟨fl, hfl, hfl_view⟩ := hflat ii2
          obtain ⟨ch, hch, hch_view⟩ := hchain fl sw_list
          have hch_eq : viewChain ch =
              (hwl.map fun x => mkKeyParameter x hw_sec_level) ++
                (swl.map fun x => mkKeyParameter x 100#i32) := by
            rw [hch_view, hfl_view, hopt_view, hsw_view]
            simp [hm_view, hv2]
          obtain ⟨params, hcol, hparams_val⟩ := chain_collect_ok viewChain hchnext ch sz hsz0 (by
            rw [hch_eq, List.length_append, List.length_map, List.length_map]; exact hcap)
          refine ⟨.Ok (.Cache params), ?_, ?_⟩
          · unfold read_characteristics_file
            simp [hpb, hpp, hr, ha, hs, core.hint.must_use, hc, hdec, ha1, hs1, hc1,
              core.result.Result.Insts.CoreOpsTry.branch, legacy_blob.Blob.impl.value, hval,
              hstream, hrkp1, ha2, hs2, hc2, alloc.vec.IntoIteratorVec.into_iter]
            erw [Std.bind_ok, hm_map, Std.bind_ok]
            simp [hrkp2, ha3, hs3, hc3]
            erw [Std.bind_ok, hsw_map, Std.bind_ok, hii2, Std.bind_ok, hfl, Std.bind_ok, hch,
              Std.bind_ok, hcol, Std.bind_ok]
          · refine ⟨fun f1' hf1' hwl' hhwl' => ?_, fun c hc_f => False.elim (hnot_fail1 c hc_f)⟩
            rw [hfp1] at hf1'; cases hf1'; rw [hde1] at hhwl'; cases hhwl'
            refine ⟨fun f2' hf2' swl' hswl' => ?_, fun c hc_fail => ?_⟩
            · rw [hfp2] at hf2'; cases hf2'; rw [hde2] at hswl'; cases hswl'
              exact ⟨params, rfl, hparams_val.trans hch_eq⟩
            · rcases hc_fail with ⟨h1 | ⟨f2', h1, hoth⟩, _⟩ | ⟨⟨_, h1⟩ | ⟨f2', h1, hcor_e⟩, _⟩
              · rw [hfp2] at h1; cases h1
              · rw [hfp2] at h1; cases h1; rw [hde2] at hoth; cases hoth
              · rw [hfp2] at h1; cases h1
              · rw [hfp2] at h1; cases h1; rw [hde2] at hcor_e; cases hcor_e

/-- **Spec theorem for `keystore2::legacy_blob::{keystore2::legacy_blob::LegacyBlobLoader}::read_characteristics_file`**

boundary(read_generic_blob, decrypt_if_required, read_key_parameters, SuperKey::decrypt):
`read_generic_blob`, `decrypt_if_required`, and `read_key_parameters` are left opaque by
extraction, so the file-read and header/type outcomes come from `ReadGenericBlobContract`, the
decryption and locked-component dispatch comes from `DecryptIfRequiredContract` (together with the
`Encrypted` outcome observed in `hdec`), and parameter-list decoding comes from
`CharacteristicsDecodeContract` / `CharacteristicsCacheDecodeContract`. The statement also pins the
outcome of `SuperKey::decrypt` on the encrypted value (one call): the AES-GCM decryption under the
super key is not modelled (ledger row BD-111).
dropped effect: the `ZVec` `z` of the `Decrypted` value of an unencrypted Keymaster blob is dropped
when the function returns the error; the plaintext `ZVec` of an encrypted value is dropped: for
`EncryptedCharacteristics` after its bytes are copied into a `Vec` (legacy_blob.rs:644-652), for
`EncryptedGeneric` likewise (669-679), for `Encrypted` as the value `Decrypted` that the function
discards when it returns the error (709-716). Discarding a nonempty plaintext `ZVec` runs
`ZVec::drop`, which wipes its bytes and attempts to unlock them (`munlock`), and logs with `error!`
when `munlock` fails (crypto/zvec.rs:74-89); an enabled logger that panics could unwind there, so
the typed error would not be returned. Idealisation I1 erases `Drop::drop`, which excludes that
run; S1 had no premise about `ZVec::drop`, and none is added here, so that the S1 statements
follow from this one.
conditional: the statement pins the outcome `fr` of `file` at the path of the file and, when the
file has a good header and a value, that value `v`. Then:
if the characteristics file is absent, `read_characteristics_file` returns `Ok (Cache params)`
with `params` empty, whatever the prefix;
if it cannot be opened or read, or is shorter than its header or its value, or is an unencrypted
Keymaster blob (`BlobKmPlain`) whose value cannot be converted into a `ZVec` (`zconv` gives an
error: its `mlock` fails), it returns an error of class `other` (an `io::Error`, `Error::BadLen` or
a `ZVec` error);
if it has another version than 3, or is a super key without a salt, or has an unknown type, it
returns an error whose root cause is `Rc VALUE_CORRUPTED`, the number 8 (class `ks`);
if it is an unencrypted Keymaster blob (type 4, neither encryption flag set) whose conversion into
a `ZVec` gives `z`, or a `Generic` blob (type 1, not encrypted), which hold no key characteristics,
it returns an error whose root cause is `Rc VALUE_CORRUPTED` (the value `Decrypted z` or `Generic`
is passed through `decrypt_if_required` and fails the test for key characteristics);
if it is encrypted and there is no super key, or it is a password-encrypted blob, it returns an
error whose root cause is `legacy_blob::Error::LockedComponent`: of class `other`, and
`LockedComponent` through the finer observation `detail`;
if it holds a `Characteristics` value `d` (type 5, not encrypted) whose key parameter list is
complete (`frameParams` gives `f`) and whose elements give the values `vals` (`decodeElems`), it
returns `Ok (File params)`, where `params` has one key parameter for each value, in order, with the
security level `SecurityLevel::KEYSTORE`, the number 100 (the bytes after the list are ignored);
if reading that list fails with the class `c` (`ParamsFail`: a field cut off, a section too long, a
range outside the indirect section or a bogus tag type), it returns an error of class `c`;
if it holds a `CharacteristicsCache` value `d` (type 6) with two complete key parameter lists, the
elements of the first (`f1`) giving `hwl` and those of the second, read from the bytes after the
first (`f1.rest`), giving `swl`, it returns `Ok (Cache params)`: the parameters of `hwl` with the
security level `hw_sec_level`, then those of `swl` with the security level
`SecurityLevel::KEYSTORE` (100); if reading the first list fails with the class `c`, it returns an
error of class `c` (in the Rust source this path returns before the second list is read); if the
first list gives `hwl` and reading the second fails with the class `c`, it returns an error of
class `c`;
if it is encrypted (`EncryptedCharacteristics`, `Encrypted` or `EncryptedGeneric`, with the IV `iv`,
the tag `tag` and the ciphertext `d`) and the super key is keystore2's `SuperKey` behind `k`: when
the decryption of the ciphertext with the IV and the tag returns an error `x` whose cause chain can
be walked, it returns an error with the root cause of `x`; when it returns the plaintext `z`, an
`EncryptedCharacteristics` file is read as the `Characteristics` value of the slice view `s` of `z`
(`Ok (File params)`, or an error of class `c` when reading the list of `s` fails with the class
`c`), and an `Encrypted` or `EncryptedGeneric` file, which holds no key characteristics, gives an
error whose root cause is `Rc VALUE_CORRUPTED` (the decrypted value is `Decrypted` or `Generic`).
Hypotheses: the contract for opaque `read_generic_blob` (`ReadGenericBlobContract`), the outcome
`fr` of `file`, and the value `v` of a file with a good header (`hv`); the `context` assumption for
an `anyhow::Error`; and the message assumptions. Where a blob is passed to opaque
`decrypt_if_required` (`hdir`): its contract (`DecryptIfRequiredContract`) and the `context`
assumption for an `anyhow::Error`.
For a corrupted file: the value 8 of the constant `VALUE_CORRUPTED` (`ValueCorruptedSpec`). For a
file that holds no key characteristics (`hks`, and in `hdec` for a decrypted `Encrypted` or
`EncryptedGeneric` value): the `context` assumption for a `keystore2::error::Error` and the value
8 of `VALUE_CORRUPTED`. For a locked file (`hdctx`): the `context` assumption for an
`anyhow::Error` seen through `detail` (the contract gives `walks` for the `LockedComponent` error).
For an encrypted file with a super key (`hdec`): the super key is keystore2's `SuperKey`, the
decryption returns, and an error `x` of it can be walked; for a plaintext `z`: for
`EncryptedCharacteristics` and `EncryptedGeneric`, whose plaintext bytes `decrypt_if_required`
copies (legacy_blob.rs:644-652, 669-679), the slice view of `z` returns; for `Encrypted`, whose
plaintext it keeps as `Decrypted z` without taking its slice view (654-668), the observed outcome
`Ok (Blob flags (Decrypted z))` of opaque `decrypt_if_required` (`DecryptIfRequiredContract` states
that outcome only together with the slice view).
Where a key parameter list is read (`hchar` via `CharacteristicsDecodeContract`, `hcache` via
`CharacteristicsCacheDecodeContract`, and in `hdec` for `EncryptedCharacteristics`): the contract for
opaque `read_key_parameters` and the `context` assumption
for an `anyhow::Error`; where the list is corrupted (`frameParams` gives `corrupted`, or the
elements give `corrupted`: a section too long or a bogus tag type), that the constant
`VALUE_CORRUPTED` returns (`∃ rc, VALUE_CORRUPTED = ok rc`), since the contract gives the error of
such a list only then: for the first list of a cache, for the second list once the first is read,
and for the list of a decrypted `EncryptedCharacteristics`; no element of the list has a byte range
that ends past `usize::MAX` (the contract says nothing about such a list); and, where every list is
complete, the assumptions about the iterator adapters that build the result, with the views
`viewSw`, `viewOpt`, `viewHw`, `viewFlat` and `viewChain` (with the `map` adapter of the hardware
list of a cache, which the translation builds before the second read), the bound on the vector,
and, when the software list (the one list of a file, the second list of a cache) is not empty, the
value 100 of the constant `KEYSTORE` (`KeystoreSecurityLevelSpec`): the closure of the software
list reads it once per element (legacy_blob.rs:733), and building the `map` adapter does not; when
the software list is empty, the observed outcome of the `map` call on its empty iterator, an
adapter whose view `viewSw` is empty (`MapSwSpec` states that outcome only for a closure that
returns on every value, which needs `KEYSTORE`).
Intent: the code legacy_blob.rs:701-704 and the caller `characteristics_file_to_cache`
(legacy_importer.rs:488-492), which keeps a `Cache` as it is: a key without a characteristics file
has no legacy parameters to add.
Intent: the code legacy_blob.rs:698-699 (the error of the read is returned with a context), the
code of `new_from_stream` (457-460: the error of the conversion is returned with a context) and
the test `read_golden_key_blob_too_short_test` (legacy_blob/tests.rs:138-145: a short blob is
`Error::BadLen`).
Intent: the code of `new_from_stream` (legacy_blob.rs:384-387, 462-470) and of
`read_characteristics_file` (698-699: the error is returned with a context).
Intent: the test `test_with_encrypted_characteristics` (legacy_blob/tests.rs:314-400: without the
super key, the root cause downcasts to `Error::LockedComponent`) and the caller
legacy_importer.rs:606-624, which checks for that error.
Intent: the code legacy_blob.rs:639-682 (for each of the three values the error of the decryption
is returned with a context) and 706-707, and the doc comment 625-632.
Intent: the code legacy_blob.rs:709-716 ("Characteristics file does not hold key
characteristics.").
Intent: the code legacy_blob.rs:457-460 (an unencrypted Keymaster blob is read as `Decrypted`),
633-638 (`Decrypted` is passed through) and 709-716 ("Characteristics file does not hold key
characteristics."); the test `test_legacy_blobs` (legacy_blob/tests.rs:255-262) reads such a blob
as `Decrypted` of its value.
Intent: the code legacy_blob.rs:654-682 (`Encrypted` decrypts to `Decrypted`, `EncryptedGeneric` to
`Generic`) and 709-716 ("Characteristics file does not hold key characteristics.").
Intent: the code legacy_blob.rs:730-740 (each value of the one list becomes a `KeyParameter` at
`SecurityLevel::KEYSTORE`, and a characteristics file gives `File`) and the doc comment 517-519 (a
characteristics file stores one list). No test reads an unencrypted characteristics file; the
encrypted file of the `EncryptedCharacteristics` case decrypts to this value.
Intent: the doc comment legacy_blob.rs:625-632 (`EncryptedCharacteristics` maps to
`Characteristics`) and the code 639-653, 730-740. The test `test_with_encrypted_characteristics`
(legacy_blob/tests.rs:314-400) asserts the parameters read from an encrypted file
(`structured_test_params()`), with a super key of the test type `TestKey`, which is not keystore2's
`SuperKey` and so is outside `SuperKeyArc`; the on-device test `keystore2_encrypted_characteristics`
(tests/legacy_blobs/keystore2_legacy_blob_tests.rs:128-340) runs the decryption with keystore2's
super key and compares the authorizations that keystore2 imports with `structured_test_params()`.
Intent: the code legacy_blob.rs:718-740 and its comment 719-720 ("the first is the hardware
enforced list"). The test `test_legacy_blobs` (legacy_blob/tests.rs:177-297) exercises this parse of
the cache files `USRPKEY_AUTHBOUND_CHR` and `USRPKEY_NON_AUTHBOUND_CHR` but does not assert the
lists (it binds them to `_params`); the on-device test `keystore2_encrypted_certificates`
(tests/legacy_blobs/keystore2_legacy_blob_tests.rs:371-552) compares the authorizations that
keystore2 imports from such a file with `structured_test_params_cache()`.
Intent: the code legacy_blob.rs:720-723 (the error of the first list is returned with a context)
and the doc comment of `read_key_parameters` (legacy_blob.rs:517-546, the layout that a corrupted
list breaks).
Intent: the code legacy_blob.rs:730-731 (the error of the list is returned with a context) and the
doc comment legacy_blob.rs:517-546.
Intent: the code legacy_blob.rs:639-653 (`EncryptedCharacteristics` decrypts to `Characteristics`)
and 730-731 (the error of the list is returned with a context), and the doc comment
legacy_blob.rs:517-546.
Intent: the code legacy_blob.rs:730-731 and the doc comment legacy_blob.rs:517-546. -/
@[step]
theorem read_characteristics_file_spec (root : anyhow.Error → ErrRoot) (hmsg : MessageSpecs)
    (walks : anyhow.Error → Prop) (hctx : AnyWalkedCtxSpec walks root (Option legacy_blob.Blob))
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hps : PathSpecs pview view) (henc : EncodeAliasContract)
    (file : List Std.U8 → Option FileRead) (zconv : ZVecConv)
    (h64 : System.Platform.numBits = 64)
    (hrgb : ReadGenericBlobContract h64 pview file zconv root walks)
    (self : legacy_blob.LegacyBlobLoader) (uid : utils.AppUid) (pre al : Str) (tp ta : String)
    (hpre : utf8Bytes tp = pre.val) (hal : utf8Bytes ta = al.val) (hw_sec_level : SecurityLevel)
    (super_key : Option (alloc.sync.Arc (Dyn (fun (_dyn : Type) => utils.AesGcm _dyn))))
    (user : utils.AndroidUserId)
    (hu : utils.AppUid.owning_user uid = ok user)
    (hlen : 2 * (chrFileBytes (view self.path) user uid pre.val al.val).length ≤ Std.Isize.max)
    (fr : FileRead)
    (hfile : file (chrFileBytes (view self.path) user uid pre.val al.val) = some fr)
    (v : legacy_blob.BlobValue)
    (hv : ∀ bs, fr = .bytes bs → BlobHeaderOk bs → (∃ v', BlobValueOf bs v') → BlobValueOf bs v)
    (detail : anyhow.Error → ExternalsMore.ErrDetail)
    (hdir : (∃ bs, fr = .bytes bs ∧ (BlobHeaderOk bs ∧ BlobValueOf bs v ∨
        BlobKmPlain bs ∧ ∃ z, zconv (blobPayload bs) = .Ok z)) →
      DecryptIfRequiredContract root detail walks ∧ AnyWalkedCtxSpec walks root legacy_blob.Blob)
    (hvc : ∀ bs, fr = .bytes bs → BlobCorrupted bs → ValueCorruptedSpec)
    (hks : (∃ bs, fr = .bytes bs ∧ (BlobHeaderOk bs ∧ BlobValueOf bs v ∧ (∃ d, v = .Generic d) ∨
        BlobKmPlain bs ∧ ∃ z, zconv (blobPayload bs) = .Ok z)) →
      KsErrCtxSpec root legacy_blob.LegacyKeyCharacteristics ∧ ValueCorruptedSpec)
    (hdctx : ∀ bs, fr = .bytes bs → BlobHeaderOk bs → BlobValueOf bs v →
      LegacyValueLocked super_key v → AnyDetailCtxSpec walks detail legacy_blob.Blob)
    (viewHw : HwMap → List key_parameter.KeyParameter)
    (viewSw : SwMap → List key_parameter.KeyParameter) (viewOpt : HwOpt → List HwMap)
    (viewFlat : HwFlat → List key_parameter.KeyParameter)
    (viewChain : ParamChain → List key_parameter.KeyParameter) (sz : Std.Usize)
    (hchar : ∀ bs, fr = .bytes bs → BlobHeaderOk bs → BlobValueOf bs v → ∀ d,
      v = .Characteristics d →
      CharacteristicsDecodeContract root walks viewHw viewSw viewOpt viewFlat viewChain sz d.val)
    (hcache : ∀ bs, fr = .bytes bs → BlobHeaderOk bs → BlobValueOf bs v → ∀ d,
      v = .CharacteristicsCache d →
      CharacteristicsCacheDecodeContract root walks viewHw viewSw viewOpt viewFlat viewChain sz
        d.val)
    (hdec : ∀ k, super_key = some k → ∀ bs, fr = .bytes bs → BlobHeaderOk bs →
      BlobValueOf bs v → ∀ iv tag d, EncryptedBlobValue v iv tag d →
      SuperKeyArc k ∧ ∃ r, superKeyDecrypt k (alloc.vec.Vec.deref d) (alloc.vec.Vec.deref iv)
        (alloc.vec.Vec.deref tag) = ok r ∧ (∀ x, r = .Err x → walks x) ∧
      ∀ z, r = .Ok z →
        (v = .EncryptedCharacteristics iv tag d → ∃ s, zvecSlice z = ok s ∧
          CharacteristicsDecodeContract root walks viewHw viewSw viewOpt viewFlat viewChain sz
            s.val) ∧
        (v = .EncryptedGeneric iv tag d → ∃ s, zvecSlice z = ok s) ∧
        (v = .Encrypted iv tag d →
          decrypt_if_required (some k) { flags := bs.getD 2 0#u8, value := v } =
            ok (.Ok { flags := bs.getD 2 0#u8, value := .Decrypted z })) ∧
        (v ≠ .EncryptedCharacteristics iv tag d →
          KsErrCtxSpec root legacy_blob.LegacyKeyCharacteristics ∧ ValueCorruptedSpec)) :
    read_characteristics_file self uid pre al hw_sec_level super_key
      ⦃ (result : core.result.Result legacy_blob.LegacyKeyCharacteristics anyhow.Error) =>
      (fr = .absent → ∃ params, result = .Ok (.Cache params) ∧ params.val = []) ∧
      (LegacyBlobReadFailed zconv fr → ErrWithRoot root result ErrRoot.other) ∧
      (∀ bs, fr = .bytes bs → BlobCorrupted bs →
        ErrWithRoot root result (ErrRoot.ks (error.Error.Rc 8#i32))) ∧
      (∀ bs, fr = .bytes bs → BlobKmPlain bs → (∃ z, zconv (blobPayload bs) = .Ok z) →
        ErrWithRoot root result (ErrRoot.ks (error.Error.Rc 8#i32))) ∧
      (∀ bs, fr = .bytes bs → BlobHeaderOk bs → BlobValueOf bs v →
        CharacteristicsBlobOutcome root detail hw_sec_level super_key v result) ⦄ := by
  obtain ⟨pb, hpb, hvpb⟩ := chrPath_ok pview view hps henc self uid al pre ta tp hal hpre user hu hlen
  obtain ⟨pp, hpp, hvpp⟩ := hps.2.2.2.1 pb
  have hfile_pp : file (pview pp) = some fr := by rw [hvpp, hvpb]; exact hfile
  have ⟨hrgb_abs, hrgb_fail, hrgb_bytes⟩ := hrgb pp
  cases hfr : fr with
  | absent =>
    subst hfr
    have hr := hrgb_abs hfile_pp
    obtain ⟨a, ha⟩ := hmsg.2 (toStr "keystore2/src/legacy_blob.rs:699")
    obtain ⟨s, hs⟩ := hmsg.1 a
    have hc := hctx.1 (Or.inl rfl) none s
    unfold read_characteristics_file
    simp [hpb, hpp, hr, ha, hs, core.hint.must_use, hc,
      core.result.Result.Insts.CoreOpsTry.branch, LegacyBlobReadFailed,
      alloc.vec.Vec.new, alloc.vec.Vec.from, Slice.from, alloc.vec.Vec.val, Slice.val,
      Data.ListN.ListN.fromList, Data.ListN.ListN.toList]
  | failed =>
    subst hfr
    obtain ⟨e, hr, hroot, hwalk⟩ := hrgb_fail hfile_pp
    obtain ⟨e', hres, hroot'⟩ := rcf_read_err self uid pre al hw_sec_level super_key pb pp hpb hpp
      hmsg root walks hctx e hr hwalk
    rw [hres, Aeneas.Std.WP.spec_ok]
    simp [ErrWithRoot, hroot', hroot]
  | bytes bs =>
    subst hfr
    have ⟨hb_val, hb_km_ok, hb_km_err, hb_bad, hb_cor⟩ := hrgb_bytes bs hfile_pp
    rcases classify_bytes h64 bs with hbad | hcor | hkm | ⟨hhdr, v', hv'⟩
    · have hnot_hdr : ¬ BlobHeaderOk bs := by
        intro ⟨h1, _, h3⟩
        rcases hbad with hlt | ⟨_, _, hlt⟩ <;> omega
      obtain ⟨e, hr, hroot, hwalk⟩ := hb_bad hbad
      obtain ⟨e', hres, hroot'⟩ := rcf_read_err self uid pre al hw_sec_level super_key pb pp hpb hpp
        hmsg root walks hctx e hr hwalk
      rw [hres, Aeneas.Std.WP.spec_ok]
      refine ⟨by simp, fun _ => ⟨e', rfl, hroot'.trans hroot⟩,
        fun bs' hbs' hcor' => ?_,
        fun bs' hbs' hkm' _ => (by cases hbs'; exact False.elim (hnot_hdr hkm'.1)),
        fun bs' hbs' hhdr' _ => (by cases hbs'; exact False.elim (hnot_hdr hhdr'))⟩
      cases hbs'
      rcases hcor' with ⟨hge, hne⟩ | ⟨hhdr', _⟩
      · rcases hbad with hlt | ⟨heq, _, _⟩
        · omega
        · exact False.elim (hne heq)
      · exact False.elim (hnot_hdr hhdr')
    · have hnot_bad : ¬ BlobBadLen bs := by
        intro hbad
        rcases hcor with ⟨hge, hne⟩ | ⟨⟨h1, _, h3⟩, _⟩
        · rcases hbad with hlt | ⟨heq, _, _⟩ <;> [omega; exact hne heq]
        · rcases hbad with hlt | ⟨_, _, hlt⟩ <;> omega
      have hnot_km : ¬ BlobKmPlain bs := by
        intro ⟨⟨_, h2, _⟩, h4, _⟩
        rcases hcor with ⟨_, hne⟩ | ⟨_, (⟨h27, _⟩ | hnotin)⟩
        · exact hne h2
        · rcases h27 with h2' | h7' <;> omega
        · exact hnotin (by simp [h4])
      have hvc' : VALUE_CORRUPTED = ok 8#i32 := hvc bs rfl hcor
      obtain ⟨e, hr, hroot, hwalk⟩ := hb_cor hcor 8#i32 hvc'
      obtain ⟨e', hres, hroot'⟩ := rcf_read_err self uid pre al hw_sec_level super_key pb pp hpb hpp
        hmsg root walks hctx e hr hwalk
      rw [hres, Aeneas.Std.WP.spec_ok]
      refine ⟨by simp, fun hf => ?_,
        fun _ _ _ => ⟨e', rfl, hroot'.trans hroot⟩,
        fun bs' hbs' hkm' _ => (by cases hbs'; exact False.elim (hnot_km hkm')),
        fun bs' hbs' hhdr' hv' => (by cases hbs'; exact False.elim (blob_value_not_corrupted hv' hcor hhdr'))⟩
      rcases hf with h | ⟨bs', hbs', h1 | ⟨h2, _⟩⟩
      · cases h
      · cases hbs'; exact False.elim (hnot_bad h1)
      · cases hbs'; exact False.elim (hnot_km h2)
    · have hnot_bad : ¬ BlobBadLen bs := by
        intro hbad
        rcases hkm with ⟨⟨h1, _, h3⟩, _, _⟩
        rcases hbad with hlt | ⟨_, _, hlt⟩ <;> omega
      have hnot_cor : ¬ BlobCorrupted bs := by
        intro hcor
        rcases hkm with ⟨⟨_, h2, _⟩, h4, _⟩
        rcases hcor with ⟨_, hne⟩ | ⟨_, (⟨h27, _⟩ | hnotin)⟩
        · exact hne h2
        · rcases h27 with h2' | h7' <;> omega
        · exact hnotin (by simp [h4])
      cases hz : zconv (blobPayload bs) with
      | Ok z =>
        have hr := hb_km_ok hkm z hz
        obtain ⟨hdir_c, hctxB⟩ := hdir ⟨bs, rfl, Or.inr ⟨hkm, z, hz⟩⟩
        obtain ⟨hks_c, hvc_c⟩ := hks ⟨bs, rfl, Or.inr ⟨hkm, z, hz⟩⟩
        have hdec_z := hdir_c.1 super_key { flags := bs.getD 2 0#u8, value := .Decrypted z }
          (Or.inr (Or.inr (Or.inr rfl)))
        obtain ⟨e', hres, hroot'⟩ := rcf_not_char_err self uid pre al hw_sec_level super_key pb pp
          { flags := bs.getD 2 0#u8, value := .Decrypted z }
          { flags := bs.getD 2 0#u8, value := .Decrypted z }
          hpb hpp hmsg root walks hctx hctxB hks_c hvc_c hr hdec_z (Or.inr ⟨z, rfl⟩)
        rw [hres, Aeneas.Std.WP.spec_ok]
        refine ⟨by simp, fun hf => ?_,
          fun bs' hbs' hcor' => (by cases hbs'; exact False.elim (hnot_cor hcor')),
          fun _ _ _ _ => ⟨e', rfl, hroot'⟩,
          fun bs' hbs' _ hv' => (by cases hbs'; exact False.elim (blob_value_not_kmplain hv' hkm))⟩
        rcases hf with h | ⟨bs', hbs', h1 | ⟨_, x, hx⟩⟩
        · cases h
        · cases hbs'; exact False.elim (hnot_bad h1)
        · cases hbs'; rw [hz] at hx; cases hx
      | Err x =>
        obtain ⟨e, hr, hroot, hwalk⟩ := hb_km_err hkm x hz
        obtain ⟨e', hres, hroot'⟩ := rcf_read_err self uid pre al hw_sec_level super_key pb pp hpb hpp
          hmsg root walks hctx e hr hwalk
        rw [hres, Aeneas.Std.WP.spec_ok]
        refine ⟨by simp, fun _ => ⟨e', rfl, hroot'.trans hroot⟩,
          fun bs' hbs' hcor' => (by cases hbs'; exact False.elim (hnot_cor hcor')),
          fun bs' hbs' _ ⟨z, hz'⟩ => (by cases hbs'; rw [hz] at hz'; cases hz'),
          fun bs' hbs' _ hv' => (by cases hbs'; exact False.elim (blob_value_not_kmplain hv' hkm))⟩
    · have hv_bs : BlobValueOf bs v := hv bs rfl hhdr ⟨v', hv'⟩
      have hnot_bad : ¬ BlobBadLen bs := by
        intro hbad
        rcases hhdr with ⟨h1, _, h3⟩
        rcases hbad with hlt | ⟨_, _, hlt⟩ <;> omega
      have hnot_cor : ¬ BlobCorrupted bs := fun hcor => blob_value_not_corrupted hv_bs hcor hhdr
      have hnot_km : ¬ BlobKmPlain bs := fun hkm => blob_value_not_kmplain hv_bs hkm
      have hnot_fail : ¬ LegacyBlobReadFailed zconv (.bytes bs) := by
        intro hf
        rcases hf with h | ⟨bs', hbs', h1 | ⟨h2, _⟩⟩
        · cases h
        · cases hbs'; exact hnot_bad h1
        · cases hbs'; exact hnot_km h2
      have hr := hb_val hhdr v hv_bs
      obtain ⟨hdir_c, hctxB⟩ := hdir ⟨bs, rfl, Or.inl ⟨hhdr, hv_bs⟩⟩
      cases hv_ctor : v with
      | Decrypted _ =>
        rw [hv_ctor] at hv_bs; exact False.elim hv_bs
      | Generic d =>
        rw [hv_ctor] at hv_bs hr
        obtain ⟨hks_c, hvc_c⟩ := hks ⟨bs, rfl, Or.inl ⟨hhdr, by rw [hv_ctor]; exact hv_bs, d, hv_ctor⟩⟩
        have hdec_g := hdir_c.1 super_key { flags := bs.getD 2 0#u8, value := .Generic d } (Or.inl rfl)
        obtain ⟨e', hres, hroot'⟩ := rcf_not_char_err self uid pre al hw_sec_level super_key pb pp
          { flags := bs.getD 2 0#u8, value := .Generic d }
          { flags := bs.getD 2 0#u8, value := .Generic d }
          hpb hpp hmsg root walks hctx hctxB hks_c hvc_c hr hdec_g (Or.inl ⟨d, rfl⟩)
        rw [hres, Aeneas.Std.WP.spec_ok]
        refine ⟨by simp, fun hf => False.elim (hnot_fail hf),
          fun bs' hbs' hc => (by cases hbs'; exact False.elim (hnot_cor hc)),
          fun bs' hbs' hk' _ => (by cases hbs'; exact False.elim (hnot_km hk')),
          fun _ _ _ _ => ⟨fun hl => ?_, fun _ _ => ⟨e', rfl, hroot'⟩,
            fun _ h => (by cases h), fun _ h => (by cases h),
            fun _ _ _ _ _ heb => ?_⟩⟩
        · rcases hl with ⟨_, h | h | h⟩ | h <;> simp [blobValueIndex] at h
        · rcases heb with h | h | h <;> cases h
      | PwEncrypted iv tag d salt n =>
        rw [hv_ctor] at hv_bs hr
        have hlocked : LegacyValueLocked super_key (.PwEncrypted iv tag d salt n) := Or.inr rfl
        have hdctx_c := hdctx bs rfl hhdr (by rw [hv_ctor]; exact hv_bs) (by rw [hv_ctor]; exact hlocked)
        obtain ⟨e, hdec_e, hroot_e, hdet_e, hwalk_e⟩ :=
          hdir_c.2.1 super_key { flags := bs.getD 2 0#u8, value := .PwEncrypted iv tag d salt n }
            (Or.inr rfl)
        obtain ⟨e', hres, hroot', hdet'⟩ := rcf_decrypt_err_detail self uid pre al hw_sec_level
          super_key pb pp { flags := bs.getD 2 0#u8, value := .PwEncrypted iv tag d salt n }
          hpb hpp hmsg root detail walks hctx hctxB hdctx_c hr e hdec_e hwalk_e
        rw [hres, Aeneas.Std.WP.spec_ok]
        refine ⟨by simp, fun hf => False.elim (hnot_fail hf),
          fun bs' hbs' hc => (by cases hbs'; exact False.elim (hnot_cor hc)),
          fun bs' hbs' hk' _ => (by cases hbs'; exact False.elim (hnot_km hk')),
          fun _ _ _ _ => ⟨fun _ => ⟨e', rfl, hroot'.trans hroot_e, hdet'.trans hdet_e⟩,
            fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h),
            fun _ _ _ _ _ heb => ?_⟩⟩
        rcases heb with h | h | h <;> cases h
      | Characteristics d =>
        rw [hv_ctor] at hv_bs hr
        have hdec_c := hdir_c.1 super_key { flags := bs.getD 2 0#u8, value := .Characteristics d }
          (Or.inr (Or.inl rfl))
        have hcd := hchar bs rfl hhdr (by rw [hv_ctor]; exact hv_bs) d hv_ctor
        obtain ⟨result, hres, hdec_out⟩ := rcf_char_file_ok self uid pre al hw_sec_level super_key
          pb pp { flags := bs.getD 2 0#u8, value := .Characteristics d }
          { flags := bs.getD 2 0#u8, value := .Characteristics d }
          d hpb hpp hmsg root walks hctx hctxB hr hdec_c rfl
          viewHw viewSw viewOpt viewFlat viewChain sz hcd
        rw [hres, Aeneas.Std.WP.spec_ok]
        refine ⟨by simp, fun hf => False.elim (hnot_fail hf),
          fun bs' hbs' hc => (by cases hbs'; exact False.elim (hnot_cor hc)),
          fun bs' hbs' hk' _ => (by cases hbs'; exact False.elim (hnot_km hk')),
          fun _ _ _ _ => ⟨fun hl => ?_, fun _ h => (by cases h),
            fun d' hd' => (by cases hd'; exact hdec_out),
            fun _ h => (by cases h), fun _ _ _ _ _ heb => ?_⟩⟩
        · rcases hl with ⟨_, h | h | h⟩ | h <;> simp [blobValueIndex] at h
        · rcases heb with h | h | h <;> cases h
      | CharacteristicsCache d =>
        rw [hv_ctor] at hv_bs hr
        have hdec_c := hdir_c.1 super_key { flags := bs.getD 2 0#u8, value := .CharacteristicsCache d }
          (Or.inr (Or.inr (Or.inl rfl)))
        have hcd := hcache bs rfl hhdr (by rw [hv_ctor]; exact hv_bs) d hv_ctor
        obtain ⟨result, hres, hdec_out⟩ := rcf_char_cache_ok self uid pre al hw_sec_level super_key
          pb pp { flags := bs.getD 2 0#u8, value := .CharacteristicsCache d }
          { flags := bs.getD 2 0#u8, value := .CharacteristicsCache d }
          d hpb hpp hmsg root walks hctx hctxB hr hdec_c rfl
          viewHw viewSw viewOpt viewFlat viewChain sz hcd
        rw [hres, Aeneas.Std.WP.spec_ok]
        refine ⟨by simp, fun hf => False.elim (hnot_fail hf),
          fun bs' hbs' hc => (by cases hbs'; exact False.elim (hnot_cor hc)),
          fun bs' hbs' hk' _ => (by cases hbs'; exact False.elim (hnot_km hk')),
          fun _ _ _ _ => ⟨fun hl => ?_, fun _ h => (by cases h),
            fun _ h => (by cases h),
            fun d' hd' => (by cases hd'; exact hdec_out),
            fun _ _ _ _ _ heb => ?_⟩⟩
        · rcases hl with ⟨_, h | h | h⟩ | h <;> simp [blobValueIndex] at h
        · rcases heb with h | h | h <;> cases h
      | EncryptedCharacteristics iv tag d =>
        rw [hv_ctor] at hv_bs hr
        cases hsk : super_key with
        | none =>
          subst hsk
          have hlocked : LegacyValueLocked none (.EncryptedCharacteristics iv tag d) :=
            Or.inl ⟨rfl, Or.inl rfl⟩
          have hdctx_c := hdctx bs rfl hhdr (by rw [hv_ctor]; exact hv_bs)
            (by rw [hv_ctor]; exact hlocked)
          obtain ⟨e, hdec_e, hroot_e, hdet_e, hwalk_e⟩ :=
            hdir_c.2.1 none { flags := bs.getD 2 0#u8, value := .EncryptedCharacteristics iv tag d }
              (Or.inl ⟨rfl, Or.inl rfl⟩)
          obtain ⟨e', hres, hroot', hdet'⟩ := rcf_decrypt_err_detail self uid pre al hw_sec_level
            none pb pp { flags := bs.getD 2 0#u8, value := .EncryptedCharacteristics iv tag d }
            hpb hpp hmsg root detail walks hctx hctxB hdctx_c hr e hdec_e hwalk_e
          rw [hres, Aeneas.Std.WP.spec_ok]
          refine ⟨by simp, fun hf => False.elim (hnot_fail hf),
            fun bs' hbs' hc => (by cases hbs'; exact False.elim (hnot_cor hc)),
            fun bs' hbs' hk' _ => (by cases hbs'; exact False.elim (hnot_km hk')),
            fun _ _ _ _ => ⟨fun _ => ⟨e', rfl, hroot'.trans hroot_e, hdet'.trans hdet_e⟩,
              fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h),
              fun _ h => (by cases h)⟩⟩
        | some k =>
          subst hsk
          obtain ⟨hska, r, hdec_r, hwalk_err, hdec_ok⟩ :=
            hdec k rfl bs rfl hhdr (by rw [hv_ctor]; exact hv_bs) iv tag d
              (Or.inl hv_ctor)
          have ⟨hdo_ok, hdo_err, _⟩ := hdir_c.2.2.1 k (bs.getD 2 0#u8) iv tag d hska
          cases r with
          | Err x =>
            obtain ⟨e, hdec_e, hroot_e, _, hwalk_e⟩ := hdo_err x hdec_r (hwalk_err x rfl)
            obtain ⟨e', hres, hroot'⟩ := rcf_decrypt_err self uid pre al hw_sec_level (some k)
              pb pp { flags := bs.getD 2 0#u8, value := .EncryptedCharacteristics iv tag d }
              hpb hpp hmsg root walks hctx hctxB hr e hdec_e hwalk_e
            rw [hres, Aeneas.Std.WP.spec_ok]
            refine ⟨by simp, fun hf => False.elim (hnot_fail hf),
              fun bs' hbs' hc => (by cases hbs'; exact False.elim (hnot_cor hc)),
              fun bs' hbs' hk' _ => (by cases hbs'; exact False.elim (hnot_km hk')),
              fun _ _ _ _ => ⟨fun hl => ?_, fun _ h => (by cases h),
                fun _ h => (by cases h), fun _ h => (by cases h),
                fun k' hk' iv' tag' d' heb => ?_⟩⟩
            · rcases hl with ⟨h, _⟩ | h
              · cases h
              · simp [blobValueIndex] at h
            · cases hk'
              rcases heb with h | h | h <;> try cases h
              refine ⟨fun x' hx' => ?_, fun z hz => ?_⟩
              · have heq : core.result.Result.Err x = core.result.Result.Err x' :=
                  Result.ok_injective (hdec_r.symm.trans hx')
                injection heq with heq; subst heq
                exact ⟨e', rfl, hroot'.trans hroot_e⟩
              · have := Result.ok_injective (hdec_r.symm.trans hz)
                cases this
          | Ok z =>
            obtain ⟨s, hs, hcd⟩ := (hdec_ok z rfl).1 hv_ctor
            obtain ⟨vdec, ⟨d', rfl, hd'val⟩, hdec_z⟩ := hdo_ok z s hdec_r hs
            obtain ⟨result, hres, hdec_out⟩ := rcf_char_file_ok self uid pre al hw_sec_level (some k)
              pb pp { flags := bs.getD 2 0#u8, value := .EncryptedCharacteristics iv tag d }
              { flags := bs.getD 2 0#u8, value := .Characteristics d' }
              d' hpb hpp hmsg root walks hctx hctxB hr hdec_z rfl
              viewHw viewSw viewOpt viewFlat viewChain sz (by rw [hd'val]; exact hcd)
            rw [hres, Aeneas.Std.WP.spec_ok]
            refine ⟨by simp, fun hf => False.elim (hnot_fail hf),
              fun bs' hbs' hc => (by cases hbs'; exact False.elim (hnot_cor hc)),
              fun bs' hbs' hk' _ => (by cases hbs'; exact False.elim (hnot_km hk')),
              fun _ _ _ _ => ⟨fun hl => ?_, fun _ h => (by cases h),
                fun _ h => (by cases h), fun _ h => (by cases h),
                fun k' hk' iv' tag' d'' heb => ?_⟩⟩
            · rcases hl with ⟨h, _⟩ | h
              · cases h
              · simp [blobValueIndex] at h
            · cases hk'
              rcases heb with h | h | h <;> try cases h
              refine ⟨fun x hx => ?_, fun z' hz' => ?_⟩
              · have := Result.ok_injective (hdec_r.symm.trans hx); cases this
              · have heq : core.result.Result.Ok z = core.result.Result.Ok z' :=
                  Result.ok_injective (hdec_r.symm.trans hz')
                injection heq with heq; subst heq
                refine ⟨fun s' hs' _ => ?_, fun hne => False.elim (hne rfl)⟩
                obtain rfl := Result.ok_injective (hs.symm.trans hs')
                rwa [← hd'val]
      | Encrypted iv tag d =>
        rw [hv_ctor] at hv_bs hr
        cases hsk : super_key with
        | none =>
          subst hsk
          have hlocked : LegacyValueLocked none (.Encrypted iv tag d) :=
            Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩
          have hdctx_c := hdctx bs rfl hhdr (by rw [hv_ctor]; exact hv_bs)
            (by rw [hv_ctor]; exact hlocked)
          obtain ⟨e, hdec_e, hroot_e, hdet_e, hwalk_e⟩ :=
            hdir_c.2.1 none { flags := bs.getD 2 0#u8, value := .Encrypted iv tag d }
              (Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩)
          obtain ⟨e', hres, hroot', hdet'⟩ := rcf_decrypt_err_detail self uid pre al hw_sec_level
            none pb pp { flags := bs.getD 2 0#u8, value := .Encrypted iv tag d }
            hpb hpp hmsg root detail walks hctx hctxB hdctx_c hr e hdec_e hwalk_e
          rw [hres, Aeneas.Std.WP.spec_ok]
          refine ⟨by simp, fun hf => False.elim (hnot_fail hf),
            fun bs' hbs' hc => (by cases hbs'; exact False.elim (hnot_cor hc)),
            fun bs' hbs' hk' _ => (by cases hbs'; exact False.elim (hnot_km hk')),
            fun _ _ _ _ => ⟨fun _ => ⟨e', rfl, hroot'.trans hroot_e, hdet'.trans hdet_e⟩,
              fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h),
              fun _ h => (by cases h)⟩⟩
        | some k =>
          subst hsk
          obtain ⟨hska, r, hdec_r, hwalk_err, hdec_ok⟩ :=
            hdec k rfl bs rfl hhdr (by rw [hv_ctor]; exact hv_bs) iv tag d
              (Or.inr (Or.inl hv_ctor))
          have ⟨_, hdo_err, _⟩ := hdir_c.2.2.2.1 k (bs.getD 2 0#u8) iv tag d hska
          cases r with
          | Err x =>
            obtain ⟨e, hdec_e, hroot_e, _, hwalk_e⟩ := hdo_err x hdec_r (hwalk_err x rfl)
            obtain ⟨e', hres, hroot'⟩ := rcf_decrypt_err self uid pre al hw_sec_level (some k)
              pb pp { flags := bs.getD 2 0#u8, value := .Encrypted iv tag d }
              hpb hpp hmsg root walks hctx hctxB hr e hdec_e hwalk_e
            rw [hres, Aeneas.Std.WP.spec_ok]
            refine ⟨by simp, fun hf => False.elim (hnot_fail hf),
              fun bs' hbs' hc => (by cases hbs'; exact False.elim (hnot_cor hc)),
              fun bs' hbs' hk' _ => (by cases hbs'; exact False.elim (hnot_km hk')),
              fun _ _ _ _ => ⟨fun hl => ?_, fun _ h => (by cases h),
                fun _ h => (by cases h), fun _ h => (by cases h),
                fun k' hk' iv' tag' d' heb => ?_⟩⟩
            · rcases hl with ⟨h, _⟩ | h
              · cases h
              · simp [blobValueIndex] at h
            · cases hk'
              rcases heb with h | h | h <;> try cases h
              refine ⟨fun x' hx' => ?_, fun z hz => ?_⟩
              · have heq : core.result.Result.Err x = core.result.Result.Err x' :=
                  Result.ok_injective (hdec_r.symm.trans hx')
                injection heq with heq; subst heq
                exact ⟨e', rfl, hroot'.trans hroot_e⟩
              · have := Result.ok_injective (hdec_r.symm.trans hz); cases this
          | Ok z =>
            have hdec_z : decrypt_if_required (some k)
                { flags := bs.getD 2 0#u8, value := .Encrypted iv tag d } =
                ok (.Ok { flags := bs.getD 2 0#u8, value := .Decrypted z }) := by
              have := (hdec_ok z rfl).2.2.1 hv_ctor
              rwa [hv_ctor] at this
            obtain ⟨hks_c, hvc_c⟩ := (hdec_ok z rfl).2.2.2 (by rw [hv_ctor]; intro h; cases h)
            obtain ⟨e', hres, hroot'⟩ := rcf_not_char_err self uid pre al hw_sec_level (some k)
              pb pp { flags := bs.getD 2 0#u8, value := .Encrypted iv tag d }
              { flags := bs.getD 2 0#u8, value := .Decrypted z }
              hpb hpp hmsg root walks hctx hctxB hks_c hvc_c hr hdec_z (Or.inr ⟨z, rfl⟩)
            rw [hres, Aeneas.Std.WP.spec_ok]
            refine ⟨by simp, fun hf => False.elim (hnot_fail hf),
              fun bs' hbs' hc => (by cases hbs'; exact False.elim (hnot_cor hc)),
              fun bs' hbs' hk' _ => (by cases hbs'; exact False.elim (hnot_km hk')),
              fun _ _ _ _ => ⟨fun hl => ?_, fun _ h => (by cases h),
                fun _ h => (by cases h), fun _ h => (by cases h),
                fun k' hk' iv' tag' d' heb => ?_⟩⟩
            · rcases hl with ⟨h, _⟩ | h
              · cases h
              · simp [blobValueIndex] at h
            · cases hk'
              rcases heb with h | h | h <;> try cases h
              refine ⟨fun x hx => ?_, fun z' hz' => ?_⟩
              · have := Result.ok_injective (hdec_r.symm.trans hx); cases this
              · exact ⟨fun _ _ h => (by cases h), fun _ => ⟨e', rfl, hroot'⟩⟩
      | EncryptedGeneric iv tag d =>
        rw [hv_ctor] at hv_bs hr
        cases hsk : super_key with
        | none =>
          subst hsk
          have hlocked : LegacyValueLocked none (.EncryptedGeneric iv tag d) :=
            Or.inl ⟨rfl, Or.inr (Or.inr rfl)⟩
          have hdctx_c := hdctx bs rfl hhdr (by rw [hv_ctor]; exact hv_bs)
            (by rw [hv_ctor]; exact hlocked)
          obtain ⟨e, hdec_e, hroot_e, hdet_e, hwalk_e⟩ :=
            hdir_c.2.1 none { flags := bs.getD 2 0#u8, value := .EncryptedGeneric iv tag d }
              (Or.inl ⟨rfl, Or.inr (Or.inr rfl)⟩)
          obtain ⟨e', hres, hroot', hdet'⟩ := rcf_decrypt_err_detail self uid pre al hw_sec_level
            none pb pp { flags := bs.getD 2 0#u8, value := .EncryptedGeneric iv tag d }
            hpb hpp hmsg root detail walks hctx hctxB hdctx_c hr e hdec_e hwalk_e
          rw [hres, Aeneas.Std.WP.spec_ok]
          refine ⟨by simp, fun hf => False.elim (hnot_fail hf),
            fun bs' hbs' hc => (by cases hbs'; exact False.elim (hnot_cor hc)),
            fun bs' hbs' hk' _ => (by cases hbs'; exact False.elim (hnot_km hk')),
            fun _ _ _ _ => ⟨fun _ => ⟨e', rfl, hroot'.trans hroot_e, hdet'.trans hdet_e⟩,
              fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h),
              fun _ h => (by cases h)⟩⟩
        | some k =>
          subst hsk
          obtain ⟨hska, r, hdec_r, hwalk_err, hdec_ok⟩ :=
            hdec k rfl bs rfl hhdr (by rw [hv_ctor]; exact hv_bs) iv tag d
              (Or.inr (Or.inr hv_ctor))
          have ⟨hdo_ok, hdo_err, _⟩ := hdir_c.2.2.2.2 k (bs.getD 2 0#u8) iv tag d hska
          cases r with
          | Err x =>
            obtain ⟨e, hdec_e, hroot_e, _, hwalk_e⟩ := hdo_err x hdec_r (hwalk_err x rfl)
            obtain ⟨e', hres, hroot'⟩ := rcf_decrypt_err self uid pre al hw_sec_level (some k)
              pb pp { flags := bs.getD 2 0#u8, value := .EncryptedGeneric iv tag d }
              hpb hpp hmsg root walks hctx hctxB hr e hdec_e hwalk_e
            rw [hres, Aeneas.Std.WP.spec_ok]
            refine ⟨by simp, fun hf => False.elim (hnot_fail hf),
              fun bs' hbs' hc => (by cases hbs'; exact False.elim (hnot_cor hc)),
              fun bs' hbs' hk' _ => (by cases hbs'; exact False.elim (hnot_km hk')),
              fun _ _ _ _ => ⟨fun hl => ?_, fun _ h => (by cases h),
                fun _ h => (by cases h), fun _ h => (by cases h),
                fun k' hk' iv' tag' d' heb => ?_⟩⟩
            · rcases hl with ⟨h, _⟩ | h
              · cases h
              · simp [blobValueIndex] at h
            · cases hk'
              rcases heb with h | h | h <;> try cases h
              refine ⟨fun x' hx' => ?_, fun z hz => ?_⟩
              · have heq : core.result.Result.Err x = core.result.Result.Err x' :=
                  Result.ok_injective (hdec_r.symm.trans hx')
                injection heq with heq; subst heq
                exact ⟨e', rfl, hroot'.trans hroot_e⟩
              · have := Result.ok_injective (hdec_r.symm.trans hz); cases this
          | Ok z =>
            obtain ⟨s, hs⟩ := (hdec_ok z rfl).2.1 hv_ctor
            obtain ⟨vdec, ⟨d', rfl, _⟩, hdec_z⟩ := hdo_ok z s hdec_r hs
            obtain ⟨hks_c, hvc_c⟩ := (hdec_ok z rfl).2.2.2 (by rw [hv_ctor]; intro h; cases h)
            obtain ⟨e', hres, hroot'⟩ := rcf_not_char_err self uid pre al hw_sec_level (some k)
              pb pp { flags := bs.getD 2 0#u8, value := .EncryptedGeneric iv tag d }
              { flags := bs.getD 2 0#u8, value := .Generic d' }
              hpb hpp hmsg root walks hctx hctxB hks_c hvc_c hr hdec_z (Or.inl ⟨d', rfl⟩)
            rw [hres, Aeneas.Std.WP.spec_ok]
            refine ⟨by simp, fun hf => False.elim (hnot_fail hf),
              fun bs' hbs' hc => (by cases hbs'; exact False.elim (hnot_cor hc)),
              fun bs' hbs' hk' _ => (by cases hbs'; exact False.elim (hnot_km hk')),
              fun _ _ _ _ => ⟨fun hl => ?_, fun _ h => (by cases h),
                fun _ h => (by cases h), fun _ h => (by cases h),
                fun k' hk' iv' tag' d'' heb => ?_⟩⟩
            · rcases hl with ⟨h, _⟩ | h
              · cases h
              · simp [blobValueIndex] at h
            · cases hk'
              rcases heb with h | h | h <;> try cases h
              refine ⟨fun x hx => ?_, fun z' hz' => ?_⟩
              · have := Result.ok_injective (hdec_r.symm.trans hx); cases this
              · exact ⟨fun _ _ h => (by cases h), fun _ => ⟨e', rfl, hroot'⟩⟩

end keystore2.legacy_blob.LegacyBlobLoader

namespace keystore2.legacy_blob.LegacyBlobLoader.read_characteristics_file.closure.Insts.CoreOpsFunctionFnMutTupleKeyParameterValueKeyParameter
open Aeneas Aeneas.Std Result
open Keystore2Verify.Externals Keystore2Verify.LegacyBlob

/-- **Spec theorem for `keystore2::legacy_blob::{keystore2::legacy_blob::LegacyBlobLoader}::read_characteristics_file::{impl core::ops::function::FnMut<(keystore2::key_parameter::KeyParameterValue,), keystore2::key_parameter::KeyParameter> for keystore2::legacy_blob::{keystore2::legacy_blob::LegacyBlobLoader}::read_characteristics_file::{closure}<'_0>}::call_mut`**

exact: the closure of the hardware list of `read_characteristics_file` (legacy_blob.rs:725),
whose state is the captured security level `sl`, maps a value `value` to the key parameter of
`value` at `sl` and keeps its state.
Intent: the code legacy_blob.rs:725 (`.map(|value| KeyParameter::new(value, hw_sec_level))`) and
the comment legacy_blob.rs:719-720: the parameters of the hardware-enforced list carry the security
level of the device. -/
@[step]
theorem call_mut_spec (sl : SecLevel) (value : key_parameter.KeyParameterValue) :
    call_mut sl value
      ⦃ (result : key_parameter.KeyParameter ×
          legacy_blob.LegacyBlobLoader.read_characteristics_file.closure) =>
      result = (mkKeyParameter value sl, sl) ⦄ := by
  unfold call_mut
  simp only [key_parameter.KeyParameter.new, bind_ok]
  rw [Aeneas.Std.WP.spec_ok]
  rfl

end keystore2.legacy_blob.LegacyBlobLoader.read_characteristics_file.closure.Insts.CoreOpsFunctionFnMutTupleKeyParameterValueKeyParameter

namespace keystore2.legacy_blob.LegacyBlobLoader.read_characteristics_file.closure_1.Insts.CoreOpsFunctionFnMutTupleKeyParameterValueKeyParameter
open Aeneas Aeneas.Std Result
open Keystore2Verify.Externals Keystore2Verify.LegacyBlob

/-- **Spec theorem for `keystore2::legacy_blob::{keystore2::legacy_blob::LegacyBlobLoader}::read_characteristics_file::{impl core::ops::function::FnMut<(keystore2::key_parameter::KeyParameterValue,), keystore2::key_parameter::KeyParameter> for keystore2::legacy_blob::{keystore2::legacy_blob::LegacyBlobLoader}::read_characteristics_file::{closure#1}}::call_mut`**

conditional: the closure of the software list of `read_characteristics_file`
(legacy_blob.rs:733), which captures nothing (its state is `()`), maps a value `value` to the key
parameter of `value` at `SecurityLevel::KEYSTORE`, the number 100, and keeps its state `()`.
Hypothesis: the value 100 of the constant `KEYSTORE` (`KeystoreSecurityLevelSpec`).
Intent: the code legacy_blob.rs:733 (`.map(|value| KeyParameter::new(value,
SecurityLevel::KEYSTORE))`) and `test_with_encrypted_characteristics` (legacy_blob/tests.rs:357-373), which
compares the loaded parameters with `structured_test_params`; its expected software parameters
use `KEYSTORE` (legacy_blob/test_utils/legacy_blob_test_vectors.rs:35-44). -/
@[step]
theorem call_mut_spec (hks : KeystoreSecurityLevelSpec)
    (value : key_parameter.KeyParameterValue) :
    call_mut () value
      ⦃ (result : key_parameter.KeyParameter ×
          legacy_blob.LegacyBlobLoader.read_characteristics_file.closure_1) =>
      result = (mkKeyParameter value 100#i32, ()) ⦄ := by
  unfold call_mut
  have h : android_hardware_security_keymint.aidl.android.hardware.security.keymint.SecurityLevel.SecurityLevel.KEYSTORE = ok 100#i32 := hks
  simp only [h, key_parameter.KeyParameter.new, bind_ok]
  rw [Aeneas.Std.WP.spec_ok]
  rfl

end keystore2.legacy_blob.LegacyBlobLoader.read_characteristics_file.closure_1.Insts.CoreOpsFunctionFnMutTupleKeyParameterValueKeyParameter
