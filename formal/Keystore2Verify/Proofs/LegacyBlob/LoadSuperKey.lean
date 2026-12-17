import Keystore2Verify.Specs.Defs.LegacyBlob
import Keystore2Verify.Specs.Defs.EcCrypto
import Keystore2Verify.Proofs.Lemmas.SpecStyle
import Keystore2Verify.Proofs.LegacyBlob.MakeSuperKeyFilename

/-!
# Spec theorems for `keystore2::legacy_blob::LegacyBlobLoader::load_super_key`

`load_super_key` reads the legacy super key file of a user. It returns `None` for a user without
a super key, decrypts the key with a key derived from the password when the file is encrypted,
and returns the key as it is for the unencrypted super keys of 2019.

Source: "keystore2/src/legacy_blob.rs"
-/

namespace keystore2.legacy_blob.LegacyBlobLoader
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.LegacyBlob
open Keystore2Verify.ExternalsMore (AnyWalkedCtxSpec)
open Aeneas.Std.alloc.vec.Vec renaming deref → vecDeref
open keystore2_crypto.zvec.ZVec.Insts.CoreConvertTryFromVecU8Error renaming try_from → tryFromVec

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

private lemma superKey_ok (pview : std.path.Path → List Std.U8)
    (view : std.path.PathBuf → List Std.U8) (hps : PathSpecs pview view)
    (self : legacy_blob.LegacyBlobLoader) (user : utils.AndroidUserId)
    (hlen : 2 * (superKeyFileBytes (view self.path) user).length ≤ Std.Isize.max) :
    ∃ r, make_super_key_filename self user = ok r ∧
      view r = superKeyFileBytes (view self.path) user := by
  have hne : (utf8Bytes ".masterkey").head? ≠ some 47#u8 := by decide +kernel
  have hlen1 : 2 * (userDirBytes (view self.path) user).length ≤ Std.Isize.max := by
    have : (userDirBytes (view self.path) user).length ≤
        (superKeyFileBytes (view self.path) user).length := by
      unfold superKeyFileBytes pathPush
      simp only [hne, ↓reduceIte]
      split_ifs <;> simp
    omega
  obtain ⟨r, hr, hvr⟩ := userPath_ok pview view hps self user hlen1
  obtain ⟨-, hpushS, hpushStr, -, -, -, -, -, -⟩ := hps
  obtain ⟨q, hq, hvq⟩ := hpushStr r (toStr ".masterkey")
  have hv : (toStr ".masterkey").val = utf8Bytes ".masterkey" := by decide +kernel
  refine ⟨q, ?_, ?_⟩
  · unfold make_super_key_filename
    simp only [hr, hq, bind_ok]
  · rw [hvq, hvr]
    simp only [hv]
    rfl

private lemma u8_val_le_255 (b : Std.U8) : b.val ≤ 255 := by scalar_tac

private lemma blobByte_le_255 (bs : List Std.U8) (i : Nat) : blobByte bs i ≤ 255 :=
  u8_val_le_255 (bs.getD i 0#u8)

private lemma blobPayload_len_le_usize (h64 : System.Platform.numBits = 64) (bs : List Std.U8) :
    (blobPayload bs).length ≤ Std.Usize.max := by
  have hbl : blobLength bs < 2 ^ 32 := by
    unfold blobLength
    have h36 := blobByte_le_255 bs 36
    have h37 := blobByte_le_255 bs 37
    have h38 := blobByte_le_255 bs 38
    have h39 := blobByte_le_255 bs 39
    omega
  have hpl : (blobPayload bs).length ≤ blobLength bs := by
    unfold blobPayload
    exact List.length_take_le _ _
  have hum : Std.Usize.max = 2 ^ 64 - 1 := by
    simp [Usize.max, Usize.numBits, h64]
  omega

private lemma blobIv_len_le_usize (h64 : System.Platform.numBits = 64) (bs : List Std.U8) :
    (blobIv bs).length ≤ Std.Usize.max := by
  have h1 : (blobIv bs).length ≤ 16 := by unfold blobIv; exact List.length_take_le _ _
  have hum : Std.Usize.max = 2 ^ 64 - 1 := by simp [Usize.max, Usize.numBits, h64]
  omega

private lemma blobTag_len_le_usize (h64 : System.Platform.numBits = 64) (bs : List Std.U8) :
    (blobTag bs).length ≤ Std.Usize.max := by
  have h1 : (blobTag bs).length ≤ 16 := by unfold blobTag; exact List.length_take_le _ _
  have hum : Std.Usize.max = 2 ^ 64 - 1 := by simp [Usize.max, Usize.numBits, h64]
  omega

private lemma blobSalt_len (bs s : List Std.U8) (h40 : 40 ≤ bs.length)
    (hs : blobSalt bs = some s) : s.length = 16 := by
  unfold blobSalt at hs
  split_ifs at hs with h3
  cases hs
  simp only [List.length_drop]
  omega

private lemma flags_encrypted_eq : legacy_blob.flags.ENCRYPTED = ok 1#u8 := by
  unfold legacy_blob.flags.ENCRYPTED
  change UScalar.shiftLeft_IScalar 1#u8 0#i32 = ok 1#u8
  simp [UScalar.shiftLeft_IScalar, UScalar.shiftLeft]
  rfl

private lemma u8_and_one_ne_zero (b : Std.U8) :
    ((b &&& 1#u8) != 0#u8) = Nat.testBit b.val 0 := by
  have hval : (b &&& 1#u8).val = b.val % 2 := by
    rw [UScalar.val_and]
    exact Nat.and_one_is_mod b.val
  rw [Nat.testBit_zero]
  cases hmod : b.val % 2 with
  | zero =>
    have hz : (b &&& 1#u8) = 0#u8 := by apply UScalar.val_eq_imp; rw [hval, hmod]; rfl
    simp [hz]
  | succ k =>
    have hne : (b &&& 1#u8) ≠ 0#u8 := by
      intro h
      have := congrArg UScalar.val h
      rw [hval, hmod] at this
      simp at this
    have hk : k = 0 := by omega
    subst hk
    simp [hne]

private lemma blobValueOf_byte1 {bs : List Std.U8} {v : legacy_blob.BlobValue}
    (hv : BlobValueOf bs v) :
    (blobValueIndex v = 4 → blobByte bs 1 = 2 ∨ blobByte bs 1 = 7) ∧
    (blobValueIndex v ≠ 4 → blobByte bs 1 ∈ [1, 4, 5, 6]) := by
  cases v with
  | Generic _ => simp [BlobValueOf, blobValueIndex] at hv ⊢; exact Or.inl hv.1
  | Characteristics _ => simp [BlobValueOf, blobValueIndex] at hv ⊢; exact Or.inr (Or.inr (Or.inl hv.1))
  | EncryptedCharacteristics _ _ _ => simp [BlobValueOf, blobValueIndex] at hv ⊢; exact Or.inr (Or.inr (Or.inl hv.1))
  | CharacteristicsCache _ => simp [BlobValueOf, blobValueIndex] at hv ⊢; exact Or.inr (Or.inr (Or.inr hv.1))
  | PwEncrypted _ _ _ _ _ =>
    simp only [BlobValueOf, blobValueIndex] at hv ⊢
    refine ⟨fun _ => hv.1.imp And.left And.left, fun h => absurd rfl h⟩
  | Encrypted _ _ _ => simp [BlobValueOf, blobValueIndex] at hv ⊢; exact Or.inr (Or.inl hv.1)
  | EncryptedGeneric _ _ _ => simp [BlobValueOf, blobValueIndex] at hv ⊢; exact Or.inl hv.1
  | Decrypted _ => simp [BlobValueOf] at hv

private lemma load_super_key_wrong_blob_arm (root : anyhow.Error → ErrRoot) (hmsg : MessageSpecs)
    (hvc : ValueCorruptedSpec) (hks : KsErrCtxSpec root (Option keystore2_crypto.zvec.ZVec)) :
    (do
      let rc ← android_system_keystore2.aidl.android.system.keystore2.ResponseCode.ResponseCode.VALUE_CORRUPTED
      let a1 ← core.fmt.Arguments.from_str_nonconst (toStr
        "keystore2/src/legacy_blob.rs:1335: Found wrong blob type in legacy super key blob file.")
      let s2 ← alloc.fmt.format a1
      let s3 ← core.hint.must_use s2
      core.result.Result.Insts.AnyhowContext.context
        (anyhow.context.ext.StdError.Blanket error.Error.Insts.CoreErrorError)
        alloc.string.String.Insts.CoreFmtDisplay (core.result.Result.Err (error.Error.Rc rc)) s3)
      ⦃ (result : core.result.Result (Option keystore2_crypto.zvec.ZVec) anyhow.Error) =>
      ErrWithRoot root result (ErrRoot.ks (error.Error.Rc 8#i32)) ⦄ := by
  obtain ⟨hfmt, hfrom⟩ := hmsg
  obtain ⟨a1, ha1⟩ := hfrom (toStr
    "keystore2/src/legacy_blob.rs:1335: Found wrong blob type in legacy super key blob file.")
  obtain ⟨s2, hs2⟩ := hfmt a1
  have hs3 : core.hint.must_use s2 = ok s2 := rfl
  obtain ⟨e', he', hroot'⟩ := hks.2 (error.Error.Rc 8#i32) s2
  have hrc : android_system_keystore2.aidl.android.system.keystore2.ResponseCode.ResponseCode.VALUE_CORRUPTED = ok 8#i32 := hvc
  rw [hrc]; erw [Std.bind_ok]; rw [ha1]; erw [Std.bind_ok]; rw [hs2]; erw [Std.bind_ok]
  rw [hs3]; erw [Std.bind_ok]
  exact Keystore2Verify.SpecStyle.spec_of_ok he' ⟨e', rfl, hroot'⟩

/-- **Spec theorem for `keystore2::legacy_blob::{keystore2::legacy_blob::LegacyBlobLoader}::load_super_key`**

boundary(keystore2_crypto::Password::derive_key_pbkdf2, ZVec::try_from): `load_super_key` reads
the file `<root>/user_<user>/.masterkey` (`superKeyFileBytes`) with `read_generic_blob`, whose
contract relates its outcome to the partial observation `file` of those bytes: the statement pins
the exact outcome `fr` at that path (`some fr`). It also pins the outcome of the key derivation
(one call, idealisation I3; the model does not compute it) and of the conversion of the value into
a `ZVec` (one call), which locks its memory with `mlock` (ambient state; ledger row BD-094).
dropped effect: for an unencrypted Keymaster blob, the `ZVec` `z` of its `Decrypted` value is
dropped when the function returns the error. Discarding a nonempty plaintext `ZVec` runs
`ZVec::drop`, which wipes its bytes and attempts to unlock them (`munlock`), and logs with `error!`
when `munlock` fails (crypto/zvec.rs:74-89); an enabled logger that panics could unwind there, so
the typed error would not be returned. Idealisation I1 erases `Drop::drop`, which excludes that
run; S1 had no premise about `ZVec::drop`, and none is added here, so that the S1 statements
follow from this one.
conditional: where the file is read, `bs` are its bytes; a super key file holds a `PwEncrypted`
value: the IV, the tag and the encrypted key of the file, its salt, and the key size of its type
(16 bytes for type 2, 32 for type 7). Bit 0 of the flags (`ENCRYPTED`) says whether the key is
encrypted with a key derived from the password. Then:
if the file is absent, `load_super_key` returns `Ok None`;
if the file cannot be opened or read, or is shorter than its header or its value, or is an
unencrypted Keymaster blob (`BlobKmPlain`) whose value cannot be converted into a `ZVec` (`zconv`
gives an error: its `mlock` fails), it returns an error of class `other` (an `io::Error`,
`Error::BadLen` or a `ZVec` error);
if the file has another version than 3, or is a super key without a salt, or has an unknown type,
it returns an error whose root cause is `Rc VALUE_CORRUPTED`, the number 8 (class `ks`);
if the file holds a blob value other than `PwEncrypted` (a file of another type), or is an
unencrypted Keymaster blob whose value the conversion into a `ZVec` turns into `z`, it returns an
error whose root cause is `Rc VALUE_CORRUPTED` (class `ks`);
if it holds a `PwEncrypted` value with the bit `ENCRYPTED` set and the key derivation returns an
error `e`, it returns an error whose root cause is `e` (class `crypto`), and `e` is a `ZVec` error:
the salt of the file has 16 bytes and the key size is 16 or 32, so only the `mlock` of the new key
can fail; in the Rust source this path returns before `aes_gcm_decrypt` is called;
if it holds a `PwEncrypted` value with the bit `ENCRYPTED` clear (an unencrypted super key, from
b/141955555) and `ZVec::try_from` returns `z` for the encrypted-key field, it returns
`Ok (Some z)`, and the slice view of `z` holds exactly the value of the file; if `try_from` returns
an error, it returns an error whose root cause is a `ZVec` error (class `other`). In the Rust source
this path does not derive a key.
The path where the key derivation returns a key is not covered here: it is the subject of the open
statements `load_super_key_decrypted` and `load_super_key_decrypt_err`, and this statement assumes
that on that path the derivation returns an error (`hkey`).
Hypotheses: the contract for `read_generic_blob` (`ReadGenericBlobContract`, on the 64-bit AArch64
extraction target `h64`, EXTRACTION.md:49-52) and the outcome `fr` of `file`; when the file holds a
`PwEncrypted` value, its fields are `iv`, `tag`, `data`, `salt` and `n` (`hv`); the `context`
assumption for an `anyhow::Error` (`AnyWalkedCtxSpec`), which keeps the root cause of an error of
`read_generic_blob`, whose cause chain the contract says can be walked (`walks`); the message
assumptions; the path is built by the external functions of `PathSpecs`, and twice its bytes are
at most `isize::MAX` bytes (idealisation I5). Only for a corrupted file or a file of a wrong type:
the value 8 of the constant `VALUE_CORRUPTED` (`ValueCorruptedSpec`), and for a wrong type the
`context` assumption for a `keystore2::error::Error`. Only for a `PwEncrypted` value with the bit
`ENCRYPTED` set: the `context` assumption for a crypto error, the assumption about
`derive_key_pbkdf2` and its outcome (`hkey`, the part for the bit set). Only for a `PwEncrypted`
value with the bit `ENCRYPTED` clear: the `context` assumption for a `ZVec` error, that `try_from`
returns, and the assumption about `try_from` when it returns `Ok` (`hkey`, the part for the bit
clear).
Intent: the result type of `load_super_key` (legacy_blob.rs:1313-1314: `Option<ZVec>`) and the
caller legacy_importer.rs:719-742 (`None` gives `KEY_NOT_FOUND`: no legacy super key to import).
Intent: the code legacy_blob.rs:1316 (the error of the read is returned with the context "While
loading super key."), the code of `new_from_stream` (457-460: the error of the conversion is
returned with a context) and the test `read_golden_key_blob_too_short_test`
(legacy_blob/tests.rs:138-145).
Intent: the code of `new_from_stream` (legacy_blob.rs:384-387, 462-470: "Super key without salt
for key derivation.").
Intent: the code legacy_blob.rs:1322-1324 ("Failed to derive key from password.") and
crypto/lib.rs:209-219 (the checks of the salt and the key size, then `ZVec::new(out_len)?`).
Intent: the comment legacy_blob.rs:1329 ("In 2019 we had some unencrypted super keys due to
b/141955555") and the caller legacy_importer.rs:719-735, which stores the returned key.
Intent: the code legacy_blob.rs:1330 ("Trying to convert key into ZVec").
Intent: the code legacy_blob.rs:1333-1336 ("Found wrong blob type in legacy super key blob
file."), with `new_from_stream` (457-460: an unencrypted Keymaster blob is read as `Decrypted`). -/
@[step]
theorem load_super_key_spec (self : legacy_blob.LegacyBlobLoader) (user : utils.AndroidUserId)
    (pw : keystore2_crypto.Password) (root : anyhow.Error → ErrRoot) (hmsg : MessageSpecs)
    (walks : anyhow.Error → Prop) (hctx : AnyWalkedCtxSpec walks root (Option legacy_blob.Blob))
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hps : PathSpecs pview view)
    (file : List Std.U8 → Option FileRead) (zconv : ZVecConv)
    (h64 : System.Platform.numBits = 64)
    (hrgb : ReadGenericBlobContract h64 pview file zconv root walks)
    (hlen : 2 * (superKeyFileBytes (view self.path) user).length ≤ Std.Isize.max)
    (fr : FileRead) (hfile : file (superKeyFileBytes (view self.path) user) = some fr)
    (kdf : List Std.U8 → List Std.U8 → Nat → List Std.U8)
    (iv tag data salt : alloc.vec.Vec Std.U8) (n : Std.Usize)
    (hv : ∀ bs, fr = .bytes bs → BlobHeaderOk bs →
      (∃ iv' tag' data' salt' n', BlobValueOf bs (.PwEncrypted iv' tag' data' salt' n')) →
      BlobValueOf bs (.PwEncrypted iv tag data salt n))
    (hvc : ∀ bs, fr = .bytes bs →
      (BlobCorrupted bs ∨ BlobHeaderOk bs ∧ LegacySuperKeyWrongBlob zconv bs) → ValueCorruptedSpec)
    (hks : ∀ bs, fr = .bytes bs → BlobHeaderOk bs → LegacySuperKeyWrongBlob zconv bs →
      KsErrCtxSpec root (Option keystore2_crypto.zvec.ZVec))
    (hkey : ∀ bs, fr = .bytes bs → BlobHeaderOk bs →
      BlobValueOf bs (.PwEncrypted iv tag data salt n) →
      LegacySuperKeyLoadContract root kdf pw data salt n bs) :
    load_super_key self user pw
      ⦃ (result : core.result.Result (Option keystore2_crypto.zvec.ZVec) anyhow.Error) =>
      (fr = .absent → result = .Ok none) ∧
      (LegacyBlobReadFailed zconv fr → ErrWithRoot root result ErrRoot.other) ∧
      (∀ bs, fr = .bytes bs → BlobCorrupted bs →
        ErrWithRoot root result (ErrRoot.ks (error.Error.Rc 8#i32))) ∧
      (∀ bs, fr = .bytes bs → BlobHeaderOk bs → LegacySuperKeyWrongBlob zconv bs →
        ErrWithRoot root result (ErrRoot.ks (error.Error.Rc 8#i32))) ∧
      (∀ bs, fr = .bytes bs → BlobHeaderOk bs →
        BlobValueOf bs (.PwEncrypted iv tag data salt n) →
        (Nat.testBit (blobByte bs 2) 0 = true →
          EncryptedLegacySuperKeyOutcome root pw salt n result) ∧
        (Nat.testBit (blobByte bs 2) 0 = false →
          PlainLegacySuperKeyOutcome root data bs result)) ⦄ := by
  obtain ⟨path, hpath, hvpath⟩ := superKey_ok pview view hps self user hlen
  obtain ⟨-, -, -, hderef, -, -, -, -, -⟩ := hps
  obtain ⟨p, hp, hvp⟩ := hderef path
  have hp_bytes : pview p = superKeyFileBytes (view self.path) user := by rw [hvp, hvpath]
  have hfile_p : file (pview p) = some fr := by rw [hp_bytes, hfile]
  obtain ⟨hfmt, hfrom⟩ := hmsg
  obtain ⟨a0, ha0⟩ := hfrom (toStr
    "keystore2/src/legacy_blob.rs:1316: While loading super key.")
  obtain ⟨s0, hs0⟩ := hfmt a0
  have hs1 : core.hint.must_use s0 = ok s0 := rfl
  have hrgb_p := hrgb p
  unfold load_super_key
  simp only [hpath, bind_ok, hp]
  cases hfr : fr with
  | absent =>
    subst hfr
    have hread : read_generic_blob p = ok (.Ok none) := hrgb_p.1 hfile_p
    have hc0 := hctx.1 (Or.inl rfl) none s0
    rw [hread]; erw [Std.bind_ok]; rw [ha0]; erw [Std.bind_ok]; rw [hs0]; erw [Std.bind_ok]
    rw [hs1]; erw [Std.bind_ok]; rw [hc0]; erw [Std.bind_ok]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    refine Keystore2Verify.SpecStyle.spec_of_ok rfl ⟨fun _ => rfl, ?_, ?_, ?_, ?_⟩
    · intro hfail; rcases hfail with h | ⟨_, h, _⟩ <;> cases h
    · intro _ h; cases h
    · intro _ h; cases h
    · intro _ h; cases h
  | failed =>
    subst hfr
    obtain ⟨e, hread, hroot_e, hwalks_e⟩ := hrgb_p.2.1 hfile_p
    obtain ⟨e', hc0, hroot_e'⟩ := hctx.2 e s0 hwalks_e
    rw [hread]; erw [Std.bind_ok]; rw [ha0]; erw [Std.bind_ok]; rw [hs0]; erw [Std.bind_ok]
    rw [hs1]; erw [Std.bind_ok]; rw [hc0]; erw [Std.bind_ok]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    refine Keystore2Verify.SpecStyle.spec_of_ok (v := core.result.Result.Err e') (by simp)
      ⟨fun h => (by cases h), fun _ => ⟨e', rfl, by rw [hroot_e', hroot_e]⟩,
        fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h)⟩
  | bytes bs =>
    subst hfr
    have hbr := hrgb_p.2.2 bs hfile_p
    -- Case analysis on bs
    by_cases hbad : BlobBadLen bs
    · obtain ⟨e, hread, hroot_e, hwalks_e⟩ := hbr.2.2.2.1 hbad
      obtain ⟨e', hc0, hroot_e'⟩ := hctx.2 e s0 hwalks_e
      rw [hread]; erw [Std.bind_ok]; rw [ha0]; erw [Std.bind_ok]; rw [hs0]; erw [Std.bind_ok]
      rw [hs1]; erw [Std.bind_ok]; rw [hc0]; erw [Std.bind_ok]
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
      have hnhdr : ¬ BlobHeaderOk bs := by
        intro ⟨h40, hv0, hlen_ok⟩
        rcases hbad with h | ⟨_, _, h⟩ <;> omega
      refine Keystore2Verify.SpecStyle.spec_of_ok (v := core.result.Result.Err e') (by simp)
        ⟨fun h => (by cases h), fun _ => ⟨e', rfl, by rw [hroot_e', hroot_e]⟩,
          fun bs' hbs' hcorr => ?_, fun bs' hbs' hhdr _ => ?_, fun bs' hbs' hhdr _ => ?_⟩
      · cases hbs'
        exfalso
        rcases hcorr with ⟨h40, hv0⟩ | ⟨hhdr, _⟩
        · rcases hbad with h | ⟨hv0', _, _⟩ <;> [omega; exact hv0 hv0']
        · exact hnhdr hhdr
      · cases hbs'; exact absurd hhdr hnhdr
      · cases hbs'; exact absurd hhdr hnhdr
    · by_cases hcorr : BlobCorrupted bs
      · have hvc' : ValueCorruptedSpec := hvc bs rfl (Or.inl hcorr)
        obtain ⟨e, hread, hroot_e, hwalks_e⟩ := hbr.2.2.2.2 hcorr 8#i32 hvc'
        obtain ⟨e', hc0, hroot_e'⟩ := hctx.2 e s0 hwalks_e
        rw [hread]; erw [Std.bind_ok]; rw [ha0]; erw [Std.bind_ok]; rw [hs0]; erw [Std.bind_ok]
        rw [hs1]; erw [Std.bind_ok]; rw [hc0]; erw [Std.bind_ok]
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
        refine Keystore2Verify.SpecStyle.spec_of_ok (v := core.result.Result.Err e') (by simp)
          ⟨fun h => (by cases h), fun hfail => ?_,
            fun bs' hbs' _ => ⟨e', rfl, by rw [hroot_e', hroot_e]⟩,
            fun bs' hbs' hhdr hwrong => ?_, fun bs' hbs' hhdr hpw => ?_⟩
        · exfalso
          rcases hfail with h | ⟨bs', hbs', h1 | ⟨⟨hhdr, hb1, _⟩, _⟩⟩
          · cases h
          · cases hbs'; exact hbad h1
          · cases hbs'
            rcases hcorr with ⟨_, hv0⟩ | ⟨_, ⟨h27, _⟩ | hnotin⟩
            · exact hv0 hhdr.2.1
            · rcases h27 with h2 | h7 <;> omega
            · apply hnotin; simp [hb1]
        · cases hbs'
          exfalso
          rcases hcorr with ⟨_, hv0⟩ | ⟨_, ⟨h27, hsalt⟩ | hnotin⟩
          · exact hv0 hhdr.2.1
          · rcases hwrong with ⟨v, hbv, hne4⟩ | ⟨⟨_, hb1, _⟩, _⟩
            · have hb1 := (blobValueOf_byte1 hbv).2 hne4
              rcases h27 with h2 | h7
              · simp [h2] at hb1
              · simp [h7] at hb1
            · rcases h27 with h2 | h7 <;> omega
          · rcases hwrong with ⟨v, hbv, hne4⟩ | ⟨⟨_, hb1, _⟩, _⟩
            · have hb1 := (blobValueOf_byte1 hbv).2 hne4
              apply hnotin; simp at hb1 ⊢; omega
            · apply hnotin; simp [hb1]
        · cases hbs'
          exfalso
          rcases hcorr with ⟨_, hv0⟩ | ⟨_, ⟨_, hsalt⟩ | hnotin⟩
          · exact hv0 hhdr.2.1
          · simp [BlobValueOf, hsalt] at hpw
          · have hb1 := (blobValueOf_byte1 hpw).1 rfl
            apply hnotin
            rcases hb1 with h2 | h7
            · simp [h2]
            · simp [h7]
      · -- Neither BlobBadLen nor BlobCorrupted => BlobHeaderOk bs and valid type
        have hhdr : BlobHeaderOk bs := by
          unfold BlobHeaderOk
          unfold BlobBadLen at hbad
          unfold BlobCorrupted at hcorr
          by_contra h
          push Not at hbad hcorr
          have h40 : 40 ≤ bs.length := by omega
          have hv0 : blobByte bs 0 = 3 := hcorr.1 h40
          have hlen_ok : 40 + blobLength bs ≤ bs.length := by
            have := hbad.2 hv0 h40
            omega
          exact h ⟨h40, hv0, hlen_ok⟩
        have hb1_mem : blobByte bs 1 ∈ [1, 2, 4, 5, 6, 7] := by
          by_contra hnotin
          exact hcorr (Or.inr ⟨hhdr, Or.inr hnotin⟩)
        -- Split on blobByte bs 1 ∈ [1, 2, 4, 5, 6, 7]
        have hb1_cases : blobByte bs 1 = 1 ∨ blobByte bs 1 = 2 ∨ blobByte bs 1 = 4 ∨
            blobByte bs 1 = 5 ∨ blobByte bs 1 = 6 ∨ blobByte bs 1 = 7 := by
          simpa using hb1_mem
        rcases hb1_cases with hb1 | hb1 | hb1 | hb1 | hb1 | hb1
        · -- type 1 (Generic / EncryptedGeneric)
          have hwrong_v : ∃ v, BlobValueOf bs v ∧ blobValueIndex v ≠ 4 := by
            cases henc : blobEncrypted bs with
            | false =>
              exact ⟨.Generic (alloc.vec.Vec.from (blobPayload bs) (blobPayload_len_le_usize h64 bs)),
                ⟨hb1, henc, by simp⟩, by simp [blobValueIndex]⟩
            | true =>
              exact ⟨.EncryptedGeneric
                (alloc.vec.Vec.from (blobIv bs) (blobIv_len_le_usize h64 bs))
                (alloc.vec.Vec.from (blobTag bs) (blobTag_len_le_usize h64 bs))
                (alloc.vec.Vec.from (blobPayload bs) (blobPayload_len_le_usize h64 bs)),
                ⟨hb1, henc, by simp, by simp, by simp⟩, by simp [blobValueIndex]⟩
          obtain ⟨v, hbv, hne4⟩ := hwrong_v
          have hwrong : LegacySuperKeyWrongBlob zconv bs := Or.inl ⟨v, hbv, hne4⟩
          have hread := hbr.1 hhdr v hbv
          have hc0 := hctx.1 (Or.inl rfl) (some { flags := bs.getD 2 0#u8, value := v }) s0
          rw [hread]; erw [Std.bind_ok]; rw [ha0]; erw [Std.bind_ok]; rw [hs0]; erw [Std.bind_ok]
          rw [hs1]; erw [Std.bind_ok]; rw [hc0]; erw [Std.bind_ok]
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
          have hvc' := hvc bs rfl (Or.inr ⟨hhdr, hwrong⟩)
          have hks' := hks bs rfl hhdr hwrong
          obtain ⟨res, hres, herr⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp
            (load_super_key_wrong_blob_arm root ⟨hfmt, hfrom⟩ hvc' hks')
          cases v <;> simp [BlobValueOf, blobValueIndex] at hbv hne4
          all_goals
            refine Keystore2Verify.SpecStyle.spec_of_ok hres
              ⟨fun h => (by cases h), fun hfail => ?_, fun bs' hbs' hc => ?_,
                fun _ _ _ _ => herr, fun bs' hbs' _ hpw => ?_⟩
            · exfalso; rcases hfail with h | ⟨bs', hbs', h1 | ⟨⟨_, hb1', _⟩, _⟩⟩
              · cases h
              · cases hbs'; exact hbad h1
              · cases hbs'; omega
            · cases hbs'; exact absurd hc hcorr
            · cases hbs'; have := (blobValueOf_byte1 hpw).1 rfl; rcases this with h2 | h7 <;> omega
        · -- type 2 (PwEncrypted, 16)
          cases hsalt : blobSalt bs with
          | none => exact absurd (Or.inr ⟨hhdr, Or.inl ⟨Or.inl hb1, hsalt⟩⟩) hcorr
          | some sl =>
            have hsl16 : sl.length = 16 := blobSalt_len bs sl hhdr.1 hsalt
            have hsl_le : sl.length ≤ Std.Usize.max := by
              have hum : Std.Usize.max = 2 ^ 64 - 1 := by simp [Usize.max, Usize.numBits, h64]
              omega
            have hbv_ex : ∃ iv' tag' data' salt' n', BlobValueOf bs (.PwEncrypted iv' tag' data' salt' n') :=
              ⟨alloc.vec.Vec.from (blobIv bs) (blobIv_len_le_usize h64 bs),
               alloc.vec.Vec.from (blobTag bs) (blobTag_len_le_usize h64 bs),
               alloc.vec.Vec.from (blobPayload bs) (blobPayload_len_le_usize h64 bs),
               alloc.vec.Vec.from sl hsl_le, 16#usize,
               ⟨Or.inl ⟨hb1, by decide⟩, by simpa using hsalt, by simp, by simp, by simp⟩⟩
            have hbv : BlobValueOf bs (.PwEncrypted iv tag data salt n) := hv bs rfl hhdr hbv_ex
            have hread := hbr.1 hhdr _ hbv
            have hc0 := hctx.1 (Or.inl rfl)
              (some { flags := bs.getD 2 0#u8, value := .PwEncrypted iv tag data salt n }) s0
            rw [hread]; erw [Std.bind_ok]; rw [ha0]; erw [Std.bind_ok]; rw [hs0]; erw [Std.bind_ok]
            rw [hs1]; erw [Std.bind_ok]; rw [hc0]; erw [Std.bind_ok]
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
            rw [flags_encrypted_eq]; erw [Std.bind_ok]; simp only [lift, bind_ok]
            have hbit := u8_and_one_ne_zero (bs.getD 2 0#u8)
            have hkey' := hkey bs rfl hhdr hbv
            cases htb : Nat.testBit (blobByte bs 2) 0 with
            | true =>
              have hcond : (bs.getD 2 0#u8 &&& 1#u8 != 0#u8) = true := by
                rw [hbit]; exact htb
              simp only [hcond, ↓reduceIte]
              obtain ⟨hcc, hdl, e, hder⟩ := hkey'.1 htb
              obtain ⟨a1, ha1⟩ := hfrom (toStr
                "keystore2/src/legacy_blob.rs:1324: Failed to derive key from password.")
              obtain ⟨s3, hs3⟩ := hfmt a1
              have hs4 : core.hint.must_use s3 = ok s3 := rfl
              obtain ⟨e', hc1, hroot_e'⟩ := hcc.2 e s3
              rw [hder]; erw [Std.bind_ok]; rw [ha1]; erw [Std.bind_ok]; rw [hs3]; erw [Std.bind_ok]
              rw [hs4]; erw [Std.bind_ok]; rw [hc1]; erw [Std.bind_ok]
              simp only [bind_ok,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame.from]
              have hsalt16 : (vecDeref salt).length = 16 := by
                have hs_eq : salt.val = sl := by
                  have h1 := hbv.2.1; rw [hsalt] at h1; simpa using h1.symm
                simpa [vecDeref, hs_eq] using hsl16
              have hn1632 : n.val = 16 ∨ n.val = 32 := hbv.1.imp And.right And.right
              have hze : ∃ ze, e = .ZVec ze := hdl.2.1 pw (vecDeref salt) n e hsalt16 hn1632 hder
              refine Keystore2Verify.SpecStyle.spec_of_ok (v := core.result.Result.Err e') (by simp)
                ⟨fun h => (by cases h), fun hfail => ?_, fun bs' hbs' hc => ?_,
                  fun bs' hbs' _ hwrong => ?_, fun bs' hbs' _ _ => ⟨fun _ => ?_, fun hf => (by cases hbs'; rw [htb] at hf; cases hf)⟩⟩
              · exfalso; rcases hfail with h | ⟨bs', hbs', h1 | ⟨⟨_, hb1', _⟩, _⟩⟩
                · cases h
                · cases hbs'; exact hbad h1
                · cases hbs'; omega
              · cases hbs'; exact absurd hc hcorr
              · cases hbs'; exfalso
                rcases hwrong with ⟨v, hbv', hne4⟩ | ⟨⟨_, hb1', _⟩, _⟩
                · have := (blobValueOf_byte1 hbv').2 hne4; simp [hb1] at this
                · omega
              · intro e2 hder2
                have heq : e = e2 := by rw [hder] at hder2; simpa using hder2
                subst heq
                exact ⟨e', rfl, hroot_e', hze⟩
            | false =>
              have hcond : (bs.getD 2 0#u8 &&& 1#u8 != 0#u8) = false := by
                rw [hbit]; exact htb
              simp only [hcond, Bool.false_eq_true, ↓reduceIte]
              obtain ⟨hzctx, r, hr, htf_spec⟩ := hkey'.2 htb
              obtain ⟨a1, ha1⟩ := hfrom (toStr
                "keystore2/src/legacy_blob.rs:1330: Trying to convert key into ZVec")
              obtain ⟨s2, hs2⟩ := hfmt a1
              have hs3 : core.hint.must_use s2 = ok s2 := rfl
              rw [hr]; erw [Std.bind_ok]; rw [ha1]; erw [Std.bind_ok]; rw [hs2]; erw [Std.bind_ok]
              rw [hs3]; erw [Std.bind_ok]
              cases r with
              | Ok z =>
                have hc1 := hzctx.1 z s2
                rw [hc1]; erw [Std.bind_ok]
                simp only [bind_ok]
                obtain ⟨sz, hsz, hszv⟩ := htf_spec z rfl data z hr
                refine Keystore2Verify.SpecStyle.spec_of_ok rfl
                  ⟨fun h => (by cases h), fun hfail => ?_, fun bs' hbs' hc => ?_,
                    fun bs' hbs' _ hwrong => ?_,
                    fun bs' hbs' _ _ => ⟨fun ht => (by cases hbs'; rw [htb] at ht; cases ht), fun _ => ⟨?_, ?_⟩⟩⟩
                · exfalso; rcases hfail with h | ⟨bs', hbs', h1 | ⟨⟨_, hb1', _⟩, _⟩⟩
                  · cases h
                  · cases hbs'; exact hbad h1
                  · cases hbs'; omega
                · cases hbs'; exact absurd hc hcorr
                · cases hbs'; exfalso
                  rcases hwrong with ⟨v, hbv', hne4⟩ | ⟨⟨_, hb1', _⟩, _⟩
                  · have := (blobValueOf_byte1 hbv').2 hne4; simp [hb1] at this
                  · omega
                · cases hbs'
                  intro z' hz'
                  have hz_eq : z = z' := by rw [hr] at hz'; simpa using hz'
                  subst hz_eq
                  exact ⟨rfl, sz, hsz, by rw [hszv, hbv.2.2.2.2]⟩
                · intro e' he'; rw [hr] at he'; simp at he'
              | Err e =>
                obtain ⟨e', hc1, hroot_e'⟩ := hzctx.2 e s2
                rw [hc1]; erw [Std.bind_ok]
                simp only [bind_ok,
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                  core.convert.FromSame.from]
                refine Keystore2Verify.SpecStyle.spec_of_ok (v := core.result.Result.Err e') (by simp)
                  ⟨fun h => (by cases h), fun hfail => ?_, fun bs' hbs' hc => ?_,
                    fun bs' hbs' _ hwrong => ?_,
                    fun bs' hbs' _ _ => ⟨fun ht => (by cases hbs'; rw [htb] at ht; cases ht), fun _ => ⟨?_, ?_⟩⟩⟩
                · exfalso; rcases hfail with h | ⟨bs', hbs', h1 | ⟨⟨_, hb1', _⟩, _⟩⟩
                  · cases h
                  · cases hbs'; exact hbad h1
                  · cases hbs'; omega
                · cases hbs'; exact absurd hc hcorr
                · cases hbs'; exfalso
                  rcases hwrong with ⟨v, hbv', hne4⟩ | ⟨⟨_, hb1', _⟩, _⟩
                  · have := (blobValueOf_byte1 hbv').2 hne4; simp [hb1] at this
                  · omega
                · intro z' hz'; rw [hr] at hz'; simp at hz'
                · intro _ _; exact ⟨e', rfl, hroot_e'⟩
        · -- type 4 (Encrypted or BlobKmPlain)
          cases henc : blobEncrypted bs with
          | true =>
            let v : legacy_blob.BlobValue := .Encrypted
              (alloc.vec.Vec.from (blobIv bs) (blobIv_len_le_usize h64 bs))
              (alloc.vec.Vec.from (blobTag bs) (blobTag_len_le_usize h64 bs))
              (alloc.vec.Vec.from (blobPayload bs) (blobPayload_len_le_usize h64 bs))
            have hbv : BlobValueOf bs v := ⟨hb1, henc, by simp, by simp, by simp⟩
            have hwrong : LegacySuperKeyWrongBlob zconv bs := Or.inl ⟨v, hbv, by simp [v, blobValueIndex]⟩
            have hread := hbr.1 hhdr v hbv
            have hc0 := hctx.1 (Or.inl rfl) (some { flags := bs.getD 2 0#u8, value := v }) s0
            rw [hread]; erw [Std.bind_ok]; rw [ha0]; erw [Std.bind_ok]; rw [hs0]; erw [Std.bind_ok]
            rw [hs1]; erw [Std.bind_ok]; rw [hc0]; erw [Std.bind_ok]
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
            have hvc' := hvc bs rfl (Or.inr ⟨hhdr, hwrong⟩)
            have hks' := hks bs rfl hhdr hwrong
            obtain ⟨res, hres, herr⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp
              (load_super_key_wrong_blob_arm root ⟨hfmt, hfrom⟩ hvc' hks')
            refine Keystore2Verify.SpecStyle.spec_of_ok hres
              ⟨fun h => (by cases h), fun hfail => ?_, fun bs' hbs' hc => ?_,
                fun _ _ _ _ => herr, fun bs' hbs' _ hpw => ?_⟩
            · exfalso; rcases hfail with h | ⟨bs', hbs', h1 | ⟨⟨_, _, henc'⟩, _⟩⟩
              · cases h
              · cases hbs'; exact hbad h1
              · cases hbs'; rw [henc] at henc'; cases henc'
            · cases hbs'; exact absurd hc hcorr
            · cases hbs'; have := (blobValueOf_byte1 hpw).1 rfl; rcases this with h2 | h7 <;> omega
          | false =>
            have hkm : BlobKmPlain bs := ⟨hhdr, hb1, henc⟩
            cases hzc : zconv (blobPayload bs) with
            | Ok z =>
              have hwrong : LegacySuperKeyWrongBlob zconv bs := Or.inr ⟨hkm, z, hzc⟩
              have hread := hbr.2.1 hkm z hzc
              have hc0 := hctx.1 (Or.inl rfl)
                (some { flags := bs.getD 2 0#u8, value := .Decrypted z }) s0
              rw [hread]; erw [Std.bind_ok]; rw [ha0]; erw [Std.bind_ok]; rw [hs0]; erw [Std.bind_ok]
              rw [hs1]; erw [Std.bind_ok]; rw [hc0]; erw [Std.bind_ok]
              simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
              have hvc' := hvc bs rfl (Or.inr ⟨hhdr, hwrong⟩)
              have hks' := hks bs rfl hhdr hwrong
              obtain ⟨res, hres, herr⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp
                (load_super_key_wrong_blob_arm root ⟨hfmt, hfrom⟩ hvc' hks')
              refine Keystore2Verify.SpecStyle.spec_of_ok hres
                ⟨fun h => (by cases h), fun hfail => ?_, fun bs' hbs' hc => ?_,
                  fun _ _ _ _ => herr, fun bs' hbs' _ hpw => ?_⟩
              · exfalso; rcases hfail with h | ⟨bs', hbs', h1 | ⟨_, x, hx⟩⟩
                · cases h
                · cases hbs'; exact hbad h1
                · cases hbs'; rw [hzc] at hx; cases hx
              · cases hbs'; exact absurd hc hcorr
              · cases hbs'; have := (blobValueOf_byte1 hpw).1 rfl; rcases this with h2 | h7 <;> omega
            | Err x =>
              obtain ⟨e, hread, hroot_e, hwalks_e⟩ := hbr.2.2.1 hkm x hzc
              obtain ⟨e', hc0, hroot_e'⟩ := hctx.2 e s0 hwalks_e
              rw [hread]; erw [Std.bind_ok]; rw [ha0]; erw [Std.bind_ok]; rw [hs0]; erw [Std.bind_ok]
              rw [hs1]; erw [Std.bind_ok]; rw [hc0]; erw [Std.bind_ok]
              simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame.from]
              refine Keystore2Verify.SpecStyle.spec_of_ok (v := core.result.Result.Err e') (by simp)
                ⟨fun h => (by cases h), fun _ => ⟨e', rfl, by rw [hroot_e', hroot_e]⟩,
                  fun bs' hbs' hc => ?_, fun bs' hbs' _ hwrong => ?_, fun bs' hbs' _ hpw => ?_⟩
              · cases hbs'; exact absurd hc hcorr
              · cases hbs'; exfalso
                rcases hwrong with ⟨v, hbv', hne4⟩ | ⟨_, z, hz⟩
                · cases v <;> simp [BlobValueOf, blobValueIndex] at hbv' hne4
                  · omega
                  · omega
                  · omega
                  · omega
                  · rw [henc] at hbv'; cases hbv'.2.1
                  · omega
                · rw [hzc] at hz; cases hz
              · cases hbs'; have := (blobValueOf_byte1 hpw).1 rfl; rcases this with h2 | h7 <;> omega
        · -- type 5 (Characteristics / EncryptedCharacteristics)
          have hwrong_v : ∃ v, BlobValueOf bs v ∧ blobValueIndex v ≠ 4 := by
            cases henc : blobEncrypted bs with
            | false =>
              exact ⟨.Characteristics (alloc.vec.Vec.from (blobPayload bs) (blobPayload_len_le_usize h64 bs)),
                ⟨hb1, henc, by simp⟩, by simp [blobValueIndex]⟩
            | true =>
              exact ⟨.EncryptedCharacteristics
                (alloc.vec.Vec.from (blobIv bs) (blobIv_len_le_usize h64 bs))
                (alloc.vec.Vec.from (blobTag bs) (blobTag_len_le_usize h64 bs))
                (alloc.vec.Vec.from (blobPayload bs) (blobPayload_len_le_usize h64 bs)),
                ⟨hb1, henc, by simp, by simp, by simp⟩, by simp [blobValueIndex]⟩
          obtain ⟨v, hbv, hne4⟩ := hwrong_v
          have hwrong : LegacySuperKeyWrongBlob zconv bs := Or.inl ⟨v, hbv, hne4⟩
          have hread := hbr.1 hhdr v hbv
          have hc0 := hctx.1 (Or.inl rfl) (some { flags := bs.getD 2 0#u8, value := v }) s0
          rw [hread]; erw [Std.bind_ok]; rw [ha0]; erw [Std.bind_ok]; rw [hs0]; erw [Std.bind_ok]
          rw [hs1]; erw [Std.bind_ok]; rw [hc0]; erw [Std.bind_ok]
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
          have hvc' := hvc bs rfl (Or.inr ⟨hhdr, hwrong⟩)
          have hks' := hks bs rfl hhdr hwrong
          obtain ⟨res, hres, herr⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp
            (load_super_key_wrong_blob_arm root ⟨hfmt, hfrom⟩ hvc' hks')
          cases v <;> simp [BlobValueOf, blobValueIndex] at hbv hne4
          all_goals
            refine Keystore2Verify.SpecStyle.spec_of_ok hres
              ⟨fun h => (by cases h), fun hfail => ?_, fun bs' hbs' hc => ?_,
                fun _ _ _ _ => herr, fun bs' hbs' _ hpw => ?_⟩
            · exfalso; rcases hfail with h | ⟨bs', hbs', h1 | ⟨⟨_, hb1', _⟩, _⟩⟩
              · cases h
              · cases hbs'; exact hbad h1
              · cases hbs'; omega
            · cases hbs'; exact absurd hc hcorr
            · cases hbs'; have := (blobValueOf_byte1 hpw).1 rfl; rcases this with h2 | h7 <;> omega
        · -- type 6 (CharacteristicsCache)
          let v : legacy_blob.BlobValue :=
            .CharacteristicsCache (alloc.vec.Vec.from (blobPayload bs) (blobPayload_len_le_usize h64 bs))
          have hbv : BlobValueOf bs v := ⟨hb1, by simp⟩
          have hwrong : LegacySuperKeyWrongBlob zconv bs := Or.inl ⟨v, hbv, by simp [v, blobValueIndex]⟩
          have hread := hbr.1 hhdr v hbv
          have hc0 := hctx.1 (Or.inl rfl) (some { flags := bs.getD 2 0#u8, value := v }) s0
          rw [hread]; erw [Std.bind_ok]; rw [ha0]; erw [Std.bind_ok]; rw [hs0]; erw [Std.bind_ok]
          rw [hs1]; erw [Std.bind_ok]; rw [hc0]; erw [Std.bind_ok]
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
          have hvc' := hvc bs rfl (Or.inr ⟨hhdr, hwrong⟩)
          have hks' := hks bs rfl hhdr hwrong
          obtain ⟨res, hres, herr⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp
            (load_super_key_wrong_blob_arm root ⟨hfmt, hfrom⟩ hvc' hks')
          refine Keystore2Verify.SpecStyle.spec_of_ok hres
            ⟨fun h => (by cases h), fun hfail => ?_, fun bs' hbs' hc => ?_,
              fun _ _ _ _ => herr, fun bs' hbs' _ hpw => ?_⟩
          · exfalso; rcases hfail with h | ⟨bs', hbs', h1 | ⟨⟨_, hb1', _⟩, _⟩⟩
            · cases h
            · cases hbs'; exact hbad h1
            · cases hbs'; omega
          · cases hbs'; exact absurd hc hcorr
          · cases hbs'; have := (blobValueOf_byte1 hpw).1 rfl; rcases this with h2 | h7 <;> omega
        · -- type 7 (PwEncrypted, 32)
          cases hsalt : blobSalt bs with
          | none => exact absurd (Or.inr ⟨hhdr, Or.inl ⟨Or.inr hb1, hsalt⟩⟩) hcorr
          | some sl =>
            have hsl16 : sl.length = 16 := blobSalt_len bs sl hhdr.1 hsalt
            have hsl_le : sl.length ≤ Std.Usize.max := by
              have hum : Std.Usize.max = 2 ^ 64 - 1 := by simp [Usize.max, Usize.numBits, h64]
              omega
            have hbv_ex : ∃ iv' tag' data' salt' n', BlobValueOf bs (.PwEncrypted iv' tag' data' salt' n') :=
              ⟨alloc.vec.Vec.from (blobIv bs) (blobIv_len_le_usize h64 bs),
               alloc.vec.Vec.from (blobTag bs) (blobTag_len_le_usize h64 bs),
               alloc.vec.Vec.from (blobPayload bs) (blobPayload_len_le_usize h64 bs),
               alloc.vec.Vec.from sl hsl_le, 32#usize,
               ⟨Or.inr ⟨hb1, by decide⟩, by simpa using hsalt, by simp, by simp, by simp⟩⟩
            have hbv : BlobValueOf bs (.PwEncrypted iv tag data salt n) := hv bs rfl hhdr hbv_ex
            have hread := hbr.1 hhdr _ hbv
            have hc0 := hctx.1 (Or.inl rfl)
              (some { flags := bs.getD 2 0#u8, value := .PwEncrypted iv tag data salt n }) s0
            rw [hread]; erw [Std.bind_ok]; rw [ha0]; erw [Std.bind_ok]; rw [hs0]; erw [Std.bind_ok]
            rw [hs1]; erw [Std.bind_ok]; rw [hc0]; erw [Std.bind_ok]
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
            rw [flags_encrypted_eq]; erw [Std.bind_ok]; simp only [lift, bind_ok]
            have hbit := u8_and_one_ne_zero (bs.getD 2 0#u8)
            have hkey' := hkey bs rfl hhdr hbv
            cases htb : Nat.testBit (blobByte bs 2) 0 with
            | true =>
              have hcond : (bs.getD 2 0#u8 &&& 1#u8 != 0#u8) = true := by
                rw [hbit]; exact htb
              simp only [hcond, ↓reduceIte]
              obtain ⟨hcc, hdl, e, hder⟩ := hkey'.1 htb
              obtain ⟨a1, ha1⟩ := hfrom (toStr
                "keystore2/src/legacy_blob.rs:1324: Failed to derive key from password.")
              obtain ⟨s3, hs3⟩ := hfmt a1
              have hs4 : core.hint.must_use s3 = ok s3 := rfl
              obtain ⟨e', hc1, hroot_e'⟩ := hcc.2 e s3
              rw [hder]; erw [Std.bind_ok]; rw [ha1]; erw [Std.bind_ok]; rw [hs3]; erw [Std.bind_ok]
              rw [hs4]; erw [Std.bind_ok]; rw [hc1]; erw [Std.bind_ok]
              simp only [bind_ok,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame.from]
              have hsalt16 : (vecDeref salt).length = 16 := by
                have hs_eq : salt.val = sl := by
                  have h1 := hbv.2.1; rw [hsalt] at h1; simpa using h1.symm
                simpa [vecDeref, hs_eq] using hsl16
              have hn1632 : n.val = 16 ∨ n.val = 32 := hbv.1.imp And.right And.right
              have hze : ∃ ze, e = .ZVec ze := hdl.2.1 pw (vecDeref salt) n e hsalt16 hn1632 hder
              refine Keystore2Verify.SpecStyle.spec_of_ok (v := core.result.Result.Err e') (by simp)
                ⟨fun h => (by cases h), fun hfail => ?_, fun bs' hbs' hc => ?_,
                  fun bs' hbs' _ hwrong => ?_, fun bs' hbs' _ _ => ⟨fun _ => ?_, fun hf => (by cases hbs'; rw [htb] at hf; cases hf)⟩⟩
              · exfalso; rcases hfail with h | ⟨bs', hbs', h1 | ⟨⟨_, hb1', _⟩, _⟩⟩
                · cases h
                · cases hbs'; exact hbad h1
                · cases hbs'; omega
              · cases hbs'; exact absurd hc hcorr
              · cases hbs'; exfalso
                rcases hwrong with ⟨v, hbv', hne4⟩ | ⟨⟨_, hb1', _⟩, _⟩
                · have := (blobValueOf_byte1 hbv').2 hne4; simp [hb1] at this
                · omega
              · intro e2 hder2
                have heq : e = e2 := by rw [hder] at hder2; simpa using hder2
                subst heq
                exact ⟨e', rfl, hroot_e', hze⟩
            | false =>
              have hcond : (bs.getD 2 0#u8 &&& 1#u8 != 0#u8) = false := by
                rw [hbit]; exact htb
              simp only [hcond, Bool.false_eq_true, ↓reduceIte]
              obtain ⟨hzctx, r, hr, htf_spec⟩ := hkey'.2 htb
              obtain ⟨a1, ha1⟩ := hfrom (toStr
                "keystore2/src/legacy_blob.rs:1330: Trying to convert key into ZVec")
              obtain ⟨s2, hs2⟩ := hfmt a1
              have hs3 : core.hint.must_use s2 = ok s2 := rfl
              rw [hr]; erw [Std.bind_ok]; rw [ha1]; erw [Std.bind_ok]; rw [hs2]; erw [Std.bind_ok]
              rw [hs3]; erw [Std.bind_ok]
              cases r with
              | Ok z =>
                have hc1 := hzctx.1 z s2
                rw [hc1]; erw [Std.bind_ok]
                simp only [bind_ok]
                obtain ⟨sz, hsz, hszv⟩ := htf_spec z rfl data z hr
                refine Keystore2Verify.SpecStyle.spec_of_ok rfl
                  ⟨fun h => (by cases h), fun hfail => ?_, fun bs' hbs' hc => ?_,
                    fun bs' hbs' _ hwrong => ?_,
                    fun bs' hbs' _ _ => ⟨fun ht => (by cases hbs'; rw [htb] at ht; cases ht), fun _ => ⟨?_, ?_⟩⟩⟩
                · exfalso; rcases hfail with h | ⟨bs', hbs', h1 | ⟨⟨_, hb1', _⟩, _⟩⟩
                  · cases h
                  · cases hbs'; exact hbad h1
                  · cases hbs'; omega
                · cases hbs'; exact absurd hc hcorr
                · cases hbs'; exfalso
                  rcases hwrong with ⟨v, hbv', hne4⟩ | ⟨⟨_, hb1', _⟩, _⟩
                  · have := (blobValueOf_byte1 hbv').2 hne4; simp [hb1] at this
                  · omega
                · cases hbs'
                  intro z' hz'
                  have hz_eq : z = z' := by rw [hr] at hz'; simpa using hz'
                  subst hz_eq
                  exact ⟨rfl, sz, hsz, by rw [hszv, hbv.2.2.2.2]⟩
                · intro e' he'; rw [hr] at he'; simp at he'
              | Err e =>
                obtain ⟨e', hc1, hroot_e'⟩ := hzctx.2 e s2
                rw [hc1]; erw [Std.bind_ok]
                simp only [bind_ok,
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                  core.convert.FromSame.from]
                refine Keystore2Verify.SpecStyle.spec_of_ok (v := core.result.Result.Err e') (by simp)
                  ⟨fun h => (by cases h), fun hfail => ?_, fun bs' hbs' hc => ?_,
                    fun bs' hbs' _ hwrong => ?_,
                    fun bs' hbs' _ _ => ⟨fun ht => (by cases hbs'; rw [htb] at ht; cases ht), fun _ => ⟨?_, ?_⟩⟩⟩
                · exfalso; rcases hfail with h | ⟨bs', hbs', h1 | ⟨⟨_, hb1', _⟩, _⟩⟩
                  · cases h
                  · cases hbs'; exact hbad h1
                  · cases hbs'; omega
                · cases hbs'; exact absurd hc hcorr
                · cases hbs'; exfalso
                  rcases hwrong with ⟨v, hbv', hne4⟩ | ⟨⟨_, hb1', _⟩, _⟩
                  · have := (blobValueOf_byte1 hbv').2 hne4; simp [hb1] at this
                  · omega
                · intro z' hz'; rw [hr] at hz'; simp at hz'
                · intro _ _; exact ⟨e', rfl, hroot_e'⟩

end keystore2.legacy_blob.LegacyBlobLoader

namespace Keystore2Verify.LegacyBlob
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open Keystore2Verify.ExternalsMore (AnyWalkedCtxSpec)
open legacy_blob.LegacyBlobLoader
open android_system_keystore2.aidl.android.system.keystore2.ResponseCode.ResponseCode
open Aeneas.Std.alloc.vec.Vec renaming deref → vecDeref
open keystore2_crypto.zvec.ZVec.Insts.CoreConvertTryFromVecU8Error renaming try_from → tryFromVec

/-! In each theorem `load_super_key` reads the file `<root>/user_<user>/.masterkey`
(`superKeyFileBytes`) with `read_generic_blob`, whose contract relates its outcome to the partial
observation `file` of those bytes: each theorem requires the exact outcome at that path (`some`).
The `context` assumption for an `anyhow::Error` (`AnyWalkedCtxSpec`) keeps the root cause of an
error of `read_generic_blob`, whose cause chain the contract says can be walked (`walks`). The
path is built by the external functions of `PathSpecs`, and twice its bytes are at most
`isize::MAX` bytes (idealisation I5). Where the file is read, `bs` are its bytes and its header is
good; a super key file holds a `PwEncrypted` value: the IV, the tag and the encrypted key
of the file, its salt, and the key size of its type (16 bytes for type 2, 32 for type 7). Bit 0 of
the flags (`ENCRYPTED`) says whether the key is encrypted with a key derived from the password. The reader contracts and their callers require the 64-bit AArch64 extraction target
(`h64`, EXTRACTION.md:49-52). -/

/-- **Spec theorem for `keystore2::legacy_blob::{keystore2::legacy_blob::LegacyBlobLoader}::load_super_key`**

boundary(keystore2_crypto::Password::derive_key_pbkdf2, keystore2_crypto::aes_gcm_decrypt): the
statement pins the password, the salt, the key size, the encrypted key, the IV, the tag and the
outcomes of the two calls (one call each, idealisation I3); the model computes neither PBKDF2 nor
AES-GCM, which stand as the functions `kdf` and `gcmOpen` of the assumptions about the two
external functions.
dropped effect: when the derived key `key` (a `ZVec`) drops with a nonempty buffer, it wipes the buffer and attempts to unlock the memory
at the end of the branch; the model runs no destructor (idealisation I1).
conditional: if the super key file holds a `PwEncrypted` value with the bit `ENCRYPTED` set,
`derive_key_pbkdf2` returns the key `key` for the salt and the key size of the file, and
`aes_gcm_decrypt` (called with the encrypted key, the IV, the tag and the bytes `ks` of `key`, in
that order) returns `plain`, then `load_super_key` returns `Ok (Some plain)`; the derived key has
the key size of the header (16 or 32 bytes) and is PBKDF2 (`kdf`) of the bytes `pwb` of the
password, the salt and the key size; and the bytes of `plain` are the authenticated AES-GCM
decryption (`gcmOpen`) of the encrypted key under the derived key, with the first 12 bytes of the
IV and the tag, as long as the encrypted key. The bit `SUPER_ENCRYPTED` is not tested.
Hypotheses: the outcomes of the read, of the key derivation, of the view of `key` as a slice and of
the decryption; the bytes of the password; the assumptions about `derive_key_pbkdf2` and
`aes_gcm_decrypt` (`DeriveKeyPbkdf2Spec`, `AesGcmOpenSpec`, and the length of the plaintext,
`EcCrypto.AesGcmDecryptSpec`); the `context` assumptions for an `anyhow::Error` and for a crypto
error; and the message assumptions.
open: verification of this intended behaviour is incomplete
Intent: the code legacy_blob.rs:1318-1328, the doc comments crypto/lib.rs:98-104 (the plaintext of
`aes_gcm_decrypt`) and 203-208 (`derive_key_pbkdf2` derives the key from the password and the salt
with PBKDF2), and the caller legacy_importer.rs:719-735, which re-encrypts the returned key as the
user's super key; the test vectors `SUPERKEY` (version 3, type
7, flag `ENCRYPTED`, a salt of 16 bytes), `PASSWORD` and `SUPERKEY_PAYLOAD`
(legacy_blob/test_utils/legacy_blob_test_vectors.rs:269-306), which `test_legacy_blobs`
(legacy_blob/tests.rs:177-297) writes as `user_0/.masterkey`. -/
theorem load_super_key_decrypted (root : anyhow.Error → ErrRoot) (hmsg : MessageSpecs)
    (walks : anyhow.Error → Prop) (hctx : AnyWalkedCtxSpec walks root (Option legacy_blob.Blob))
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hps : PathSpecs pview view)
    (file : List Std.U8 → Option FileRead) (zconv : ZVecConv)
    (h64 : System.Platform.numBits = 64)
    (hrgb : ReadGenericBlobContract h64 pview file zconv root walks)
    (self : legacy_blob.LegacyBlobLoader) (user : utils.AndroidUserId)
    (pw : keystore2_crypto.Password)
    (hlen : 2 * (superKeyFileBytes (view self.path) user).length ≤ Std.Isize.max)
    (hcc : CryptoCtxSpec root keystore2_crypto.zvec.ZVec)
    (kdf : List Std.U8 → List Std.U8 → Nat → List Std.U8)
    (gcmOpen : List Std.U8 → List Std.U8 → List Std.U8 → List Std.U8 → Option (List Std.U8))
    (hdl : DeriveKeyPbkdf2Spec kdf) (hgcm : AesGcmOpenSpec gcmOpen)
    (hglen : EcCrypto.AesGcmDecryptSpec) (pwb : List Std.U8) (hpw : PasswordBytes pw pwb)
    (bs : List Std.U8) (hfile : file (superKeyFileBytes (view self.path) user) = some (.bytes bs))
    (hhdr : BlobHeaderOk bs)
    (iv tag data salt : alloc.vec.Vec Std.U8) (n : Std.Usize)
    (hv : BlobValueOf bs (.PwEncrypted iv tag data salt n))
    (hfl : Nat.testBit (blobByte bs 2) 0 = true) (key plain : keystore2_crypto.zvec.ZVec)
    (ks : Slice Std.U8)
    (hder : keystore2_crypto.Password.derive_key_pbkdf2 pw (vecDeref salt) n = ok (.Ok key))
    (hk : zvecSlice key = ok ks)
    (hdec : keystore2_crypto.aes_gcm_decrypt (vecDeref data) (vecDeref iv) (vecDeref tag) ks =
      ok (.Ok plain)) :
    load_super_key self user pw
      ⦃ (result : core.result.Result (Option keystore2_crypto.zvec.ZVec) anyhow.Error) =>
      result = .Ok (some plain) ∧ ks.val.length = n.val ∧
      ks.val = kdf pwb salt.val n.val ∧
      ∃ s, zvecSlice plain = ok s ∧
        gcmOpen ks.val (iv.val.take 12) data.val tag.val = some s.val ∧
        s.val.length = data.val.length ⦄ := by
  obtain ⟨path, hpath, hvpath⟩ := superKey_ok pview view hps self user hlen
  obtain ⟨-, -, -, hderef, -, -, -, -, -⟩ := hps
  obtain ⟨p, hp, hvp⟩ := hderef path
  have hp_bytes : pview p = superKeyFileBytes (view self.path) user := by rw [hvp, hvpath]
  have hfile_p : file (pview p) = some (.bytes bs) := by rw [hp_bytes, hfile]
  obtain ⟨hfmt, hfrom⟩ := hmsg
  obtain ⟨a0, ha0⟩ := hfrom (toStr
    "keystore2/src/legacy_blob.rs:1316: While loading super key.")
  obtain ⟨s0, hs0⟩ := hfmt a0
  have hs1 : core.hint.must_use s0 = ok s0 := rfl
  have hread := ((hrgb p).2.2 bs hfile_p).1 hhdr _ hv
  have hc0 := hctx.1 (Or.inl rfl)
    (some { flags := bs.getD 2 0#u8, value := .PwEncrypted iv tag data salt n }) s0
  obtain ⟨a1, ha1⟩ := hfrom (toStr
    "keystore2/src/legacy_blob.rs:1324: Failed to derive key from password.")
  obtain ⟨s3, hs3⟩ := hfmt a1
  have hs4 : core.hint.must_use s3 = ok s3 := rfl
  have hc1 := hcc.1 key s3
  obtain ⟨a2, ha2⟩ := hfrom (toStr
    "keystore2/src/legacy_blob.rs:1326: while trying to decrypt legacy super key blob.")
  obtain ⟨s9, hs9⟩ := hfmt a2
  have hs10 : core.hint.must_use s9 = ok s9 := rfl
  have hc2 := hcc.1 plain s9
  have hcond : (bs.getD 2 0#u8 &&& 1#u8 != 0#u8) = true := by
    rw [u8_and_one_ne_zero]; exact hfl
  obtain ⟨s_key, hs_key, hks_len, hks_kdf⟩ := hdl.1 pw (vecDeref salt) n key hder
  have hsk_eq : s_key = ks := by rw [hk] at hs_key; simpa using hs_key.symm
  subst s_key
  have hks_val : ks.val = kdf pwb salt.val n.val := by
    simpa [vecDeref] using hks_kdf pwb hpw
  have hiv_len : (vecDeref iv).length = 16 := by
    have h40 : 40 ≤ bs.length := hhdr.1
    have hiv_eq : iv.val = blobIv bs := hv.2.2.1
    simp only [vecDeref, alloc.vec.Vec.deref, Slice.length, Slice.from_val, hiv_eq, blobIv,
      List.length_take, List.length_drop]
    omega
  have htag_len : (vecDeref tag).length = 16 := by
    have h40 : 40 ≤ bs.length := hhdr.1
    have htag_eq : tag.val = blobTag bs := hv.2.2.2.1
    simp only [vecDeref, alloc.vec.Vec.deref, Slice.length, Slice.from_val, htag_eq, blobTag,
      List.length_take, List.length_drop]
    omega
  have hks1632 : ks.length = 16 ∨ ks.length = 32 := by
    change ks.val.length = 16 ∨ ks.val.length = 32
    rw [hks_len]
    exact hv.1.imp And.right And.right
  obtain ⟨s, hs_eq, hs_open⟩ :=
    (hgcm (vecDeref data) (vecDeref iv) (vecDeref tag) ks (Or.inr hiv_len) htag_len hks1632).1
      plain hdec
  have hs_open' : gcmOpen ks.val (iv.val.take 12) data.val tag.val = some s.val := by
    simpa [vecDeref] using hs_open
  obtain ⟨s', hs'_eq, hs'_len⟩ :=
    hglen (vecDeref data) (vecDeref iv) (vecDeref tag) ks plain hdec
  have hs'_eq' : s' = s := by
    change zvecSlice plain = ok s' at hs'_eq
    rw [hs_eq] at hs'_eq
    simpa using hs'_eq.symm
  subst s'
  have hs_len : s.val.length = data.val.length := by
    simpa [vecDeref, Slice.length] using hs'_len
  refine Keystore2Verify.SpecStyle.spec_of_ok (v := .Ok (some plain)) ?_
    ⟨rfl, hks_len, hks_val, s, hs_eq, hs_open', hs_len⟩
  unfold load_super_key
  simp only [hpath, bind_ok, hp]
  rw [hread]; erw [Std.bind_ok]; rw [ha0]; erw [Std.bind_ok]; rw [hs0]; erw [Std.bind_ok]
  rw [hs1]; erw [Std.bind_ok]; rw [hc0]; erw [Std.bind_ok]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  rw [flags_encrypted_eq]; erw [Std.bind_ok]; simp only [lift, bind_ok, hcond, ↓reduceIte]
  rw [hder]; erw [Std.bind_ok]; rw [ha1]; erw [Std.bind_ok]; rw [hs3]; erw [Std.bind_ok]
  rw [hs4]; erw [Std.bind_ok]; rw [hc1]; erw [Std.bind_ok]
  simp only [bind_ok]
  change (do
    let s8 ← zvecSlice key
    let r4 ← keystore2_crypto.aes_gcm_decrypt (vecDeref data) (vecDeref iv) (vecDeref tag) s8
    let a2 ← core.fmt.Arguments.from_str_nonconst
      (toStr "keystore2/src/legacy_blob.rs:1326: while trying to decrypt legacy super key blob.")
    let s9 ← alloc.fmt.format a2
    let s10 ← core.hint.must_use s9
    let r5 ← core.result.Result.Insts.AnyhowContext.context
      (anyhow.context.ext.StdError.Blanket keystore2_crypto.error.Error.Insts.CoreErrorError)
      alloc.string.String.Insts.CoreFmtDisplay r4 s10
    let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
    match cf2 with
    | core.ops.control_flow.ControlFlow.Continue val2 => ok (core.result.Result.Ok (some val2))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Option keystore2_crypto.zvec.ZVec) (core.convert.FromSame anyhow.Error) residual) = _
  simp only [hk, bind_tc_ok, hdec, ha2, hs9, hs10, hc2, core.result.Result.Insts.CoreOpsTry.branch]

/-- **Spec theorem for `keystore2::legacy_blob::{keystore2::legacy_blob::LegacyBlobLoader}::load_super_key`**

boundary(keystore2_crypto::Password::derive_key_pbkdf2, keystore2_crypto::aes_gcm_decrypt): the
statement pins the password, the salt, the key size, the encrypted key, the IV, the tag and the
outcomes of the two calls (one call each, idealisation I3); the model computes neither PBKDF2 nor
AES-GCM, which stand as the functions `kdf` and `gcmOpen`.
dropped effect: when the derived key `key` (a `ZVec`) drops with a nonempty buffer, it wipes the buffer and attempts to unlock the memory
while the error is returned; the model runs no destructor (idealisation I1).
conditional: if the super key file holds a `PwEncrypted` value with the bit `ENCRYPTED` set, the
key derivation returns `key` with the bytes `ks`, and `aes_gcm_decrypt` returns an error `e`,
`load_super_key` returns an error whose root cause is `e` (class `crypto`); `ks` is PBKDF2 (`kdf`)
of the bytes of the password, the salt and the key size; and either the tag does not authenticate
the encrypted key under `ks` with the first 12 bytes of the IV (`gcmOpen` gives `none`: for example
a wrong password) and `e` is `DecryptionFailed`, or `e` is a `ZVec` error (the `mlock` of the
plaintext buffer fails). Hypotheses: those of `load_super_key_decrypted` without the length of the
plaintext, with the outcome `Err e` of the decryption.
open: verification of this intended behaviour is incomplete
The assumption about `aes_gcm_decrypt` (`AesGcmOpenSpec`) states its error for an encrypted key of
fewer than 2^31 bytes only.
Intent: the code legacy_blob.rs:1325-1326 ("while trying to decrypt legacy super key blob.") and
crypto/lib.rs:105-139 (`DecryptionFailed` when `AES_gcm_decrypt` returns false, after
`ZVec::new(data.len())?`). -/
theorem load_super_key_decrypt_err (root : anyhow.Error → ErrRoot) (hmsg : MessageSpecs)
    (walks : anyhow.Error → Prop) (hctx : AnyWalkedCtxSpec walks root (Option legacy_blob.Blob))
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hps : PathSpecs pview view)
    (file : List Std.U8 → Option FileRead) (zconv : ZVecConv)
    (h64 : System.Platform.numBits = 64)
    (hrgb : ReadGenericBlobContract h64 pview file zconv root walks)
    (self : legacy_blob.LegacyBlobLoader) (user : utils.AndroidUserId)
    (pw : keystore2_crypto.Password)
    (hlen : 2 * (superKeyFileBytes (view self.path) user).length ≤ Std.Isize.max)
    (hcc : CryptoCtxSpec root keystore2_crypto.zvec.ZVec)
    (kdf : List Std.U8 → List Std.U8 → Nat → List Std.U8)
    (gcmOpen : List Std.U8 → List Std.U8 → List Std.U8 → List Std.U8 → Option (List Std.U8))
    (hdl : DeriveKeyPbkdf2Spec kdf) (hgcm : AesGcmOpenSpec gcmOpen) (pwb : List Std.U8)
    (hpw : PasswordBytes pw pwb)
    (bs : List Std.U8) (hfile : file (superKeyFileBytes (view self.path) user) = some (.bytes bs))
    (hhdr : BlobHeaderOk bs)
    (iv tag data salt : alloc.vec.Vec Std.U8) (n : Std.Usize)
    (hv : BlobValueOf bs (.PwEncrypted iv tag data salt n))
    (hfl : Nat.testBit (blobByte bs 2) 0 = true) (key : keystore2_crypto.zvec.ZVec)
    (ks : Slice Std.U8) (e : keystore2_crypto.error.Error)
    (hder : keystore2_crypto.Password.derive_key_pbkdf2 pw (vecDeref salt) n = ok (.Ok key))
    (hk : zvecSlice key = ok ks)
    (hdec : keystore2_crypto.aes_gcm_decrypt (vecDeref data) (vecDeref iv) (vecDeref tag) ks =
      ok (.Err e)) :
    load_super_key self user pw
      ⦃ (result : core.result.Result (Option keystore2_crypto.zvec.ZVec) anyhow.Error) =>
      ∃ e', result = .Err e' ∧ root e' = ErrRoot.crypto e ∧
        ks.val = kdf pwb salt.val n.val ∧
        ((e = .DecryptionFailed ∧ gcmOpen ks.val (iv.val.take 12) data.val tag.val = none) ∨
          ∃ ze, e = .ZVec ze) ⦄ := by
  sorry

/-- **Spec theorem for `keystore2::legacy_blob::{keystore2::legacy_blob::LegacyBlobLoader}::load_super_key`**

boundary(keystore2_crypto::Password::derive_key_pbkdf2, keystore2_crypto::aes_gcm_decrypt): the
statement pins the password, the salt, the key size, the encrypted key, the IV, the tag and the
outcomes of the two calls (one call each, idealisation I3); the model computes neither PBKDF2 nor
AES-GCM, which stand as the functions `kdf` and `gcmOpen`.
dropped effect: when the derived key `key` (a `ZVec`) drops with a nonempty buffer, it wipes the
buffer and attempts to unlock the memory while the error is returned; the model runs no destructor
(idealisation I1).
conditional: for a ciphertext of fewer than `2^31` bytes (`hdata_lt`), if the super key file holds
a `PwEncrypted` value with the bit `ENCRYPTED` set, the key derivation returns `key` with the bytes
`ks`, and `aes_gcm_decrypt` returns an error `e`, then `load_super_key` returns an error whose root
cause is `e` (class `crypto`); `ks` is PBKDF2 (`kdf`) of the bytes of the password, the salt and
the key size; and either the tag does not authenticate the encrypted key under `ks` with the first
12 bytes of the IV (`gcmOpen` gives `none`) and `e` is `DecryptionFailed`, or `e` is a `ZVec` error
(the `mlock` of the plaintext buffer fails).
Domain: ciphertexts of fewer than `2^31` bytes (`data.val.length < 2 ^ 31`), which the C++ helper
decrypts in one `EVP_DecryptUpdate` call (crypto/crypto.cpp:136-153).
Intent: the code legacy_blob.rs:1325-1326 ("while trying to decrypt legacy super key blob.") and
crypto/lib.rs:105-139 (`DecryptionFailed` when `AES_gcm_decrypt` returns false, after
`ZVec::new(data.len())?`). -/
theorem load_super_key_decrypt_err_lt_2g (root : anyhow.Error → ErrRoot) (hmsg : MessageSpecs)
    (walks : anyhow.Error → Prop) (hctx : AnyWalkedCtxSpec walks root (Option legacy_blob.Blob))
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hps : PathSpecs pview view)
    (file : List Std.U8 → Option FileRead) (zconv : ZVecConv)
    (h64 : System.Platform.numBits = 64)
    (hrgb : ReadGenericBlobContract h64 pview file zconv root walks)
    (self : legacy_blob.LegacyBlobLoader) (user : utils.AndroidUserId)
    (pw : keystore2_crypto.Password)
    (hlen : 2 * (superKeyFileBytes (view self.path) user).length ≤ Std.Isize.max)
    (hcc : CryptoCtxSpec root keystore2_crypto.zvec.ZVec)
    (kdf : List Std.U8 → List Std.U8 → Nat → List Std.U8)
    (gcmOpen : List Std.U8 → List Std.U8 → List Std.U8 → List Std.U8 → Option (List Std.U8))
    (hdl : DeriveKeyPbkdf2Spec kdf) (hgcm : AesGcmOpenSpec gcmOpen) (pwb : List Std.U8)
    (hpw : PasswordBytes pw pwb)
    (bs : List Std.U8) (hfile : file (superKeyFileBytes (view self.path) user) = some (.bytes bs))
    (hhdr : BlobHeaderOk bs)
    (iv tag data salt : alloc.vec.Vec Std.U8) (n : Std.Usize)
    (hv : BlobValueOf bs (.PwEncrypted iv tag data salt n))
    (hfl : Nat.testBit (blobByte bs 2) 0 = true) (key : keystore2_crypto.zvec.ZVec)
    (ks : Slice Std.U8) (e : keystore2_crypto.error.Error)
    (hder : keystore2_crypto.Password.derive_key_pbkdf2 pw (vecDeref salt) n = ok (.Ok key))
    (hk : zvecSlice key = ok ks)
    (hdec : keystore2_crypto.aes_gcm_decrypt (vecDeref data) (vecDeref iv) (vecDeref tag) ks =
      ok (.Err e))
    (hdata_lt : data.val.length < 2 ^ 31) :
    load_super_key self user pw
      ⦃ (result : core.result.Result (Option keystore2_crypto.zvec.ZVec) anyhow.Error) =>
      ∃ e', result = .Err e' ∧ root e' = ErrRoot.crypto e ∧
        ks.val = kdf pwb salt.val n.val ∧
        ((e = .DecryptionFailed ∧ gcmOpen ks.val (iv.val.take 12) data.val tag.val = none) ∨
          ∃ ze, e = .ZVec ze) ⦄ := by
  obtain ⟨path, hpath, hvpath⟩ := superKey_ok pview view hps self user hlen
  obtain ⟨-, -, -, hderef, -, -, -, -, -⟩ := hps
  obtain ⟨p, hp, hvp⟩ := hderef path
  have hp_bytes : pview p = superKeyFileBytes (view self.path) user := by rw [hvp, hvpath]
  have hfile_p : file (pview p) = some (.bytes bs) := by rw [hp_bytes, hfile]
  obtain ⟨hfmt, hfrom⟩ := hmsg
  obtain ⟨a0, ha0⟩ := hfrom (toStr
    "keystore2/src/legacy_blob.rs:1316: While loading super key.")
  obtain ⟨s0, hs0⟩ := hfmt a0
  have hs1 : core.hint.must_use s0 = ok s0 := rfl
  have hread := ((hrgb p).2.2 bs hfile_p).1 hhdr _ hv
  have hc0 := hctx.1 (Or.inl rfl)
    (some { flags := bs.getD 2 0#u8, value := .PwEncrypted iv tag data salt n }) s0
  obtain ⟨a1, ha1⟩ := hfrom (toStr
    "keystore2/src/legacy_blob.rs:1324: Failed to derive key from password.")
  obtain ⟨s3, hs3⟩ := hfmt a1
  have hs4 : core.hint.must_use s3 = ok s3 := rfl
  have hc1 := hcc.1 key s3
  obtain ⟨a2, ha2⟩ := hfrom (toStr
    "keystore2/src/legacy_blob.rs:1326: while trying to decrypt legacy super key blob.")
  obtain ⟨s9, hs9⟩ := hfmt a2
  have hs10 : core.hint.must_use s9 = ok s9 := rfl
  obtain ⟨e', hc2, hroot_e'⟩ := hcc.2 e s9
  have hcond : (bs.getD 2 0#u8 &&& 1#u8 != 0#u8) = true := by
    rw [u8_and_one_ne_zero]; exact hfl
  obtain ⟨s_key, hs_key, hks_len, hks_kdf⟩ := hdl.1 pw (vecDeref salt) n key hder
  have hsk_eq : s_key = ks := by rw [hk] at hs_key; simpa using hs_key.symm
  subst s_key
  have hks_val : ks.val = kdf pwb salt.val n.val := by
    simpa [vecDeref] using hks_kdf pwb hpw
  have hiv_len : (vecDeref iv).length = 16 := by
    have h40 : 40 ≤ bs.length := hhdr.1
    have hiv_eq : iv.val = blobIv bs := hv.2.2.1
    simp only [vecDeref, alloc.vec.Vec.deref, Slice.length, Slice.from_val, hiv_eq, blobIv,
      List.length_take, List.length_drop]
    omega
  have htag_len : (vecDeref tag).length = 16 := by
    have h40 : 40 ≤ bs.length := hhdr.1
    have htag_eq : tag.val = blobTag bs := hv.2.2.2.1
    simp only [vecDeref, alloc.vec.Vec.deref, Slice.length, Slice.from_val, htag_eq, blobTag,
      List.length_take, List.length_drop]
    omega
  have hks1632 : ks.length = 16 ∨ ks.length = 32 := by
    change ks.val.length = 16 ∨ ks.val.length = 32
    rw [hks_len]
    exact hv.1.imp And.right And.right
  have hdata_len : (vecDeref data).length < 2 ^ 31 := by
    simpa [vecDeref, alloc.vec.Vec.deref, Slice.length] using hdata_lt
  have herr :=
    (hgcm (vecDeref data) (vecDeref iv) (vecDeref tag) ks (Or.inr hiv_len) htag_len hks1632).2
      e hdec hdata_len
  have herr' : (e = .DecryptionFailed ∧ gcmOpen ks.val (iv.val.take 12) data.val tag.val = none) ∨
      ∃ ze, e = .ZVec ze := by
    simpa [vecDeref] using herr
  refine Keystore2Verify.SpecStyle.spec_of_ok (v := .Err e') ?_
    ⟨e', rfl, hroot_e', hks_val, herr'⟩
  unfold load_super_key
  simp only [hpath, bind_ok, hp]
  rw [hread]; erw [Std.bind_ok]; rw [ha0]; erw [Std.bind_ok]; rw [hs0]; erw [Std.bind_ok]
  rw [hs1]; erw [Std.bind_ok]; rw [hc0]; erw [Std.bind_ok]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  rw [flags_encrypted_eq]; erw [Std.bind_ok]; simp only [lift, bind_ok, hcond, ↓reduceIte]
  rw [hder]; erw [Std.bind_ok]; rw [ha1]; erw [Std.bind_ok]; rw [hs3]; erw [Std.bind_ok]
  rw [hs4]; erw [Std.bind_ok]; rw [hc1]; erw [Std.bind_ok]
  simp only [bind_ok]
  change (do
    let s8 ← zvecSlice key
    let r4 ← keystore2_crypto.aes_gcm_decrypt (vecDeref data) (vecDeref iv) (vecDeref tag) s8
    let a2 ← core.fmt.Arguments.from_str_nonconst
      (toStr "keystore2/src/legacy_blob.rs:1326: while trying to decrypt legacy super key blob.")
    let s9 ← alloc.fmt.format a2
    let s10 ← core.hint.must_use s9
    let r5 ← core.result.Result.Insts.AnyhowContext.context
      (anyhow.context.ext.StdError.Blanket keystore2_crypto.error.Error.Insts.CoreErrorError)
      alloc.string.String.Insts.CoreFmtDisplay r4 s10
    let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
    match cf2 with
    | core.ops.control_flow.ControlFlow.Continue val2 => ok (core.result.Result.Ok (some val2))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Option keystore2_crypto.zvec.ZVec) (core.convert.FromSame anyhow.Error) residual) = _
  simp only [hk, bind_tc_ok, hdec, ha2, hs9, hs10, hc2, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from]

end Keystore2Verify.LegacyBlob
