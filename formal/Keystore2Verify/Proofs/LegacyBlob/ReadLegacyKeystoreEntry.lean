/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.LegacyBlob
import Keystore2Verify.Proofs.Lemmas.SpecStyle
import Keystore2Verify.Proofs.Lemmas.StepAdapters
import Keystore2Verify.Proofs.LegacyBlob.MakeLegacyKeystoreEntryFilename

/-!
# Spec theorems for `keystore2::legacy_blob::LegacyBlobLoader::read_legacy_keystore_entry`

`read_legacy_keystore_entry` reads an entry of the Keystore 1.0 database of an app. It returns
`None` for an entry that is absent, has a known prefix or is not of type `Generic`, and the
bytes of the entry otherwise, decrypted with the closure that the caller gives when the entry is
encrypted. The statements also cover the closure that it passes to `Option::and_then`.

Source: "keystore2/src/legacy_blob.rs"
-/

namespace keystore2.legacy_blob.LegacyBlobLoader.read_legacy_keystore_entry.closure.Insts
namespace CoreOpsFunctionFnOnceTupleBlobOptionVecU8
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.LegacyBlob

private lemma log_info_ignore_spec
    (hl : ExternalsMore.LogCallReturnsSpec (toStr "keystore2::legacy_blob") log.Level.Info) :
    (do
      let b ← core.cmp.PartialOrd.le.trait_default
        log.Level.Insts.CoreCmpPartialOrdLevelFilter log.Level.Info log.STATIC_MAX_LEVEL
      if b then
        let lf ← log.max_level
        let b1 ← core.cmp.PartialOrd.le.trait_default
          log.Level.Insts.CoreCmpPartialOrdLevelFilter log.Level.Info lf
        if b1 then
          let a ← core.fmt.Arguments.from_str
            (toStr "Unexpected legacy keystore entry blob type. Ignoring")
          let l ← log.__private_api.loc
          log.__private_api.log Tuple.Insts.Log__private_apiSealedKVs
            log.__private_api.GlobalLogger.Insts.LogLog () a log.Level.Info
            (toStr "keystore2::legacy_blob", toStr "keystore2::legacy_blob", l) ()
          ok none
        else ok none
      else ok none) ⦃ (r : Option (alloc.vec.Vec Std.U8)) => r = none ⦄ := by
  unfold Keystore2Verify.ExternalsMore.LogCallReturnsSpec
    Keystore2Verify.ExternalsMore.LogCallReturnsAssumption at hl
  rcases hl with (hl | ⟨h1, lf, h2, h3⟩) | ⟨h1, ⟨lf, h2, h3⟩, l, h4, h5⟩
  · step with Keystore2Verify.SpecStyle.of_eq_ok hl as ⟨b, hb⟩
    subst hb
    step*
  · step with Keystore2Verify.SpecStyle.of_eq_ok h1 as ⟨b, hb⟩
    subst hb
    simp only [↓reduceIte]
    step with Keystore2Verify.SpecStyle.of_eq_ok h2 as ⟨lf', hlf⟩
    subst hlf
    step with Keystore2Verify.SpecStyle.of_eq_ok h3 as ⟨b1, hb1⟩
    subst hb1
    step*
  · step with Keystore2Verify.SpecStyle.of_eq_ok h1 as ⟨b, hb⟩
    subst hb
    simp only [↓reduceIte]
    step with Keystore2Verify.SpecStyle.of_eq_ok h2 as ⟨lf', hlf⟩
    subst hlf
    step with Keystore2Verify.SpecStyle.of_eq_ok h3 as ⟨b1, hb1⟩
    subst hb1
    simp only [↓reduceIte]
    step
    step with Keystore2Verify.SpecStyle.of_eq_ok h4 as ⟨l', hl'⟩
    subst l'
    have hlog_eq : log.__private_api.log Tuple.Insts.Log__private_apiSealedKVs
        log.__private_api.GlobalLogger.Insts.LogLog () a log.Level.Info
        (toStr "keystore2::legacy_blob", toStr "keystore2::legacy_blob", l) () = ok () :=
      h5 () a
    step with Keystore2Verify.SpecStyle.of_eq_ok hlog_eq

/-- **Spec theorem for
`keystore2::legacy_blob::{keystore2::legacy_blob::LegacyBlobLoader}::
read_legacy_keystore_entry::{impl
core::ops::function::FnOnce<(keystore2::legacy_blob::Blob,),
core::option::Option<alloc::vec::Vec<u8>>> for
keystore2::legacy_blob::{keystore2::legacy_blob::LegacyBlobLoader}::
read_legacy_keystore_entry::{closure}<F>}::call_once`**

exact: the closure that `read_legacy_keystore_entry` passes to `Option::and_then` returns the
bytes of a blob whose value is `Generic`.
conditional: it returns `None` for a blob whose value is not `Generic` (it logs a message).
Hypothesis: the returning-log assumption `ExternalsMore.LogCallReturnsSpec` at the `info!` of
legacy_blob.rs:826 (target `keystore2::legacy_blob`, level `Info`): logging at `Info` is disabled,
or `loc` and `log` return for that record; taken only for a value that is not `Generic`, because
only that path logs.
dropped effect: dropping a consumed `Decrypted` payload whose `ZVec` is nonempty runs
`ZVec::drop`, which wipes its bytes and attempts to unlock them (`munlock`), and logs with `error!`
when `munlock` fails (crypto/zvec.rs:74-89, BD-110); an enabled logger that panics could unwind
there, so the closure would not return `None`. Idealisation I1 erases `Drop::drop`, which excludes
that run; S1 had no premise about `ZVec::drop`, and none is added here, so that the S1 statements
follow from this one.
Intent: the code legacy_blob.rs:823-824 (`BlobValue::Generic(blob) => Some(blob)`) and the caller
legacykeystore/lib.rs:528-530, which stores these bytes.
Intent: the code legacy_blob.rs:825-828 ("Unexpected legacy keystore entry blob type.
Ignoring"). -/
@[step]
theorem call_once_spec {F : Type} (inst : DecryptFn F)
    (c : read_legacy_keystore_entry.closure F) (blob : legacy_blob.Blob)
    (hlog : (∀ d, blob.value ≠ .Generic d) →
      ExternalsMore.LogCallReturnsSpec (toStr "keystore2::legacy_blob") log.Level.Info) :
    call_once inst c blob ⦃ (result : Option (alloc.vec.Vec Std.U8)) =>
      (∀ d, blob.value = .Generic d → result = some d) ∧
      ((∀ d, blob.value ≠ .Generic d) → result = none) ⦄ := by
  unfold call_once
  cases hv : blob.value with
  | Generic d =>
    step*
    exact ⟨fun _ hd => by cases hd; rfl, fun h => False.elim (h d rfl)⟩
  | Characteristics _ | EncryptedCharacteristics _ _ _ | CharacteristicsCache _
  | PwEncrypted _ _ _ _ _ | Encrypted _ _ _ | EncryptedGeneric _ _ _ | Decrypted _ =>
    have hng : ∀ d, blob.value ≠ .Generic d := fun d h => by rw [hv] at h; cases h
    refine WP.spec_mono (log_info_ignore_spec (hlog hng)) fun _ hr => ?_
    subst hr
    exact ⟨fun _ h => (by cases h), fun _ => rfl⟩

end CoreOpsFunctionFnOnceTupleBlobOptionVecU8
end keystore2.legacy_blob.LegacyBlobLoader.read_legacy_keystore_entry.closure.Insts

namespace keystore2.legacy_blob.LegacyBlobLoader
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.LegacyBlob
open read_legacy_keystore_entry.closure.Insts renaming
  CoreOpsFunctionFnOnceTupleBlobOptionVecU8 → entryClosureInst

private lemma any_ctx_ok_spec {walks : anyhow.Error → Prop} {root : anyhow.Error → ErrRoot}
    {α : Type} (hctx : ExternalsMore.AnyWalkedCtxSpec walks root α) (v : α) (s : String) :
    core.result.Result.Insts.AnyhowContext.context
      anyhow.Error.Insts.AnyhowContextExtStdError
      alloc.string.String.Insts.CoreFmtDisplay (.Ok v) s
      ⦃ (r : core.result.Result α anyhow.Error) => r = .Ok v ⦄ :=
  Keystore2Verify.SpecStyle.of_eq_ok (hctx.1 (Or.inl rfl) v s)

private lemma any_ctx_err_spec {walks : anyhow.Error → Prop} {root : anyhow.Error → ErrRoot}
    {α : Type} (hctx : ExternalsMore.AnyWalkedCtxSpec walks root α) (e : anyhow.Error)
    (s : String) (hw : walks e) :
    core.result.Result.Insts.AnyhowContext.context
      anyhow.Error.Insts.AnyhowContextExtStdError
      alloc.string.String.Insts.CoreFmtDisplay (.Err e) s
      ⦃ (r : core.result.Result α anyhow.Error) =>
        ∃ e', r = .Err e' ∧ root e' = root e ⦄ := by
  obtain ⟨e', he', hroot⟩ := hctx.2 e s hw
  exact Keystore2Verify.SpecStyle.spec_of_ok he' ⟨e', rfl, hroot⟩

private lemma any_ctx_err_detail_spec {walks : anyhow.Error → Prop}
    {root : anyhow.Error → ErrRoot} {detail : anyhow.Error → ExternalsMore.ErrDetail} {α : Type}
    (hctx : ExternalsMore.AnyWalkedCtxSpec walks root α) (hdctx : AnyDetailCtxSpec walks detail α)
    (e : anyhow.Error) (s : String) (hw : walks e) :
    core.result.Result.Insts.AnyhowContext.context
      anyhow.Error.Insts.AnyhowContextExtStdError
      alloc.string.String.Insts.CoreFmtDisplay (.Err e) s
      ⦃ (r : core.result.Result α anyhow.Error) =>
        ∃ e', r = .Err e' ∧ root e' = root e ∧ detail e' = detail e ⦄ := by
  obtain ⟨e', he', hroot⟩ := hctx.2 e s hw
  obtain ⟨e'', he'', hdet⟩ := hdctx.2 e s hw
  have heq : core.result.Result.Err e' = core.result.Result.Err e'' :=
    Result.ok_injective (he'.symm.trans he'')
  injection heq with heq
  subst heq
  exact Keystore2Verify.SpecStyle.spec_of_ok he' ⟨e', rfl, hroot, hdet⟩

private lemma from_residual_err_spec {T E : Type} (e : E) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      T (core.convert.FromSame E) (.Err e)
      ⦃ (r : core.result.Result T E) => r = .Err e ⦄ := by
  simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from, bind_tc_ok, WP.spec_ok]

private lemma entryFalse_ok (hik : IsKeystoreAliasContract)
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (self : legacy_blob.LegacyBlobLoader) (uid : utils.AppUid) (al : Str)
    (user : utils.AndroidUserId) (hk : hasKnownPrefix al.val = false)
    (hps' : PathSpecs pview view) (henc' : EncodeAliasContract)
    (hu' : utils.AppUid.owning_user uid = ok user)
    (hlen' : 2 * (entryFileBytes (view self.path) user uid al.val).length ≤ Std.Isize.max) :
    ∃ p, make_legacy_keystore_entry_filename self uid al = ok (some p) ∧
      view p = entryFileBytes (view self.path) user uid al.val := by
  obtain ⟨res, hres, _, hfalse⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp
    (make_legacy_keystore_entry_filename_spec pview view hik self uid al user
      (fun h => by rw [hk] at h; cases h) (fun _ => hps') (fun _ => henc')
      (fun _ => hu') (fun _ => hlen'))
  obtain ⟨p, hp, hvp⟩ := hfalse hk
  subst hp
  exact ⟨p, hres, hvp⟩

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
          have : ((bs.drop 40).take (blobLength bs)).length ≤ blobLength bs :=
            List.length_take_le _ _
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
          · exact Or.inr (Or.inr (Or.inr
              ⟨hhdr, .EncryptedGeneric iv tag d, ht1, henc, hiv, htag, hd⟩))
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
                · exact Or.inr (Or.inr (Or.inr
                    ⟨hhdr, .EncryptedCharacteristics iv tag d, ht5, henc, hiv, htag, hd⟩))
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
                  · exact Or.inr (Or.inl (Or.inr
                      ⟨hhdr, Or.inr (by simp [ht1, ht2, ht4, ht5, ht6, ht7])⟩))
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

private lemma entry_read_err {F : Type} (inst : DecryptFn F)
    (self : legacy_blob.LegacyBlobLoader) (uid : utils.AppUid) (al : Str) (decrypt : F)
    (p : std.path.PathBuf) (pp : std.path.Path)
    (hp : make_legacy_keystore_entry_filename self uid al = ok (some p))
    (hpp : std.path.PathBuf.Insts.CoreOpsDerefDerefPath.deref p = ok pp)
    (hmsg : MessageSpecs) (root : anyhow.Error → ErrRoot) (walks : anyhow.Error → Prop)
    (hctx : ExternalsMore.AnyWalkedCtxSpec walks root (Option legacy_blob.Blob))
    (e : anyhow.Error) (hr : read_generic_blob_decrypt_with inst pp decrypt = ok (.Err e))
    (hw : walks e) :
    read_legacy_keystore_entry inst self uid al decrypt
      ⦃ (result : core.result.Result (Option (alloc.vec.Vec Std.U8)) anyhow.Error) =>
        ∃ e', result = .Err e' ∧ root e' = root e ⦄ := by
  obtain ⟨hfmt, hfrom⟩ := hmsg
  unfold read_legacy_keystore_entry
  step with Keystore2Verify.SpecStyle.of_eq_ok hp as ⟨o, ho⟩
  subst ho
  dsimp only
  step with Keystore2Verify.SpecStyle.of_eq_ok hpp as ⟨pp', hpp'⟩
  subst hpp'
  step with Keystore2Verify.SpecStyle.of_eq_ok hr as ⟨r, hr'⟩
  subst hr'
  step*
  step with any_ctx_err_spec hctx e s1 hw as ⟨r1, e', hr1, hroot⟩
  subst hr1
  step as ⟨cf, hcf⟩
  subst hcf
  step with from_residual_err_spec e' as ⟨res, hres⟩
  subst hres
  exact ⟨e', rfl, hroot⟩

private lemma entry_read_err_detail {F : Type} (inst : DecryptFn F)
    (self : legacy_blob.LegacyBlobLoader) (uid : utils.AppUid) (al : Str) (decrypt : F)
    (p : std.path.PathBuf) (pp : std.path.Path)
    (hp : make_legacy_keystore_entry_filename self uid al = ok (some p))
    (hpp : std.path.PathBuf.Insts.CoreOpsDerefDerefPath.deref p = ok pp)
    (hmsg : MessageSpecs) (root : anyhow.Error → ErrRoot)
    (detail : anyhow.Error → ExternalsMore.ErrDetail) (walks : anyhow.Error → Prop)
    (hctx : ExternalsMore.AnyWalkedCtxSpec walks root (Option legacy_blob.Blob))
    (hdctx : AnyDetailCtxSpec walks detail (Option legacy_blob.Blob))
    (e : anyhow.Error) (hr : read_generic_blob_decrypt_with inst pp decrypt = ok (.Err e))
    (hw : walks e) :
    read_legacy_keystore_entry inst self uid al decrypt
      ⦃ (result : core.result.Result (Option (alloc.vec.Vec Std.U8)) anyhow.Error) =>
        ∃ e', result = .Err e' ∧ root e' = root e ∧ detail e' = detail e ⦄ := by
  obtain ⟨hfmt, hfrom⟩ := hmsg
  unfold read_legacy_keystore_entry
  step with Keystore2Verify.SpecStyle.of_eq_ok hp as ⟨o, ho⟩
  subst ho
  dsimp only
  step with Keystore2Verify.SpecStyle.of_eq_ok hpp as ⟨pp', hpp'⟩
  subst hpp'
  step with Keystore2Verify.SpecStyle.of_eq_ok hr as ⟨r, hr'⟩
  subst hr'
  step*
  step with any_ctx_err_detail_spec hctx hdctx e s1 hw as ⟨r1, e', hr1, hroot, hdet⟩
  subst hr1
  step as ⟨cf, hcf⟩
  subst hcf
  step with from_residual_err_spec e' as ⟨res, hres⟩
  subst hres
  exact ⟨e', rfl, hroot, hdet⟩

private lemma entry_read_ok_none {F : Type} (inst : DecryptFn F)
    (self : legacy_blob.LegacyBlobLoader) (uid : utils.AppUid) (al : Str) (decrypt : F)
    (p : std.path.PathBuf) (pp : std.path.Path)
    (hp : make_legacy_keystore_entry_filename self uid al = ok (some p))
    (hpp : std.path.PathBuf.Insts.CoreOpsDerefDerefPath.deref p = ok pp)
    (hmsg : MessageSpecs) (root : anyhow.Error → ErrRoot) (walks : anyhow.Error → Prop)
    (hctx : ExternalsMore.AnyWalkedCtxSpec walks root (Option legacy_blob.Blob))
    (hand : OptionAndThenSpec (entryClosureInst inst))
    (hr : read_generic_blob_decrypt_with inst pp decrypt = ok (.Ok none)) :
    read_legacy_keystore_entry inst self uid al decrypt
      ⦃ (result : core.result.Result (Option (alloc.vec.Vec Std.U8)) anyhow.Error) =>
        result = .Ok none ⦄ := by
  obtain ⟨hfmt, hfrom⟩ := hmsg
  have ha := hand.1 ExternalsMore.DropSafe.captureless ()
  unfold read_legacy_keystore_entry
  step with Keystore2Verify.SpecStyle.of_eq_ok hp as ⟨o, ho⟩
  subst ho
  dsimp only
  step with Keystore2Verify.SpecStyle.of_eq_ok hpp as ⟨pp', hpp'⟩
  subst hpp'
  step with Keystore2Verify.SpecStyle.of_eq_ok hr as ⟨r, hr'⟩
  subst hr'
  step*
  step with any_ctx_ok_spec hctx none s1 as ⟨r1, hr1⟩
  subst hr1
  step as ⟨cf, hcf⟩
  subst hcf
  dsimp only
  step with Keystore2Verify.SpecStyle.of_eq_ok ha as ⟨o1, ho1⟩
  subst ho1
  step*

private lemma entry_read_ok_some {F : Type} (inst : DecryptFn F)
    (self : legacy_blob.LegacyBlobLoader) (uid : utils.AppUid) (al : Str) (decrypt : F)
    (p : std.path.PathBuf) (pp : std.path.Path)
    (hp : make_legacy_keystore_entry_filename self uid al = ok (some p))
    (hpp : std.path.PathBuf.Insts.CoreOpsDerefDerefPath.deref p = ok pp)
    (hmsg : MessageSpecs) (root : anyhow.Error → ErrRoot) (walks : anyhow.Error → Prop)
    (hctx : ExternalsMore.AnyWalkedCtxSpec walks root (Option legacy_blob.Blob))
    (hand : OptionAndThenSpec (entryClosureInst inst))
    (blob : legacy_blob.Blob)
    (hr : read_generic_blob_decrypt_with inst pp decrypt = ok (.Ok (some blob)))
    (hlog : (∀ d, blob.value ≠ .Generic d) →
      ExternalsMore.LogCallReturnsSpec (toStr "keystore2::legacy_blob") log.Level.Info) :
    read_legacy_keystore_entry inst self uid al decrypt
      ⦃ (result : core.result.Result (Option (alloc.vec.Vec Std.U8)) anyhow.Error) =>
        ∃ o1, result = .Ok o1 ∧
          (∀ d, blob.value = .Generic d → o1 = some d) ∧
          ((∀ d, blob.value ≠ .Generic d) → o1 = none) ⦄ := by
  obtain ⟨hfmt, hfrom⟩ := hmsg
  have ha := hand.2 blob ()
  unfold read_legacy_keystore_entry
  step with Keystore2Verify.SpecStyle.of_eq_ok hp as ⟨o, ho⟩
  subst ho
  dsimp only
  step with Keystore2Verify.SpecStyle.of_eq_ok hpp as ⟨pp', hpp'⟩
  subst hpp'
  step with Keystore2Verify.SpecStyle.of_eq_ok hr as ⟨r, hr'⟩
  subst hr'
  step*
  step with any_ctx_ok_spec hctx (some blob) s1 as ⟨r1, hr1⟩
  subst hr1
  step as ⟨cf, hcf⟩
  subst hcf
  dsimp only
  rw [ha]
  step with entryClosureInst.call_once_spec inst () blob hlog as ⟨o1, hgen, hng⟩
  exact ⟨o1, rfl, hgen, hng⟩

/-- **Spec theorem for
`keystore2::legacy_blob::{keystore2::legacy_blob::LegacyBlobLoader}::read_legacy_keystore_entry`**

boundary(read_generic_blob_decrypt_with, decryption callback): `read_generic_blob_decrypt_with` is
left opaque by extraction, so the file-read, blob-header/type decoding, and decryption-callback
dispatch outcomes come from its contract (`LegacyEntryReadContract`, wrapping
`ReadGenericBlobDecryptWithAssumption` at the closure instance `inst` on the 64-bit AArch64
extraction target, EXTRACTION.md:49-52, together with `LegacyEntryDecryptContract` for encrypted
blobs), while the extracted `read_legacy_keystore_entry` proves the known-prefix check, filename
construction, context wrapping, and `Option::and_then` filtering of `Generic` vs. non-`Generic`
blobs. When the alias does not start with one of the four prefixes of
Keystore 1.0, `owning_user` returns `user` for `uid`, and `read_legacy_keystore_entry` reads the
file `<root>/user_<user>/<uid>_<encoded alias>` (`entryFileBytes`) with
`read_generic_blob_decrypt_with`, whose contract relates its
outcome to the partial observation `file` of those bytes: the statement pins the exact outcome
`fr` at that path, the value `v` of the file when it has one, the arguments `a` of the decryption
callback when it is called, and the outcome of that one call (its read of the global super key and
`SuperKey::decrypt` are not modelled, ledger row BD-111). For keystore2's closure of
`import_one_legacy_entry` (legacykeystore/lib.rs:516-525, `EntryDecryptClosure`, of the type
`AppUid` of its capture), `ReadGenericBlobDecryptWithContract` gives that contract. `drops`
observes whether dropping a closure value returns (keystore2's closure captures `&uid`, and its
drop does nothing). Under idealisation I1 the translation erases `Drop::drop`, so no extracted
call stands for the drop of the closure: `drops` is a drop-normality assumption that the caller
supplies at the Rust boundary, and `hdrop` takes it where the closure is dropped unused (on the
path of a known prefix, and where the reader does not call it). It is kept as in S1, so that the
S1 statements follow from this one.
dropped effect: the plaintext `ZVec` `z` of an `EncryptedGeneric` file is dropped after its bytes
are copied into a `Vec` (legacy_blob.rs:502-506); the `ZVec` `z` of a value `Decrypted z` is
dropped by the closure of `and_then` (legacy_blob.rs:823-829); dropping the ignored Keymaster
`ZVec` likewise. Dropping a nonempty `ZVec` runs `ZVec::drop`, which wipes its bytes and attempts
to unlock them (`munlock`), and logs with `error!` when `munlock` fails (crypto/zvec.rs:74-89); an
enabled logger that panics could unwind there, so the stated result (such as `Ok None`) would not
be returned. Idealisation I1 erases `Drop::drop`, which excludes that run; S1 had no premise about
`ZVec::drop`, and none is added here, so that the S1 statements follow from this one.
conditional: if the alias starts with one of the four prefixes (`hasKnownPrefix`),
`read_legacy_keystore_entry` returns `Ok None`; in the Rust source this path logs a warning and
returns before any file is read; the closure is dropped unused. Otherwise:
if the file of the entry is absent, it returns `Ok None`;
if it cannot be opened or read, or is shorter than its header or its value, or converting its
plaintext Keymaster payload fails (legacy_blob.rs:457-460), it returns an error of class `other`;
if it has another version than 3, or is a super key without a salt, or has an unknown type, it
returns an error whose root cause is `Rc VALUE_CORRUPTED`, the number 8 (class `ks`);
in these three cases the closure is dropped unused;
if it is a blob of type `Generic` (not encrypted) with the value `d`, it returns `Ok (Some d)`, the
bytes of the file; the closure is not called and is dropped;
a file holding key characteristics (`Characteristics`, `EncryptedCharacteristics` or
`CharacteristicsCache`) or a successfully converted plaintext Keymaster payload gives `Ok None`:
the reader drops the unused callback and logs that it ignored the blob type;
if it is an encrypted blob (`EncryptedGeneric`, `Encrypted` or `PwEncrypted`), the closure is
called once with the arguments of `CallbackArgs` (no salt and no key size, or for `PwEncrypted`
the salt and the key size of the file): when it returns the plaintext `z` whose slice view is
`s`, an `EncryptedGeneric` file gives `Ok (Some w)` with the bytes of `s`, and an `Encrypted` or
`PwEncrypted` file (a super key file) gives `Ok None`: the reader gives `Decrypted z` without
reading the bytes of `z`, which is not a legacy keystore entry, and the Rust source logs a message;
when it returns an error `x` whose
cause chain can be walked, `read_legacy_keystore_entry` returns an error with the root cause of
`x`, seen through `root` and through `detail`: no bytes are returned. For the closure of a user
without a super key (`NoSuperKeyError`: `legacykeystore::Error::Error(4)`, `ERROR_SYSTEM_ERROR`,
with a context) that root cause is of class `other` and `legacyKeystore (some 4)` through
`detail`; it is not keystore2's `Error::sys()` (the class `ks (Rc SYSTEM_ERROR)`), although the
legacy keystore service reports both as a system error. A panic of the closure is the separate
statement `read_legacy_keystore_entry_decrypt_fails`; here the call returns.
Hypotheses: the contract for `is_keystore_alias`. On the path of a known prefix: the returning-log
assumption `ExternalsMore.LogCallReturnsSpec` at the `warn!` of
`make_legacy_keystore_entry_filename` (legacy_blob.rs:924, target `keystore2::legacy_blob`, level
`Warn`, `hwarn`) and the drop of the closure. On the other path: the path is built by the
external functions of `PathSpecs` with the contract for `encode_alias`, and twice its bytes are at
most `isize::MAX` bytes (idealisation I5); the outcome of `owning_user`; the message assumptions;
the `context` assumption for an `anyhow::Error` (`AnyWalkedCtxSpec`), which keeps the root cause
of an error whose cause chain can be walked (`walks`; the contract gives `walks` for the errors it
returns); the contract of opaque `read_generic_blob_decrypt_with` (`LegacyEntryReadContract`) and
the outcome `fr` of `file` (`file` is a partial
observation: nothing is said about other paths); the drop of the closure where it is dropped
unused; the assumption about `and_then` where the reader returns `Ok`; where the closure of
`and_then` logs, the returning-log assumption `ExternalsMore.LogCallReturnsSpec` at its `info!`
(legacy_blob.rs:826, target `keystore2::legacy_blob`, level `Info`, `hinfo`); the value 8 of
`VALUE_CORRUPTED` (`ValueCorruptedSpec`) for a corrupted file; and, for an encrypted blob, the
arguments `a` and `LegacyEntryDecryptContract` (`hdec`), stating that the call of the closure
returns, and, when it returns the plaintext `z`: for
`EncryptedGeneric`, whose bytes the reader copies (legacy_blob.rs:502-506), that the slice view of
`z` returns; for `Encrypted` or `PwEncrypted`, whose plaintext the reader keeps as `Decrypted z`
without taking its slice view (legacy_blob.rs:491-501), the observed outcome
`Ok (Some (Blob flags (Decrypted z)))` of opaque `read_generic_blob_decrypt_with` at the path of
the entry (`ReadGenericBlobDecryptWithAssumption` states that outcome only together with the slice
view); and, for an error `x` of the
closure, `walks x` and the `context` assumption for an `anyhow::Error` seen through `detail`
(`AnyDetailCtxSpec`).
Intent: the doc comment of `make_legacy_keystore_entry_filename` (legacy_blob.rs:918-920: "Legacy
blob file names must not use known keystore prefixes").
Intent: the doc comment legacy_blob.rs:805 ("Read a legacy keystore entry blob") and the caller
legacykeystore/lib.rs:526-536 (`None` means that there is no legacy entry to import).
Intent: the doc comment legacy_blob.rs:805 and the caller legacykeystore/lib.rs:528-530, which
stores the returned bytes as the entry; the doc comment of `new_from_stream_decrypt_with`
(legacy_blob.rs:483-484: "The callback is only called if the to-be-read blob is encrypted").
Intent: the doc comment of `new_from_stream_decrypt_with` (legacy_blob.rs:473-484: the callback
deciphers the message with the IV and the AEAD tag) and the caller legacykeystore/lib.rs:516-531,
whose closure decrypts with the super key of the user and stores the plaintext.
Intent: the code legacy_blob.rs:491-501 (the callback is called for `Encrypted` and `PwEncrypted`,
and its result is kept as `Decrypted`) and 823-829 ("Unexpected legacy keystore entry blob type.
Ignoring"); the test `read_aes_gcm_encrypted_key_blob_test` (legacy_blob/tests.rs:105-135: an
`Encrypted` blob calls the callback without salt and key size and gives `Decrypted`).
Intent: the code legacy_blob.rs:491-506 (the error of the callback is returned with a context),
803 and 820-821, and the caller legacykeystore/lib.rs:516-527, whose closure returns an error when
the device is locked ("No key found for user. Device may be locked."), which the caller passes
on.
Intent: the closure legacykeystore/lib.rs:516-525 ("No key found for user. Device may be locked."),
whose `Error` is the error type of its crate (legacykeystore/lib.rs:182-198), the code
legacy_blob.rs:491-506, 803, 820-821 (the error is returned with contexts), and the caller
legacykeystore/lib.rs:526-527, 220-227 (`into_logged_binder` downcasts the root cause to that
type).
Intent: the code legacy_blob.rs:823-829 ("Unexpected legacy keystore entry blob type. Ignoring").
Intent: the code legacy_blob.rs:820-821 (the error of the read is returned with the context
"Failed to read blob.") and the Binder conversion at error.rs:277-288: such an error reaches the
caller as `SYSTEM_ERROR`.
Intent: the code of `new_from_stream` (legacy_blob.rs:384-387, 462-470: a blob of an unknown
version or type is `VALUE_CORRUPTED`) and legacy_blob.rs:820-821 (the error of the read is returned
with a context). -/
@[step]
theorem read_legacy_keystore_entry_spec {F : Type} (inst : DecryptFn F)
    (self : legacy_blob.LegacyBlobLoader) (uid : utils.AppUid) (al : Str) (decrypt : F)
    (hik : IsKeystoreAliasContract) (root : anyhow.Error → ErrRoot)
    (detail : anyhow.Error → ExternalsMore.ErrDetail) (walks : anyhow.Error → Prop)
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (file : List Std.U8 → Option FileRead) (drops : F → Prop) (zconv : ZVecConv)
    (called : std.path.Path → F → Bool) (user : utils.AndroidUserId) (fr : FileRead)
    (v : legacy_blob.BlobValue) (a : DecryptArgs)
    (hwarn : hasKnownPrefix al.val = true →
      ExternalsMore.LogCallReturnsSpec (toStr "keystore2::legacy_blob") log.Level.Warn)
    (hinfo : hasKnownPrefix al.val = false → LegacyEntryIgnored inst decrypt zconv fr v a →
      ExternalsMore.LogCallReturnsSpec (toStr "keystore2::legacy_blob") log.Level.Info)
    (hdrop : hasKnownPrefix al.val = true ∨
      ¬ (∃ bs, fr = .bytes bs ∧ BlobHeaderOk bs ∧ BlobValueOf bs v ∧ CallbackArgs v a) →
      drops decrypt)
    (hpath : hasKnownPrefix al.val = false → LegacyEntryPathContract pview view self uid al user)
    (hread : hasKnownPrefix al.val = false →
      LegacyEntryReadContract inst pview file root detail walks drops zconv called fr)
    (hfile : hasKnownPrefix al.val = false →
      file (entryFileBytes (view self.path) user uid al.val) = some fr)
    (hand : hasKnownPrefix al.val = false → LegacyEntryReadOk inst decrypt zconv fr v a →
      OptionAndThenSpec (entryClosureInst inst))
    (hv : hasKnownPrefix al.val = false → ∀ bs, fr = .bytes bs → BlobHeaderOk bs →
      (∃ v', BlobValueOf bs v') → BlobValueOf bs v)
    (ha : hasKnownPrefix al.val = false → ∀ bs, fr = .bytes bs → BlobHeaderOk bs →
      BlobValueOf bs v → (∃ a', CallbackArgs v a') → CallbackArgs v a)
    (hdec : hasKnownPrefix al.val = false → ∀ bs, fr = .bytes bs → BlobHeaderOk bs →
      BlobValueOf bs v → CallbackArgs v a →
      LegacyEntryDecryptContract inst decrypt pview
        (entryFileBytes (view self.path) user uid al.val) walks detail v a bs) :
    read_legacy_keystore_entry inst self uid al decrypt
      ⦃ (result : core.result.Result (Option (alloc.vec.Vec Std.U8)) anyhow.Error) =>
      (hasKnownPrefix al.val = true → result = .Ok none) ∧
      (hasKnownPrefix al.val = false →
        (fr = .absent → result = .Ok none) ∧
        (LegacyBlobReadFailed zconv fr → ErrWithRoot root result ErrRoot.other) ∧
        (∀ bs, fr = .bytes bs → BlobCorrupted bs →
          ErrWithRoot root result (ErrRoot.ks (error.Error.Rc 8#i32))) ∧
        (∀ bs, fr = .bytes bs → BlobKmPlain bs → (∃ z, zconv (blobPayload bs) = .Ok z) →
          result = .Ok none) ∧
        (∀ bs, fr = .bytes bs → BlobHeaderOk bs → BlobValueOf bs v →
          LegacyEntryBlobOutcome inst decrypt root detail v a result)) ⦄ := by
  cases hk : hasKnownPrefix al.val with
  | true =>
    unfold read_legacy_keystore_entry
    step with make_legacy_keystore_entry_filename_spec (fun _ => []) (fun _ => [])
      hik self uid al user (fun _ => hwarn hk) (fun h => by rw [hk] at h; cases h)
      (fun h => by rw [hk] at h; cases h) (fun h => by rw [hk] at h; cases h)
      (fun h => by rw [hk] at h; cases h) as ⟨o, ho_t, _⟩
    rw [ho_t hk]
    step*
  | false =>
    obtain ⟨hps, henc, hu, hlen⟩ := hpath hk
    obtain ⟨hmsg, hctx, ⟨h64, hrgbd⟩, hvc⟩ := hread hk
    obtain ⟨p, hp, hvp⟩ := entryFalse_ok hik pview view self uid al user hk hps henc hu hlen
    obtain ⟨pp, hpp, hvpp⟩ := hps.2.2.2.1 p
    have hfile_pp : file (pview pp) = some fr := by rw [hvpp, hvp]; exact hfile hk
    have ⟨_, hrgbd_drop, hrgbd_eg, hrgbd_e, hrgbd_pw⟩ := hrgbd pp decrypt
    cases hfr : fr with
    | absent =>
      subst hfr
      have hd : drops decrypt := hdrop (Or.inr (by intro ⟨_, h, _⟩; cases h))
      have hr := (hrgbd_drop hd).1 hfile_pp
      refine WP.spec_mono (entry_read_ok_none inst self uid al decrypt p pp hp hpp hmsg root
        walks hctx (hand hk (Or.inl rfl)) hr) fun _ hres => ?_
      subst hres
      simp [LegacyBlobReadFailed]
    | failed =>
      subst hfr
      have hd : drops decrypt := hdrop (Or.inr (by intro ⟨_, h, _⟩; cases h))
      obtain ⟨e, hr, hroot, hwalk⟩ := (hrgbd_drop hd).2.1 hfile_pp
      refine WP.spec_mono (entry_read_err inst self uid al decrypt p pp hp hpp hmsg root
        walks hctx e hr hwalk) fun _ ⟨e', he', hroot'⟩ => ?_
      subst he'
      simp [ErrWithRoot, hroot', hroot]
    | bytes bs =>
      subst hfr
      rcases classify_bytes h64 bs with hbad | hcor | hkm | ⟨hhdr, v', hv'⟩
      · have hnot_hdr : ¬ BlobHeaderOk bs := by
          intro ⟨h1, h2, h3⟩
          rcases hbad with hlt | ⟨_, _, hlt⟩ <;> omega
        have hd : drops decrypt :=
          hdrop (Or.inr (by intro ⟨bs', h, hhdr', _⟩; cases h; exact hnot_hdr hhdr'))
        obtain ⟨e, hr, hroot, hwalk⟩ := ((hrgbd_drop hd).2.2 bs hfile_pp).1 hbad
        refine WP.spec_mono (entry_read_err inst self uid al decrypt p pp hp hpp hmsg root
          walks hctx e hr hwalk) fun _ ⟨e', he', hroot'⟩ => ?_
        subst he'
        refine ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨e', rfl, hroot'.trans hroot⟩,
          fun bs' hbs' hcor' => ?_, fun bs' hbs' hkm' _ => ?_, fun bs' hbs' hhdr' _ => ?_⟩⟩
        · cases hbs'
          rcases hcor' with ⟨hge, hne⟩ | ⟨hhdr', _⟩
          · rcases hbad with hlt | ⟨heq, _, _⟩
            · omega
            · exact False.elim (hne heq)
          · exact False.elim (hnot_hdr hhdr')
        · cases hbs'; exact False.elim (hnot_hdr hkm'.1)
        · cases hbs'; exact False.elim (hnot_hdr hhdr')
      · have hnot_bad : ¬ BlobBadLen bs := by
          intro hbad
          rcases hcor with ⟨hge, hne⟩ | ⟨⟨h1, h2, h3⟩, _⟩
          · rcases hbad with hlt | ⟨heq, _, _⟩ <;> [omega; exact hne heq]
          · rcases hbad with hlt | ⟨_, _, hlt⟩ <;> omega
        have hnot_km : ¬ BlobKmPlain bs := by
          intro ⟨⟨h1, h2, h3⟩, h4, _⟩
          rcases hcor with ⟨_, hne⟩ | ⟨_, (⟨h27, _⟩ | hnotin)⟩
          · exact hne h2
          · rcases h27 with h2' | h7' <;> omega
          · exact hnotin (by simp [h4])
        have hd : drops decrypt := hdrop (Or.inr (by
          intro ⟨bs', h, hhdr', hv', _⟩; cases h; exact blob_value_not_corrupted hv' hcor hhdr'))
        open android_system_keystore2.aidl.android.system.keystore2.ResponseCode.ResponseCode in
        have hvc' : VALUE_CORRUPTED = ok 8#i32 := hvc bs rfl hcor
        obtain ⟨e, hr, hroot, hwalk⟩ := ((hrgbd_drop hd).2.2 bs hfile_pp).2.1 hcor 8#i32 hvc'
        refine WP.spec_mono (entry_read_err inst self uid al decrypt p pp hp hpp hmsg root
          walks hctx e hr hwalk) fun _ ⟨e', he', hroot'⟩ => ?_
        subst he'
        refine ⟨by simp, fun _ => ⟨by simp, fun hf => ?_,
          fun _ _ _ => ⟨e', rfl, hroot'.trans hroot⟩,
          fun bs' hbs' hkm' _ => (by cases hbs'; exact False.elim (hnot_km hkm')),
          fun bs' hbs' hhdr' hv' =>
            (by cases hbs'; exact False.elim (blob_value_not_corrupted hv' hcor hhdr'))⟩⟩
        rcases hf with h | ⟨bs', hbs', h1 | ⟨h2, _⟩⟩
        · cases h
        · cases hbs'; exact False.elim (hnot_bad h1)
        · cases hbs'; exact False.elim (hnot_km h2)
      · have hnot_bad : ¬ BlobBadLen bs := by
          intro hbad
          rcases hkm with ⟨⟨h1, h2, h3⟩, _, _⟩
          rcases hbad with hlt | ⟨_, _, hlt⟩ <;> omega
        have hnot_cor : ¬ BlobCorrupted bs := by
          intro hcor
          rcases hkm with ⟨⟨_, h2, _⟩, h4, _⟩
          rcases hcor with ⟨_, hne⟩ | ⟨_, (⟨h27, _⟩ | hnotin)⟩
          · exact hne h2
          · rcases h27 with h2' | h7' <;> omega
          · exact hnotin (by simp [h4])
        have hd : drops decrypt := hdrop (Or.inr (by
          intro ⟨bs', h, _, hv', _⟩; cases h; exact blob_value_not_kmplain hv' hkm))
        cases hz : zconv (blobPayload bs) with
        | Ok z =>
          have hr := ((hrgbd_drop hd).2.2 bs hfile_pp).2.2.2 hkm |>.2.1 z hz
          have hok : LegacyEntryReadOk inst decrypt zconv (.bytes bs) v a :=
            Or.inr ⟨bs, rfl, Or.inr ⟨hkm, z, hz⟩⟩
          have hign : LegacyEntryIgnored inst decrypt zconv (.bytes bs) v a :=
            ⟨bs, rfl, Or.inr ⟨hkm, z, hz⟩⟩
          refine WP.spec_mono (entry_read_ok_some inst self uid al decrypt p pp hp hpp hmsg
            root walks hctx (hand hk hok) { flags := bs.getD 2 0#u8, value := .Decrypted z } hr
            (fun _ => hinfo hk hign)) fun _ ⟨o1, ho1_res, _, hng⟩ => ?_
          have ho1 : o1 = none := hng (fun d h => by cases h)
          subst ho1; subst ho1_res
          refine ⟨by simp, fun _ => ⟨by simp, fun hf => ?_,
            fun bs' hbs' hcor' => (by cases hbs'; exact False.elim (hnot_cor hcor')),
            fun _ _ _ _ => rfl,
            fun bs' hbs' _ hv' =>
              (by cases hbs'; exact False.elim (blob_value_not_kmplain hv' hkm))⟩⟩
          rcases hf with h | ⟨bs', hbs', h1 | ⟨_, x, hx⟩⟩
          · cases h
          · cases hbs'; exact False.elim (hnot_bad h1)
          · cases hbs'; rw [hz] at hx; cases hx
        | Err x =>
          obtain ⟨e, hr, hroot, hwalk⟩ := ((hrgbd_drop hd).2.2 bs hfile_pp).2.2.2 hkm |>.2.2 x hz
          refine WP.spec_mono (entry_read_err inst self uid al decrypt p pp hp hpp hmsg root
            walks hctx e hr hwalk) fun _ ⟨e', he', hroot'⟩ => ?_
          subst he'
          refine ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨e', rfl, hroot'.trans hroot⟩,
            fun bs' hbs' hcor' => (by cases hbs'; exact False.elim (hnot_cor hcor')),
            fun bs' hbs' _ ⟨z, hz'⟩ => (by cases hbs'; rw [hz] at hz'; cases hz'),
            fun bs' hbs' _ hv' =>
              (by cases hbs'; exact False.elim (blob_value_not_kmplain hv' hkm))⟩⟩
      · have hv_bs : BlobValueOf bs v := hv hk bs rfl hhdr ⟨v', hv'⟩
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
        cases hv_ctor : v with
        | Decrypted _ =>
          rw [hv_ctor] at hv_bs; exact False.elim hv_bs
        | Generic d =>
          rw [hv_ctor] at hv_bs
          have hd : drops decrypt := hdrop (Or.inr (by
            intro ⟨bs', h, _, hv'', ha''⟩; cases h; rw [hv_ctor] at ha''; exact ha''))
          have hr := ((hrgbd_drop hd).2.2 bs hfile_pp).2.2.1 hhdr (.Generic d) hv_bs (Or.inl rfl)
          have hok : LegacyEntryReadOk inst decrypt zconv (.bytes bs) (.Generic d) a :=
            Or.inr ⟨bs, rfl, Or.inl ⟨hhdr, hv_bs, Or.inl (fun ha' => ha')⟩⟩
          refine WP.spec_mono (entry_read_ok_some inst self uid al decrypt p pp hp hpp hmsg
            root walks hctx (hand hk (by rw [hv_ctor]; exact hok))
            { flags := bs.getD 2 0#u8, value := .Generic d } hr
            (fun h => False.elim (h d rfl))) fun _ ⟨o1, ho1_res, hgen, _⟩ => ?_
          have ho1 : o1 = some d := hgen d rfl
          subst ho1; subst ho1_res
          refine ⟨by simp, fun _ => ⟨by simp, fun hf => False.elim (hnot_fail hf),
            fun bs' hbs' hc => (by cases hbs'; exact False.elim (hnot_cor hc)),
            fun bs' hbs' hk' _ => (by cases hbs'; exact False.elim (hnot_km hk')),
            fun _ _ _ _ => ⟨fun d' hd' => (by cases hd'; rfl), by simp [blobValueIndex],
              fun ha' => False.elim ha'⟩⟩⟩
        | Characteristics d =>
          rw [hv_ctor] at hv_bs
          have hd : drops decrypt := hdrop (Or.inr (by
            intro ⟨bs', h, _, hv'', ha''⟩; cases h; rw [hv_ctor] at ha''; exact ha''))
          have hr := ((hrgbd_drop hd).2.2 bs hfile_pp).2.2.1 hhdr (.Characteristics d) hv_bs
            (Or.inr (Or.inl rfl))
          have hok : LegacyEntryReadOk inst decrypt zconv (.bytes bs) (.Characteristics d) a :=
            Or.inr ⟨bs, rfl, Or.inl ⟨hhdr, hv_bs, Or.inl (fun ha' => ha')⟩⟩
          have hign : LegacyEntryIgnored inst decrypt zconv (.bytes bs) (.Characteristics d) a :=
            ⟨bs, rfl, Or.inl ⟨hhdr, hv_bs, Or.inl rfl⟩⟩
          refine WP.spec_mono (entry_read_ok_some inst self uid al decrypt p pp hp hpp hmsg
            root walks hctx (hand hk (by rw [hv_ctor]; exact hok))
            { flags := bs.getD 2 0#u8, value := .Characteristics d } hr
            (fun _ => hinfo hk (by rw [hv_ctor]; exact hign))) fun _ ⟨o1, ho1_res, _, hng⟩ => ?_
          have ho1 : o1 = none := hng (fun d' h => by cases h)
          subst ho1; subst ho1_res
          refine ⟨by simp, fun _ => ⟨by simp, fun hf => False.elim (hnot_fail hf),
            fun bs' hbs' hc => (by cases hbs'; exact False.elim (hnot_cor hc)),
            fun bs' hbs' hk' _ => (by cases hbs'; exact False.elim (hnot_km hk')),
            fun _ _ _ _ => ⟨fun d' hd' => (by cases hd'), fun _ => rfl,
              fun ha' => False.elim ha'⟩⟩⟩
        | EncryptedCharacteristics iv tag d =>
          rw [hv_ctor] at hv_bs
          have hd : drops decrypt := hdrop (Or.inr (by
            intro ⟨bs', h, _, hv'', ha''⟩; cases h; rw [hv_ctor] at ha''; exact ha''))
          have hr := ((hrgbd_drop hd).2.2 bs hfile_pp).2.2.1 hhdr
            (.EncryptedCharacteristics iv tag d) hv_bs (Or.inr (Or.inr (Or.inl rfl)))
          have hok : LegacyEntryReadOk inst decrypt zconv (.bytes bs)
              (.EncryptedCharacteristics iv tag d) a :=
            Or.inr ⟨bs, rfl, Or.inl ⟨hhdr, hv_bs, Or.inl (fun ha' => ha')⟩⟩
          have hign : LegacyEntryIgnored inst decrypt zconv (.bytes bs)
              (.EncryptedCharacteristics iv tag d) a :=
            ⟨bs, rfl, Or.inl ⟨hhdr, hv_bs, Or.inr (Or.inl rfl)⟩⟩
          refine WP.spec_mono (entry_read_ok_some inst self uid al decrypt p pp hp hpp hmsg
            root walks hctx (hand hk (by rw [hv_ctor]; exact hok))
            { flags := bs.getD 2 0#u8, value := .EncryptedCharacteristics iv tag d } hr
            (fun _ => hinfo hk (by rw [hv_ctor]; exact hign))) fun _ ⟨o1, ho1_res, _, hng⟩ => ?_
          have ho1 : o1 = none := hng (fun d' h => by cases h)
          subst ho1; subst ho1_res
          refine ⟨by simp, fun _ => ⟨by simp, fun hf => False.elim (hnot_fail hf),
            fun bs' hbs' hc => (by cases hbs'; exact False.elim (hnot_cor hc)),
            fun bs' hbs' hk' _ => (by cases hbs'; exact False.elim (hnot_km hk')),
            fun _ _ _ _ => ⟨fun d' hd' => (by cases hd'), fun _ => rfl,
              fun ha' => False.elim ha'⟩⟩⟩
        | CharacteristicsCache d =>
          rw [hv_ctor] at hv_bs
          have hd : drops decrypt := hdrop (Or.inr (by
            intro ⟨bs', h, _, hv'', ha''⟩; cases h; rw [hv_ctor] at ha''; exact ha''))
          have hr := ((hrgbd_drop hd).2.2 bs hfile_pp).2.2.1 hhdr
            (.CharacteristicsCache d) hv_bs (Or.inr (Or.inr (Or.inr rfl)))
          have hok : LegacyEntryReadOk inst decrypt zconv (.bytes bs)
              (.CharacteristicsCache d) a :=
            Or.inr ⟨bs, rfl, Or.inl ⟨hhdr, hv_bs, Or.inl (fun ha' => ha')⟩⟩
          have hign : LegacyEntryIgnored inst decrypt zconv (.bytes bs)
              (.CharacteristicsCache d) a :=
            ⟨bs, rfl, Or.inl ⟨hhdr, hv_bs, Or.inr (Or.inr (Or.inl rfl))⟩⟩
          refine WP.spec_mono (entry_read_ok_some inst self uid al decrypt p pp hp hpp hmsg
            root walks hctx (hand hk (by rw [hv_ctor]; exact hok))
            { flags := bs.getD 2 0#u8, value := .CharacteristicsCache d } hr
            (fun _ => hinfo hk (by rw [hv_ctor]; exact hign))) fun _ ⟨o1, ho1_res, _, hng⟩ => ?_
          have ho1 : o1 = none := hng (fun d' h => by cases h)
          subst ho1; subst ho1_res
          refine ⟨by simp, fun _ => ⟨by simp, fun hf => False.elim (hnot_fail hf),
            fun bs' hbs' hc => (by cases hbs'; exact False.elim (hnot_cor hc)),
            fun bs' hbs' hk' _ => (by cases hbs'; exact False.elim (hnot_km hk')),
            fun _ _ _ _ => ⟨fun d' hd' => (by cases hd'), fun _ => rfl,
              fun ha' => False.elim ha'⟩⟩⟩
        | EncryptedGeneric iv tag d =>
          rw [hv_ctor] at hv_bs
          have ha_bs : CallbackArgs (.EncryptedGeneric iv tag d) a := by
            have := ha hk bs rfl hhdr (by rw [hv_ctor]; exact hv_bs)
              ⟨(alloc.vec.Vec.deref d, alloc.vec.Vec.deref iv, alloc.vec.Vec.deref tag, none, none),
                by rw [hv_ctor]; rfl⟩
            rwa [hv_ctor] at this
          have ha_eq : a = (alloc.vec.Vec.deref d, alloc.vec.Vec.deref iv,
              alloc.vec.Vec.deref tag, none, none) := ha_bs
          obtain ⟨⟨r, hcall, hz_spec⟩, herr_spec⟩ :=
            hdec hk bs rfl hhdr (by rw [hv_ctor]; exact hv_bs) (by rw [hv_ctor]; exact ha_bs)
          have ⟨_, hdo_ok, hdo_err, _⟩ := hrgbd_eg bs iv tag d hfile_pp hhdr hv_bs
          cases r with
          | Ok z =>
            obtain ⟨s, hs⟩ := (hz_spec z rfl).1 (by rw [hv_ctor]; rfl)
            obtain ⟨vdec, ⟨w, rfl, hwval⟩, hr⟩ := hdo_ok z s (by rw [← ha_eq]; exact hcall) hs
            have hok : LegacyEntryReadOk inst decrypt zconv (.bytes bs)
                (.EncryptedGeneric iv tag d) a :=
              Or.inr ⟨bs, rfl, Or.inl ⟨hhdr, hv_bs, Or.inr ⟨z, hcall⟩⟩⟩
            refine WP.spec_mono (entry_read_ok_some inst self uid al decrypt p pp hp hpp
              hmsg root walks hctx (hand hk (by rw [hv_ctor]; exact hok))
              { flags := bs.getD 2 0#u8, value := .Generic w } hr
              (fun h => False.elim (h w rfl))) fun _ ⟨o1, ho1_res, hgen, _⟩ => ?_
            have ho1 : o1 = some w := hgen w rfl
            subst ho1; subst ho1_res
            refine ⟨by simp, fun _ => ⟨by simp, fun hf => False.elim (hnot_fail hf),
              fun bs' hbs' hc => (by cases hbs'; exact False.elim (hnot_cor hc)),
              fun bs' hbs' hk' _ => (by cases hbs'; exact False.elim (hnot_km hk')),
              fun _ _ _ _ => ⟨fun _ h => (by cases h), by simp [blobValueIndex],
                fun _ => ⟨?_, ?_⟩⟩⟩⟩
            · intro z' hz'
              have heq : core.result.Result.Ok z = core.result.Result.Ok z' :=
                Result.ok_injective (hcall.symm.trans hz')
              injection heq with heq; subst heq
              refine ⟨fun s' hs' _ => ?_, by simp [blobValueIndex]⟩
              obtain rfl := Result.ok_injective (hs.symm.trans hs')
              exact ⟨w, rfl, hwval⟩
            · intro x hx
              have := Result.ok_injective (hcall.symm.trans hx)
              cases this
          | Err x =>
            obtain ⟨hwx, hdctx⟩ := herr_spec x hcall
            obtain ⟨e, hr, hroot_e, hdet_e, hwe⟩ := hdo_err x (by rw [← ha_eq]; exact hcall) hwx
            refine WP.spec_mono (entry_read_err_detail inst self uid al decrypt p pp
              hp hpp hmsg root detail walks hctx hdctx e hr hwe)
              fun _ ⟨e', he', hroot', hdet'⟩ => ?_
            subst he'
            refine ⟨by simp, fun _ => ⟨by simp, fun hf => False.elim (hnot_fail hf),
              fun bs' hbs' hc => (by cases hbs'; exact False.elim (hnot_cor hc)),
              fun bs' hbs' hk' _ => (by cases hbs'; exact False.elim (hnot_km hk')),
              fun _ _ _ _ => ⟨fun _ h => (by cases h), by simp [blobValueIndex],
                fun _ => ⟨?_, ?_⟩⟩⟩⟩
            · intro z' hz'
              have := Result.ok_injective (hcall.symm.trans hz')
              cases this
            · intro x' hx'
              have heq : core.result.Result.Err x = core.result.Result.Err x' :=
                Result.ok_injective (hcall.symm.trans hx')
              injection heq with heq; subst heq
              exact ⟨e', rfl, hroot'.trans hroot_e, hdet'.trans hdet_e⟩
        | Encrypted iv tag d =>
          rw [hv_ctor] at hv_bs
          have ha_bs : CallbackArgs (.Encrypted iv tag d) a := by
            have := ha hk bs rfl hhdr (by rw [hv_ctor]; exact hv_bs)
              ⟨(alloc.vec.Vec.deref d, alloc.vec.Vec.deref iv, alloc.vec.Vec.deref tag, none, none),
                by rw [hv_ctor]; rfl⟩
            rwa [hv_ctor] at this
          have ha_eq : a = (alloc.vec.Vec.deref d, alloc.vec.Vec.deref iv,
              alloc.vec.Vec.deref tag, none, none) := ha_bs
          obtain ⟨⟨r, hcall, hz_spec⟩, herr_spec⟩ :=
            hdec hk bs rfl hhdr (by rw [hv_ctor]; exact hv_bs) (by rw [hv_ctor]; exact ha_bs)
          have ⟨_, _, hdo_err, _⟩ := hrgbd_e bs iv tag d hfile_pp hhdr hv_bs
          cases r with
          | Ok z =>
            have hr := (hz_spec z rfl).2 (by rw [hv_ctor]; exact Or.inr rfl) pp (by rw [hvpp, hvp])
            have hok : LegacyEntryReadOk inst decrypt zconv (.bytes bs)
                (.Encrypted iv tag d) a :=
              Or.inr ⟨bs, rfl, Or.inl ⟨hhdr, hv_bs, Or.inr ⟨z, hcall⟩⟩⟩
            have hign : LegacyEntryIgnored inst decrypt zconv (.bytes bs)
                (.Encrypted iv tag d) a :=
              ⟨bs, rfl, Or.inl
                ⟨hhdr, hv_bs, Or.inr (Or.inr (Or.inr ⟨Or.inr rfl, ha_bs, z, hcall⟩))⟩⟩
            refine WP.spec_mono (entry_read_ok_some inst self uid al decrypt p pp hp hpp
              hmsg root walks hctx (hand hk (by rw [hv_ctor]; exact hok))
              { flags := bs.getD 2 0#u8, value := .Decrypted z } hr
              (fun _ => hinfo hk (by rw [hv_ctor]; exact hign))) fun _ ⟨o1, ho1_res, _, hng⟩ => ?_
            have ho1 : o1 = none := hng (fun _ h => by cases h)
            subst ho1; subst ho1_res
            refine ⟨by simp, fun _ => ⟨by simp, fun hf => False.elim (hnot_fail hf),
              fun bs' hbs' hc => (by cases hbs'; exact False.elim (hnot_cor hc)),
              fun bs' hbs' hk' _ => (by cases hbs'; exact False.elim (hnot_km hk')),
              fun _ _ _ _ => ⟨fun _ h => (by cases h), by simp [blobValueIndex],
                fun _ => ⟨?_, ?_⟩⟩⟩⟩
            · intro z' hz'
              exact ⟨fun _ _ h6 => by simp [blobValueIndex] at h6, fun _ => rfl⟩
            · intro x hx
              have := Result.ok_injective (hcall.symm.trans hx)
              cases this
          | Err x =>
            obtain ⟨hwx, hdctx⟩ := herr_spec x hcall
            obtain ⟨e, hr, hroot_e, hdet_e, hwe⟩ := hdo_err x (by rw [← ha_eq]; exact hcall) hwx
            refine WP.spec_mono (entry_read_err_detail inst self uid al decrypt p pp
              hp hpp hmsg root detail walks hctx hdctx e hr hwe)
              fun _ ⟨e', he', hroot', hdet'⟩ => ?_
            subst he'
            refine ⟨by simp, fun _ => ⟨by simp, fun hf => False.elim (hnot_fail hf),
              fun bs' hbs' hc => (by cases hbs'; exact False.elim (hnot_cor hc)),
              fun bs' hbs' hk' _ => (by cases hbs'; exact False.elim (hnot_km hk')),
              fun _ _ _ _ => ⟨fun _ h => (by cases h), by simp [blobValueIndex],
                fun _ => ⟨?_, ?_⟩⟩⟩⟩
            · intro z' hz'
              have := Result.ok_injective (hcall.symm.trans hz')
              cases this
            · intro x' hx'
              have heq : core.result.Result.Err x = core.result.Result.Err x' :=
                Result.ok_injective (hcall.symm.trans hx')
              injection heq with heq; subst heq
              exact ⟨e', rfl, hroot'.trans hroot_e, hdet'.trans hdet_e⟩
        | PwEncrypted iv tag d salt n =>
          rw [hv_ctor] at hv_bs
          have ha_bs : CallbackArgs (.PwEncrypted iv tag d salt n) a := by
            have := ha hk bs rfl hhdr (by rw [hv_ctor]; exact hv_bs)
              ⟨(alloc.vec.Vec.deref d, alloc.vec.Vec.deref iv, alloc.vec.Vec.deref tag,
                some (alloc.vec.Vec.deref salt), some n), by rw [hv_ctor]; rfl⟩
            rwa [hv_ctor] at this
          have ha_eq : a = (alloc.vec.Vec.deref d, alloc.vec.Vec.deref iv,
              alloc.vec.Vec.deref tag, some (alloc.vec.Vec.deref salt), some n) := ha_bs
          obtain ⟨⟨r, hcall, hz_spec⟩, herr_spec⟩ :=
            hdec hk bs rfl hhdr (by rw [hv_ctor]; exact hv_bs) (by rw [hv_ctor]; exact ha_bs)
          have ⟨_, _, hdo_err, _⟩ := hrgbd_pw bs iv tag d salt n hfile_pp hhdr hv_bs
          cases r with
          | Ok z =>
            have hr := (hz_spec z rfl).2 (by rw [hv_ctor]; exact Or.inl rfl) pp (by rw [hvpp, hvp])
            have hok : LegacyEntryReadOk inst decrypt zconv (.bytes bs)
                (.PwEncrypted iv tag d salt n) a :=
              Or.inr ⟨bs, rfl, Or.inl ⟨hhdr, hv_bs, Or.inr ⟨z, hcall⟩⟩⟩
            have hign : LegacyEntryIgnored inst decrypt zconv (.bytes bs)
                (.PwEncrypted iv tag d salt n) a :=
              ⟨bs, rfl, Or.inl
                ⟨hhdr, hv_bs, Or.inr (Or.inr (Or.inr ⟨Or.inl rfl, ha_bs, z, hcall⟩))⟩⟩
            refine WP.spec_mono (entry_read_ok_some inst self uid al decrypt p pp hp hpp
              hmsg root walks hctx (hand hk (by rw [hv_ctor]; exact hok))
              { flags := bs.getD 2 0#u8, value := .Decrypted z } hr
              (fun _ => hinfo hk (by rw [hv_ctor]; exact hign))) fun _ ⟨o1, ho1_res, _, hng⟩ => ?_
            have ho1 : o1 = none := hng (fun _ h => by cases h)
            subst ho1; subst ho1_res
            refine ⟨by simp, fun _ => ⟨by simp, fun hf => False.elim (hnot_fail hf),
              fun bs' hbs' hc => (by cases hbs'; exact False.elim (hnot_cor hc)),
              fun bs' hbs' hk' _ => (by cases hbs'; exact False.elim (hnot_km hk')),
              fun _ _ _ _ => ⟨fun _ h => (by cases h), by simp [blobValueIndex],
                fun _ => ⟨?_, ?_⟩⟩⟩⟩
            · intro z' hz'
              exact ⟨fun _ _ h6 => by simp [blobValueIndex] at h6, fun _ => rfl⟩
            · intro x hx
              have := Result.ok_injective (hcall.symm.trans hx)
              cases this
          | Err x =>
            obtain ⟨hwx, hdctx⟩ := herr_spec x hcall
            obtain ⟨e, hr, hroot_e, hdet_e, hwe⟩ := hdo_err x (by rw [← ha_eq]; exact hcall) hwx
            refine WP.spec_mono (entry_read_err_detail inst self uid al decrypt p pp
              hp hpp hmsg root detail walks hctx hdctx e hr hwe)
              fun _ ⟨e', he', hroot', hdet'⟩ => ?_
            subst he'
            refine ⟨by simp, fun _ => ⟨by simp, fun hf => False.elim (hnot_fail hf),
              fun bs' hbs' hc => (by cases hbs'; exact False.elim (hnot_cor hc)),
              fun bs' hbs' hk' _ => (by cases hbs'; exact False.elim (hnot_km hk')),
              fun _ _ _ _ => ⟨fun _ h => (by cases h), by simp [blobValueIndex],
                fun _ => ⟨?_, ?_⟩⟩⟩⟩
            · intro z' hz'
              have := Result.ok_injective (hcall.symm.trans hz')
              cases this
            · intro x' hx'
              have heq : core.result.Result.Err x = core.result.Result.Err x' :=
                Result.ok_injective (hcall.symm.trans hx')
              injection heq with heq; subst heq
              exact ⟨e', rfl, hroot'.trans hroot_e, hdet'.trans hdet_e⟩

end keystore2.legacy_blob.LegacyBlobLoader

namespace Keystore2Verify.LegacyBlob
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open Keystore2Verify.ExternalsMore (AnyWalkedCtxSpec)
open legacy_blob.LegacyBlobLoader
open core.ops.function
open android_system_keystore2.aidl.android.system.keystore2.ResponseCode.ResponseCode
open read_legacy_keystore_entry.closure.Insts renaming
  CoreOpsFunctionFnOnceTupleBlobOptionVecU8 → entryClosureInst

/-! In each theorem but the first, the alias does not start with one of the four prefixes of
Keystore 1.0, `owning_user` returns `user` for `uid`, and `read_legacy_keystore_entry` reads the
file `<root>/user_<user>/<uid>_<encoded alias>` (`entryFileBytes`) with
`read_generic_blob_decrypt_with`, whose contract relates its outcome to `file` of those bytes.
The path is built by the external functions of `PathSpecs` with the contracts for
`is_keystore_alias` and `encode_alias`, and twice its bytes are at most `isize::MAX` bytes
(idealisation I5). The decryption closure `decrypt` comes from a crate that the translation does
not extract: where the contract for `read_generic_blob_decrypt_with` is used, it is the closure of
`import_one_legacy_entry` (legacykeystore/lib.rs:516-525, `EntryDecryptClosure`), whose type is the
type `AppUid` of its capture; `walks` observes whether the cause chain of an error can be walked,
and `drops` whether dropping a closure value returns (keystore2's closure captures `&uid`, and its
drop does nothing). Where the closure is dropped unused, a theorem takes `drops decrypt`. In the
first theorem the closure is any closure whose drop returns, and in the two theorems about the
closure of `and_then` any closure. `file` is a partial observation: each theorem requires the exact
outcome at the path of the entry (`some`), and nothing is said about other paths. The `context`
assumptions for an `anyhow::Error` (`AnyWalkedCtxSpec`, `AnyDetailCtxSpec`) keep the root cause of
an error whose cause chain can be walked (`walks`); the contract gives `walks` for the errors it
returns. The reader contracts and their callers require the 64-bit AArch64 extraction target
(`h64`, EXTRACTION.md:49-52). -/

/-- boundary(decryption callback): the statement pins the outcome of the decryption callback of
`import_one_legacy_entry` on the blob (one call): its read of the global super key and
`SuperKey::decrypt` are not modelled (ledger row BD-111).
conditional: if the file of the entry is an encrypted blob (`EncryptedGeneric`, `Encrypted` or
`PwEncrypted`) and the closure, called once with the arguments of `CallbackArgs`, fails with `er` (a
panic: keystore2's closure panics when the lock of `SUPER_KEY` is poisoned),
`read_legacy_keystore_entry` fails with `er`: the panic is passed on. Hypotheses: those of
`read_legacy_keystore_entry_decrypt_err` without the `context` assumptions, with the failure of the
closure.
Intent: the caller legacykeystore/lib.rs:516-519 (`SUPER_KEY.read().unwrap()` in the closure) and
the code legacy_blob.rs:491-506, 820-821 (neither `read_generic_blob_decrypt_with` nor
`read_legacy_keystore_entry` catches a panic of the closure). -/
theorem read_legacy_keystore_entry_decrypt_fails (inst : DecryptFn utils.AppUid)
    (root : anyhow.Error → ErrRoot) (detail : anyhow.Error → ExternalsMore.ErrDetail)
    (walks : anyhow.Error → Prop) (hinst : EntryDecryptClosure root detail walks inst)
    (hmsg : MessageSpecs)
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hps : PathSpecs pview view) (hik : IsKeystoreAliasContract) (henc : EncodeAliasContract)
    (file : List Std.U8 → Option FileRead) (drops : utils.AppUid → Prop)
    (zconv : ZVecConv) (called : DecryptFn utils.AppUid → std.path.Path → utils.AppUid → Bool)
    (h64 : System.Platform.numBits = 64)
    (hrd : ReadGenericBlobDecryptWithContract h64 pview file root detail walks drops zconv called)
    (self : legacy_blob.LegacyBlobLoader) (uid : utils.AppUid) (al : Str) (decrypt : utils.AppUid)
    (hpre : hasKnownPrefix al.val = false)
    (user : utils.AndroidUserId) (hu : utils.AppUid.owning_user uid = ok user)
    (hlen : 2 * (entryFileBytes (view self.path) user uid al.val).length ≤ Std.Isize.max)
    (bs : List Std.U8)
    (hfile : file (entryFileBytes (view self.path) user uid al.val) = some (.bytes bs))
    (hhdr : BlobHeaderOk bs)
    (v : legacy_blob.BlobValue) (hv : BlobValueOf bs v) (a : DecryptArgs) (ha : CallbackArgs v a)
    (er : Error) (hcall : inst.call_once decrypt a = fail er) :
    read_legacy_keystore_entry inst self uid al decrypt = fail er := by
  have _ := hmsg
  obtain ⟨p, hp, hvp⟩ := entryFalse_ok hik pview view self uid al user hpre hps henc hu hlen
  obtain ⟨pp, hpp, hvpp⟩ := hps.2.2.2.1 p
  have hfile_pp : file (pview pp) = some (.bytes bs) := by rw [hvpp, hvp]; exact hfile
  have ⟨_, _, hrgbd_eg, hrgbd_e, hrgbd_pw⟩ := hrd inst hinst pp decrypt
  have hfail : read_generic_blob_decrypt_with inst pp decrypt = fail er := by
    cases v with
    | EncryptedGeneric iv tag d =>
      have ha_eq : a = (alloc.vec.Vec.deref d, alloc.vec.Vec.deref iv,
          alloc.vec.Vec.deref tag, none, none) := ha
      exact (hrgbd_eg bs iv tag d hfile_pp hhdr hv).2.2.2 er (by rw [← ha_eq]; exact hcall)
    | Encrypted iv tag d =>
      have ha_eq : a = (alloc.vec.Vec.deref d, alloc.vec.Vec.deref iv,
          alloc.vec.Vec.deref tag, none, none) := ha
      exact (hrgbd_e bs iv tag d hfile_pp hhdr hv).2.2.2 er (by rw [← ha_eq]; exact hcall)
    | PwEncrypted iv tag d salt n =>
      have ha_eq : a = (alloc.vec.Vec.deref d, alloc.vec.Vec.deref iv,
          alloc.vec.Vec.deref tag, some (alloc.vec.Vec.deref salt), some n) := ha
      exact (hrgbd_pw bs iv tag d salt n hfile_pp hhdr hv).2.2.2 er (by rw [← ha_eq]; exact hcall)
    | Generic _ | Characteristics _ | EncryptedCharacteristics _ _ _
    | CharacteristicsCache _ | Decrypted _ =>
      exact False.elim ha
  unfold read_legacy_keystore_entry
  simp [hp, hpp, hfail]

end Keystore2Verify.LegacyBlob
