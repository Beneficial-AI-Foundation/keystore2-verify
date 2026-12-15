import Keystore2Verify.Specs.Defs.LegacyBlob
import Keystore2Verify.Proofs.Lemmas.SpecStyle

/-!
# Spec theorems for `keystore2::legacy_blob::LegacyBlobLoader::decode_alias`

`decode_alias` reverses `encode_alias`. It returns an error when the alias is not in the encoding
or when the decoded bytes are not valid UTF-8, and the decoded string otherwise.

Source: "keystore2/src/legacy_blob.rs"
-/

namespace keystore2.legacy_blob.LegacyBlobLoader
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.LegacyBlob

private lemma u8_val_inj : Function.Injective (fun x : Std.U8 => x.val) := by
  intro a b h
  exact UScalar.val_eq_imp a b h

private lemma utf8Bytes_map_val_inj {s t : String}
    (h : (utf8Bytes s).map (·.val) = (utf8Bytes t).map (·.val)) : s = t := by
  have hb : utf8Bytes s = utf8Bytes t := (List.map_injective_iff.mpr u8_val_inj) h
  unfold utf8Bytes Keystore2Verify.ExternalsMore.utf8Bytes at hb
  have hf : Function.Injective (fun b : UInt8 => (⟨b.toBitVec⟩ : Std.U8)) := by
    intro a b hab
    have h1 : a.toBitVec = b.toBitVec := congrArg (fun x : Std.U8 => x.bv) hab
    exact UInt8.toBitVec_inj.mp h1
  have h1 := (List.map_injective_iff.mpr hf) hb
  apply String.toByteArray_inj.mp
  cases hs : s.toByteArray
  cases ht : t.toByteArray
  rw [hs, ht] at h1
  simp only at h1
  rw [Array.toList_inj.mp h1]

private lemma nat_div_mod_or_64 (n : Nat) (hn : n < 256) :
    ((n / 64) <<< 6) ||| (n % 64) = n := by
  have h : ∀ k < 256, ((k / 64) <<< 6) ||| (k % 64) = k := by decide +kernel
  exact h n hn

private lemma decodeNat_encodeAlias (bs : List Std.U8) :
    ∀ acc, decodeNat none ((encodeAlias bs).map (·.val)) acc = some (acc ++ bs.map (·.val)) := by
  induction bs with
  | nil =>
    intro acc
    simp [encodeAlias, decodeNat]
  | cons b rest ih =>
    intro acc
    have hb_lt : b.val < 256 := by scalar_tac
    change decodeNat none ((encodeByte b ++ encodeAlias rest).map (·.val)) acc = _
    simp only [List.map_append]
    unfold encodeByte
    split_ifs with hrange
    · simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append]
      unfold decodeNat
      have hnot43 : ¬ (43 ≤ b.val ∧ b.val ≤ 46) := by omega
      simp only [hnot43, ↓reduceIte, hrange]
      rw [ih (acc ++ [b.val])]
      simp [List.append_assoc]
    · simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append]
      have hc1 : (⟨BitVec.ofNat 8 (43 + b.val / 64)⟩ : Std.U8).val = 43 + b.val / 64 := by
        change (BitVec.ofNat 8 (43 + b.val / 64)).toNat = 43 + b.val / 64
        rw [BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt (by omega)
      have hc2 : (⟨BitVec.ofNat 8 (48 + b.val % 64)⟩ : Std.U8).val = 48 + b.val % 64 := by
        change (BitVec.ofNat 8 (48 + b.val % 64)).toNat = 48 + b.val % 64
        rw [BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hc1, hc2]
      unfold decodeNat
      have h1 : 43 ≤ 43 + b.val / 64 ∧ 43 + b.val / 64 ≤ 46 := by omega
      simp only [h1]
      unfold decodeNat
      have h2 : 48 ≤ 48 + b.val % 64 ∧ 48 + b.val % 64 ≤ 111 := by omega
      simp only [h2]
      have hsub1 : 43 + b.val / 64 - 43 = b.val / 64 := by omega
      have hsub2 : 48 + b.val % 64 - 48 = b.val % 64 := by omega
      rw [hsub1, hsub2, nat_div_mod_or_64 b.val hb_lt]
      rw [ih (acc ++ [b.val])]
      simp [List.append_assoc]

private lemma u8_shiftLeft_6_of_le_3 (x : Std.U8) (hx : x.val ≤ 3) :
    ∃ y : Std.U8, x <<< 6#i32 = ok y ∧ y.val = x.val <<< 6 := by
  have hcases : x = 0#u8 ∨ x = 1#u8 ∨ x = 2#u8 ∨ x = 3#u8 := by
    have : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 ∨ x.val = 3 := by omega
    rcases this with h | h | h | h
    · exact Or.inl (UScalar.val_eq_imp x 0#u8 h)
    · exact Or.inr (Or.inl (UScalar.val_eq_imp x 1#u8 h))
    · exact Or.inr (Or.inr (Or.inl (UScalar.val_eq_imp x 2#u8 h)))
    · exact Or.inr (Or.inr (Or.inr (UScalar.val_eq_imp x 3#u8 h)))
  rcases hcases with rfl | rfl | rfl | rfl
  · refine ⟨0#u8, ?_, by decide⟩
    change UScalar.shiftLeft_IScalar 0#u8 6#i32 = ok 0#u8
    simp [UScalar.shiftLeft_IScalar, UScalar.shiftLeft]; rfl
  · refine ⟨64#u8, ?_, by decide⟩
    change UScalar.shiftLeft_IScalar 1#u8 6#i32 = ok 64#u8
    simp [UScalar.shiftLeft_IScalar, UScalar.shiftLeft]; rfl
  · refine ⟨128#u8, ?_, by decide⟩
    change UScalar.shiftLeft_IScalar 2#u8 6#i32 = ok 128#u8
    simp [UScalar.shiftLeft_IScalar, UScalar.shiftLeft]; rfl
  · refine ⟨192#u8, ?_, by decide⟩
    change UScalar.shiftLeft_IScalar 3#u8 6#i32 = ok 192#u8
    simp [UScalar.shiftLeft_IScalar, UScalar.shiftLeft]; rfl

private lemma bad_encoding_done (root : anyhow.Error → ErrRoot)
    (detail : anyhow.Error → ExternalsMore.ErrDetail)
    (hmsg : MessageSpecs)
    (hctx : LegacyErrCtxSpec root String)
    (hdet : LegacyErrDetailCtxSpec detail String)
    (msg : Str) :
    ∃ e,
      (do
        let a ← core.fmt.Arguments.from_str_nonconst msg
        let s1 ← alloc.fmt.format a
        let s2 ← core.hint.must_use s1
        let r ← core.result.Result.Insts.AnyhowContext.context
          (anyhow.context.ext.StdError.Blanket legacy_blob.Error.Insts.CoreErrorError)
          alloc.string.String.Insts.CoreFmtDisplay
          (core.result.Result.Err (T := String) legacy_blob.Error.BadEncoding) s2
        ok (ControlFlow.done (α := core.str.iter.Bytes × (Option Std.U8) × (alloc.vec.Vec Std.U8)) r)) =
      ok (ControlFlow.done (core.result.Result.Err (T := String) e)) ∧
      root e = ErrRoot.other ∧ detail e = .legacy legacy_blob.Error.BadEncoding := by
  obtain ⟨hfmt, hfrom⟩ := hmsg
  obtain ⟨a, ha⟩ := hfrom msg
  obtain ⟨s1, hs1⟩ := hfmt a
  have hs2 : core.hint.must_use s1 = ok s1 := rfl
  obtain ⟨e1, hc1, hroot1⟩ := hctx.2 legacy_blob.Error.BadEncoding s1
  obtain ⟨e2, hc2, hdet2⟩ := hdet.2 legacy_blob.Error.BadEncoding s1
  have heq : e1 = e2 := by rw [hc1] at hc2; simpa using hc2
  subst heq
  refine ⟨e1, ?_, hroot1, hdet2⟩
  rw [ha]; erw [Std.bind_ok]; rw [hs1]; erw [Std.bind_ok]; rw [hs2]; erw [Std.bind_ok]
  rw [hc1]; erw [Std.bind_ok]

private lemma decode_alias_loop_run
    (root : anyhow.Error → ErrRoot) (detail : anyhow.Error → ExternalsMore.ErrDetail)
    (view : StrBytesIter → List Std.U8) (hnext : BytesNextSpec view) (hmsg : MessageSpecs)
    (xs : List Std.U8) :
    ∀ (iter : StrBytesIter) (multi : Option Std.U8) (s : alloc.vec.Vec Std.U8),
      view iter = xs →
      s.val.length + xs.length ≤ Std.Usize.max →
      (decodeNat (multi.map (·.val)) (xs.map (·.val)) (s.val.map (·.val)) = none →
        LegacyErrCtxSpec root String ∧ LegacyErrDetailCtxSpec detail String) →
      (∀ acc, decodeNat (multi.map (·.val)) (xs.map (·.val)) (s.val.map (·.val)) = some acc →
        StringFromUtf8Spec ∧ Utf8ErrCtxSpec root String ∧
        ((¬ ∃ str, (utf8Bytes str).map (·.val) = acc) → Utf8ErrDetailCtxSpec detail String)) →
      decode_alias_loop iter multi s ⦃ (result : core.result.Result String anyhow.Error) =>
        match result with
        | .Ok str => ∃ acc,
            decodeNat (multi.map (·.val)) (xs.map (·.val)) (s.val.map (·.val)) = some acc ∧
            (utf8Bytes str).map (·.val) = acc
        | .Err e => root e = ErrRoot.other ∧
            ((decodeNat (multi.map (·.val)) (xs.map (·.val)) (s.val.map (·.val)) = none ∧
                detail e = .legacy legacy_blob.Error.BadEncoding) ∨
              ∃ acc, decodeNat (multi.map (·.val)) (xs.map (·.val)) (s.val.map (·.val)) = some acc ∧
                (¬ ∃ str, (utf8Bytes str).map (·.val) = acc) ∧ ∃ u, detail e = .utf8 u) ⦄ := by
  induction xs with
  | nil =>
    intro iter multi s hview _ hbad_ctx hok_ctx
    obtain ⟨o, iter1, hnext_eq, hnil, _⟩ := hnext iter
    obtain ⟨ho, _⟩ := hnil hview
    subst ho
    cases multi with
    | some m =>
      have hdn : decodeNat ((some m).map (·.val)) (([] : List Std.U8).map (·.val)) (s.val.map (·.val)) = none := rfl
      obtain ⟨hctx, hdet⟩ := hbad_ctx hdn
      obtain ⟨e, hdone, hroot, hdetail⟩ := bad_encoding_done root detail hmsg hctx hdet
        (toStr "keystore2/src/legacy_blob.rs:360: could not decode filename.")
      have hbody : decode_alias_loop.body iter (some m) s =
          ok (ControlFlow.done (core.result.Result.Err e)) := by
        unfold decode_alias_loop.body
        simp only [hnext_eq, bind_ok, uncurry_apply_pair, core.option.Option.is_some,
          Option.isSome_some, ↓reduceIte]
        exact hdone
      have hloop : decode_alias_loop iter (some m) s = ok (core.result.Result.Err e) := by
        unfold decode_alias_loop
        rw [loop]; dsimp only; rw [hbody]; erw [Std.bind_ok]
      exact Keystore2Verify.SpecStyle.spec_of_ok hloop ⟨hroot, Or.inl ⟨hdn, hdetail⟩⟩
    | none =>
      have hdn : decodeNat ((none : Option Std.U8).map (·.val)) (([] : List Std.U8).map (·.val))
          (s.val.map (·.val)) = some (s.val.map (·.val)) := rfl
      obtain ⟨hutf, hctxu, hdetu⟩ := hok_ctx (s.val.map (·.val)) hdn
      obtain ⟨hfmt, hfrom⟩ := hmsg
      obtain ⟨r, hr, hrok, hrerr⟩ := hutf s
      obtain ⟨a, ha⟩ := hfrom
        (toStr "keystore2/src/legacy_blob.rs:363: encoded alias was not valid UTF-8.")
      obtain ⟨s1, hs1⟩ := hfmt a
      have hs2 : core.hint.must_use s1 = ok s1 := rfl
      cases r with
      | Ok str =>
        have hstr_bytes := hrok str rfl
        have hc := hctxu.1 str s1
        have hbody : decode_alias_loop.body iter none s =
            ok (ControlFlow.done (core.result.Result.Ok str)) := by
          unfold decode_alias_loop.body
          simp only [hnext_eq, bind_ok, uncurry_apply_pair, core.option.Option.is_some,
            Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
          rw [hr]; erw [Std.bind_ok]; rw [ha]; erw [Std.bind_ok]; rw [hs1]; erw [Std.bind_ok]
          rw [hs2]; erw [Std.bind_ok]; rw [hc]; erw [Std.bind_ok]
        have hloop : decode_alias_loop iter none s = ok (core.result.Result.Ok str) := by
          unfold decode_alias_loop
          rw [loop]; dsimp only; rw [hbody]; erw [Std.bind_ok]
        exact Keystore2Verify.SpecStyle.spec_of_ok hloop
          ⟨s.val.map (·.val), hdn, by rw [hstr_bytes]⟩
      | Err u =>
        have hnvalid := hrerr u rfl
        have hnex : ¬ ∃ str, (utf8Bytes str).map (·.val) = s.val.map (·.val) := by
          rintro ⟨str, hstr⟩
          exact hnvalid ⟨str, (List.map_injective_iff.mpr u8_val_inj) hstr⟩
        have hdetu' := hdetu hnex
        obtain ⟨e1, hc1, hroot1⟩ := hctxu.2 u s1
        obtain ⟨e2, hc2, hdet2⟩ := hdetu'.2 u s1
        have heq : e1 = e2 := by rw [hc1] at hc2; simpa using hc2
        subst heq
        have hbody : decode_alias_loop.body iter none s =
            ok (ControlFlow.done (core.result.Result.Err e1)) := by
          unfold decode_alias_loop.body
          simp only [hnext_eq, bind_ok, uncurry_apply_pair, core.option.Option.is_some,
            Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
          rw [hr]; erw [Std.bind_ok]; rw [ha]; erw [Std.bind_ok]; rw [hs1]; erw [Std.bind_ok]
          rw [hs2]; erw [Std.bind_ok]; rw [hc1]; erw [Std.bind_ok]
        have hloop : decode_alias_loop iter none s = ok (core.result.Result.Err e1) := by
          unfold decode_alias_loop
          rw [loop]; dsimp only; rw [hbody]; erw [Std.bind_ok]
        exact Keystore2Verify.SpecStyle.spec_of_ok hloop
          ⟨hroot1, Or.inr ⟨s.val.map (·.val), hdn, hnex, u, hdet2⟩⟩
  | cons c rest ih =>
    intro iter multi s hview hlen hbad_ctx hok_ctx
    obtain ⟨o, iter1, hnext_eq, _, hcons⟩ := hnext iter
    obtain ⟨ho, hview1⟩ := hcons c rest hview
    subst ho
    have hpush_bound : s.length < Std.Usize.max := by
      have : s.length = s.val.length := rfl
      simp only [List.length_cons] at hlen
      omega
    cases multi with
    | some m =>
      by_cases h1 : 48 ≤ c.val ∧ c.val ≤ 111
      · have hge48 : 48#u8 ≤ c := by scalar_tac
        have hle111 : c ≤ 111#u8 := by scalar_tac
        obtain ⟨i, hi, hiv, _⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp
          (UScalar.sub_spec (x := c) (y := 48#u8) (by scalar_tac))
        obtain ⟨s1, hpush, hs1_val⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp
          (alloc.vec.Vec.push_spec s (m ||| i) hpush_bound)
        have hbody : decode_alias_loop.body iter (some m) s =
            ok (ControlFlow.cont (iter1, none, s1)) := by
          unfold decode_alias_loop.body
          simp only [hnext_eq, bind_ok, uncurry_apply_pair, hge48, hle111, ↓reduceIte, hi, lift, hpush]
        have hstep : decode_alias_loop iter (some m) s = decode_alias_loop iter1 none s1 := by
          unfold decode_alias_loop
          conv_lhs => rw [loop]
          dsimp only; rw [hbody]; erw [Std.bind_ok]
        have hdn_eq :
            decodeNat ((some m).map (·.val)) ((c :: rest).map (·.val)) (s.val.map (·.val)) =
            decodeNat ((none : Option Std.U8).map (·.val)) (rest.map (·.val)) (s1.val.map (·.val)) := by
          simp only [Option.map_some, Option.map_none, List.map_cons, decodeNat, h1, and_self, ↓reduceIte,
            hs1_val, List.map_append, List.map_nil]
          have hor : (m ||| i).val = m.val ||| (c.val - 48) := by
            rw [UScalar.val_or, hiv]; rfl
          rw [hor]
        rw [hstep, hdn_eq]
        exact ih iter1 none s1 hview1
          (by rw [hs1_val]; simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega)
          (fun h => hbad_ctx (by rwa [hdn_eq]))
          (fun acc h => hok_ctx acc (by rwa [hdn_eq]))
      · have hdn : decodeNat ((some m).map (·.val)) ((c :: rest).map (·.val)) (s.val.map (·.val)) = none := by
          simp only [Option.map_some, List.map_cons, decodeNat, h1, ↓reduceIte]
        obtain ⟨hctx, hdet⟩ := hbad_ctx hdn
        obtain ⟨e, hdone, hroot, hdetail⟩ := bad_encoding_done root detail hmsg hctx hdet
          (toStr "keystore2/src/legacy_blob.rs:355: could not decode filename.")
        have hbody : decode_alias_loop.body iter (some m) s =
            ok (ControlFlow.done (core.result.Result.Err e)) := by
          unfold decode_alias_loop.body
          simp only [hnext_eq, bind_ok, uncurry_apply_pair]
          split_ifs
          all_goals first | (exfalso; scalar_tac) | exact hdone
        have hloop : decode_alias_loop iter (some m) s = ok (core.result.Result.Err e) := by
          unfold decode_alias_loop
          rw [loop]; dsimp only; rw [hbody]; erw [Std.bind_ok]
        exact Keystore2Verify.SpecStyle.spec_of_ok hloop ⟨hroot, Or.inl ⟨hdn, hdetail⟩⟩
    | none =>
      by_cases h43 : 43 ≤ c.val ∧ c.val ≤ 46
      · have hn48 : ¬ (48#u8 ≤ c) := by scalar_tac
        have hge43 : 43#u8 ≤ c := by scalar_tac
        have hle46 : c ≤ 46#u8 := by scalar_tac
        obtain ⟨i, hi, hiv, _⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp
          (UScalar.sub_spec (x := c) (y := 43#u8) (by scalar_tac))
        have hi_le : i.val ≤ 3 := by rw [hiv]; scalar_tac
        obtain ⟨i1, hi1, hi1v⟩ := u8_shiftLeft_6_of_le_3 i hi_le
        have hbody : decode_alias_loop.body iter none s =
            ok (ControlFlow.cont (iter1, some i1, s)) := by
          unfold decode_alias_loop.body
          simp only [hnext_eq, bind_ok, uncurry_apply_pair, hn48, hge43, hle46, ↓reduceIte, hi, hi1]
        have hstep : decode_alias_loop iter none s = decode_alias_loop iter1 (some i1) s := by
          unfold decode_alias_loop
          conv_lhs => rw [loop]
          dsimp only; rw [hbody]; erw [Std.bind_ok]
        have hdn_eq :
            decodeNat ((none : Option Std.U8).map (·.val)) ((c :: rest).map (·.val)) (s.val.map (·.val)) =
            decodeNat ((some i1).map (·.val)) (rest.map (·.val)) (s.val.map (·.val)) := by
          simp only [Option.map_none, Option.map_some, List.map_cons, decodeNat, h43, and_self, ↓reduceIte]
          have hsh : i1.val = (c.val - 43) <<< 6 := by rw [hi1v, hiv]; rfl
          rw [hsh]
        rw [hstep, hdn_eq]
        exact ih iter1 (some i1) s hview1
          (by simp only [List.length_cons] at hlen; omega)
          (fun h => hbad_ctx (by rwa [hdn_eq]))
          (fun acc h => hok_ctx acc (by rwa [hdn_eq]))
      · by_cases h48 : 48 ≤ c.val ∧ c.val ≤ 126
        · obtain ⟨s1, hpush, hs1_val⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp
            (alloc.vec.Vec.push_spec s c hpush_bound)
          have hbody : decode_alias_loop.body iter none s =
              ok (ControlFlow.cont (iter1, none, s1)) := by
            unfold decode_alias_loop.body
            simp only [hnext_eq, bind_ok, uncurry_apply_pair]
            split_ifs
            all_goals first | (exfalso; scalar_tac) | simp [hpush]
          have hstep : decode_alias_loop iter none s = decode_alias_loop iter1 none s1 := by
            unfold decode_alias_loop
            conv_lhs => rw [loop]
            dsimp only; rw [hbody]; erw [Std.bind_ok]
          have hdn_eq :
              decodeNat ((none : Option Std.U8).map (·.val)) ((c :: rest).map (·.val)) (s.val.map (·.val)) =
              decodeNat ((none : Option Std.U8).map (·.val)) (rest.map (·.val)) (s1.val.map (·.val)) := by
            simp only [Option.map_none, List.map_cons, decodeNat, h43, h48, and_self, ↓reduceIte,
              hs1_val, List.map_append, List.map_nil]
          rw [hstep, hdn_eq]
          exact ih iter1 none s1 hview1
            (by rw [hs1_val]; simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega)
            (fun h => hbad_ctx (by rwa [hdn_eq]))
            (fun acc h => hok_ctx acc (by rwa [hdn_eq]))
        · have hdn : decodeNat ((none : Option Std.U8).map (·.val)) ((c :: rest).map (·.val)) (s.val.map (·.val)) = none := by
            simp only [Option.map_none, List.map_cons, decodeNat, h43, h48, ↓reduceIte]
          obtain ⟨hctx, hdet⟩ := hbad_ctx hdn
          obtain ⟨e, hdone, hroot, hdetail⟩ := bad_encoding_done root detail hmsg hctx hdet
            (toStr "keystore2/src/legacy_blob.rs:355: could not decode filename.")
          have hbody : decode_alias_loop.body iter none s =
              ok (ControlFlow.done (core.result.Result.Err e)) := by
            unfold decode_alias_loop.body
            simp only [hnext_eq, bind_ok, uncurry_apply_pair]
            split_ifs
            all_goals first | (exfalso; scalar_tac) | exact hdone
          have hloop : decode_alias_loop iter none s = ok (core.result.Result.Err e) := by
            unfold decode_alias_loop
            rw [loop]; dsimp only; rw [hbody]; erw [Std.bind_ok]
          exact Keystore2Verify.SpecStyle.spec_of_ok hloop ⟨hroot, Or.inl ⟨hdn, hdetail⟩⟩

/-- **Spec theorem for `keystore2::legacy_blob::{keystore2::legacy_blob::LegacyBlobLoader}::decode_alias`**

conditional: the pure decoder `decodeNat` runs on the bytes of the alias `nm`.
If it rejects them (the alias is not in the encoding of `encode_alias`), `decode_alias` returns an
error whose root cause is a `legacy_blob::Error` (class `other`); through the finer observation
`detail` it is `legacy_blob::Error::BadEncoding`.
If it accepts them with the decoded bytes `acc` and these are valid UTF-8, `decode_alias` returns
the decoded string, whose bytes are `acc`.
If it accepts them but the decoded bytes are not valid UTF-8, `decode_alias` returns an error whose
root cause is a `FromUtf8Error` (class `other`); through `detail` it is a `FromUtf8Error`.
`decode_alias` reverses `encode_alias`: on the encoding of the bytes of a text `a` (`encodeAlias`,
the bytes that the contract for `encode_alias` gives), `decodeNat` accepts the bytes with the bytes
of `a`, and `decode_alias` returns `Ok a`; the round trip is stated for an alias whose bytes,
doubled, are at most `isize::MAX` (the bound of the vector of decoded bytes, idealisation I5).
Hypotheses: the assumptions about the byte iterator of a string and the message assumptions.
Only when `decodeNat` rejects the bytes: the assumption `ResultContextAssumption` about `context`
for a `legacy_blob::Error` (`LegacyErrCtxSpec`, `LegacyErrDetailCtxSpec`). Only when it accepts
them: the assumption about `from_utf8` and the assumption `ResultContextAssumption` about `context`
for a `FromUtf8Error` (`Utf8ErrCtxSpec`, and `Utf8ErrDetailCtxSpec` when the bytes are not valid
UTF-8). The decoded bytes are pushed into a vector, which grows to at most double their number;
above `isize::MAX` bytes Rust panics with a capacity overflow, which the model does not represent
(idealisation I5).
Intent: the test `decode_encode_alias_test` of legacy_blob/tests.rs (the root cause of the error
downcasts to `Error::BadEncoding`).
Intent: the doc comment legacy_blob.rs:335-338 (the function fails on an invalid encoding, and on a
valid one whose result is not valid UTF-8) and the test `decode_encode_alias_test`
(legacy_blob/tests.rs:45: the encoded alias decodes to `Ok` of the alias).
Intent: the test `decode_encode_alias_test` of legacy_blob/tests.rs (the root cause of the error
downcasts to `FromUtf8Error`).
Intent: the test `decode_encode_alias_test` (legacy_blob/tests.rs:30-77: "Any valid UTF-8 string
should be en- and decoded without loss") and the doc comment legacy_blob.rs:335-338 ("This
function reverses the encoding described in `encode_alias`"). -/
@[step]
theorem decode_alias_spec (nm : Str) (root : anyhow.Error → ErrRoot)
    (view : StrBytesIter → List Std.U8)
    (hbytes : StrBytesSpec view) (hnext : BytesNextSpec view) (hmsg : MessageSpecs)
    (detail : anyhow.Error → ExternalsMore.ErrDetail)
    (hctx : decodeNat none (nm.val.map (·.val)) [] = none → LegacyErrCtxSpec root String)
    (hdet : decodeNat none (nm.val.map (·.val)) [] = none →
      LegacyErrDetailCtxSpec detail String)
    (hutf : ∀ acc, decodeNat none (nm.val.map (·.val)) [] = some acc → StringFromUtf8Spec)
    (hctxu : ∀ acc, decodeNat none (nm.val.map (·.val)) [] = some acc →
      Utf8ErrCtxSpec root String)
    (hdetu : ∀ acc, decodeNat none (nm.val.map (·.val)) [] = some acc →
      (¬ ∃ s, (utf8Bytes s).map (·.val) = acc) → Utf8ErrDetailCtxSpec detail String) :
    decode_alias nm ⦃ (result : core.result.Result String anyhow.Error) =>
      match result with
      | .Ok s => ∃ acc, decodeNat none (nm.val.map (·.val)) [] = some acc ∧
          (utf8Bytes s).map (·.val) = acc ∧
          ∀ a, nm.val = encodeAlias (utf8Bytes a) → 2 * nm.val.length ≤ Std.Isize.max →
            s = a
      | .Err e => root e = ErrRoot.other ∧
          ((decodeNat none (nm.val.map (·.val)) [] = none ∧
              detail e = .legacy legacy_blob.Error.BadEncoding) ∨
            ∃ acc, decodeNat none (nm.val.map (·.val)) [] = some acc ∧
              (¬ ∃ s, (utf8Bytes s).map (·.val) = acc) ∧ ∃ u, detail e = .utf8 u) ⦄ := by
  obtain ⟨it, hit, hview⟩ := hbytes nm
  have hlen : (alloc.vec.Vec.new Std.U8).val.length + nm.val.length ≤ Std.Usize.max := by
    have h0 : (alloc.vec.Vec.new Std.U8).val.length = 0 := rfl
    have hnm : nm.val.length ≤ Std.Usize.max := nm.property
    omega
  have hrun := decode_alias_loop_run root detail view hnext hmsg nm.val it none
    (alloc.vec.Vec.new Std.U8) hview hlen
    (fun h => ⟨hctx h, hdet h⟩)
    (fun acc h => ⟨hutf acc h, hctxu acc h, hdetu acc h⟩)
  obtain ⟨res, hloop, hpost⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp hrun
  unfold decode_alias
  rw [hit]; erw [Std.bind_ok]
  refine Keystore2Verify.SpecStyle.spec_of_ok hloop ?_
  cases res with
  | Err e => exact hpost
  | Ok str =>
    obtain ⟨acc, hdn, hstr_acc⟩ := hpost
    refine ⟨acc, hdn, hstr_acc, fun a hnm_enc _ => ?_⟩
    have hdn_enc := decodeNat_encodeAlias (utf8Bytes a) []
    rw [← hnm_enc] at hdn_enc
    simp only [List.nil_append] at hdn_enc
    change decodeNat none (nm.val.map (·.val)) [] = some acc at hdn
    rw [hdn_enc] at hdn
    have hacc : acc = (utf8Bytes a).map (·.val) := by simpa using hdn.symm
    rw [hacc] at hstr_acc
    exact utf8Bytes_map_val_inj hstr_acc

end keystore2.legacy_blob.LegacyBlobLoader
