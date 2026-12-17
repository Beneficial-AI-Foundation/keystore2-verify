/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.DatabaseKeystoreDb
import Keystore2Verify.Proofs.Lemmas.SpecStyle
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorem for `keystore2::database::KeystoreDB::make_persistent_path`

`make_persistent_path` gives the SQLite `file:` URI of the persistent database
`persistent.sqlite` in the database directory.

Source: "keystore2/src/database.rs"
-/

namespace keystore2.database.KeystoreDB
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.DatabaseKeystoreDb

private theorem persistentUtf8Bytes_inj {s t : String}
    (h : ExternalsMore.utf8Bytes s = ExternalsMore.utf8Bytes t) : s = t := by
  unfold ExternalsMore.utf8Bytes at h
  have hf : Function.Injective (fun b : UInt8 => (⟨b.toBitVec⟩ : Std.U8)) := by
    intro a b hab
    exact UInt8.toBitVec_inj.mp (congrArg (fun x : Std.U8 => x.bv) hab)
  have he := (List.map_injective_iff.mpr hf) h
  apply String.toByteArray_inj.mp
  cases hs : s.toByteArray
  cases ht : t.toByteArray
  rw [hs, ht] at he
  simp only at he
  rw [Array.toList_inj.mp he]

private theorem persistentUtf8Lossy_length (bs : List Std.U8) :
    (LegacyBlob.utf8LossyBytes bs).length ≤ 3 * bs.length := by
  cases bs with
  | nil => simp [LegacyBlob.utf8LossyBytes]
  | cons b rest =>
    rw [LegacyBlob.utf8LossyBytes, List.length_append]
    let n := (LegacyBlob.utf8LossyUnit b.val (rest.getD 0 0#u8).val
      (rest.getD 1 0#u8).val (rest.getD 2 0#u8).val).2 - 1
    have hr := persistentUtf8Lossy_length (rest.drop n)
    dsimp only [n] at hr
    have hsplit := congrArg List.length (List.take_append_drop n rest)
    simp only [List.length_append, n] at hsplit
    split <;> simp only [List.length_cons, List.length_nil] at * <;> omega
termination_by bs.length
decreasing_by simp only [List.length_drop, List.length_cons]; omega

/-- **Spec theorem for
`keystore2::database::{keystore2::database::KeystoreDB}::make_persistent_path`**

conditional: `make_persistent_path` never returns an error. The result is `"file:"` followed by
a text `u`. When `db_root` joined with `persistent.sqlite` (`pathPush` covers an empty root and a
trailing `/`) is valid UTF-8, `u` is the text with the bytes of the joined path. When the joined
path is not valid UTF-8, the bytes of `u` are the lossy UTF-8 decoding of the joined path
(`LegacyBlob.utf8LossyBytes`: each valid character kept, each invalid sequence replaced by U+FFFD,
as `String::from_utf8_lossy` does), so at most 3 bytes for each byte of the joined path. For the
Unix root of the one byte `FF` the result is `file:\u{FFFD}/persistent.sqlite`.
Hypotheses: the assumptions about the external functions `str::to_owned`, `String::push_str`,
`Path::to_path_buf`, `PathBuf::push`, the dereference of `PathBuf`, `Path::to_string_lossy` and
the dereference of `Cow<str>`, with the observations `pview` and `view` of the bytes of paths.
Only for a joined path that is valid UTF-8 with the bytes of `u`: twice the bytes of the result
(`"file:"` and the path) are at most `isize::MAX` bytes (`push` grows the `PathBuf` of the root and
`push_str` the `String` to at least double their capacity, and above `isize::MAX` bytes Rust panics
with a capacity overflow, which the model does not represent, idealisation I5). Only for a joined
path that is not valid UTF-8: 4 bytes for each byte of the joined path fit in `isize::MAX` bytes
(the lossy conversion starts with a `String` of the length of the path and may double it twice,
and above `isize::MAX` bytes growing it panics with a capacity overflow, I5).
Intent: the code database.rs:1171-1180 and the constant `PERSISTENT_DB_FILENAME`
(database.rs:934): the database file is `persistent.sqlite` in the database directory, opened by
an SQLite `file:` URI.
Intent: the code database.rs:1171-1180 (`to_string_lossy` never fails, and its text is the file
name passed to SQLite) and the documentation of `Path::to_string_lossy` ("Any non-UTF-8 sequences
are replaced with U+FFFD REPLACEMENT CHARACTER"). -/
@[step]
theorem make_persistent_path_spec (db_root : std.path.Path)
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hto : StrToOwnedSpec) (hpush : StringPushStrSpec)
    (hpb : LegacyBlob.PathToPathBufSpec pview view) (hjoin : LegacyBlob.PathBufPushStrSpec view)
    (hder : LegacyBlob.PathBufDerefSpec pview view)
    (hlossy : LegacyBlob.PathToStringLossySpec pview)
    (hcow : LegacyBlob.CowStrDerefSpec)
    (hlen : ∀ u : String, ExternalsMore.utf8Bytes u = persistentSqlitePathBytes (pview db_root) →
      2 * ((ExternalsMore.utf8Bytes u).length + 5) ≤ Std.Isize.max)
    (hcap : ¬ LegacyBlob.ValidUtf8 (persistentSqlitePathBytes (pview db_root)) →
      4 * (persistentSqlitePathBytes (pview db_root)).length ≤ Std.Isize.max) :
    make_persistent_path db_root ⦃ (result : core.result.Result String anyhow.Error) =>
      match result with
      | .Ok s =>
          (∀ u : String, ExternalsMore.utf8Bytes u = persistentSqlitePathBytes (pview db_root) →
            s = "file:" ++ u) ∧
          (¬ LegacyBlob.ValidUtf8 (persistentSqlitePathBytes (pview db_root)) →
            ∃ u, s = "file:" ++ u ∧
              ExternalsMore.utf8Bytes u =
                LegacyBlob.utf8LossyBytes (persistentSqlitePathBytes (pview db_root)) ∧
              (ExternalsMore.utf8Bytes u).length ≤
                3 * (persistentSqlitePathBytes (pview db_root)).length)
      | .Err _ => False ⦄ := by
  have hpb_spec : std.path.Path.to_path_buf db_root
      ⦃ (buffer : std.path.PathBuf) => view buffer = pview db_root ⦄ :=
    Keystore2Verify.SpecStyle.spec_iff_ok.mpr (hpb db_root)
  have hjoin_spec : ∀ (buf : std.path.PathBuf),
      std.path.PathBuf.push (Shared0T.Insts.CoreConvertAsRef Str.Insts.CoreConvertAsRefPath)
        buf database.KeystoreDB.PERSISTENT_DB_FILENAME
        ⦃ (joined : std.path.PathBuf) =>
          view joined = LegacyBlob.pathPush (view buf)
            database.KeystoreDB.PERSISTENT_DB_FILENAME.val ⦄ := fun buf =>
    Keystore2Verify.SpecStyle.spec_iff_ok.mpr (hjoin buf database.KeystoreDB.PERSISTENT_DB_FILENAME)
  have hder_spec : ∀ (joined : std.path.PathBuf),
      std.path.PathBuf.Insts.CoreOpsDerefDerefPath.deref joined
        ⦃ (path : std.path.Path) => pview path = view joined ⦄ := fun joined =>
    Keystore2Verify.SpecStyle.spec_iff_ok.mpr (hder joined)
  have hsize : Std.Isize.max ≤ Std.Usize.max := by
    rcases System.Platform.numBits_eq with h | h <;>
      simp [Isize.max, Usize.max, Isize.numBits, Usize.numBits, h]
  unfold make_persistent_path
  step with hpb_spec as ⟨buffer, hvb⟩
  step with hjoin_spec buffer as ⟨joined, hvj⟩
  step as ⟨s0, hs0⟩
  subst hs0
  step with hder_spec joined as ⟨path, hvd⟩
  have hbytes : pview path = persistentSqlitePathBytes (pview db_root) := by
    rw [hvd, hvj, hvb]
    simp only [persistentSqlitePathBytes, database.KeystoreDB.PERSISTENT_DB_FILENAME]
  have hl := hlossy path
  by_cases hv : LegacyBlob.ValidUtf8 (persistentSqlitePathBytes (pview db_root))
  · obtain ⟨u, hu⟩ := hv
    change ExternalsMore.utf8Bytes u = _ at hu
    have hbound := hlen u hu
    have hfit : (pview path).length ≤ Std.Usize.max := by
      rw [hbytes, ← hu]
      omega
    obtain ⟨s, hs, hvs⟩ := hl.1 (by rw [hbytes]; exact ⟨u, hu⟩) hfit
    step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hs as ⟨c, hc⟩
    subst c
    step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr (hcow.1 s) as ⟨s1, hs1⟩
    subst s1
    step with Keystore2Verify.StepAdapters.string_push_str_spec hpush "file:" u s
      (hu.trans (hvs.trans hbytes).symm) as ⟨s2, hs2⟩
    subst s2
    exact ⟨fun v hv => congrArg ("file:" ++ ·) (persistentUtf8Bytes_inj (hu.trans hv.symm)),
      fun hn => False.elim (hn ⟨u, hu⟩)⟩
  · have hbound := hcap hv
    obtain ⟨u, hu, hbu⟩ := hl.2 (by simpa only [hbytes] using hv) (by rwa [hbytes])
    change ExternalsMore.utf8Bytes u = _ at hbu
    rw [hbytes] at hbu
    have hlu : (ExternalsMore.utf8Bytes u).length ≤
        3 * (persistentSqlitePathBytes (pview db_root)).length := by
      rw [hbu]
      exact persistentUtf8Lossy_length _
    have hfit : (LegacyBlob.utf8Bytes u).length ≤ Std.Usize.max := by
      change (ExternalsMore.utf8Bytes u).length ≤ Std.Usize.max
      omega
    obtain ⟨s, hs, hvs⟩ := hcow.2 u hfit
    step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hu as ⟨c, hc⟩
    subst c
    step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hs as ⟨s1, hs1⟩
    subst s1
    step with Keystore2Verify.StepAdapters.string_push_str_spec hpush "file:" u s hvs.symm
      as ⟨s2, hs2⟩
    subst s2
    exact ⟨fun v h => False.elim (hv ⟨v, h⟩), fun _ => ⟨u, rfl, hbu, hlu⟩⟩

end keystore2.database.KeystoreDB
