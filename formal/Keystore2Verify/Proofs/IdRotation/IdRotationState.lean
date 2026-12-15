import Keystore2Verify.Specs.Defs.IdRotation

/-!
# Spec theorems for `keystore2::id_rotation::IdRotationState`

`IdRotationState` holds the path to the timestamp file. `new` builds the state from the path of the
database, and `clone` (derived) copies the path.

Source: "keystore2/src/id_rotation.rs"
-/

namespace keystore2.id_rotation.IdRotationState.Insts.CoreCloneClone
open Aeneas Aeneas.Std Result
open Keystore2Verify.IdRotation

/-- **Spec theorem for `keystore2::id_rotation::{impl core::clone::Clone for keystore2::id_rotation::IdRotationState}::clone`**

conditional: `clone self` never fails. It returns the state `{ timestamp_path := pb }`, where `pb`
is the result of cloning the path `self.timestamp_path`, and `pb` has the same observation `view`
as the path of `self`. Hypothesis: the assumption about `PathBuf::clone`
(`PathBufCloneSpec view`), for the observation `view` of paths that the model chooses.
Intent: the derived `Clone` of `IdRotationState` (id_rotation.rs:37): the clone holds the same
path. -/
@[step]
theorem clone_spec {β : Type} (view : std.path.PathBuf → β) (hp : PathBufCloneSpec view)
    (self : IdRotationState) :
    clone self ⦃ (result : IdRotationState) =>
      ∃ pb, result = { timestamp_path := pb } ∧
        std.path.PathBuf.Insts.CoreCloneClone.clone self.timestamp_path = ok pb ∧
        view pb = view self.timestamp_path ⦄ := by
  obtain ⟨pb, hpb, hview⟩ := hp self.timestamp_path
  unfold clone
  simp [hpb, hview]

end keystore2.id_rotation.IdRotationState.Insts.CoreCloneClone

namespace keystore2.id_rotation.IdRotationState
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.IdRotation

/-- **Spec theorem for `keystore2::id_rotation::{keystore2::id_rotation::IdRotationState}::new`**

conditional: `new` never fails and returns the state whose path is the database path joined
with the file name `"timestamp"` (`TIMESTAMP_FILE_NAME`). No other state is kept. Hypotheses: the
assumptions about `Path::to_owned` and `PathBuf::push` with a `&str`, with the observations
`pview` and `view` of the bytes of paths.
Intent: doc comment id_rotation.rs:45 (the state holds the path to the timestamp file). -/
@[step]
theorem new_spec (keystore_db_path : std.path.Path)
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hown : LegacyBlob.PathToOwnedSpec pview view) (hjoin : LegacyBlob.PathBufPushStrSpec view) :
    new keystore_db_path ⦃ (result : IdRotationState) =>
      ∃ p1, result = { timestamp_path := p1 } ∧
        view p1 = LegacyBlob.pathPush (pview keystore_db_path) (toStr "timestamp").val ⦄ := by
  obtain ⟨p0, hp0, hv0⟩ := hown keystore_db_path
  obtain ⟨p1, hp1, hv1⟩ := hjoin p0 id_rotation.TIMESTAMP_FILE_NAME
  have hts : id_rotation.TIMESTAMP_FILE_NAME = toStr "timestamp" := by
    unfold id_rotation.TIMESTAMP_FILE_NAME; rfl
  unfold new
  simp [hp0, hp1, hv1, hv0]
  rw [hts]

end keystore2.id_rotation.IdRotationState
