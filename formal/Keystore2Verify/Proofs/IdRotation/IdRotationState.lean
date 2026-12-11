import Keystore2Verify.Specs.Defs.IdRotation

namespace Keystore2Verify.IdRotation
open Aeneas Aeneas.Std Result keystore2
open id_rotation.IdRotationState.Insts.CoreCloneClone renaming clone → stateClone
open id_rotation.IdRotationState renaming new → stateNew

/-- conditional: if cloning the path `self.timestamp_path` returns `pb`, `clone self` returns the
state `{ timestamp_path := pb }`, and `pb` has the same observation `view` as the path of `self`.
Hypotheses: the assumption about `PathBuf::clone` (`PathBufCloneSpec view`) and its outcome.
Intent: the derived `Clone` of `IdRotationState` (id_rotation.rs:37): the clone holds the same
path. -/
theorem id_rotation_state_clone {β : Type} (view : std.path.PathBuf → β)
    (hp : PathBufCloneSpec view) (self : id_rotation.IdRotationState) (pb : std.path.PathBuf)
    (h : std.path.PathBuf.Insts.CoreCloneClone.clone self.timestamp_path = ok pb) :
    stateClone self = ok { timestamp_path := pb } ∧ view pb = view self.timestamp_path := by
  sorry

/-- conditional: `new` never fails and returns the state whose path is the database path joined
with the file name `"timestamp"` (`TIMESTAMP_FILE_NAME`). No other state is kept. Hypotheses: the
assumptions about `Path::to_owned` and `PathBuf::push` with a `&str`, with the observations
`pview` and `view` of the bytes of paths.
Intent: doc comment id_rotation.rs:45 (the state holds the path to the timestamp file). -/
theorem id_rotation_state_new (keystore_db_path : std.path.Path)
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hown : LegacyBlob.PathToOwnedSpec pview view) (hjoin : LegacyBlob.PathBufPushStrSpec view) :
    ∃ p1, stateNew keystore_db_path = ok { timestamp_path := p1 } ∧
      view p1 = LegacyBlob.pathPush (pview keystore_db_path) (toStr "timestamp").val := by
  sorry

/-- conditional: `clone self` returns a state whose path has the same observation `view` as the
path of `self`. It never fails. Hypothesis: the assumption about `PathBuf::clone`
(`PathBufCloneSpec view`), for the observation `view` of paths that the model chooses. -/
theorem id_rotation_state_clone_view {β : Type} (view : std.path.PathBuf → β)
    (hp : PathBufCloneSpec view) (self : id_rotation.IdRotationState) :
    ∃ y, stateClone self = ok y ∧ view y.timestamp_path = view self.timestamp_path := by
  sorry
