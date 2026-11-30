import Keystore2Verify.Specs.Defs.Externals
import Keystore2Verify.Specs.Defs.ExternalsMore

/-!
# Definitions for the statements about `maintenance.rs`

The contract for `KeystoreDB::get_app_uids_affected_by_sid`, which the translation keeps opaque.
Nothing here is an axiom.
-/

namespace Keystore2Verify.Maintenance
open Aeneas Aeneas.Std Result keystore2

/-- Unproved assumption about keystore2 code: `KeystoreDB::get_app_uids_affected_by_sid`
(database.rs:3056-3123), over two observations of the database and the function `f`:
* `candidates db user`, the outcome of the first transaction (database.rs:3067-3094), one read:
  `some ks`, the key ids and namespaces (app uids) of the rows of `persistent.keyentry` with key
  type `Client`, domain `APP`, state `Live` and `namespace / 100000 = user`; `none` when that
  transaction fails;
* `bound db id sid`, the outcome of the transaction that reads the parameters of the key `id`
  (database.rs:3101-3112), one read per key: `some b` when it succeeds, with `b` true exactly when
  a parameter of the key is `UserSecureID(sid)`; `none` when it fails.
When the call returns `r`: if the first transaction fails, `r` is an error; otherwise, for fewer
than `usize::MAX` candidates, `r` is `Ok uids`, where `uids` has no duplicates and holds exactly
the app uids of the candidate keys whose parameter read succeeded and found `sid`. A failed
parameter read skips its key (the key may have been deleted meanwhile, database.rs:3097-3100).
The order of `uids` is not specified (it comes from a `HashSet`).
Intent: the AIDL doc comment keystore2/aidl/android/security/maintenance/
IKeystoreMaintenance.aidl:122-138; the doc comment database.rs:3056-3059; the test
`test_get_list_app_uids_for_sid` (database/tests.rs:2846).
Domain: runs that return whose first attempts are final, fewer than `usize::MAX` candidates;
call sites: maintenance.rs:399. -/
def GetAppUidsAffectedBySidAssumption {Err : Type}
    (candidates : database.KeystoreDB → utils.AndroidUserId →
      Option (List (Std.I64 × utils.AppUid)))
    (bound : database.KeystoreDB → Std.I64 → utils.SecureUserId → Option Bool)
    (f : database.KeystoreDB → utils.AndroidUserId → utils.SecureUserId →
      Result ((core.result.Result (alloc.vec.Vec utils.AppUid) Err) × database.KeystoreDB)) :
    Prop :=
  ∀ db user sid r db', f db user sid = ok (r, db') →
    (candidates db user = none → ∃ e, r = .Err e) ∧
    ∀ ks, candidates db user = some ks → ks.length ≤ Std.Usize.max →
      ∃ uids, r = .Ok uids ∧ uids.val.Nodup ∧
        ∀ u, u ∈ uids.val ↔ ∃ id, (id, u) ∈ ks ∧ bound db id sid = some true

/-- Unproved assumption about keystore2 code: `KeystoreDB::get_app_uids_affected_by_sid` (record
`ks2-ext-database-keystoredb-get-app-uids-affected-by-sid`), the contract
`GetAppUidsAffectedBySidAssumption` at the opaque function, for `anyhow::Error`.
Intent: IKeystoreMaintenance.aidl:122-138; database.rs:3056-3059; database/tests.rs:2846.
Domain: runs that return whose first attempts are final, fewer than `usize::MAX` candidates;
call sites: maintenance.rs:399. -/
def GetAppUidsAffectedBySidContract
    (candidates : database.KeystoreDB → utils.AndroidUserId →
      Option (List (Std.I64 × utils.AppUid)))
    (bound : database.KeystoreDB → Std.I64 → utils.SecureUserId → Option Bool) : Prop :=
  GetAppUidsAffectedBySidAssumption (Err := anyhow.Error) candidates bound
    database.KeystoreDB.get_app_uids_affected_by_sid

end Keystore2Verify.Maintenance
