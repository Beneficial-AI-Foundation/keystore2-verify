import Keystore2Verify.Specs.Defs.DatabaseKeystoreDb

namespace Keystore2Verify.DatabaseKeystoreDb
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open alloc.sync.Arc.Insts.CoreOpsDerefDeref renaming deref → arcDeref
open core.ops.function renaming Fn → FnTrait

/-- boundary(Arc::deref): the statement pins the per-boot state `pd` behind the shared `Arc` of the
database (the model shows no contents of an `Arc`); the token set in it is process-wide state that
the statement reads through `tokens` (one read, idealisation I3).
conditional: when the predicate returns a `Bool` on every token of the per-boot state,
`find_auth_token_entry` returns some `o`; `o` is `None` exactly when the predicate returns `false`
on every token of the per-boot state, and `o = Some x` means that `x` is a token on which the
predicate returns `true` and that no token on which it returns `true` has a later `time_received`
(tokens with the same time are allowed). Hypotheses: `deref` of the shared state returns `pd`; the
predicate is one that keystore2 passes (`AuthTokenPredicate`: it reads fields of the entry only, so
a clone gives the same answer); the contract for `PerbootDB::find_auth_token_entry`, with the
observation `tokens` of the token set it reads; the predicate returns a `Bool` on every token of
`tokens pd`.
Intent: doc comment database.rs:3024 ("Find the newest auth token matching the given predicate") and
the test `find_auth_token_entry_returns_latest` (database/tests.rs:2522-2555), where the token
inserted last is returned although other tokens have a later token timestamp. -/
theorem find_auth_token_entry_newest {F : Type}
    (inst : FnTrait F database.AuthTokenEntry Bool)
    (self : database.KeystoreDB) (p : F) (pd : database.perboot.PerbootDB)
    (tokens : database.perboot.PerbootDB → List database.AuthTokenEntry)
    (hp : AuthTokenPredicate inst)
    (hderef : arcDeref alloc.alloc.Global self.perboot = ok pd)
    (hfind : FindAuthTokenEntryContract tokens)
    (htot : ∀ x ∈ tokens pd, ∃ b, inst.call p x = ok b) :
    ∃ o, database.KeystoreDB.find_auth_token_entry inst self p = ok o ∧
      (o = none ↔ ∀ x ∈ tokens pd, inst.call p x = ok false) ∧
      ∀ x, o = some x → x ∈ tokens pd ∧ inst.call p x = ok true ∧
        ∀ y ∈ tokens pd, inst.call p y = ok true → y.time_received.val ≤ x.time_received.val := by
  sorry
