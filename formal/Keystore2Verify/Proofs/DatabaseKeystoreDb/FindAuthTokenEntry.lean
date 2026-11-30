import Keystore2Verify.Specs.Defs.DatabaseKeystoreDb

namespace Keystore2Verify.DatabaseKeystoreDb
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open alloc.sync.Arc.Insts.CoreOpsDerefDeref renaming deref → arcDeref
open database.perboot.PerbootDB renaming find_auth_token_entry → findAuthTokenEntry
open core.ops.function renaming Fn → FnTrait

/-- conditional: the result is the result of the search for an entry that satisfies `p` in the
shared per-boot state. The database is not changed. Which entry the search finds is stated by
`find_auth_token_entry_newest`, from the contract for `PerbootDB::find_auth_token_entry`.
Hypothesis: `deref` of the shared state returns `pd`.
Intent: doc comment database.rs:3024 ("Find the newest auth token matching the given predicate"); the
tokens are kept in the per-boot state (the code database.rs:3029). -/
theorem find_auth_token_entry_search {F : Type _}
    (inst : FnTrait F database.AuthTokenEntry Bool)
    (self : database.KeystoreDB) (p : F) (pd : database.perboot.PerbootDB)
    (hderef : arcDeref alloc.alloc.Global self.perboot =
      ok pd) :
    database.KeystoreDB.find_auth_token_entry inst self p =
      findAuthTokenEntry inst pd p := by
  sorry

/-- conditional: when `find_auth_token_entry` returns `o`, `o` is `None` exactly when the predicate
returns `false` on every token of the per-boot state, and `o = Some x` means that `x` is a token on
which the predicate returns `true` and that no token on which it returns `true` has a later
`time_received` (tokens with the same time are allowed). Hypotheses: `deref` of the shared state
returns `pd`; the contract for `PerbootDB::find_auth_token_entry`, with the observation `tokens` of
the token set it reads; the call returns `o`.
Intent: doc comment database.rs:3024 ("Find the newest auth token matching the given predicate") and
the test `find_auth_token_entry_returns_latest` (database/tests.rs:2522-2555), where the token
inserted last is returned although other tokens have a later token timestamp. -/
theorem find_auth_token_entry_newest {F : Type}
    (inst : FnTrait F database.AuthTokenEntry Bool)
    (self : database.KeystoreDB) (p : F) (pd : database.perboot.PerbootDB)
    (tokens : database.perboot.PerbootDB → List database.AuthTokenEntry)
    (o : Option database.AuthTokenEntry)
    (hderef : arcDeref alloc.alloc.Global self.perboot = ok pd)
    (hfind : FindAuthTokenEntryContract tokens)
    (hres : database.KeystoreDB.find_auth_token_entry inst self p = ok o) :
    (o = none ↔ ∀ x ∈ tokens pd, inst.call p x = ok false) ∧
    ∀ x, o = some x → x ∈ tokens pd ∧ inst.call p x = ok true ∧
      ∀ y ∈ tokens pd, inst.call p y = ok true → y.time_received.val ≤ x.time_received.val := by
  sorry
