import Keystore2Verify.Specs.Defs.DatabasePerboot

namespace Keystore2Verify.DatabasePerboot
open Aeneas Aeneas.Std Result keystore2
open keystore2.std.sync.poison.rwlock
open keystore2.std.collections.hash.set
open database.perboot
open PerbootDB.Insts.CoreDefaultDefault renaming «default» → perbootDefault
open RwLock.Insts.CoreDefaultDefault renaming «default» → rwLockDefault
open RwLockWriteGuard.Insts.CoreOpsDerefDerefMut renaming deref_mut → guardDerefMut
open RwLockReadGuard.Insts.CoreOpsDerefDeref renaming deref → guardDeref
open keystore2.std.hash.random.RandomState.Insts
open keystore2.std.sync.poison
open std.hash.random
open Aeneas.Std.core.result.Result renaming Ok → ROk, Err → RErr

/-- conditional: `default` returns the database whose lock holds an empty token set. `tokens`
observes the set in a lock and `elems` the entries of a set (`task` is the observation of the other
value type of the shared assumption). Hypotheses: the assumption about `RwLock::default`, whose
conjunct at the token set says that the lock holds an empty set when the hasher seed is
available, and that the hasher seed is available (Rust panics when the OS gives no random seed).
Intent: the test `find_auth_token_entry_returns_latest` (database/tests.rs:2522-2551): a database
made with `PerbootDB::new()` (database/tests.rs:57) counts exactly the three tokens inserted into
it. -/
theorem perboot_db_default_ok
    (task : RwLock (Option (alloc.sync.Arc async_task.AsyncTask)) →
      Option (alloc.sync.Arc async_task.AsyncTask))
    (tokens : RwLock TokenSet → TokenSet) (elems : TokenSet → List AuthTokenEntryWrap)
    (hrw : ExternalsMore.RwLockDefaultSpec task tokens elems)
    (hseed : ExternalsMore.HasherSeeded) :
    ∃ rl, perbootDefault = ok { auth_tokens := rl } ∧ elems (tokens rl) = [] := by
  sorry

/-- conditional: if the default of the lock fails with `e`, `default` fails with `e`. Hypothesis:
that call returns `fail e`. -/
theorem perboot_db_default_fail (e : Error)
    (h : rwLockDefault (HashSetTSGlobal.Insts.CoreDefaultDefault AuthTokenEntryWrap
      CoreDefaultDefault) = fail e) :
    perbootDefault = fail e := by
  sorry

/-- exact: `new` is the derived `default`. -/
theorem perboot_db_new : PerbootDB.new = perbootDefault := by
  sorry

/-- boundary(RwLock::write): acquiring `self.auth_tokens` returns the write guard `g`.
The guard exposes the token set used for this replacement (database/perboot.rs:85-87).
dropped write: `insert_auth_token_entry` replaces the entry with the same id in the token set
through the write guard; the translation discards the new set that `replace` returns, so later lock reads remain outside this statement (idealisation I2). The returned set and
displaced entry are observed before the guard drops. No statement claims exclusive
access or the release of the lock.
conditional: if taking the write lock gives a guard `g` and `replace` on the set behind `g`
returns, `insert_auth_token_entry` returns `ok ()`. Hypotheses: `TokenSetWriteDerefMutSpec held`
(the guard gives the set `held g`); `write` returns `ok (Ok g)`; `replace` returns `ok r`.
Intent: doc comment database/perboot.rs:83-84 (add a token entry, replacing any with the same user
id, authenticator id and type); the function returns nothing. -/
theorem perboot_db_insert_auth_token_entry_ok (self : PerbootDB) (entry : database.AuthTokenEntry)
    (held : RwLockWriteGuard TokenSet → TokenSet) (hdm : TokenSetWriteDerefMutSpec held)
    (view : TokenSet → AuthTokenId → Option AuthTokenEntryWrap) (replace : TokenReplaceSpec view)
    (g : RwLockWriteGuard TokenSet) (r : Option AuthTokenEntryWrap × TokenSet)
    (hw : RwLock.write self.auth_tokens = ok (ROk g))
    (hr : HashSet.replace AuthTokenEntryWrap.Insts.CoreCmpEq AuthTokenEntryWrap.Insts.CoreHashHash
      CoreHashBuildHasherDefaultHasher (held g) entry = ok r) :
    PerbootDB.insert_auth_token_entry self entry = ok () ∧
      r.1 = view (held g) (idOf entry.auth_token) ∧
      view r.2 (idOf entry.auth_token) = some entry ∧
      ∀ id, id ≠ idOf entry.auth_token → view r.2 id = view (held g) id := by
  sorry

/-- dropped write: see `perboot_db_insert_auth_token_entry_ok`; on this path the write is not
reached.
conditional: if the write lock is poisoned, `insert_auth_token_entry` panics. This is the
`unwrap` on line 86 of the Rust source. Hypothesis: `write` returns `ok (Err p)`. -/
theorem perboot_db_insert_auth_token_entry_poisoned (self : PerbootDB)
    (entry : database.AuthTokenEntry) (p : PoisonError (RwLockWriteGuard TokenSet))
    (hw : RwLock.write self.auth_tokens = ok (RErr p)) :
    PerbootDB.insert_auth_token_entry self entry = fail Error.panic := by
  sorry

/-- dropped write: see `perboot_db_insert_auth_token_entry_ok`; on this path the write is not
reached.
conditional: if `write` fails with `e`, `insert_auth_token_entry` fails with `e`. Hypothesis:
`write` returns `fail e`. -/
theorem perboot_db_insert_auth_token_entry_write_fails (self : PerbootDB)
    (entry : database.AuthTokenEntry) (e : Error)
    (hw : RwLock.write self.auth_tokens = fail e) :
    PerbootDB.insert_auth_token_entry self entry = fail e := by
  sorry

/-- dropped write: see `perboot_db_insert_auth_token_entry_ok`.
conditional: if `write` gives a guard `g` and `replace` on the set behind `g` fails with `e`,
`insert_auth_token_entry` fails with `e`. Hypotheses: `TokenSetWriteDerefMutSpec held`; `write`
returns `ok (Ok g)`; `replace` returns `fail e`.
Intent: doc comment database/perboot.rs:83-84; `replace` (line 86) is the last step, and a panic
there is not caught. -/
theorem perboot_db_insert_auth_token_entry_replace_fails (self : PerbootDB)
    (entry : database.AuthTokenEntry) (held : RwLockWriteGuard TokenSet → TokenSet)
    (hdm : TokenSetWriteDerefMutSpec held) (g : RwLockWriteGuard TokenSet) (e : Error)
    (hw : RwLock.write self.auth_tokens = ok (ROk g))
    (hr : HashSet.replace AuthTokenEntryWrap.Insts.CoreCmpEq AuthTokenEntryWrap.Insts.CoreHashHash
      CoreHashBuildHasherDefaultHasher (held g) entry = fail e) :
    PerbootDB.insert_auth_token_entry self entry = fail e := by
  sorry

/-- boundary(RwLock::read): conditional: if taking the read lock gives a guard `g`,
`auth_tokens_len` returns the number of entries of the set behind `g`. This is one read of the set
(idealisation I3): nothing relates it to the entries that `insert_auth_token_entry` stored. Hypotheses: `TokenSetReadDerefSpec held`
(the guard gives the set `held g`), `TokenSetLenSpec elems`, and `read` returns `ok (Ok g)`.
Intent: doc comment database/perboot.rs:99 (how many auth tokens are tracked) and the test
`find_auth_token_entry_returns_latest` (database/tests.rs:2551, three entries give 3). -/
theorem perboot_db_auth_tokens_len_ok (self : PerbootDB)
    (held : RwLockReadGuard TokenSet → TokenSet) (elems : TokenSet → List AuthTokenEntryWrap)
    (hd : TokenSetReadDerefSpec held) (hl : TokenSetLenSpec elems)
    (g : RwLockReadGuard TokenSet) (hr : RwLock.read self.auth_tokens = ok (ROk g)) :
    ∃ n, PerbootDB.auth_tokens_len self = ok n ∧ n.val = (elems (held g)).length := by
  sorry

/-- conditional: if the read lock is poisoned, `auth_tokens_len` panics. This is the `unwrap` on
line 101 of the Rust source. Hypothesis: `read` returns `ok (Err p)`. -/
theorem perboot_db_auth_tokens_len_poisoned (self : PerbootDB)
    (p : PoisonError (RwLockReadGuard TokenSet))
    (hr : RwLock.read self.auth_tokens = ok (RErr p)) :
    PerbootDB.auth_tokens_len self = fail Error.panic := by
  sorry

/-- conditional: if `read` fails with `e`, `auth_tokens_len` fails with `e`. Hypothesis: `read`
returns `fail e`. -/
theorem perboot_db_auth_tokens_len_read_fails (self : PerbootDB) (e : Error)
    (hr : RwLock.read self.auth_tokens = fail e) :
    PerbootDB.auth_tokens_len self = fail e := by
  sorry

end Keystore2Verify.DatabasePerboot
