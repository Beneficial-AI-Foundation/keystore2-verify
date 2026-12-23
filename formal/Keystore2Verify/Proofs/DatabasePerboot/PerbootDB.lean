/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.DatabasePerboot
import Keystore2Verify.Proofs.DatabasePerboot.AuthTokenEntryWrap
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorems for `PerbootDB`

`PerbootDB` keeps the authentication tokens of the current boot in a set behind a `RwLock`. The
statements are for `default` and `new`, for `insert_auth_token_entry`, which replaces the entry
with the same id, and for `auth_tokens_len`, which counts the entries.

Source: "keystore2/src/database/perboot.rs"
-/

namespace keystore2.database.perboot.PerbootDB.Insts.CoreDefaultDefault
open Aeneas Aeneas.Std Result
open keystore2.std.sync.poison.rwlock
open Keystore2Verify Keystore2Verify.DatabasePerboot

/-- **Spec theorem for
`keystore2::database::perboot::{impl core::default::Default for
keystore2::database::perboot::PerbootDB}::default`**

conditional: `default` returns the database whose lock holds an empty token set and is unpoisoned
(both `RwLock::read` and `RwLock::write` succeed with `Ok`). `tokens` observes the set in a lock
and `elems` the entries of a set (`task` is the observation of the other value type of the shared
assumption). Hypotheses: the assumption about `RwLock::default`, whose conjunct at the token set
says that the lock holds an empty set and is unpoisoned when the hasher seed is available, and
that the hasher seed is available (Rust panics when the OS gives no random seed).
Intent: the test `find_auth_token_entry_returns_latest` (database/tests.rs:2522-2551): a database
made with `PerbootDB::new()` (database/tests.rs:57) counts exactly the three tokens inserted into
it. -/
@[step]
theorem default_spec
    (task : RwLock (Option (alloc.sync.Arc async_task.AsyncTask)) →
      Option (alloc.sync.Arc async_task.AsyncTask))
    (tokens : RwLock TokenSet → TokenSet) (elems : TokenSet → List AuthTokenEntryWrap)
    (hrw : ExternalsMore.RwLockDefaultSpec task tokens elems)
    (hseed : ExternalsMore.HasherSeeded) :
    «default» ⦃ (result : PerbootDB) =>
      ∃ rl, result = { auth_tokens := rl } ∧ elems (tokens rl) = [] ∧
        (∃ g, RwLock.read rl = ok (.Ok g)) ∧
        (∃ g, RwLock.write rl = ok (.Ok g)) ⦄ := by
  obtain ⟨rl, hrl, hempty, hread, hwrite⟩ := hrw.2 hseed
  unfold «default»
  step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hrl as ⟨rl', hrl'⟩
  subst hrl'
  exact ⟨rl', rfl, hempty, hread, hwrite⟩

end keystore2.database.perboot.PerbootDB.Insts.CoreDefaultDefault

namespace keystore2.database.perboot.PerbootDB
open Aeneas Aeneas.Std Result
open keystore2.std.sync.poison.rwlock
open keystore2.std.collections.hash.set
open keystore2.std.hash.random.RandomState.Insts
open Keystore2Verify.DatabasePerboot
open Aeneas.Std.core.result.Result renaming Ok → ROk

/-- **Spec theorem for
`keystore2::database::perboot::{keystore2::database::perboot::PerbootDB}::insert_auth_token_entry`**

boundary(RwLock::write, HashSet::replace): acquiring `self.auth_tokens` returns the write guard `g`.
The guard exposes the token set used for this replacement (database/perboot.rs:85-87).
`HashSet::replace` is left opaque by extraction, so the postcondition on the displaced entry `r.1`
and updated set `r.2` comes directly from its contract (`TokenReplaceSpec view`); the extracted
`insert_auth_token_entry` proves only the `RwLock::write`, `unwrap`, `RwLockWriteGuard::deref_mut`,
and `HashSet::replace` call returning `()`.
dropped write: `insert_auth_token_entry` replaces the entry with the same id in the token set
through the write guard; the translation discards the new set that `replace` returns (the
write-back through the guard is dropped), so later lock reads remain outside this statement
(idealisation I2). The returned set and displaced entry are observed before the guard drops. No
statement claims exclusive access or the release of the lock.
conditional: if taking the write lock gives a guard `g` and `HashSet::replace` on the set behind
`g` returns `ok r`, `insert_auth_token_entry` returns `ok ()` and `r` satisfies the replacement
characterization from `TokenReplaceSpec view`. Hypotheses: `TokenSetWriteDerefMutSpec held` (the
guard gives the set `held g`); the contract for opaque `HashSet::replace` (`TokenReplaceSpec view`);
`write` returns `ok (Ok g)`; `HashSet::replace` returns `ok r`.
Intent: doc comment database/perboot.rs:83-84 (add a token entry, replacing any with the same user
id, authenticator id and type); the function returns nothing. -/
@[step]
theorem insert_auth_token_entry_spec (self : PerbootDB) (entry : database.AuthTokenEntry)
    (held : RwLockWriteGuard TokenSet → TokenSet) (hdm : TokenSetWriteDerefMutSpec held)
    (view : TokenSet → AuthTokenId → Option AuthTokenEntryWrap)
    (replace : TokenReplaceSpec view)
    (g : RwLockWriteGuard TokenSet) (r : Option AuthTokenEntryWrap × TokenSet)
    (hw : RwLock.write self.auth_tokens = ok (ROk g))
    (hr : HashSet.replace AuthTokenEntryWrap.Insts.CoreCmpEq AuthTokenEntryWrap.Insts.CoreHashHash
      CoreHashBuildHasherDefaultHasher (held g) entry = ok r) :
    insert_auth_token_entry self entry ⦃ (result : Unit) =>
      r.1 = view (held g) (idOf entry.auth_token) ∧
      view r.2 (idOf entry.auth_token) = some entry ∧
      ∀ id, id ≠ idOf entry.auth_token → view r.2 id = view (held g) id ⦄ := by
  obtain ⟨back, hback, -⟩ := hdm g
  unfold insert_auth_token_entry
  step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hw as ⟨w, hw'⟩
  subst hw'
  step*
  injection rlwg_post with hg
  subst hg
  step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hback as ⟨hs, bk, hs_eq, _⟩
  subst hs_eq
  step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hr as ⟨r', hr'⟩
  subst hr'
  exact replace (held g) entry r'.1 r'.2 hr

/-- **Spec theorem for
`keystore2::database::perboot::{keystore2::database::perboot::PerbootDB}::auth_tokens_len`**

boundary(RwLock::read): conditional: if taking the read lock gives a guard `g`,
`auth_tokens_len` returns the number of entries of the set behind `g`. This is one read of the set
(idealisation I3): nothing relates it to the entries that `insert_auth_token_entry` stored.
Hypotheses: `TokenSetReadDerefSpec held` (the guard gives the set `held g`),
`TokenSetLenSpec elems`, and `read` returns `ok (Ok g)`.
Intent: doc comment database/perboot.rs:99 (how many auth tokens are tracked) and the test
`find_auth_token_entry_returns_latest` (database/tests.rs:2551, three entries give 3). -/
@[step]
theorem auth_tokens_len_spec (self : PerbootDB)
    (held : RwLockReadGuard TokenSet → TokenSet) (elems : TokenSet → List AuthTokenEntryWrap)
    (hd : TokenSetReadDerefSpec held) (hl : TokenSetLenSpec elems)
    (g : RwLockReadGuard TokenSet) (hr : RwLock.read self.auth_tokens = ok (ROk g)) :
    auth_tokens_len self ⦃ (result : Usize) =>
      result.val = (elems (held g)).length ⦄ := by
  obtain ⟨n, hn, hlen⟩ := hl (held g)
  unfold auth_tokens_len
  step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hr as ⟨w, hw'⟩
  subst hw'
  step*
  injection rlrg_post with hg
  subst hg
  step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr (hd g) as ⟨hs, hhs⟩
  subst hhs
  step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hn as ⟨n', hn'⟩
  subst hn'
  exact hlen

/-- **Spec theorem for
`keystore2::database::perboot::{keystore2::database::perboot::PerbootDB}::new`**

boundary(RwLock::default): `RwLock::default` is left opaque by extraction, so the empty-set and
unpoisoned-lock postcondition comes from its contract (`ExternalsMore.RwLockDefaultSpec`), while
`PerbootDB::new` proves delegation to `PerbootDB::default`.
conditional: `new` returns a `PerbootDB` whose `auth_tokens` lock holds an empty token set and is
unpoisoned (both `RwLock::read` and `RwLock::write` succeed with `Ok`). `tokens` observes the set
in a lock and `elems` the entries of a set (`task` is the observation of the other value type of
the shared assumption). Hypotheses: `ExternalsMore.RwLockDefaultSpec` and
`ExternalsMore.HasherSeeded` (the OS random hasher seed is available).
Intent: database/perboot.rs:79-82 (`PerbootDB::new` constructs a new per-boot database via
`Default::default`) and database/tests.rs:57, 2522-2551 (a fresh `PerbootDB` starts empty). -/
@[step]
theorem new_spec
    (task : RwLock (Option (alloc.sync.Arc async_task.AsyncTask)) →
      Option (alloc.sync.Arc async_task.AsyncTask))
    (tokens : RwLock TokenSet → TokenSet) (elems : TokenSet → List AuthTokenEntryWrap)
    (hrw : Keystore2Verify.ExternalsMore.RwLockDefaultSpec task tokens elems)
    (hseed : Keystore2Verify.ExternalsMore.HasherSeeded) :
    new ⦃ (result : PerbootDB) =>
      ∃ rl, result = { auth_tokens := rl } ∧ elems (tokens rl) = [] ∧
        (∃ g, RwLock.read rl = ok (ROk g)) ∧
        (∃ g, RwLock.write rl = ok (ROk g)) ⦄ := by
  unfold new
  exact Insts.CoreDefaultDefault.default_spec task tokens elems hrw hseed

end keystore2.database.perboot.PerbootDB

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

/-- exact: `new` is the derived `default`. -/
theorem perboot_db_new : PerbootDB.new = perbootDefault := by
  rfl

end Keystore2Verify.DatabasePerboot
