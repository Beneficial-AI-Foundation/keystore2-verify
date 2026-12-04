import Keystore2Verify.Specs.Defs.MetricsStore

namespace Keystore2Verify.MetricsStore
open Aeneas Aeneas.Std Result keystore2
open android_security_metrics.aidl.android.security.metrics
open std.sync.poison.mutex
open std.sync.poison.mutex.Mutex.Insts.CoreDefaultDefault renaming default → mutexDefault
open std.collections.hash.map.HashMapKVSGlobal.Insts renaming CoreDefaultDefault → hashMapDefault
open std.hash.random.RandomState.Insts renaming CoreDefaultDefault → randomStateDefault
open metrics_store.MetricsStore.Insts.CoreDefaultDefault renaming default → metricsStoreDefault

/-- conditional: the derived `default` of `MetricsStore` returns the store whose mutex holds an
empty map of maps. `ents` observes the entries of the outer map and `held` the value in the
mutex (`users` and `userElems` are the observations of the other value type of the shared
assumption). Hypotheses: the assumption about `Mutex::default`, whose conjunct at this map type
says that the mutex holds an empty map when the hasher seed is available, and that the hasher seed
is available.
Intent: the doc comment of `MetricsStore` (metrics_store.rs:84-93): the store counts the atoms
inserted into it, so a new store holds no atom. -/
theorem MetricsStore_default_ok
    (users : Mutex ExternalsMore.UserIdSet → ExternalsMore.UserIdSet)
    (userElems : ExternalsMore.UserIdSet → List utils.AndroidUserId)
    (held : Mutex AtomStore → AtomStore) (ents : AtomStore → List (Std.I32 × AtomMap))
    (hheld : ExternalsMore.MutexDefaultSpec users userElems held ents)
    (hseed : ExternalsMore.HasherSeeded) :
    ∃ m, metricsStoreDefault = ok { metrics_store := m } ∧ ents (held m) = [] := by
  sorry

end Keystore2Verify.MetricsStore
