import Keystore2Verify.Specs.Defs.Externals
import Keystore2Verify.Specs.Defs.Globals

namespace Keystore2Verify.Entropy
open Aeneas Aeneas.Std Result keystore2
open android_hardware_security_keymint.aidl.android.hardware.security.keymint
open entropy.FeederInfo.Insts.CoreDefaultDefault renaming default → feederDefault
open std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault
  renaming default → hashMapDefault

/-- conditional: the default `FeederInfo` has an empty map `last_feed`. `ents` observes the entries
of the map. Hypotheses: the assumption about `HashMap::default`, and that the hasher seed is
available.
Intent: the feeder (entropy.rs:46-49) feeds a security level with no entry in `last_feed`, so
at the start every level is fed at its first call. -/
theorem feeder_info_default
    (ents : std.collections.hash.map.HashMap SecurityLevel.SecurityLevel std.time.Instant
      std.hash.random.RandomState alloc.alloc.Global →
      List (SecurityLevel.SecurityLevel × std.time.Instant))
    (hdef : Globals.HashMapDefaultAssumption ents
      (hashMapDefault SecurityLevel.SecurityLevel std.time.Instant
        std.hash.random.RandomState.Insts.CoreDefaultDefault))
    (hseed : ExternalsMore.HasherSeeded) :
    ∃ hm, feederDefault = ok { last_feed := hm } ∧ ents hm = [] := by
  sorry
