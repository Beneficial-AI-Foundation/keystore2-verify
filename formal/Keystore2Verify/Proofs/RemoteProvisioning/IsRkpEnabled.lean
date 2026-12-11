import Keystore2Verify.Specs.Defs.RemoteProvisioning

namespace Keystore2Verify.RemoteProvisioning
open Aeneas Aeneas.Std Result keystore2
open remote_provisioning.RemProvState renaming is_rkp_enabled → isRkpEnabled
open rustutils.android.system_properties

/-- boundary(rustutils::android::system_properties::read): the statement pins the property name
`remote_provisioning.hostname` and the outcome of the read (one read, idealisation I3); the
property store is ambient state.
conditional: if the property `remote_provisioning.hostname` is set to the string `value`,
`is_rkp_enabled` returns `true` exactly when `value` is not empty. Hypotheses: the outcome of
`read` (the system property) and the assumption about `String::is_empty` (`StringIsEmptySpec`).
Intent: the body remote_provisioning.rs:66-72 (`Ok(Some(value)) => !value.is_empty()`) and its
caller remote_provisioning.rs:99-111: RKP is enabled when the hostname property is set to a
non-empty string. -/
theorem is_rkp_enabled_some (hie : StringIsEmptySpec) (self : remote_provisioning.RemProvState)
    (value : String)
    (hread : read (toStr "remote_provisioning.hostname") =
      ok (core.result.Result.Ok (some value) : core.result.Result _ PropertyWatcherError)) :
    isRkpEnabled self = ok (decide (value ≠ "")) := by
  sorry

/-- boundary(rustutils::android::system_properties::read): the statement pins the property name
`remote_provisioning.hostname` and the outcome of the read (one read, idealisation I3); the
property store is ambient state.
conditional: if the property `remote_provisioning.hostname` is not set, or cannot be read,
`is_rkp_enabled` returns `false`. Hypothesis: the outcome of `read`. -/
theorem is_rkp_enabled_none (self : remote_provisioning.RemProvState)
    (r : core.result.Result (Option String) PropertyWatcherError)
    (hread : read (toStr "remote_provisioning.hostname") = ok r)
    (hnone : r = .Ok none ∨ ∃ e, r = .Err e) :
    isRkpEnabled self = ok false := by
  sorry
