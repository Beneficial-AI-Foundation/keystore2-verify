import Keystore2Verify.Specs.Defs.RemoteProvisioning

namespace Keystore2Verify.RemoteProvisioning
open Aeneas Aeneas.Std Result keystore2
open android_hardware_security_keymint.aidl.android.hardware.security.keymint
open remote_provisioning.RemProvState.Insts.CoreDefaultDefault renaming default → provDefault
open remote_provisioning.RemProvState renaming new → provNew
open SecurityLevel.SecurityLevel.Insts.CoreDefaultDefault renaming default → levelDefault

/-- conditional: the derived `default` of `RemProvState` returns the state with the security level
0, `SecurityLevel::SOFTWARE`. Hypothesis: the assumption about `SecurityLevel::default`.
Intent: the derived `Default` of `RemProvState` (remote_provisioning.rs:43-46) and of the AIDL
enum `SecurityLevel`, whose default is the backing value 0, `SOFTWARE` (SecurityLevel.aidl). -/
theorem rem_prov_state_default (h : SecurityLevelDefaultSpec) :
    provDefault = ok { security_level := (0#i32 : SecurityLevel.SecurityLevel) } := by
  sorry

/-- exact: `RemProvState::new` never fails and keeps the security level. -/
theorem rem_prov_state_new (security_level : SecurityLevel.SecurityLevel) :
    provNew security_level = ok { security_level := security_level } := by
  sorry
