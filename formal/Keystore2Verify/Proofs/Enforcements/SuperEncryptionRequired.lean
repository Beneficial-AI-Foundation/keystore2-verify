import Keystore2Verify.Specs.Defs.Enforcements

/-!
# Spec theorem for `Enforcements::super_encryption_required`

`super_encryption_required` chooses the super encryption of a key from its key flags, its
domain and its key parameters.

Source: "keystore2/src/enforcements.rs"
-/

namespace keystore2.enforcements.Enforcements
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Enforcements
open android_system_keystore2.aidl.android.system.keystore2
open IKeystoreSecurityLevel renaming
  KEY_FLAG_AUTH_BOUND_WITHOUT_CRYPTOGRAPHIC_LSKF_BINDING → lskfFlag
open Domain.Domain renaming APP → domainApp
open Domain.Domain.Insts.CoreCmpPartialEqDomain renaming eq → domainEq
open super_key

/-! `superEncChoose isApp kps (0, None)` is the choice of the loop: see `Specs/Defs/Enforcements`.
`isApp` is the value that the comparison of the domain with `Domain::APP` returns. -/

/-- **Spec theorem for `keystore2::enforcements::{keystore2::enforcements::Enforcements}::super_encryption_required`**

boundary(KEY_FLAG_AUTH_BOUND_WITHOUT_CRYPTOGRAPHIC_LSKF_BINDING): the statement pins the value `k`
of the AIDL constant, which the translation keeps opaque (BD-118).
conditional: if the flags are `Some f` and `f` has a bit of the flag
`KEY_FLAG_AUTH_BOUND_WITHOUT_CRYPTOGRAPHIC_LSKF_BINDING` (whose constant is `k`),
`super_encryption_required` returns `SuperEncryptionType::None`, whatever the parameters. In the
Rust source this path returns before the parameters are read. Otherwise (the flags are `None`, or
`Some f` where `f &&& k` is 0), it returns the choice of the loop, where `isApp` is the value that
the comparison of the domain with `Domain::APP` returns. `MaxBootLevel(level)` has priority 3 and
gives `BootLevel(level as usize)`. `UnlockedDeviceRequired` has priority 2 and gives
`UnlockedDeviceRequired`, and `UserSecureID` has priority 1 and gives `CredentialEncrypted`, both
only when the domain is `APP`. Every other parameter has priority 0 and gives `None`. The first
parameter of the highest priority wins, and an empty list gives `None`. When no parameter is
`UnlockedDeviceRequired` or `UserSecureID`, the domain does not matter: the hypothesis on the
domain is empty and every `isApp` gives the same choice.
Hypotheses: if the flags are `Some f`, the constant of the flag is `k`; and only when the flag
bit is clear (or there are no flags) and some parameter is `UnlockedDeviceRequired` or
`UserSecureID`, the constant `Domain::APP` is `a` and the comparison of `domain` with `a` returns
`isApp`. In the Rust source these two calls run only for such a parameter.
Intent: the doc comment enforcements.rs:743 ("Given the set of key parameters and flags, check if
super encryption is required") and the loop enforcements.rs:748-778. -/
@[step]
theorem super_encryption_required_spec (domain : Domain.Domain)
    (key_parameters : Slice key_parameter.KeyParameter) (flags : Option Std.I32)
    (k : Std.I32) (a : Domain.Domain) (isApp : Bool)
    (hk : ∀ f, flags = some f → lskfFlag = ok k)
    (hdom : (∀ f, flags = some f → (f &&& k) = 0#i32) →
      (∃ kp ∈ key_parameters.val, DomainDependent kp.value) →
      domainApp = ok a ∧ domainEq domain a = ok isApp) :
    super_encryption_required domain key_parameters flags ⦃ (result : SuperEncryptionType) =>
      (∀ f, flags = some f → (f &&& k) ≠ 0#i32 → result = SuperEncryptionType.None) ∧
      ((∀ f, flags = some f → (f &&& k) = 0#i32) →
        result = superEncChoose isApp key_parameters.val (0, SuperEncryptionType.None)) ⦄ := by
  sorry

end keystore2.enforcements.Enforcements
