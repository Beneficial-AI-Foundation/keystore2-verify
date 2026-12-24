/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.ExternalsMore

/-!
# Definitions for the statements about `get_level_zero_key_km_and_strategy`
-/

namespace Keystore2Verify.BootLevelKeysMore
open Aeneas Aeneas.Std Result keystore2 Keystore2Verify.Externals
open android_hardware_security_keymint.aidl.android.hardware.security.keymint
open rustutils.android.system_properties renaming PropertyWatcherError → PropWatchErr

/-- The KeyMint device that the boot level code picks. The translation leaves it opaque. -/
abbrev KM : Type := raw_device.KeyMintDevice

/-- The security level and the strategy that `lookup_level_zero_km_and_strategy` reads from the
text `p` of the property `ro.keystore.boot_level_key.strategy`. The code splits the text at its
first `:`; the part before must be `TRUSTED_ENVIRONMENT` (the level 1 of SecurityLevel.aidl) or
`STRONGBOX` (2), and the part after `EARLY_BOOT_ONLY` or `MAX_USES_PER_BOOT`
(boot_level_keys.rs:64-85). Neither level name has a `:`, so the code accepts exactly the four
texts below, and any other text gives `none`. -/
def levelStrategyOf (p : String) :
    Option (SecurityLevel.SecurityLevel × boot_level_keys.DenyLaterStrategy) :=
  if p = "TRUSTED_ENVIRONMENT:EARLY_BOOT_ONLY" then some (1#i32, .EarlyBootOnly)
  else if p = "TRUSTED_ENVIRONMENT:MAX_USES_PER_BOOT" then some (1#i32, .MaxUsesPerBoot)
  else if p = "STRONGBOX:EARLY_BOOT_ONLY" then some (2#i32, .EarlyBootOnly)
  else if p = "STRONGBOX:MAX_USES_PER_BOOT" then some (2#i32, .MaxUsesPerBoot)
  else none

/-- Unproved assumption about keystore2 code: `lookup_level_zero_km_and_strategy`
(boot_level_keys.rs:55-89) (the shape of the contract, over a function parameter), over the
classifier `root`, the property read `read` and the result `f`. When the read of
`ro.keystore.boot_level_key.strategy` returns `x`, the call returns, and:
* an absent property gives `Ok(None)`;
* a text `p` gives `Ok(levelStrategyOf p)`: one of the four accepted texts gives its level and
  strategy, and any other text gives `Ok(None)`;
* a failed read gives an error whose root cause is of class `other`: the `PropertyWatcherError`,
  or the source of the two variants that have one in rustutils at android-17.0.0_r1
  (`BadNameError` holds a `NulError`, `BadCString` a `Utf8Error`, both `#[from]`), none of which
  is a classified type.
After the read the call splits and compares the text, logs (idealisation I6) and adds a context
message; none of these panics. Conversely, `system_properties::read(PROPERTY_NAME)` is the first
step of `lookup_level_zero_km_and_strategy` (boot_level_keys.rs:56-57), so returning `ok r` implies
the property read returned some `x`. Idealisation: allocation never fails.
Intent: the doc comment of `PROPERTY_NAME` (boot_level_keys.rs:48-52: the property, set at build
time, fixes the KeyMint device and the strategy; without it they are inferred by probing the
versions) and the log messages of the function (boot_level_keys.rs:62, 68, 75, 83: an absent or
malformed property is reported and the caller falls back to probing).
Domain: runs in which the property read returns and runs that return; call sites:
boot_level_keys.rs:92. -/
def LookupLevelZeroAssumption {Err : Type} (root : Err → ErrRoot)
    (read : Str → Result (core.result.Result (Option String) PropWatchErr))
    (f : Result (core.result.Result
      (Option (SecurityLevel.SecurityLevel × boot_level_keys.DenyLaterStrategy)) Err)) : Prop :=
  (∀ x, read boot_level_keys.PROPERTY_NAME = ok x → ∃ r, f = ok r ∧
    match x with
    | .Ok p => r = .Ok (p.bind levelStrategyOf)
    | .Err _ => ∃ e, r = .Err e ∧ root e = ErrRoot.other) ∧
  (∀ r, f = ok r → ∃ x, read boot_level_keys.PROPERTY_NAME = ok x)

/-- Unproved assumption about keystore2 code: `lookup_level_zero_km_and_strategy` (record
`ks2-ext-boot-level-keys-lookup-level-zero-km-and-strategy`), the contract
`LookupLevelZeroAssumption` at the opaque function, with the extracted property read
`rustutils::android::system_properties::read` (one read per statement, idealisation I3).
Intent: boot_level_keys.rs:48-52, 62, 68, 75, 83.
Domain: runs in which the property read returns; call sites: boot_level_keys.rs:92. -/
def LookupLevelZeroContract (root : anyhow.Error → ErrRoot) : Prop :=
  LookupLevelZeroAssumption root rustutils.android.system_properties.read
    boot_level_keys.lookup_level_zero_km_and_strategy

/-- The version in the hardware information that `get_keymint_device` returns to
`KeyMintDevice::get` (raw_device.rs:71-79). For native KeyMint, `connect_keymint` sets this
field from the interface version (globals.rs:254-256, 331-333). -/
noncomputable def keyMintHardwareVersion (sl : SecurityLevel.SecurityLevel) :
    Result (core.result.Result Std.I32 anyhow.Error) := do
  let r ← globals.get_keymint_device.{0} sl
  match r with
  | .Ok (_, info, _) => ok (.Ok info.versionNumber)
  | .Err e => ok (.Err e)

/-- Unproved assumption about keystore2 code: `KeyMintDevice::version` reads the stored
version of every device. A successful acquisition at `sl` stores exactly the version
in the hardware information returned by that lookup in the same call (idealisation I3).
The eager context message at raw_device.rs:72 uses the allocation assumption I5 on success too.
Intent: raw_device.rs:71-79 initializes the field from `hw_info.versionNumber` and :93-96 reads it.
Domain: every device and security level; call sites: boot_level_keys.rs:94, 98, 100, 103
(through `get_or_none`), 106; raw_device.rs:85, 265 (the upgrade method reads the version);
super_key.rs:906, 1026. -/
def KmVersionAssumption {D Err : Type} (storedVersion : D → Std.I32)
    (version : D → Result Std.I32)
    (hardwareVersion : SecurityLevel.SecurityLevel → Result (core.result.Result Std.I32 Err))
    (get : SecurityLevel.SecurityLevel → Result (core.result.Result D Err)) : Prop :=
  (∀ d, version d = ok (storedVersion d)) ∧
  ∀ sl v, hardwareVersion sl = ok (.Ok v) ↔
    ∃ d, get sl = ok (.Ok d) ∧ storedVersion d = v

/-- Unproved assumption about keystore2 code: the closed instance of `KmVersionAssumption`
for the projection `storedVersion` of the opaque device, the extracted getter (record
`ks2-ext-raw-device-keymintdevice-version`), and the acquisition that stores the version in the
returned hardware information.
The lookup and acquisition describe one call (I3). Allocation for its eager context message at
raw_device.rs:72 follows I5.
Intent: raw_device.rs:71-79, 93-96.
Domain: every device and security level; call sites: boot_level_keys.rs:94, 98, 100, 103
(through `get_or_none`), 106; raw_device.rs:85, 265 (the upgrade method reads the version);
super_key.rs:906, 1026. -/
def KmVersionContract (storedVersion : KM → Std.I32) : Prop :=
  KmVersionAssumption storedVersion raw_device.KeyMintDevice.version keyMintHardwareVersion
    raw_device.KeyMintDevice.get

/-- The root class of `Error::Km(ErrorCode::HARDWARE_TYPE_UNAVAILABLE)`; the code is -68 in
ErrorCode.aidl (fvs-harness/aidl/android_hardware_security_keymint/src/lib.rs:180). -/
def hwUnavailable : ErrRoot := ErrRoot.ks (error.Error.Km (-68)#i32)

/-- Unproved assumption about keystore2 code: `KeyMintDevice::get_or_none` (raw_device.rs:84-91)
(the shape of the contract, over function parameters), over the cause-chain predicate `walks`, the
classifier `root`, the call `get` and the function `getOrNone`. When `get sl` returns (one call per
statement, idealisation I3):
* `Ok(d)` gives `Ok(Some(d))`;
* an error `e` whose cause chain can be walked and whose root cause is
  `Error::Km(HARDWARE_TYPE_UNAVAILABLE)` gives `Ok(None)`;
* any other error `e` whose cause chain can be walked gives an error with the root cause of `e`,
  whose cause chain can be walked (the code returns `e`).
`root_cause` walks the cause chain, so an error whose chain cannot be walked is outside the
domain. The device type `D` and the error type `Err` are parameters of the shape only; the closed
contract fixes `KeyMintDevice` and `anyhow::Error`.
Intent: the doc comment raw_device.rs:82-83 (`None` if the error `HARDWARE_TYPE_UNAVAILABLE` is
returned) and the caller boot_level_keys.rs:103-110 (a device without StrongBox uses the TEE).
Domain: runs in which `get` returns, errors whose cause chain can be walked; call sites:
boot_level_keys.rs:103. -/
def KmGetOrNoneAssumption {D Err : Type} (walks : Err → Prop) (root : Err → ErrRoot)
    (get : SecurityLevel.SecurityLevel → Result (core.result.Result D Err))
    (getOrNone : SecurityLevel.SecurityLevel → Result (core.result.Result (Option D) Err)) :
    Prop :=
  (∀ sl d, get sl = ok (.Ok d) → getOrNone sl = ok (.Ok (some d))) ∧
  (∀ sl e, get sl = ok (.Err e) → walks e → root e = hwUnavailable →
    getOrNone sl = ok (.Ok none)) ∧
  (∀ sl e, get sl = ok (.Err e) → walks e → root e ≠ hwUnavailable →
    ∃ e', getOrNone sl = ok (.Err e') ∧ walks e' ∧ root e' = root e)

/-- Unproved assumption about keystore2 code: `KeyMintDevice::get_or_none` (record
`ks2-ext-raw-device-keymintdevice-get-or-none`), the contract `KmGetOrNoneAssumption` at the opaque
function, over the extracted `KeyMintDevice::get`.
Intent: raw_device.rs:82-83; boot_level_keys.rs:103-110.
Domain: runs in which `get` returns, errors whose cause chain can be walked; call sites:
boot_level_keys.rs:103. -/
def KmGetOrNoneContract (walks : anyhow.Error → Prop) (root : anyhow.Error → ErrRoot) : Prop :=
  KmGetOrNoneAssumption walks root raw_device.KeyMintDevice.get
    raw_device.KeyMintDevice.get_or_none

/-- The property `p` gives `(level, strategy)`, and `KeyMintDevice::get(level)` gives `device`. -/
def LevelZeroFromProperty (property : core.result.Result (Option String) PropWatchErr)
    (device : KM) (strategy : boot_level_keys.DenyLaterStrategy) : Prop :=
  ∃ p level, property = .Ok (some p) ∧
    levelStrategyOf p = some (level, strategy) ∧
    raw_device.KeyMintDevice.get level = ok (.Ok device)

/-- The property gives no level, and the TEE device `tee` is acquired with the version `i`. -/
def LevelZeroTeeProbed (property : core.result.Result (Option String) PropWatchErr) (tee : KM)
    (i : Std.I32) : Prop :=
  ∃ p sl, property = .Ok p ∧ p.bind levelStrategyOf = none ∧
    SecurityLevel.SecurityLevel.TRUSTED_ENVIRONMENT = ok sl ∧
    raw_device.KeyMintDevice.get sl = ok (.Ok tee) ∧ raw_device.KeyMintDevice.version tee = ok i

/-- The TEE device `tee` is older than 41, and `SecurityLevel::STRONGBOX` gives the level `sl2`. -/
def LevelZeroStrongBoxAsked (property : core.result.Result (Option String) PropWatchErr)
    (tee : KM) (sl2 : SecurityLevel.SecurityLevel) : Prop :=
  ∃ i, LevelZeroTeeProbed property tee i ∧ i.val < 41 ∧
    SecurityLevel.SecurityLevel.STRONGBOX = ok sl2

end Keystore2Verify.BootLevelKeysMore
