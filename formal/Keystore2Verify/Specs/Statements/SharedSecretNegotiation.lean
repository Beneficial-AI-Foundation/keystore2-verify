/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Proofs.SharedSecretNegotiation.SharedSecretParticipant

/-!
# Exported statements for `SharedSecretNegotiation`

The statements of `Proofs/SharedSecretNegotiation/`, restated with `recall`.
-/

namespace keystore2.shared_secret_negotiation.SharedSecretParticipant.Insts.CoreCloneClone
open Aeneas Aeneas.Std Result
open Keystore2Verify.LegacyImporter

recall clone_spec (self : SharedSecretParticipant)
    (hs : ∀ s, self = .Aidl s → StringCloneSpec) :
    clone self ⦃ (result : SharedSecretParticipant) =>
      result = self ⦄

/-- info: 'keystore2.shared_secret_negotiation.SharedSecretParticipant.Insts.CoreCloneClone.clone_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 alloc.string.String.Insts.CoreCloneClone.clone] -/
#guard_msgs (whitespace := lax) in
#print axioms clone_spec

end keystore2.shared_secret_negotiation.SharedSecretParticipant.Insts.CoreCloneClone

namespace keystore2.shared_secret_negotiation.SharedSecretParticipant.Insts
namespace CoreCmpPartialEqSharedSecretParticipant
open Aeneas Aeneas.Std Result
open Keystore2Verify.LegacyImporter Keystore2Verify.SharedSecretNegotiation

recall eq_spec (self other : SharedSecretParticipant)
    (hs : ∀ s t, self = .Aidl s → other = .Aidl t → StringEqSpec)
    (hp : ∀ b p q, self = .Hidl b p → other = .Hidl b q → PairEqSpec) :
    eq self other ⦃ (result : Bool) =>
      (result = true ↔ self = other) ⦄

/-- info: 'keystore2.shared_secret_negotiation.SharedSecretParticipant.Insts.CoreCmpPartialEqSharedSecretParticipant.eq_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Pair.Insts.CoreCmpPartialEqPair.eq,
 alloc.string.String.Insts.CoreCmpPartialEqString.eq] -/
#guard_msgs (whitespace := lax) in
#print axioms eq_spec

end CoreCmpPartialEqSharedSecretParticipant
end keystore2.shared_secret_negotiation.SharedSecretParticipant.Insts

namespace keystore2.shared_secret_negotiation.SharedSecretParticipant.Insts.CoreCmpOrd
open Aeneas Aeneas.Std Result
open Keystore2Verify.LegacyImporter Keystore2Verify.SharedSecretNegotiation

recall cmp_spec (self other : SharedSecretParticipant)
    (hs : ∀ s t, self = .Aidl s → other = .Aidl t → StringCmpSpec)
    (hb : ∀ b p c q, self = .Hidl b p → other = .Hidl c q → BoolCmpSpec)
    (hp : ∀ b p q, self = .Hidl b p → other = .Hidl b q → PairCmpSpec) :
    cmp self other ⦃ (result : Ordering) =>
      result = participantOrd self other ⦄

/-- info: 'keystore2.shared_secret_negotiation.SharedSecretParticipant.Insts.CoreCmpOrd.cmp_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Bool.Insts.CoreCmpOrd.cmp,
 Pair.Insts.CoreCmpOrd.cmp,
 alloc.string.String.Insts.CoreCmpOrd.cmp] -/
#guard_msgs (whitespace := lax) in
#print axioms cmp_spec

end keystore2.shared_secret_negotiation.SharedSecretParticipant.Insts.CoreCmpOrd

namespace keystore2.shared_secret_negotiation.SharedSecretParticipant.Insts
namespace CoreCmpPartialOrdSharedSecretParticipant
open Aeneas Aeneas.Std Result

recall partial_cmp_spec (self other : SharedSecretParticipant)
    (h : CoreCmpOrd.cmp self other ⦃ fun _ => True ⦄) :
    partial_cmp self other ⦃ (result : Option Ordering) =>
      ∃ o, CoreCmpOrd.cmp self other = ok o ∧ result = some o ⦄

/-- info: 'keystore2.shared_secret_negotiation.SharedSecretParticipant.Insts.CoreCmpPartialOrdSharedSecretParticipant.partial_cmp_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Bool.Insts.CoreCmpOrd.cmp,
 Pair.Insts.CoreCmpOrd.cmp,
 alloc.string.String.Insts.CoreCmpOrd.cmp] -/
#guard_msgs (whitespace := lax) in
#print axioms partial_cmp_spec

end CoreCmpPartialOrdSharedSecretParticipant
end keystore2.shared_secret_negotiation.SharedSecretParticipant.Insts

namespace keystore2.shared_secret_negotiation.SharedSecretParticipant.Insts.CoreFmtDisplay
open Aeneas Aeneas.Std Result

recall fmt_spec (self : SharedSecretParticipant) (f : core.fmt.Formatter) :
    fmt self f ⦃ (_ : core.result.Result Unit core.fmt.Error × core.fmt.Formatter) =>
      True ⦄

/-- info: 'keystore2.shared_secret_negotiation.SharedSecretParticipant.Insts.CoreFmtDisplay.fmt_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Shared0T.Insts.CoreFmtDisplay.fmt,
 Str.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 android_hardware_security_sharedsecret.aidl.android.hardware.security.sharedsecret.ISharedSecret.BpSharedSecret] -/
#guard_msgs (whitespace := lax) in
#print axioms fmt_spec

end keystore2.shared_secret_negotiation.SharedSecretParticipant.Insts.CoreFmtDisplay
