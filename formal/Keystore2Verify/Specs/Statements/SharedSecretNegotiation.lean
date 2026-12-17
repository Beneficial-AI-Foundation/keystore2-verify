import Keystore2Verify.Proofs.SharedSecretNegotiation.SharedSecretParticipant

namespace keystore2.shared_secret_negotiation.SharedSecretParticipant.Insts.CoreCloneClone
open Aeneas Aeneas.Std Result
open Keystore2Verify.LegacyImporter

recall clone_spec (self : SharedSecretParticipant)
    (hs : ∀ s, self = .Aidl s → StringCloneSpec) :
    clone self ⦃ (result : SharedSecretParticipant) =>
      result = self ⦄

end keystore2.shared_secret_negotiation.SharedSecretParticipant.Insts.CoreCloneClone

namespace keystore2.shared_secret_negotiation.SharedSecretParticipant.Insts.CoreCmpPartialEqSharedSecretParticipant
open Aeneas Aeneas.Std Result
open Keystore2Verify.LegacyImporter Keystore2Verify.SharedSecretNegotiation

recall eq_spec (self other : SharedSecretParticipant)
    (hs : ∀ s t, self = .Aidl s → other = .Aidl t → StringEqSpec)
    (hp : ∀ b p q, self = .Hidl b p → other = .Hidl b q → PairEqSpec) :
    eq self other ⦃ (result : Bool) =>
      (result = true ↔ self = other) ⦄

end keystore2.shared_secret_negotiation.SharedSecretParticipant.Insts.CoreCmpPartialEqSharedSecretParticipant

namespace keystore2.shared_secret_negotiation.SharedSecretParticipant.Insts.CoreCmpOrd
open Aeneas Aeneas.Std Result
open Keystore2Verify.LegacyImporter Keystore2Verify.SharedSecretNegotiation

recall cmp_spec (self other : SharedSecretParticipant)
    (hs : ∀ s t, self = .Aidl s → other = .Aidl t → StringCmpSpec)
    (hb : ∀ b p c q, self = .Hidl b p → other = .Hidl c q → BoolCmpSpec)
    (hp : ∀ b p q, self = .Hidl b p → other = .Hidl b q → PairCmpSpec) :
    cmp self other ⦃ (result : Ordering) =>
      result = participantOrd self other ⦄

end keystore2.shared_secret_negotiation.SharedSecretParticipant.Insts.CoreCmpOrd

namespace keystore2.shared_secret_negotiation.SharedSecretParticipant.Insts.CoreCmpPartialOrdSharedSecretParticipant
open Aeneas Aeneas.Std Result

recall partial_cmp_spec (self other : SharedSecretParticipant)
    (h : CoreCmpOrd.cmp self other ⦃ fun _ => True ⦄) :
    partial_cmp self other ⦃ (result : Option Ordering) =>
      ∃ o, CoreCmpOrd.cmp self other = ok o ∧ result = some o ⦄

end keystore2.shared_secret_negotiation.SharedSecretParticipant.Insts.CoreCmpPartialOrdSharedSecretParticipant

namespace keystore2.shared_secret_negotiation.SharedSecretParticipant.Insts.CoreFmtDisplay
open Aeneas Aeneas.Std Result

recall fmt_spec (self : SharedSecretParticipant) (f : core.fmt.Formatter) :
    fmt self f ⦃ (_ : core.result.Result Unit core.fmt.Error × core.fmt.Formatter) =>
      True ⦄

end keystore2.shared_secret_negotiation.SharedSecretParticipant.Insts.CoreFmtDisplay
