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

namespace Keystore2Verify.SharedSecretNegotiation

section SharedSecretParticipant
open Aeneas Aeneas.Std Result keystore2
open shared_secret_negotiation
open Keystore2Verify.LegacyImporter
open SharedSecretParticipant.Insts

recall participant_eq_aidl (s t : String) :
    CoreCmpPartialEqSharedSecretParticipant.eq (.Aidl s) (.Aidl t) =
      alloc.string.String.Insts.CoreCmpPartialEqString.eq s t

recall participant_eq_hidl_pair (b : Bool) (p q : Std.Usize × Std.Usize) :
    CoreCmpPartialEqSharedSecretParticipant.eq (.Hidl b p) (.Hidl b q) =
      Pair.Insts.CoreCmpPartialEqPair.eq core.cmp.PartialEqUsize core.cmp.PartialEqUsize p q

recall participant_cmp_aidl (s t : String) :
    CoreCmpOrd.cmp (.Aidl s) (.Aidl t) = alloc.string.String.Insts.CoreCmpOrd.cmp s t

recall participant_cmp_hidl_pair (b c : Bool) (p q : Std.Usize × Std.Usize)
    (h : Bool.Insts.CoreCmpOrd.cmp b c = ok Ordering.eq) :
    CoreCmpOrd.cmp (.Hidl b p) (.Hidl c q) =
      Pair.Insts.CoreCmpOrd.cmp core.cmp.OrdUsize core.cmp.OrdUsize p q

end SharedSecretParticipant

end Keystore2Verify.SharedSecretNegotiation
