/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.Database
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorems for `CertificateInfo` and `BlobInfo`

`CertificateInfo` holds an optional certificate and an optional certificate chain, and
`BlobInfo` holds a blob with its metadata and the superseded blob. The statements cover the
derived `default` of `CertificateInfo`, its `take_cert` and `take_cert_chain`, and the
constructor `BlobInfo::new_with_superseded`.

Source: "keystore2/src/database.rs"
-/

namespace keystore2.database.CertificateInfo.Insts.CoreDefaultDefault
open Aeneas Aeneas.Std Result
open Keystore2Verify.Database

/-- **Spec theorem for
`keystore2::database::{impl core::default::Default for
keystore2::database::CertificateInfo}::default`**

conditional: `default` never fails and returns the value without certificate and without
certificate chain. Hypothesis: `OptionDefaultSpec` for the certificate. -/
@[step]
theorem default_spec (h : OptionDefaultSpec (alloc.vec.Vec Std.U8)) :
    default ⦃ (result : database.CertificateInfo) =>
      result = { cert := none, cert_chain := none } ⦄ := by
  unfold OptionDefaultSpec OptionDefaultAssumption
    Keystore2Verify.Globals.OptionDefaultAssumption at h
  have hopt :
      core.option.Option.Insts.CoreDefaultDefault.default
        (T := alloc.vec.Vec Std.U8) ⦃ r => r = none ⦄ :=
    Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr h
  unfold default
  step*

end keystore2.database.CertificateInfo.Insts.CoreDefaultDefault

namespace keystore2.database.CertificateInfo
open Aeneas Aeneas.Std Result

/-- **Spec theorem for `keystore2::database::{keystore2::database::CertificateInfo}::take_cert`**

exact: `take_cert` never fails. It returns the certificate and leaves `None` in its place.
The certificate chain does not change. -/
@[step]
theorem take_cert_spec (self : database.CertificateInfo) :
    take_cert self ⦃ (result : Option (alloc.vec.Vec Std.U8) × database.CertificateInfo) =>
      result = (self.cert, { self with cert := none }) ⦄ := by
  unfold take_cert
  step*

/-- **Spec theorem for
`keystore2::database::{keystore2::database::CertificateInfo}::take_cert_chain`**

exact: `take_cert_chain` never fails. It returns the certificate chain and leaves `None` in
its place. The certificate does not change. -/
@[step]
theorem take_cert_chain_spec (self : database.CertificateInfo) :
    take_cert_chain self ⦃ (result : Option (alloc.vec.Vec Std.U8) × database.CertificateInfo) =>
      result = (self.cert_chain, { self with cert_chain := none }) ⦄ := by
  unfold take_cert_chain
  step*

end keystore2.database.CertificateInfo

namespace keystore2.database.BlobInfo
open Aeneas Aeneas.Std Result

/-- **Spec theorem for
`keystore2::database::{keystore2::database::BlobInfo<'a>}::new_with_superseded`**

exact: `BlobInfo::new_with_superseded` never fails and stores its three arguments as the
blob, its metadata and the superseded blob. -/
@[step]
theorem new_with_superseded_spec (blob : Slice Std.U8) (metadata : database.BlobMetaData)
    (superseded_blob : Option (Slice Std.U8 × database.BlobMetaData)) :
    new_with_superseded blob metadata superseded_blob ⦃ (result : database.BlobInfo) =>
      result = { blob := blob, metadata := metadata, superseded_blob := superseded_blob } ⦄ := by
  unfold new_with_superseded
  step*

end keystore2.database.BlobInfo
