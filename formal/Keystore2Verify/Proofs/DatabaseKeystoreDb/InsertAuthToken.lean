/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.DatabaseKeystoreDb
import Keystore2Verify.Proofs.Lemmas.SpecStyle
import Keystore2Verify.Proofs.Lemmas.StepAdapters
import Keystore2Verify.Proofs.Database.BootTime
import Keystore2Verify.Proofs.DatabasePerboot.PerbootDB

/-!
# Spec theorem for `keystore2::database::KeystoreDB::insert_auth_token`

`insert_auth_token` stores a hardware auth token in the per-boot token set that the database
shares, and returns the database.

Source: "keystore2/src/database.rs"
-/

namespace keystore2.database.KeystoreDB
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.DatabaseKeystoreDb
open alloc.sync.Arc.Insts.CoreOpsDerefDeref renaming deref → arcDeref
open database.perboot.PerbootDB renaming insert_auth_token_entry → insertAuthTokenEntry
open android_hardware_security_keymint.aidl.android.hardware.security.keymint
open HardwareAuthToken.HardwareAuthToken.Insts.CoreCloneClone renaming clone → hatClone

/-- **Spec theorem for `keystore2::database::{keystore2::database::KeystoreDB}::insert_auth_token`**

conditional: the function returns the same database `self`: the token is stored behind the
shared per-boot state, which `self` still points to. Hypotheses: `deref` of the shared state
returns `pd`; the clone of the token returns `hat`; the boot time `now` returns `bt`;
`AuthTokenEntry::new` returns `ate`; `insert_auth_token_entry` returns (the write lock is not
poisoned). The model has no link between the write and a later read, so no statement can say that
the token is in the set. -/
@[step]
theorem insert_auth_token_spec (self : database.KeystoreDB)
    (auth_token : HardwareAuthToken.HardwareAuthToken)
    (pd : database.perboot.PerbootDB) (hat : HardwareAuthToken.HardwareAuthToken)
    (bt : database.BootTime) (ate : database.AuthTokenEntry)
    (hderef : arcDeref alloc.alloc.Global self.perboot = ok pd)
    (hclone : hatClone auth_token = ok hat)
    (hnow : database.BootTime.now = ok bt)
    (hnew : database.AuthTokenEntry.new hat bt = ok ate)
    (hins : insertAuthTokenEntry pd ate = ok ()) :
    insert_auth_token self auth_token ⦃ (result : database.KeystoreDB) =>
      result = self ⦄ := by
  unfold insert_auth_token
  step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hderef as ⟨pd', hpd'⟩
  subst hpd'
  step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hclone as ⟨hat', hhat'⟩
  subst hhat'
  step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hnow as ⟨bt', hbt'⟩
  subst hbt'
  step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hnew as ⟨ate', hate'⟩
  subst hate'
  step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hins

end keystore2.database.KeystoreDB
