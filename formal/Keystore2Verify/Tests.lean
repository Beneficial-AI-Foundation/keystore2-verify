/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Tests.UtilsKeyCharacteristicsToInternalEmptyGap

/-!
# Specification-tightening regression tests

Barrel module importing every regression test under `Keystore2Verify.Tests.*`. Each imported
module demonstrates one concrete edge case where the previous specification was too weak and the
tightened specification handles it cleanly.
-/
