/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Tests.UtilsKeyCharacteristicsToInternalEmptyGap
import Keystore2Verify.Tests.IsGivenTimePassedPostEpoch
import Keystore2Verify.Tests.OperationDbGetInRange
import Keystore2Verify.Tests.DatabaseKeystoreDb.StoreNewCertificate
import Keystore2Verify.Tests.DatabaseKeystoreDb.StoreNewKey
import Keystore2Verify.Tests.DatabaseKeystoreDb.GetStorageStat
import Keystore2Verify.Tests.BlobEqEqualFlags
import Keystore2Verify.Tests.LegacyKeyCharacteristicsCloneGap
import Keystore2Verify.Tests.LegacyKeyCharacteristicsEqGap
import Keystore2Verify.Tests.LegacyKeyCharacteristicsCmpGap
import Keystore2Verify.Tests.LegacyKeyCharacteristicsPartialCmpGap
import Keystore2Verify.Tests.AugmentLegacyCharacteristicsGap
import Keystore2Verify.Tests.EcCryptoAgreeKey
import Keystore2Verify.Tests.EcCryptoEncryptMessage
import Keystore2Verify.Tests.EcCryptoDecryptMessage
import Keystore2Verify.Tests.SuperKeyPopulateCacheStatePinned
import Keystore2Verify.Tests.ServiceListEntriesDualOk
import Keystore2Verify.Tests.ServiceListEntriesBatchedDualOk
import Keystore2Verify.Tests.ServiceCountNumEntriesDualOk
import Keystore2Verify.Tests.SuperKeyGetOrCreatePostDb
import Keystore2Verify.Tests.BootLevelKeysExpandAndAes
import Keystore2Verify.Tests.BootLevelKeysAdvancePersistence
import Keystore2Verify.Tests.LegacyPathLongRootGap
import Keystore2Verify.Tests.HasSuperKeyPathScope
import Keystore2Verify.Tests.IsEmptyUserPathScope
import Keystore2Verify.Tests.RemoveLegacyEntryPathScope

/-!
# Specification-tightening regression tests

Barrel module importing every regression test under `Keystore2Verify.Tests.*`. Each imported
module demonstrates one concrete edge case where the previous specification was too weak and the
tightened specification handles it cleanly.
-/
