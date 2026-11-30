import Keystore2Verify.Specs.Defs.LegacyBlob

namespace Keystore2Verify.LegacyBlob
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open legacy_blob.LegacyBlobLoader

/-- conditional: if the alias starts with one of the four prefixes of Keystore 1.0
(`hasKnownPrefix`), `make_legacy_keystore_entry_filename` returns `None`. In the Rust source this
path logs a warning and returns before the path is built. Hypotheses: the contract for
`is_keystore_alias`, and the assumptions about the logging calls.
Intent: the doc comment legacy_blob.rs:918-920 ("Legacy blob file names must not use known
keystore prefixes") and the comment at 922. -/
theorem make_legacy_keystore_entry_filename_prefixed (hlog : LogSpecs)
    (hik : IsKeystoreAliasContract) (self : legacy_blob.LegacyBlobLoader) (uid : utils.AppUid)
    (al : Str) (hpre : hasKnownPrefix al.val = true) :
    make_legacy_keystore_entry_filename self uid al = ok none := by
  sorry

/-- conditional: if the alias does not start with one of the four prefixes and `owning_user` returns
`user` for `uid`, `make_legacy_keystore_entry_filename` returns the path
`<root>/user_<user>/<uid>_<encoded alias>` (`entryFileBytes`). Hypotheses: the contracts for
`is_keystore_alias` and `encode_alias`; the outcome of `owning_user`; the assumptions about the
external functions that build and view paths (`PathSpecs`); and that twice the bytes of the result
are at most `isize::MAX` bytes (idealisation I5, as in `make_user_path_name_ok`).
Intent: the doc comment legacy_blob.rs:918-920 ("user_<android user id>/<uid>_<alias>"). -/
theorem make_legacy_keystore_entry_filename_path (pview : std.path.Path → List Std.U8)
    (view : std.path.PathBuf → List Std.U8) (hps : PathSpecs pview view)
    (hik : IsKeystoreAliasContract) (henc : EncodeAliasContract)
    (self : legacy_blob.LegacyBlobLoader) (uid : utils.AppUid) (al : Str)
    (hpre : hasKnownPrefix al.val = false) (user : utils.AndroidUserId)
    (hu : utils.AppUid.owning_user uid = ok user)
    (hlen : 2 * (entryFileBytes (view self.path) user uid al.val).length ≤ Std.Isize.max) :
    ∃ p, make_legacy_keystore_entry_filename self uid al = ok (some p) ∧
      view p = entryFileBytes (view self.path) user uid al.val := by
  sorry

end Keystore2Verify.LegacyBlob
