import Keystore2Verify.Specs.Defs.DatabaseKeystoreDb

/-!
# Spec theorem for `keystore2::database::KeystoreDB::make_persistent_path`

`make_persistent_path` gives the SQLite `file:` URI of the persistent database
`persistent.sqlite` in the database directory.

Source: "keystore2/src/database.rs"
-/

namespace keystore2.database.KeystoreDB
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.DatabaseKeystoreDb

/-- **Spec theorem for `keystore2::database::{keystore2::database::KeystoreDB}::make_persistent_path`**

conditional: `make_persistent_path` never returns an error. The result is `"file:"` followed by
a text `u`. When `db_root` joined with `persistent.sqlite` (`pathPush` covers an empty root and a
trailing `/`) is valid UTF-8, `u` is the text with the bytes of the joined path. When the joined
path is not valid UTF-8, the bytes of `u` are the lossy UTF-8 decoding of the joined path
(`LegacyBlob.utf8LossyBytes`: each valid character kept, each invalid sequence replaced by U+FFFD,
as `String::from_utf8_lossy` does), so at most 3 bytes for each byte of the joined path. For the
Unix root of the one byte `FF` the result is `file:\u{FFFD}/persistent.sqlite`.
Hypotheses: the assumptions about the external functions `str::to_owned`, `String::push_str`,
`Path::to_path_buf`, `PathBuf::push`, the dereference of `PathBuf`, `Path::to_string_lossy` and
the dereference of `Cow<str>`, with the observations `pview` and `view` of the bytes of paths.
Only for a joined path that is valid UTF-8 with the bytes of `u`: twice the bytes of the result
(`"file:"` and the path) are at most `isize::MAX` bytes (`push` grows the `PathBuf` of the root and
`push_str` the `String` to at least double their capacity, and above `isize::MAX` bytes Rust panics
with a capacity overflow, which the model does not represent, idealisation I5). Only for a joined
path that is not valid UTF-8: 4 bytes for each byte of the joined path fit in `isize::MAX` bytes
(the lossy conversion starts with a `String` of the length of the path and may double it twice,
and above `isize::MAX` bytes growing it panics with a capacity overflow, I5).
Intent: the code database.rs:1171-1180 and the constant `PERSISTENT_DB_FILENAME`
(database.rs:934): the database file is `persistent.sqlite` in the database directory, opened by
an SQLite `file:` URI.
Intent: the code database.rs:1171-1180 (`to_string_lossy` never fails, and its text is the file
name passed to SQLite) and the documentation of `Path::to_string_lossy` ("Any non-UTF-8 sequences
are replaced with U+FFFD REPLACEMENT CHARACTER"). -/
@[step]
theorem make_persistent_path_spec (db_root : std.path.Path)
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hto : StrToOwnedSpec) (hpush : StringPushStrSpec)
    (hpb : LegacyBlob.PathToPathBufSpec pview view) (hjoin : LegacyBlob.PathBufPushStrSpec view)
    (hder : LegacyBlob.PathBufDerefSpec pview view)
    (hlossy : LegacyBlob.PathToStringLossySpec pview)
    (hcow : LegacyBlob.CowStrDerefSpec)
    (hlen : ∀ u : String, ExternalsMore.utf8Bytes u =
        LegacyBlob.pathPush (pview db_root) (toStr "persistent.sqlite").val →
      2 * ((ExternalsMore.utf8Bytes u).length + 5) ≤ Std.Isize.max)
    (hcap : ¬ LegacyBlob.ValidUtf8
        (LegacyBlob.pathPush (pview db_root) (toStr "persistent.sqlite").val) →
      4 * (LegacyBlob.pathPush (pview db_root) (toStr "persistent.sqlite").val).length ≤
        Std.Isize.max) :
    make_persistent_path db_root ⦃ (result : core.result.Result String anyhow.Error) =>
      match result with
      | .Ok s =>
          (∀ u : String, ExternalsMore.utf8Bytes u =
              LegacyBlob.pathPush (pview db_root) (toStr "persistent.sqlite").val →
            s = "file:" ++ u) ∧
          (¬ LegacyBlob.ValidUtf8
              (LegacyBlob.pathPush (pview db_root) (toStr "persistent.sqlite").val) →
            ∃ u, s = "file:" ++ u ∧
              ExternalsMore.utf8Bytes u = LegacyBlob.utf8LossyBytes
                (LegacyBlob.pathPush (pview db_root) (toStr "persistent.sqlite").val) ∧
              (ExternalsMore.utf8Bytes u).length ≤
                3 * (LegacyBlob.pathPush (pview db_root) (toStr "persistent.sqlite").val).length)
      | .Err _ => False ⦄ := by
  sorry

end keystore2.database.KeystoreDB
