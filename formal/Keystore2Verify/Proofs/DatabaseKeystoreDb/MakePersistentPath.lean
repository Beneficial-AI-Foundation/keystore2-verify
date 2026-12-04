import Keystore2Verify.Specs.Defs.DatabaseKeystoreDb

namespace Keystore2Verify.DatabaseKeystoreDb
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals

/-- conditional: `make_persistent_path` never returns an error. The result is `"file:"` followed
by the text `u` of `db_root` joined with `persistent.sqlite`, for a root whose joined path is valid
UTF-8 with the bytes of `u` (`pathPush` covers an empty root and a trailing `/`). Hypotheses: the
assumptions about the external functions `str::to_owned`, `String::push_str`,
`Path::to_path_buf`, `PathBuf::push`, the dereference of `PathBuf`, `Path::to_string_lossy` and
the dereference of `Cow<str>`, with the observations `pview` and `view` of the bytes of paths;
and that twice the bytes of the result (`"file:"` and the path) are at most `isize::MAX` bytes:
`push` grows the `PathBuf` of the root and `push_str` the `String` to at least double their
capacity, and above `isize::MAX` bytes Rust panics with a capacity overflow, which the model does
not represent (idealisation I5).
Intent: the code database.rs:1171-1180 and the constant `PERSISTENT_DB_FILENAME`
(database.rs:934): the database file is `persistent.sqlite` in the database directory, opened by
an SQLite `file:` URI. -/
theorem make_persistent_path_ok (db_root : std.path.Path)
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hto : StrToOwnedSpec) (hpush : StringPushStrSpec)
    (hpb : LegacyBlob.PathToPathBufSpec pview view) (hjoin : LegacyBlob.PathBufPushStrSpec view)
    (hder : LegacyBlob.PathBufDerefSpec pview view)
    (hlossy : LegacyBlob.PathToStringLossySpec pview)
    (hcow : LegacyBlob.CowStrDerefSpec) (u : String)
    (hu : ExternalsMore.utf8Bytes u = LegacyBlob.pathPush (pview db_root)
    (toStr "persistent.sqlite").val)
    (hlen : 2 * ((ExternalsMore.utf8Bytes u).length + 5) ≤ Std.Isize.max) :
    database.KeystoreDB.make_persistent_path db_root = ok (.Ok ("file:" ++ u)) := by
  sorry

/-- conditional: when `db_root` joined with `persistent.sqlite` is not valid UTF-8,
`make_persistent_path` still returns `"file:"` followed by the text `u` whose bytes are the lossy
UTF-8 decoding of the joined path (`LegacyBlob.utf8LossyBytes`: each valid character kept, each
invalid sequence replaced by U+FFFD, as `String::from_utf8_lossy` does), so at most 3 bytes for
each byte of the joined path. For the Unix root of the one byte `FF` the result is
`file:\u{FFFD}/persistent.sqlite`. Hypotheses: those of `make_persistent_path_ok`, without the text
`u`, and that 4 bytes for each byte of the joined path fit in `isize::MAX` bytes: the lossy
conversion starts with a `String` of the length of the path and may double it twice, and above
`isize::MAX` bytes growing it panics with a capacity overflow (idealisation I5).
Intent: the code database.rs:1171-1180 (`to_string_lossy` never fails, and its text is the file
name passed to SQLite) and the documentation of `Path::to_string_lossy` ("Any non-UTF-8 sequences
are replaced with U+FFFD REPLACEMENT CHARACTER"). -/
theorem make_persistent_path_not_utf8 (db_root : std.path.Path)
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hto : StrToOwnedSpec) (hpush : StringPushStrSpec)
    (hpb : LegacyBlob.PathToPathBufSpec pview view) (hjoin : LegacyBlob.PathBufPushStrSpec view)
    (hder : LegacyBlob.PathBufDerefSpec pview view)
    (hlossy : LegacyBlob.PathToStringLossySpec pview)
    (hcow : LegacyBlob.CowStrDerefSpec)
    (hbad : ¬ LegacyBlob.ValidUtf8
      (LegacyBlob.pathPush (pview db_root) (toStr "persistent.sqlite").val))
    (hcap : 4 * (LegacyBlob.pathPush (pview db_root) (toStr "persistent.sqlite").val).length ≤
      Std.Isize.max) :
    ∃ u, database.KeystoreDB.make_persistent_path db_root = ok (.Ok ("file:" ++ u)) ∧
      ExternalsMore.utf8Bytes u = LegacyBlob.utf8LossyBytes
        (LegacyBlob.pathPush (pview db_root) (toStr "persistent.sqlite").val) ∧
      (ExternalsMore.utf8Bytes u).length ≤
        3 * (LegacyBlob.pathPush (pview db_root) (toStr "persistent.sqlite").val).length := by
  sorry
