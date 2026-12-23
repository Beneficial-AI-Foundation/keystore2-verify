/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.Externals
import Keystore2Verify.Specs.Defs.ExternalsMore
import Keystore2Verify.Specs.Defs.Database
import Keystore2Verify.Specs.Defs.Globals
import Keystore2Verify.Specs.Defs.LegacyBlob
import Keystore2Verify.Specs.Defs.MetricsStore
import Keystore2Verify.Specs.Defs.Utils
import Keystore2Verify.Specs.Defs.Error
import Keystore2Verify.Specs.Defs.RemoteProvisioning
import Keystore2Verify.Specs.Defs.Enforcements
import Keystore2Verify.Specs.Defs.KmCompat
import Keystore2Verify.Specs.Defs.DatabaseKeystoreDb
import Keystore2Verify.Specs.Defs.Maintenance
import Keystore2Verify.Specs.Defs.Service
import Keystore2Verify.Specs.Defs.Entropy
import Keystore2Verify.Specs.Defs.KeyParameter
import Keystore2Verify.Specs.Defs.BootLevelKeysMore
import Keystore2Verify.Specs.Defs.BootLevelKeys
import Keystore2Verify.Specs.Defs.SuperKey
import Keystore2Verify.Specs.Defs.DatabasePerboot
import Keystore2Verify.Specs.Defs.LegacyImporter
import Keystore2Verify.Specs.Defs.AttestationKeyUtils
import Keystore2Verify.Specs.Defs.AsyncTask
import Keystore2Verify.Specs.Defs.AuditLog
import Keystore2Verify.Specs.Defs.IdRotation
import Keystore2Verify.Specs.Defs.Operation
import Keystore2Verify.Specs.Defs.SharedSecretNegotiation
import Keystore2Verify.Specs.Defs.SwKeyblobMore
import Keystore2Verify.Specs.Defs.EcCrypto

/-!
# The assumptions about external functions can hold together

These are abstract model obligations for the queue, error and byte-reading assumptions. The queue
statement covers each element type; the error statement chooses one classifier across result
and context types. The crypto length assumptions are tested together by
`ec_crypto_assumptions_satisfiable`. Neither module supplies a joint model for all closed contracts
on concrete extracted symbols. Each statement here is proved by an explicit model.
-/

open Aeneas Aeneas.Std Result keystore2

namespace Keystore2Verify.Externals

theorem vecdeque_assumptions_satisfiable (T : Type) :
    ∃ (Q : Type) (view : Q → List T) (new : Result Q) (len : Q → Result Std.Usize)
      (is_empty : Q → Result Bool) (clear : Q → Result Q) (push_back : Q → T → Result Q)
      (split_off : Q → Std.Usize → Result (Q × Q)),
      VecDequeNewAssumption view new ∧ VecDequeLenAssumption view len ∧
      VecDequeIsEmptyAssumption view is_empty ∧ VecDequeClearAssumption view clear ∧
      VecDequePushBackAssumption view push_back ∧
      VecDequeSplitOffAssumption view split_off := by
  let Q := {l : List T // l.length ≤ Std.Usize.max}
  have hb : queueBound ≤ Std.Usize.max := Nat.div_le_self _ _
  refine ⟨Q, Subtype.val, ok ⟨[], by simp⟩,
    fun q => ok (Std.Usize.ofNatCore q.1.length (by have := q.2; scalar_tac)),
    fun q => ok q.1.isEmpty, fun _ => ok ⟨[], by simp⟩,
    fun q x => if h : q.1.length < Std.Usize.max then ok ⟨q.1 ++ [x], by simp; omega⟩
      else fail Error.panic,
    fun q n => if n.val ≤ q.1.length then
        ok (⟨q.1.drop n.val, by have := q.2; simp; omega⟩,
          ⟨q.1.take n.val, by have := q.2; simp; omega⟩)
      else fail Error.panic, ⟨_, rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q; exact ⟨_, rfl, rfl⟩
  · intro q; exact ⟨_, rfl, by simp⟩
  · intro q; exact ⟨_, rfl, rfl⟩
  · intro q x hq
    have h : q.1.length < Std.Usize.max := by omega
    exact ⟨_, dite_eq_left_of_eq_true (eq_true h), rfl⟩
  · intro q n h
    simp [Nat.not_le.mpr h]
  · intro q n h
    exact ⟨⟨_, by have := q.2; simp; omega⟩, ⟨_, by have := q.2; simp; omega⟩,
      by simp [h], rfl, rfl⟩

theorem anyhow_assumptions_satisfiable :
    ∃ (Err : Type) (root : Err → ErrRoot), ∀ (T C : Type),
    ∃ (newKs : error.Error → Result Err) (newSel : keystore2_selinux.Error → Result Err)
      (newCrypto : keystore2_crypto.error.Error → Result Err)
      (fromKs : error.Error → Result Err) (fromSel : keystore2_selinux.Error → Result Err)
      (fromCrypto : keystore2_crypto.error.Error → Result Err)
      (context : Err → C → Result Err) (extError : Err → C → Result Err)
      (extKs : error.Error → C → Result Err) (extSel : keystore2_selinux.Error → C → Result Err)
      (extCrypto : keystore2_crypto.error.Error → C → Result Err)
      (resAny : core.result.Result T Err → C → Result (core.result.Result T Err))
      (resKs : core.result.Result T error.Error → C → Result (core.result.Result T Err))
      (resSel : core.result.Result T keystore2_selinux.Error → C →
        Result (core.result.Result T Err))
      (resCrypto : core.result.Result T keystore2_crypto.error.Error → C →
        Result (core.result.Result T Err)),
      ErrorNewAssumption root ErrRoot.ks newKs ∧ ErrorNewAssumption root ErrRoot.selinux newSel ∧
      ErrorNewAssumption root ErrRoot.crypto newCrypto ∧
      ErrorFromAssumption root ErrRoot.ks fromKs ∧
      ErrorFromAssumption root ErrRoot.selinux fromSel ∧
      ErrorFromAssumption root ErrRoot.crypto fromCrypto ∧
      ErrorContextAssumption root context ∧ ExtContextErrorAssumption root extError ∧
      ExtContextBlanketAssumption root ErrRoot.ks extKs ∧
      ExtContextBlanketAssumption root ErrRoot.selinux extSel ∧
      ExtContextBlanketAssumption root ErrRoot.crypto extCrypto ∧
      ResultContextAssumption root root resAny ∧ ResultContextAssumption ErrRoot.ks root resKs ∧
      ResultContextAssumption ErrRoot.selinux root resSel ∧
      ResultContextAssumption ErrRoot.crypto root resCrypto := by
  refine ⟨ErrRoot, id, fun T C => ?_⟩
  let res : ∀ {E : Type}, (E → ErrRoot) → core.result.Result T E → C →
      Result (core.result.Result T ErrRoot) := fun w r _ =>
    match r with
    | .Ok v => ok (.Ok v)
    | .Err x => ok (.Err (w x))
  refine ⟨fun x => ok (.ks x), fun x => ok (.selinux x), fun x => ok (.crypto x),
    fun x => ok (.ks x), fun x => ok (.selinux x), fun x => ok (.crypto x),
    fun e _ => ok e, fun e _ => ok e, fun x _ => ok (.ks x), fun x _ => ok (.selinux x),
    fun x _ => ok (.crypto x), res id, res ErrRoot.ks, res ErrRoot.selinux, res ErrRoot.crypto,
    ?_⟩
  refine ⟨fun _ => ⟨_, rfl, rfl⟩, fun _ => ⟨_, rfl, rfl⟩, fun _ => ⟨_, rfl, rfl⟩,
    fun _ => ⟨_, rfl, rfl⟩, fun _ => ⟨_, rfl, rfl⟩, fun _ => ⟨_, rfl, rfl⟩,
    fun _ _ => ⟨_, rfl, rfl⟩, fun _ _ => ⟨_, rfl, rfl⟩, fun _ _ => ⟨_, rfl, rfl⟩,
    fun _ _ => ⟨_, rfl, rfl⟩, fun _ _ => ⟨_, rfl, rfl⟩,
    ⟨fun _ _ => rfl, fun _ _ => ⟨_, rfl, rfl⟩⟩, ⟨fun _ _ => rfl, fun _ _ => ⟨_, rfl, rfl⟩⟩,
    ⟨fun _ _ => rfl, fun _ _ => ⟨_, rfl, rfl⟩⟩, ⟨fun _ _ => rfl, fun _ _ => ⟨_, rfl, rfl⟩⟩⟩

theorem std_assumptions_satisfiable :
    ∃ (u32 : Array Std.U8 4#usize → Result Std.U32) (i32 : Array Std.U8 4#usize → Result Std.I32)
      (i64 : Array Std.U8 8#usize → Result Std.I64),
      FromNeBytesAssumption 4#usize (fun x => x.bv) u32 ∧
      FromNeBytesAssumption 4#usize (fun x => x.bv) i32 ∧
      FromNeBytesAssumption 8#usize (fun x => x.bv) i64 := by
  refine ⟨fun b => ok ⟨BitVec.ofNat _ (leNat b.val)⟩, fun b => ok ⟨BitVec.ofNat _ (leNat b.val)⟩,
    fun b => ok ⟨BitVec.ofNat _ (leNat b.val)⟩, ?_, ?_, ?_⟩ <;>
  exact fun b => ⟨_, rfl, rfl⟩

end Keystore2Verify.Externals

namespace Keystore2Verify.WitnessB2
open Aeneas Aeneas.Std Result keystore2 Keystore2Verify.Externals Keystore2Verify.ExternalsMore

/-!
# Models for the shared assumptions about external functions of package B

Each statement exhibits functions, and where the type of the external function is opaque a
carrier type, that satisfy a group of assumptions together. Where an assumption is stated at an
extracted symbol, the statement is about the assumption it instantiates.
-/

/-- Two strings with the same UTF-8 bytes are equal. -/
private theorem utf8Bytes_inj {s t : String} (h : utf8Bytes s = utf8Bytes t) : s = t := by
  unfold utf8Bytes at h
  have hf : Function.Injective (fun b : UInt8 => (⟨b.toBitVec⟩ : Std.U8)) := by
    intro a b hab
    have h1 : a.toBitVec = b.toBitVec := congrArg (fun x : Std.U8 => x.bv) hab
    exact UInt8.toBitVec_inj.mp h1
  have h1 := (List.map_injective_iff.mpr hf) h
  apply String.toByteArray_inj.mp
  cases hs : s.toByteArray
  cases ht : t.toByteArray
  rw [hs, ht] at h1
  simp only at h1
  rw [Array.toList_inj.mp h1]

theorem string_assumptions_satisfiable :
    ∃ (to_owned : Str → Result String) (push_str : String → Str → Result String)
      (deref : String → Result Str) (ofStr : Str → Result String)
      (ofI32 : Std.I32 → Result String) (ofI64 : Std.I64 → Result String)
      (ofU32 : Std.U32 → Result String),
      StrToOwnedAssumption to_owned ∧ StringPushStrAssumption push_str ∧
      StringDerefAssumption deref ∧ ToStringAssumption ofStr ofI32 ofI64 ofU32 := by
  classical
  let dec : Str → Result String := fun t =>
    if h : ∃ s, utf8Bytes s = t.val then ok (Classical.choose h) else fail .panic
  have hdec : ∀ (t : Str) (s : String), utf8Bytes s = t.val → dec t = ok s := by
    intro t s hs
    have h : ∃ s, utf8Bytes s = t.val := ⟨s, hs⟩
    simp only [dec, h, _root_.dite_true]
    exact congrArg ok (utf8Bytes_inj ((Classical.choose_spec h).trans hs.symm))
  refine ⟨dec, fun a t => do let s ← dec t; ok (a ++ s),
    fun s => if h : (utf8Bytes s).length ≤ Std.Usize.max then ok (Slice.from (utf8Bytes s) h)
      else fail .panic,
    dec, fun x => ok (decimal x.val), fun x => ok (decimal x.val), fun x => ok (decimal x.val),
    hdec, ?_, ?_, hdec, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  · intro a s t hs
    simp [hdec t s hs]
  · intro s h
    exact ⟨Slice.from (utf8Bytes s) h, by simp [h], Slice.from_val _ _⟩

theorem io_assumptions_satisfiable (T C : Type) :
    ∃ (source : core.io.error.Error → Result (Option Unit)) (rootIo : core.io.error.Error → ErrRoot)
      (Err : Type) (root : Err → ErrRoot)
      (ctx : core.result.Result T core.io.error.Error → C → Result (core.result.Result T Err)),
      IoRootAssumption source rootIo ∧ IoContextAssumption rootIo root ctx :=
  ⟨fun _ => ok none, fun _ => .other, ErrRoot, id, fun r _ => match r with
      | .Ok v => ok (.Ok v)
      | .Err _ => ok (.Err .other),
    fun _ _ => ⟨rfl, rfl⟩, fun _ _ _ => rfl, fun _ _ _ => ⟨_, rfl, rfl⟩⟩

theorem context_assumptions_satisfiable (T E C O : Type) (rootE : E → ErrRoot) (obsE : E → O) :
    ∃ (Err : Type) (root : Err → ErrRoot) (obs : Err → O)
      (ctx : core.result.Result T E → C → Result (core.result.Result T Err)),
      ResultContextAssumption rootE root ctx ∧ ResultContextObsAssumption obsE obs ctx :=
  ⟨ErrRoot × O, Prod.fst, Prod.snd, fun r _ => match r with
      | .Ok v => ok (.Ok v)
      | .Err x => ok (.Err (rootE x, obsE x)),
    ⟨fun _ _ => rfl, fun _ _ => ⟨_, rfl, rfl⟩⟩, fun _ _ _ => rfl, fun _ _ => ⟨_, rfl, rfl⟩⟩

theorem format_err_satisfiable :
    ∃ (Err : Type) (root : Err → ErrRoot) (format_err : core.fmt.Arguments → Result Err),
      AnyhowFormatErrAssumption root format_err ∧ ∃ e, format_err () = ok e :=
  ⟨ErrRoot, id, fun _ => ok .other, fun e h => by simp only [ok.injEq] at h; subst h; rfl,
    .other, rfl⟩

theorem aidl_const_satisfiable (α : Type) (v : α) : ∃ c, AidlConstAssumption c v :=
  ⟨ok v, rfl⟩

theorem option_helpers_satisfiable (T U F V E G : Type)
    (inst : core.ops.function.FnOnce F T (Option U))
    (call_once : G → T → Result (core.result.Result V E)) :
    (∃ and_then, OptionAndThenAssumption inst and_then) ∧
      ∃ map_or, MetricsStore.OptionMapOrAssumption call_once map_or :=
  ⟨⟨fun o f => match o with
      | none => ok none
      | some x => inst.call_once f x, fun _ _ => rfl, fun _ _ => rfl⟩,
    ⟨fun o d f => match o with
      | none => ok d
      | some x => call_once f x, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩⟩

theorem hash_map_assumptions_satisfiable (K V : Type) :
    ∃ (M : Type) (ents : M → List (K × V)) (insert : M → K → V → Result (Option V × M))
      (mk : Result M),
      Globals.HashMapInsertAssumption ents insert ∧
        EmptyCollectionAssumption (fun m => ents m = []) mk := by
  classical
  let M := {l : List (K × V) // Globals.NodupKeys l}
  have hnd : ∀ (l : List (K × V)) (k : K) (v : V), Globals.NodupKeys l →
      Globals.NodupKeys ((k, v) :: l.filter (fun e => decide (e.1 ≠ k))) := by
    intro l k v h
    unfold Globals.NodupKeys at *
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, h.sublist (List.Sublist.map _ List.filter_sublist)⟩
    simp
  let old : M → K → Option V := fun m k =>
    if h : ∃ x, (k, x) ∈ m.val then some (Classical.choose h) else none
  refine ⟨M, Subtype.val, fun m k v => ok (old m k, ⟨_, hnd m.val k v m.property⟩),
    ok ⟨[], by simp [Globals.NodupKeys]⟩, ⟨fun m => m.property, ?_⟩, fun _ => ⟨_, rfl, rfl⟩⟩
  intro m k v
  refine ⟨_, _, rfl, ⟨?_, hnd m.val k v m.property⟩, ?_⟩
  · intro e
    simp only [List.mem_cons, List.mem_filter, decide_eq_true_eq]
  · intro x
    have uniq : ∀ y z, (k, y) ∈ m.val → (k, z) ∈ m.val → y = z := by
      intro y z hy hz
      have := List.inj_on_of_nodup_map m.property hy hz rfl
      simpa using this
    simp only [old]
    split
    · rename_i h
      constructor
      · intro hx
        cases hx
        exact Classical.choose_spec h
      · intro hx
        exact congrArg some (uniq _ _ (Classical.choose_spec h) hx)
    · rename_i h
      simp only [reduceCtorEq, false_iff]
      exact fun hx => h ⟨x, hx⟩

/-- `HashMap::get` can hold for every observation `ents` of the entries of a map that has one entry
for each key, as `Globals.HashMapInsertAssumption` says of every map: the model looks the key up in
the entries, so it returns `some v` for every entry and `none` for a key without one. This is the
assumption that `Globals.DevicesGetSpec` (`K = Uuid`, `V = Device T`) and `Globals.SecLevelGetSpec`
(`K = SecurityLevel`, `V = Uuid`) instantiate at the extracted `HashMap::get`. -/
theorem hash_map_get_satisfiable (K V : Type) (ents : Globals.Entries K V)
    (hnd : ∀ m, Globals.NodupKeys (ents m)) :
    ∃ get, Globals.HashMapGetAssumption ents get := by
  classical
  refine ⟨fun m k => ok (if h : ∃ v, (k, v) ∈ ents m then some (Classical.choose h) else none),
    fun m k => ⟨_, rfl, fun v => ?_⟩⟩
  have uniq : ∀ y z, (k, y) ∈ ents m → (k, z) ∈ ents m → y = z := by
    intro y z hy hz
    have := List.inj_on_of_nodup_map (hnd m) hy hz rfl
    simpa using this
  split
  · rename_i h
    constructor
    · intro hv
      cases hv
      exact Classical.choose_spec h
    · intro hv
      exact congrArg some (uniq _ _ (Classical.choose_spec h) hv)
  · rename_i h
    simp only [reduceCtorEq, false_iff]
    exact fun hv => h ⟨v, hv⟩

theorem meta_map_assumptions_satisfiable (V : Type) :
    ∃ (M : Type) (view : M → Std.I64 → Option V)
      (insert : M → Std.I64 → V → Result (Option V × M)) (default : Result M),
      Database.HashMapInsertAssumption view insert ∧
      EmptyCollectionAssumption (fun m => ∀ k, view m k = none) default := by
  classical
  refine ⟨Std.I64 → Option V, fun m k => m k, fun m k v => ok (m k, Function.update m k (some v)),
    ok (fun _ => none), ?_, fun _ => ⟨_, rfl, fun _ => rfl⟩⟩
  intro m k v
  exact ⟨_, rfl, by simp, fun j hj => by simp [Function.update_of_ne hj]⟩

theorem values_next_satisfiable (V : Type) :
    ∃ (I : Type) (elems : I → List V) (next : I → Result (Option V × I)),
      Globals.ValuesNextAssumption elems next :=
  ⟨List V, id, fun l => match l with
      | [] => ok (none, [])
      | x :: xs => ok (some x, xs),
    fun it => ⟨fun h => by subst h; exact ⟨[], rfl, rfl⟩,
      fun x xs h => by subst h; exact ⟨xs, rfl, rfl⟩⟩⟩

theorem strong_clone_satisfiable (H β : Type) (issued : H → Prop) (ident : H → β)
    (weak : H → Nat) :
    ∃ clone, Globals.StrongCloneAssumption issued ident weak clone := by
  refine ⟨fun d => if weak d ≤ 0xfffff then ok d else fail .panic,
    fun d hd hw => ⟨d, by simp only [hw, ↓reduceIte], hd, rfl⟩, fun d _ h => ?_⟩
  by_cases hw : weak d ≤ 0xfffff
  · exact hw
  · simp only [hw, ↓reduceIte] at h
    exact absurd h (by simp)

/-- `any` and `dropWhile` agree for two predicates that agree on the list. -/
private theorem any_dropWhile_congr {T : Type} (l : List T) (p q : T → Bool)
    (h : ∀ x ∈ l, p x = q x) :
    l.any p = l.any q ∧ l.dropWhile (fun x => !p x) = l.dropWhile (fun x => !q x) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a (by simp)
    have ih' := ih (fun x hx => h x (by simp [hx]))
    simp [List.any_cons, List.dropWhile_cons, ha, ih'.1, ih'.2]

theorem slice_any_satisfiable (T F : Type) (inst : core.ops.function.FnMut F T Bool) :
    ∃ any, Database.IterAnyAssumption inst any ∧ RemoteProvisioning.IterAnyAssumption inst any := by
  classical
  let rem : core.slice.iter.Iter T → List T := fun it => List.drop it.i it.slice.val
  have hlen : ∀ (it : core.slice.iter.Iter T) (p : T → Bool),
      (((rem it).dropWhile (fun x => !p x)).drop 1).length ≤ Std.Usize.max := by
    intro it p
    have h1 := (List.dropWhile_sublist (l := rem it) (fun x => !p x)).length_le
    have h2 : (rem it).length ≤ it.slice.val.length := by simp [rem]
    have h3 := it.slice.property
    simp only [List.length_drop]
    omega
  let any : core.slice.iter.Iter T → F → Result (Bool × core.slice.iter.Iter T) := fun it c =>
    if h : ∃ p : T → Bool, ∀ x ∈ rem it, inst.call_mut c x = ok (p x, c) then
      ok ((rem it).any (Classical.choose h),
        { slice := Slice.from _ (hlen it (Classical.choose h)), i := 0 })
    else fail .panic
  have key : ∀ it c (p : T → Bool), (∀ x ∈ rem it, inst.call_mut c x = ok (p x, c)) →
      ∃ it', any it c = ok ((rem it).any p, it') ∧
        List.drop it'.i it'.slice.val = ((rem it).dropWhile (fun x => !p x)).drop 1 := by
    intro it c p hp
    have h : ∃ p : T → Bool, ∀ x ∈ rem it, inst.call_mut c x = ok (p x, c) := ⟨p, hp⟩
    have hq := Classical.choose_spec h
    have hpq : ∀ x ∈ rem it, Classical.choose h x = p x := by
      intro x hx
      have := (hq x hx).symm.trans (hp x hx)
      simp only [ok.injEq, Prod.mk.injEq] at this
      exact this.1
    have hc := any_dropWhile_congr (rem it) _ _ hpq
    refine ⟨{ slice := Slice.from _ (hlen it (Classical.choose h)), i := 0 }, ?_, ?_⟩
    · simp only [any, h, _root_.dite_true, hc.1]
    · simp only [Slice.from_val, List.drop_zero, hc.2]
  exact ⟨any, fun _ => key, fun _ => key⟩

theorem system_time_assumptions_satisfiable (lo hi : Int) :
    ∃ (Tm Du : Type) (nanos : Tm → Int) (dnanos : Du → Nat)
      (sub add : Tm → Du → Result (Option Tm)),
      Database.SystemTimeCheckedSubAssumption nanos dnanos lo hi sub ∧
      Database.SystemTimeCheckedAddAssumption nanos dnanos lo hi add := by
  refine ⟨Int, Nat, id, id,
    fun t d => if lo ≤ t - d ∧ t - d ≤ hi then ok (some (t - d)) else ok none,
    fun t d => if lo ≤ t + d ∧ t + d ≤ hi then ok (some (t + d)) else ok none, ?_, ?_⟩
  · intro t d
    refine ⟨fun h => ⟨_, by simp only [id] at *; simp [h], rfl⟩, fun h => ?_⟩
    simp only [id] at *
    have : ¬ (lo ≤ t - d ∧ t - d ≤ hi) := by omega
    split
    · exact absurd ‹_› this
    · rfl
  · intro t d
    refine ⟨fun h => ⟨_, by simp only [id] at *; simp [h], rfl⟩, fun h => ?_⟩
    simp only [id] at *
    have : ¬ (lo ≤ t + d ∧ t + d ≤ hi) := by omega
    split
    · exact absurd ‹_› this
    · rfl

theorem with_context_satisfiable (T E C : Type) (ready : E → Prop) (rootE : E → ErrRoot)
    (message : Result C) :
    ∃ (Err : Type) (root : Err → ErrRoot)
      (ctx : core.result.Result T E → Result (core.result.Result T Err)),
      Database.WithContextAssumption ready rootE root ctx message := by
  refine ⟨ErrRoot, id, fun r => match r with
      | .Ok v => ok (.Ok v)
      | .Err x => do let _ ← message; ok (.Err (rootE x)), fun _ => rfl, ?_⟩
  intro x c _ hc
  exact ⟨_, by simp [hc], rfl⟩

theorem iterator_adapters_satisfiable (A B F : Type) (call : F → A → Result (B × F)) :
    ∃ next, Utils.MapNextAssumption (fun m : core.iter.adapters.map.Map
      (alloc.vec.into_iter.IntoIter A) F => m.iter) (fun m => m.f) call next := by
  refine ⟨fun m => do
      let (o, i') ← alloc.vec.into_iter.IteratorIntoIter.next m.iter
      match o with
      | none => ok (none, ⟨i', m.f⟩)
      | some x => do
        let (y, f') ← call m.f x
        ok (some y, ⟨i', f'⟩), ?_⟩
  intro m i'
  refine ⟨?_, ?_, ?_⟩
  · intro x hx y f' hc
    exact ⟨⟨i', f'⟩, by simp [hx, hc], rfl, rfl⟩
  · intro x err hx hc
    simp [hx, hc]
  · intro hx
    exact ⟨⟨i', m.f⟩, by simp [hx], rfl, rfl⟩

/-- A model of `FlatMap::next` on the states (source, closure state, inner iterator): the loop of
`FlattenCompat::next` with no back iterator. -/
private def flatNextModel {A U F B : Type} (call : F → A → Result (U × F))
    (innerNext : U → Result (Option B × U)) :
    alloc.vec.into_iter.IntoIter A × F × Option U →
      Result (Option B × (alloc.vec.into_iter.IntoIter A × F × Option U))
  | (it, f, some j) => do
    let (o, j') ← innerNext j
    match o with
    | some y => ok (some y, (it, f, some j'))
    | none => flatNextModel call innerNext (it, f, none)
  | (it, f, none) => do
    let (o, i') ← alloc.vec.into_iter.IteratorIntoIter.next it
    match o with
    | none => ok (none, (i', f, none))
    | some x => do
      let (u, f') ← call f x
      flatNextModel call innerNext (i', f', some u)
partial_fixpoint

theorem flat_map_assumptions_satisfiable (A U F B : Type) (call : F → A → Result (U × F))
    (innerNext : U → Result (Option B × U)) (dropsInner : U → Prop) :
    ∃ (M : Type) (src : M → alloc.vec.into_iter.IntoIter A) (fn : M → F) (front : M → Option U)
      (valid : M → Prop) (mk : alloc.vec.into_iter.IntoIter A → F → Result M)
      (next : M → Result (Option B × M)),
      Utils.FlatMapDefaultAssumption src fn front valid mk ∧
        Utils.FlatMapNextAssumption src fn front valid dropsInner call innerNext next := by
  refine ⟨alloc.vec.into_iter.IntoIter A × F × Option U, fun m => m.1, fun m => m.2.1,
    fun m => m.2.2, fun _ => True, fun it f => ok (it, f, none), flatNextModel call innerNext,
    fun it f => ⟨_, rfl, rfl, rfl, rfl, trivial⟩, ?_⟩
  rintro ⟨it, f, fr⟩ -
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj y j' hy
    simp only at hj; subst hj
    exact ⟨(it, f, some j'), by rw [flatNextModel.eq_1]; simp [hy], rfl, rfl, rfl, trivial⟩
  · intro j hj j' hn _
    simp only at hj; subst hj
    exact ⟨(it, f, none), rfl, rfl, rfl, trivial, by rw [flatNextModel.eq_1]; simp [hn]⟩
  · intro j err hj he
    simp only at hj; subst hj
    rw [flatNextModel.eq_1]; simp [he]
  · intro hf i' hi
    simp only at hf; subst hf
    exact ⟨(i', f, none), by rw [flatNextModel.eq_2]; simp [hi], rfl, rfl, rfl, trivial⟩
  · intro hf x i' err hi hc
    simp only at hf hi; subst hf
    rw [flatNextModel.eq_2]; simp [hi, hc]
  · intro hf x i' hi u f' hc
    simp only at hf hi; subst hf
    exact ⟨(i', f', some u), rfl, rfl, rfl, trivial, by rw [flatNextModel.eq_2]; simp [hi, hc]⟩

open metrics_store.MetricsStore.get_atoms.closure.closure.Insts in
theorem metrics_map_next_satisfiable :
    ∃ (I : Type) (seqOf : I → List (MetricsStore.AtomPayload × Std.I32))
      (next : core.iter.adapters.map.Map I Unit →
        Result (Option MetricsStore.Atom × core.iter.adapters.map.Map I Unit)),
      MetricsStore.MapNextAssumption seqOf next := by
  refine ⟨List (MetricsStore.AtomPayload × Std.I32), id, fun m => match m.iter with
      | [] => ok (none, ⟨[], ()⟩)
      | p :: rest => do
        let (a, _) ←
          CoreOpsFunctionFnMutTuplePairShared0KeystoreAtomPayloadShared1I32KeystoreAtom.call_mut
            () p
        ok (some a, ⟨rest, ()⟩), ?_⟩
  intro it
  refine ⟨fun h => ⟨[], by simp only [id] at h; subst h; rfl, rfl⟩,
    fun p rest a h hc => ⟨rest, by simp only [id] at h; subst h; simp [hc], rfl⟩,
    fun p rest err h hc => by simp only [id] at h; subst h; simp [hc]⟩

theorem os_str_satisfiable (O : Type) (bytes : O → List Std.U8) :
    ∃ to_str, LegacyBlob.OsStrToStrAssumption bytes to_str := by
  classical
  refine ⟨fun os => if h : LegacyBlob.ValidUtf8 (bytes os) ∧ (bytes os).length ≤ Std.Usize.max
    then ok (some (Slice.from (bytes os) h.2)) else ok none, fun os => ⟨?_, ?_, ?_⟩⟩
  · intro hv hl
    exact ⟨Slice.from (bytes os) hl, by simp [hv, hl], Slice.from_val _ _⟩
  · intro hv
    simp [hv]
  · intro f hf
    dsimp only at hf
    by_cases h : LegacyBlob.ValidUtf8 (bytes os) ∧ (bytes os).length ≤ Std.Usize.max
    · simp only [h, and_self, _root_.dite_true, ok.injEq] at hf
      injection hf with hf
      rw [← hf]
      exact Slice.from_val _ _
    · simp only [h, _root_.dite_false, ok.injEq, reduceCtorEq] at hf

theorem cstring_assumptions_satisfiable :
    ∃ (S C : Type) (sBytes : S → List Std.U8) (cBytes : C → List Std.U8) (deref : S → Result C)
      (as_deref : Option S → Result (Option C)),
      Error.CStringDerefAssumption sBytes cBytes deref ∧ Error.AsDerefAssumption deref as_deref :=
  ⟨List Std.U8, List Std.U8, id, id, fun x => ok x, fun o => match o with
      | none => ok none
      | some x => ok (some x),
    fun x => ⟨x, rfl, rfl⟩, rfl, fun x y h => by simp only [ok.injEq] at h; subst h; rfl⟩

theorem container_assumptions_satisfiable (T : Type) :
    (∃ (inner : T → T) (new : T → Result T), ContainerNewAssumption inner new) ∧
      (∀ (P : T → Prop) (v : T), P v →
        ∃ (inner : T → T) (mk : Result T), ContainerDefaultAssumption inner P mk) ∧
      ∃ (elems : List T → List T) (mk : Result (List T)),
        EmptyCollectionAssumption (fun s => elems s = []) mk :=
  ⟨⟨id, ok, fun v => ⟨v, rfl, rfl⟩⟩,
   fun _ v hv => ⟨id, ok v, ⟨v, rfl, hv⟩⟩,
   ⟨id, ok [], fun _ => ⟨[], rfl, rfl⟩⟩⟩

theorem unpoisoned_lock_assumptions_satisfiable (T : Type) :
    (∃ (C : Type) (inner : C → T) (lock : C → Result (core.result.Result T Unit))
        (new : T → Result C),
      Function.Surjective inner ∧ LockNewAssumption inner lock new) ∧
    (∀ (P : T → Prop) (v : T), P v →
      ∃ (C : Type) (inner : C → T) (lock : C → Result (core.result.Result T Unit))
        (mk : Result C),
        MutexDefaultAssumption inner P lock mk) ∧
    (∀ (P : T → Prop) (v : T), P v →
      ∃ (C : Type) (inner : C → T) (read write : C → Result (core.result.Result T Unit))
        (mk : Result C),
        RwLockDefaultAssumption inner P read write mk) ∧
    (∀ (P : T → Prop) (v : T), P v →
      ∃ (M A : Type) (target : A → M) (slot : M → T)
        (lock : M → Result (core.result.Result T Unit)) (mk : Result A),
        ArcMutexDefaultAssumption target slot P lock mk) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨Bool × T, Prod.snd,
      fun c => if c.1 then ok (.Err ()) else ok (.Ok c.2),
      fun v => ok (false, v), fun v => ⟨(false, v), rfl⟩, ?_⟩
    intro v
    exact ⟨(false, v), rfl, rfl, v, rfl⟩
  · intro P v hv
    exact ⟨Bool × T, Prod.snd,
      fun c => if c.1 then ok (.Err ()) else ok (.Ok c.2),
      ok (false, v), (false, v), rfl, hv, v, rfl⟩
  · intro P v hv
    exact ⟨Bool × T, Prod.snd,
      fun c => if c.1 then ok (.Err ()) else ok (.Ok c.2),
      fun c => if c.1 then ok (.Err ()) else ok (.Ok c.2),
      ok (false, v), (false, v), rfl, hv, ⟨v, rfl⟩, ⟨v, rfl⟩⟩
  · intro P v hv
    exact ⟨Bool × T, Bool × T, id, Prod.snd,
      fun c => if c.1 then ok (.Err ()) else ok (.Ok c.2),
      ok (false, v), (false, v), rfl, hv, v, rfl⟩

theorem aidl_enum_traits_satisfiable :
    (∃ eq, AidlEqAssumption eq) ∧ (∃ clone, AidlCloneAssumption clone) ∧
      ∃ cmp, AidlCmpAssumption cmp :=
  ⟨⟨fun a b => ok (decide (a = b)), fun a b => ⟨decide (a = b), rfl, decide_eq_true_iff⟩⟩,
   ⟨ok, fun _ => rfl⟩, ⟨fun a b => ok (compare a.val b.val), fun _ _ => rfl⟩⟩

theorem hmac_sha256_satisfiable : ∃ hmac, KmCompat.HmacSha256Assumption hmac :=
  ⟨fun _ _ => ok (.Ok (alloc.vec.Vec.from (List.replicate 32 0#u8)
      (by simp only [List.length_replicate]; scalar_tac))), fun _ _ =>
    ⟨_, rfl, fun tag h => by simp only [core.result.Result.Ok.injEq] at h; subst h; simp,
      fun _ h => by cases h⟩⟩

end Keystore2Verify.WitnessB2

namespace Keystore2Verify.WitnessB3
open Aeneas Aeneas.Std Result keystore2 Keystore2Verify.Externals Keystore2Verify.ExternalsMore

/-!
# Models for the assumptions of the database core

Each statement exhibits carrier types and functions that satisfy a group of assumptions together:
the columns of an SQLite row with `Row::get` and the five `column_result` functions; the guards,
the token and key sets and the transaction; the equality of pairs. Where an assumption is stated
at an extracted symbol, the statement is about the assumption it instantiates.
-/

/-- A column value whose blob fits in a slice; every SQLite value does (a blob has at most
2^31 - 1 bytes). -/
abbrev SqlCol : Type := {v : SqlValue // ∀ bs, v = .blob bs → bs.length ≤ Std.Usize.max}

theorem sql_column_assumptions_satisfiable :
    ∃ (V FE Er : Type) (vref : V → SqlValue) (fsk : FE → FromSqlErrorKind)
      (walksSql : Er → Prop) (rootSql : Er → ErrRoot),
      (∀ (Rw T : Type) (cell : Rw → Std.Usize → Option V) (colName : Rw → Std.Usize → List Std.U8)
        (cr : V → Result (core.result.Result T FE)),
        ∃ get, RowGetAssumption cell colName fsk walksSql rootSql cr get) ∧
      (∃ cr, I32FromSqlAssumption vref fsk cr) ∧ (∃ cr, VecU8FromSqlAssumption vref fsk cr) ∧
      (∃ cr, Database.DateTimeFromSqlAssumption vref fsk cr) ∧
      (∃ cr, Database.EncryptedByFromSqlAssumption vref fsk cr) ∧
      (∃ cr, Database.UuidFromSqlAssumption vref fsk cr) := by
  classical
  refine ⟨SqlCol, FromSqlErrorKind, ErrRoot, Subtype.val, id, fun _ => True, id, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · intro Rw T cell colName cr
    refine ⟨fun row i => match cell row i with
      | none => ok (.Err .other)
      | some v => do
        let r ← cr v
        match r with
        | .Ok x => ok (.Ok x)
        | .Err fe => (if fe = .invalidType ∧ ¬ Utf8Ok (colName row i) then fail .panic
            else ok (.Err .other)), ?_⟩
    intro row i
    refine ⟨fun h => ⟨_, by simp [h], trivial, rfl⟩, fun v hv => ⟨fun x hx => by simp [hv, hx],
      fun fe hfe hk hu => ⟨_, by simp_all, trivial, rfl⟩, fun fe hfe hk hu => by simp_all,
      fun fe n hfe hk => ⟨_, by simp_all, trivial, rfl⟩,
      fun fe hfe hk => ⟨.other, by simp only [id] at hk; simp [hv, hfe, hk]⟩,
      fun f hf => by simp [hv, hf], fun hdiv => by simp [hv, hdiv]⟩⟩
  · -- `i32`
    refine ⟨fun v => match v with
      | ⟨.integer i, _⟩ =>
        if h : Std.I32.min ≤ i.val ∧ i.val ≤ Std.I32.max then
          ok (.Ok (IScalar.ofIntCore i.val (by have := h; scalar_tac)))
        else ok (.Err (.outOfRange i.val))
      | _ => ok (.Err .invalidType), ?_⟩
    rintro ⟨_ | i | _ | t | bs, hv⟩
    case integer =>
      refine ⟨fun j hj h1 h2 => ?_, fun j hj h => ?_, fun hn => absurd ⟨i, rfl⟩ hn⟩
      · simp only [SqlValue.integer.injEq] at hj; subst hj
        exact ⟨IScalar.ofIntCore i.val (by scalar_tac), by simp [h1, h2], IScalar.ofInt_val_eq _⟩
      · simp only [SqlValue.integer.injEq] at hj; subst hj
        have : ¬ (Std.I32.min ≤ i.val ∧ i.val ≤ Std.I32.max) := by omega
        exact ⟨_, by simp only [this, _root_.dite_false], rfl⟩
    all_goals exact ⟨fun j hj => by simp at hj, fun j hj => by simp at hj,
      fun _ => ⟨_, rfl, rfl⟩⟩
  · -- `Vec<u8>`
    refine ⟨fun v => match v with
      | ⟨.blob bs, h⟩ => ok (.Ok ⟨Slice.from bs (h bs rfl)⟩)
      | _ => ok (.Err .invalidType), ?_⟩
    rintro ⟨_ | i | _ | t | bs, hv⟩
    case blob =>
      refine ⟨fun b hb => ?_, fun hn => absurd ⟨bs, rfl⟩ hn⟩
      simp only [SqlValue.blob.injEq] at hb; subst hb
      exact ⟨_, rfl, by simp [alloc.vec.Vec.val]⟩
    all_goals exact ⟨fun b hb => by simp at hb, fun _ => ⟨_, rfl, rfl⟩⟩
  · -- `DateTime`
    refine ⟨fun v => match v with
      | ⟨.integer i, _⟩ => ok (.Ok i)
      | _ => ok (.Err .invalidType), ?_⟩
    rintro ⟨_ | i | _ | t | bs, hv⟩
    case integer =>
      refine ⟨fun j hj => ?_, fun hn => absurd ⟨i, rfl⟩ hn⟩
      simp only [SqlValue.integer.injEq] at hj; subst hj; rfl
    all_goals exact ⟨fun j hj => by simp at hj, fun _ => ⟨_, rfl, rfl⟩⟩
  · -- `EncryptedBy`
    refine ⟨fun v => match v with
      | ⟨.null, _⟩ => ok (.Ok .Password)
      | ⟨.integer i, _⟩ => ok (.Ok (.KeyId i))
      | _ => ok (.Err .invalidType), ?_⟩
    rintro ⟨_ | i | _ | t | bs, hv⟩
    case null => exact ⟨fun _ => rfl, fun j hj => by simp at hj, fun hn => absurd (Or.inl rfl) hn⟩
    case integer =>
      refine ⟨fun hj => by simp at hj, fun j hj => ?_, fun hn => absurd (Or.inr ⟨i, rfl⟩) hn⟩
      simp only [SqlValue.integer.injEq] at hj; subst hj; rfl
    all_goals exact ⟨fun hj => by simp at hj, fun j hj => by simp at hj, fun _ => ⟨_, rfl, rfl⟩⟩
  · -- `Uuid`
    refine ⟨fun v => match v with
      | ⟨.blob bs, _⟩ =>
        if hl : bs.length = 16 then ok (.Ok (Std.Array.make 16#usize bs (by simp [hl])))
        else ok (.Err (.outOfRange bs.length))
      | _ => ok (.Err .invalidType), ?_⟩
    rintro ⟨_ | i | _ | t | bs, hv⟩
    case blob =>
      refine ⟨fun b hb hl => ?_, fun b hb hl => ?_, fun hn => absurd ⟨bs, rfl⟩ hn⟩
      · simp only [SqlValue.blob.injEq] at hb; subst hb
        exact ⟨Std.Array.make 16#usize bs (by simp [hl]), by simp only [hl, _root_.dite_true],
          by simp⟩
      · simp only [SqlValue.blob.injEq] at hb; subst hb
        exact ⟨_, by simp only [hl, _root_.dite_false], rfl⟩
    all_goals exact ⟨fun b hb => by simp at hb, fun b hb => by simp at hb,
      fun _ => ⟨_, rfl, rfl⟩⟩

theorem lock_and_set_assumptions_satisfiable :
    (∃ (G S : Type) (held : G → S) (elems : S → List Std.I64)
      (deref_mut : G → Result (S × (S → G))) (insert : S → Std.I64 → Result (Bool × S))
      (len : S → Result Std.Usize),
      DerefMutAssumption held deref_mut ∧ HashSetInsertAssumption elems insert ∧
        HashSetLenAssumption elems len) ∧
    (∀ E : Type, ∃ (S Gw Gr : Type) (heldW : Gw → S) (heldR : Gr → S) (elems : S → List E)
      (deref_mut : Gw → Result (S × (S → Gw))) (deref : Gr → Result S)
      (len : S → Result Std.Usize),
      DerefMutAssumption heldW deref_mut ∧ DerefAssumption heldR deref ∧
        HashSetLenAssumption elems len) ∧
    (∀ (Tx C : Type) (conn : Tx → C), ∃ deref, DerefAssumption conn deref) := by
  classical
  let S := {l : List Std.I64 // l.length ≤ Std.Usize.max}
  let ins : S → Std.I64 → Result (Bool × S) := fun s x =>
    if x ∈ s.val then ok (false, s)
    else if h : s.val.length < Std.Usize.max then
      ok (true, ⟨x :: s.val, by simp only [List.length_cons]; omega⟩)
    else fail .panic
  refine ⟨⟨S, S, id, Subtype.val, fun g => ok (g, fun s => s), ins,
    fun s => ok (Std.Usize.ofNatCore s.val.length (by have := s.property; scalar_tac)),
    fun g => ⟨_, rfl, fun _ => rfl⟩, ?_, fun s => ⟨_, rfl, by simp⟩⟩, fun E => ?_,
    fun Tx C conn => ⟨fun t => ok (conn t), fun _ => rfl⟩⟩
  · intro s x hs
    by_cases hx : x ∈ s.val
    · refine ⟨false, s, by simp [ins, hx], by simp [hx], fun y => ⟨Or.inr, ?_⟩⟩
      rintro (rfl | h)
      · exact hx
      · exact h
    · have hl : s.val.length < Std.Usize.max := hs.resolve_left hx
      exact ⟨true, ⟨x :: s.val, by simp only [List.length_cons]; omega⟩,
        by simp [ins, hx, hl], by simp [hx], fun y => by simp⟩
  · let T := {l : List E // l.length ≤ Std.Usize.max}
    refine ⟨T, T, T, id, id, Subtype.val, fun g => ok (g, fun s => s), fun g => ok g,
      fun s => ok (Std.Usize.ofNatCore s.val.length (by have := s.property; scalar_tac)),
      fun g => ⟨_, rfl, fun _ => rfl⟩, fun g => rfl, fun s => ⟨_, rfl, by simp⟩⟩

theorem pair_eq_satisfiable (A B : Type) (pa : core.cmp.PartialEq A A)
    (pb : core.cmp.PartialEq B B) : ∃ eq, PairEqAssumption pa pb eq :=
  ⟨fun a b => do let r ← pa.eq a.1 b.1; if r then pb.eq a.2 b.2 else ok false, fun _ _ => rfl⟩

end Keystore2Verify.WitnessB3

namespace Keystore2Verify.WitnessB4
open Aeneas Aeneas.Std Result keystore2 Keystore2Verify.Externals Keystore2Verify.ExternalsMore
open Keystore2Verify.DatabaseKeystoreDb

/-!
# Models for the assumptions of the KeystoreDB operations

Each statement exhibits functions that satisfy a group of assumptions together: `query_row`,
`optional` and `Row::get` with one error type and its root cause; the `i64` and `Option<String>`
column conversions over the column values of the database core; `context` with a `&str` message
on errors whose cause chain can be walked; the contract for `find_auth_token_entry`; and
`and_then` at the closure of `dev_by_sec_level`. The row helpers below model the blob rows for the
witness of `load_blob_components` in `WitnessC2`. Where an assumption is stated at an extracted
symbol, the statement is about the assumption it instantiates.
-/

universe u

theorem query_row_assumptions_satisfiable :
    ∃ (Er : Type) (noRows : Er) (walksSql : Er → Prop) (rootSql : Er → ErrRoot),
      rootSql noRows = ErrRoot.other ∧
      (∀ (Rw T V FE : Type) (cell : Rw → Std.Usize → Option V)
        (colName : Rw → Std.Usize → List Std.U8) (fsk : FE → FromSqlErrorKind)
        (cr : V → Result (core.result.Result T FE)),
        ∃ get, RowGetAssumption cell colName fsk walksSql rootSql cr get) ∧
      (∀ (C F Rw T : Type) (P : Type u)
        (inst : core.ops.function.FnOnce F Rw (core.result.Result T Er))
        (dom : C → Str → P → Prop) (found : C → Str → P → Option (QueryRowOutcome Rw Er)),
        ∃ query_row, QueryRowAssumption inst dom found noRows query_row) ∧
      (∀ T : Type, ∃ optional, OptionalAssumption (T := T) noRows optional) := by
  classical
  refine ⟨Bool, true, fun _ => True, fun _ => .other, rfl, ?_, ?_, ?_⟩
  · intro Rw T V FE cell colName fsk cr
    refine ⟨fun row i => match cell row i with
      | none => ok (.Err false)
      | some v => do
        let r ← cr v
        match r with
        | .Ok x => ok (.Ok x)
        | .Err fe => (if fsk fe = .invalidType ∧ ¬ Utf8Ok (colName row i) then fail .panic
            else ok (.Err false)), ?_⟩
    intro row i
    refine ⟨fun h => ⟨false, by simp [h], trivial, rfl⟩, fun v hv => ⟨fun x hx => by simp [hv, hx],
      fun fe hfe _ hu => ⟨false, by simp [hv, hfe, hu], trivial, rfl⟩,
      fun fe hfe hk hu => by simp [hv, hfe, hk, hu],
      fun fe n hfe hk => ⟨false, by simp [hv, hfe, hk], trivial, rfl⟩,
      fun fe hfe hk => ⟨false, by simp [hv, hfe, hk]⟩, fun f hf => by simp [hv, hf],
      fun hdiv => by simp [hv, hdiv]⟩⟩
  · intro C F Rw T P inst dom found
    refine ⟨fun c sql p f => match found c sql p with
      | some (.row r) => inst.call_once f r
      | some (.failed x) => ok (.Err x)
      | some .noRow => ok (.Err true)
      | none => fail .panic, fun c sql p f _ =>
        ⟨fun r h => by simp [h], fun _ x h => by simp [h], fun _ h => by simp [h],
          fun h _ hy => by simp [h] at hy⟩⟩
  · intro T
    refine ⟨fun r => match r with
      | .Ok v => ok (.Ok (some v))
      | .Err e => if e = true then ok (.Ok none) else ok (.Err e),
      fun v => rfl, by simp, fun e he => by simp [he]⟩

theorem sql_reads_satisfiable :
    (∃ cr, I64FromSqlAssumption (Subtype.val : WitnessB3.SqlCol → SqlValue)
      (id : FromSqlErrorKind → FromSqlErrorKind) cr) ∧
    (∃ cr, OptionStringFromSqlAssumption (Subtype.val : WitnessB3.SqlCol → SqlValue)
      (id : FromSqlErrorKind → FromSqlErrorKind) cr) := by
  classical
  refine ⟨⟨fun v => match v with
      | ⟨.integer i, _⟩ => ok (.Ok i)
      | _ => ok (.Err .invalidType), ?_⟩, ⟨fun v => match v with
      | ⟨.null, _⟩ => ok (.Ok none)
      | ⟨.text bs, _⟩ =>
        if h : Utf8Ok bs then ok (.Ok (some (Classical.choose h))) else ok (.Err .other)
      | _ => ok (.Err .invalidType), ?_⟩⟩
  · rintro ⟨_ | i | _ | t | bs, hv⟩
    case integer =>
      refine ⟨fun j hj => ?_, fun hn => absurd ⟨i, rfl⟩ hn⟩
      simp only [SqlValue.integer.injEq] at hj; subst hj; rfl
    all_goals exact ⟨fun j hj => by simp at hj, fun _ => ⟨_, rfl, rfl⟩⟩
  · rintro ⟨_ | i | _ | t | bs, hv⟩
    case null =>
      exact ⟨fun _ => rfl, fun s hs => by simp at hs, fun bs hb => by simp at hb,
        fun h => absurd rfl h.1⟩
    case text =>
      refine ⟨fun h => by simp at h, fun s hs => ?_, fun bs hb hn => ?_,
        fun h => absurd ⟨t, rfl⟩ h.2⟩
      · simp only [SqlValue.text.injEq] at hs; subst hs
        have h : Utf8Ok (utf8Bytes s) := ⟨s, rfl⟩
        simp only [h, _root_.dite_true]
        exact congrArg (fun x => ok (core.result.Result.Ok (some x)))
          (WitnessB2.utf8Bytes_inj (Classical.choose_spec h))
      · simp only [SqlValue.text.injEq] at hb; subst hb
        simp only [hn, _root_.dite_false]
        exact ⟨_, rfl, rfl⟩
    all_goals exact ⟨fun h => by simp at h, fun s hs => by simp at hs,
      fun bs hb => by simp at hb, fun _ => ⟨_, rfl, rfl⟩⟩

theorem walked_context_satisfiable (T E C : Type) (walksE : E → Prop) (rootE : E → ErrRoot) :
    ∃ (Err : Type) (root : Err → ErrRoot)
      (ctx : core.result.Result T E → C → Result (core.result.Result T Err)),
      WalkedContextAssumption walksE rootE root ctx :=
  ⟨ErrRoot, id, fun r _ => match r with
      | .Ok v => ok (.Ok v)
      | .Err x => ok (.Err (rootE x)),
    fun _ _ _ => rfl, fun _ _ _ => ⟨_, rfl, rfl⟩⟩

theorem find_auth_token_entry_satisfiable (P : Type)
    (inst : core.ops.function.Fn P database.AuthTokenEntry Bool)
    (tokens : database.perboot.PerbootDB → List database.AuthTokenEntry) :
    ∃ find, FindAuthTokenEntryAssumption inst tokens find := by
  classical
  refine ⟨fun pd p =>
    if (∀ x ∈ tokens pd, ∃ b, inst.call p x = ok b) then
      ok (((tokens pd).filter (fun x => decide (inst.call p x = ok true))).argmax
        (fun x => x.time_received.val)) else fail .panic,
    fun pd p hall => ⟨_, ite_eq_left hall⟩, ?_, ?_⟩
  · intro pd p o h
    dsimp only at h
    by_cases hall : ∀ x ∈ tokens pd, ∃ b, inst.call p x = ok b
    · rw [ite_eq_left hall, Result.ok.injEq] at h
      subst h
      refine ⟨?_, fun x hx => ?_⟩
      · rw [List.argmax_eq_none, List.filter_eq_nil_iff]
        constructor
        · intro hnil x hx
          obtain ⟨b, hb⟩ := hall x hx
          cases b
          · exact hb
          · exact absurd (by simp [hb]) (hnil x hx)
        · intro hf x hx
          simp [hf x hx]
      · have hm := List.argmax_mem hx
        obtain ⟨hxt, hxp⟩ := List.mem_filter.mp hm
        refine ⟨hxt, by simpa using hxp, fun y hy hpy => ?_⟩
        exact List.le_of_mem_argmax (f := fun x : database.AuthTokenEntry => x.time_received.val)
          (List.mem_filter.mpr ⟨hy, decide_eq_true hpy⟩) hx
    · rw [ite_eq_right hall] at h
      exact absurd h (by simp)
  · intro pd p o h
    dsimp only at h
    by_cases hall : ∀ x ∈ tokens pd, ∃ b, inst.call p x = ok b
    · exact hall
    · rw [ite_eq_right hall] at h
      exact absurd h (by simp)

/-- The newest row of the type `t` among `rs`, as the model of `load_blob_components` picks it. -/
private def newest (rs : List BlobEntryRow) (t : database.SubComponentType) :
    Option BlobEntryRow :=
  (rs.filter (fun r => decide (r.2.1 = t))).argmax (fun r => r.1.val)

private theorem newest_eq_none {rs : List BlobEntryRow} {t : database.SubComponentType} :
    newest rs t = none ↔ ¬ ∃ r ∈ rs, r.2.1 = t := by
  simp only [newest, List.argmax_eq_none, List.filter_eq_nil_iff, decide_eq_true_eq]
  exact ⟨fun h ⟨r, hr, ht⟩ => h r hr ht, fun h r hr ht => h ⟨r, hr, ht⟩⟩

private theorem newest_of_eq_some {rs : List BlobEntryRow} {t : database.SubComponentType}
    {r : BlobEntryRow} (h : newest rs t = some r) : NewestOf rs t (r.1, t, r.2.2) := by
  have hm : r ∈ (rs.filter (fun r => decide (r.2.1 = t))).argmax (fun r => r.1.val) := h
  obtain ⟨hr, ht⟩ := List.mem_filter.mp (List.argmax_mem hm)
  rw [decide_eq_true_eq] at ht
  obtain ⟨a, b, c⟩ := r
  simp only at ht
  subst ht
  refine ⟨hr, rfl, fun r' hr' ht' => ?_⟩
  exact List.le_of_mem_argmax (f := fun r : BlobEntryRow => r.1.val)
    (List.mem_filter.mpr ⟨hr', decide_eq_true ht'⟩) hm

/-- The key blob row that the model of `load_blob_components` loads. -/
private noncomputable def keyPart (km : Bool) (rs : List BlobEntryRow) : Option BlobEntryRow :=
  if km then newest rs database.SubComponentType.KEY_BLOB else none

private theorem keyPart_eq_none {km : Bool} {rs : List BlobEntryRow} :
    keyPart km rs = none ↔
      (km = false ∨ ¬ ∃ r ∈ rs, r.2.1 = database.SubComponentType.KEY_BLOB) := by
  unfold keyPart
  cases km
  · simp
  · rw [ite_eq_left rfl, newest_eq_none]
    exact ⟨Or.inr, fun h => h.resolve_left (by decide)⟩

private theorem keyPart_eq_some {km : Bool} {rs : List BlobEntryRow} {r : BlobEntryRow}
    (h : keyPart km rs = some r) :
    km = true ∧ newest rs database.SubComponentType.KEY_BLOB = some r := by
  unfold keyPart at h
  cases km
  · simp at h
  · rw [ite_eq_left rfl] at h
    exact ⟨rfl, h⟩

/-- The certificate or chain part that the model of `load_blob_components` returns, when it
returns: `some none` when it is not loaded or there is no row of the type `t`, `some (some b)` when
the newest such row holds the blob `b`, and `none` (the model panics, as Rust returns an error)
when that row holds no blob. -/
private noncomputable def certPart (pub : Bool) (rs : List BlobEntryRow)
    (t : database.SubComponentType) : Option (Option (alloc.vec.Vec Std.U8)) :=
  if pub then
    match newest rs t with
    | none => some none
    | some r => r.2.2.map some
  else some none

private theorem certPart_spec {pub : Bool} {rs : List BlobEntryRow}
    {t : database.SubComponentType} {c : Option (alloc.vec.Vec Std.U8)}
    (h : certPart pub rs t = some c) :
    (c = none ↔ (pub = false ∨ ¬ ∃ r ∈ rs, r.2.1 = t)) ∧
    (∀ b, c = some b → ∃ id, NewestOf rs t (id, t, some b)) := by
  unfold certPart at h
  cases pub
  · simp only [Bool.false_eq_true, ite_false, Option.some.injEq] at h
    subst h
    exact ⟨iff_of_true rfl (Or.inl rfl), fun b hb => by simp at hb⟩
  · rw [ite_eq_left rfl] at h
    cases hn : newest rs t with
    | none =>
      rw [hn] at h
      dsimp only at h
      rw [Option.some.injEq] at h
      subst h
      exact ⟨iff_of_true rfl (Or.inr (newest_eq_none.mp hn)), fun b hb => by simp at hb⟩
    | some r =>
      rw [hn] at h
      dsimp only at h
      have hr := newest_of_eq_some hn
      obtain ⟨b', hb'⟩ : ∃ b', r.2.2 = some b' := by
        cases h2 : r.2.2 with
        | none => rw [h2] at h; simp at h
        | some b' => exact ⟨b', rfl⟩
      rw [hb', Option.map_some, Option.some.injEq] at h
      subst h
      refine ⟨iff_of_false (by simp) ?_, fun b hb => ?_⟩
      · rintro (h0 | h0)
        · exact absurd h0 (by decide)
        · exact h0 ⟨_, hr.1, hr.2.1⟩
      · simp only [Option.some.injEq] at hb
        subst hb
        rw [hb'] at hr
        exact ⟨r.1, hr⟩

open Classical in
/-- An error whose root cause has the class `c`, as the model of `load_blob_components` returns
it, or a failure when no error has that class. -/
private noncomputable def errOfClass (root : anyhow.Error → ErrRoot) (c : ErrRoot) :
    Result (core.result.Result BlobComponents anyhow.Error) :=
  if h : ∃ e, root e = c then ok (.Err (Classical.choose h)) else fail .panic

private theorem errOfClass_spec {root : anyhow.Error → ErrRoot} {c : ErrRoot}
    {r : core.result.Result BlobComponents anyhow.Error} (h : errOfClass root c = ok r) :
    ∃ e, r = .Err e ∧ root e = c := by
  unfold errOfClass at h
  split at h
  · rename_i hc
    simp only [Result.ok.injEq] at h
    exact ⟨_, h.symm, Classical.choose_spec hc⟩
  · simp at h

private theorem newest_id_eq {rs : List BlobEntryRow} {t : database.SubComponentType}
    {r r' : BlobEntryRow} (h : NewestOf rs t r) (h' : NewestOf rs t r') : r.1 = r'.1 := by
  apply IScalar.eq_of_val_eq
  have a := h.2.2 r' h'.1 h'.2.1
  have b := h'.2.2 r h.1 h.2.1
  omega

private theorem certPart_some {pub km : Bool} {rs : List BlobEntryRow}
    (t : database.SubComponentType) (hp : LoadedBlobsPresent rs km pub)
    (ht : t = database.SubComponentType.CERT ∨ t = database.SubComponentType.CERT_CHAIN) :
    ∃ c, certPart pub rs t = some c := by
  unfold certPart
  cases pub
  · exact ⟨none, by simp⟩
  · rw [ite_eq_left rfl]
    cases hn : newest rs t with
    | none => exact ⟨none, rfl⟩
    | some r =>
      have hs := hp _ (newest_of_eq_some hn) (Or.inr ⟨ht, rfl⟩)
      obtain ⟨b, hb⟩ : ∃ b, r.2.2 = some b := Option.isSome_iff_exists.mp hs
      exact ⟨some b, by simp [hb]⟩

private theorem keyPart_present {rs : List BlobEntryRow} {pub : Bool} {id : Std.I64}
    {b : alloc.vec.Vec Std.U8} (hp : LoadedBlobsPresent rs true pub)
    (hn : NewestOf rs database.SubComponentType.KEY_BLOB
      (id, database.SubComponentType.KEY_BLOB, some b)) :
    ∃ t b', keyPart true rs = some (id, t, some b') := by
  cases hr : newest rs database.SubComponentType.KEY_BLOB with
  | none => exact absurd (newest_eq_none.mp hr) (fun h => h ⟨_, hn.1, rfl⟩)
  | some r =>
    have hr' := newest_of_eq_some hr
    have hs := hp _ hr' (Or.inl ⟨rfl, rfl⟩)
    obtain ⟨b', hb'⟩ : ∃ b', r.2.2 = some b' := Option.isSome_iff_exists.mp hs
    have hid : r.1 = id := newest_id_eq hr' hn
    obtain ⟨i, t, ob⟩ := r
    simp only at hid hb'
    subst hid hb'
    exact ⟨t, b', by simp [keyPart, hr]⟩

theorem dev_by_sec_level_and_then_satisfiable (T U F : Type)
    (inst : core.ops.function.FnOnce F T (Option U)) :
    ∃ and_then, (∀ f, and_then none f = ok none) ∧ OptionAndThenAssumption inst and_then :=
  ⟨fun o f => match o with
      | none => ok none
      | some x => inst.call_once f x, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

end Keystore2Verify.WitnessB4

namespace Keystore2Verify.WitnessB5
open Aeneas Aeneas.Std Result keystore2 Keystore2Verify.Externals Keystore2Verify.ExternalsMore

/-!
# Models for the assumptions of the legacy blob loader

Each statement exhibits functions that satisfy an assumption about keystore2 code or a group of
them: `encode_alias` (a model that builds the ASCII string of the encoding); `is_keystore_alias`;
`read_generic_blob`, `read_generic_blob_decrypt_with`, `decrypt_if_required` and
`read_key_parameters`, alone and together, with one type of errors (a class and a detail), one
pair of classifiers and one observation of walkable errors, for every observation of paths and
files; the key derivation and the conversion into a `ZVec` that `load_super_key` uses; a closure
that `MakeFilenameClosure` admits; a decryption closure that `EntryDecryptClosure` admits; and
`context` seen through one observation of the errors. Where an assumption is stated at an extracted
symbol, the statement is about the assumption it instantiates.
-/

/-- The string of the ASCII bytes `bs`. -/
private def asciiString (bs : List Std.U8) : String :=
  bs.foldl (fun s b => s.push (Char.ofNat b.val)) ""

private theorem utf8Bytes_push_ascii (s : String) (n : Nat) (h : n < 128) :
    utf8Bytes (s.push (Char.ofNat n)) = utf8Bytes s ++ [⟨BitVec.ofNat 8 n⟩] := by
  unfold utf8Bytes
  rw [String.toByteArray_push, List.utf8Encode_singleton]
  have hc : String.utf8EncodeChar (Char.ofNat n) = [UInt8.ofNat n] := by
    have hv : (Char.ofNat n).val.toNat = n := by
      simp [Char.ofNat, Char.ofNatAux, show n.isValidChar from Or.inl (by omega)]
    simp [String.utf8EncodeChar, hv, show n ≤ 127 by omega]
  rw [hc]
  simp
  rfl

private theorem utf8Bytes_empty : utf8Bytes "" = [] := by decide

private theorem asciiString_foldl (s : String) (bs : List Std.U8) (h : ∀ b ∈ bs, b.val < 128) :
    utf8Bytes (bs.foldl (fun s b => s.push (Char.ofNat b.val)) s) = utf8Bytes s ++ bs := by
  induction bs generalizing s with
  | nil => simp
  | cons b bs ih =>
    simp only [List.foldl_cons]
    rw [ih _ (fun x hx => h x (List.mem_cons_of_mem _ hx)),
      utf8Bytes_push_ascii _ _ (h b List.mem_cons_self)]
    have : (⟨BitVec.ofNat 8 b.val⟩ : Std.U8) = b := by
      cases b; simp [UScalar.val]
    rw [this]; simp

private theorem encodeByte_lt (c : Std.U8) : ∀ b ∈ LegacyBlob.encodeByte c, b.val < 128 := by
  intro b hb
  unfold LegacyBlob.encodeByte at hb
  have hc : c.val < 256 := c.hBounds
  split at hb
  · rename_i h; simp only [List.mem_singleton] at hb; subst hb; omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · change (BitVec.ofNat 8 _).toNat < 128
      simp only [BitVec.toNat_ofNat]; omega
    · change (BitVec.ofNat 8 _).toNat < 128
      simp only [BitVec.toNat_ofNat]; omega

theorem encode_alias_satisfiable : ∃ enc, LegacyBlob.EncodeAliasAssumption enc := by
  refine ⟨fun t => ok (asciiString (LegacyBlob.encodeAlias t.val)), fun t _ => ⟨_, rfl, ?_⟩⟩
  change utf8Bytes (asciiString _) = _
  unfold asciiString
  rw [asciiString_foldl _ _ ?_, utf8Bytes_empty, List.nil_append]
  intro b hb
  simp only [LegacyBlob.encodeAlias, List.mem_flatMap] at hb
  obtain ⟨c, _, hc⟩ := hb
  exact encodeByte_lt c b hc

/-- The errors of the model of the legacy blob contracts: a class and a detail. -/
private abbrev ModelErr : Type := ErrRoot × ErrDetail

/-- The response code `VALUE_CORRUPTED`. -/
private noncomputable abbrev valueCorrupted : Result Std.I32 :=
  android_system_keystore2.aidl.android.system.keystore2.ResponseCode.ResponseCode.VALUE_CORRUPTED

/-- The type of the decryption closures of the model. -/
private abbrev ModelDecryptFn (F : Type) : Type :=
  core.ops.function.FnOnce F ((Slice Std.U8) × (Slice Std.U8) × (Slice Std.U8) ×
    (Option (Slice Std.U8)) × (Option Std.Usize))
    (core.result.Result keystore2_crypto.zvec.ZVec ModelErr)

open Classical in
/-- The model error for `Rc VALUE_CORRUPTED`. -/
private noncomputable def vcErr : ModelErr :=
  if h : ∃ rc, valueCorrupted = ok rc then (.ks (error.Error.Rc (Classical.choose h)), .unknown)
  else (.other, .unknown)

private theorem vcErr_spec {rc : Std.I32}
    (h : valueCorrupted = ok rc) : vcErr.1 = ErrRoot.ks (error.Error.Rc rc) := by
  have he : ∃ rc, valueCorrupted = ok rc := ⟨rc, h⟩
  unfold vcErr
  rw [dite_eq_left he]
  have hc := (Classical.choose_spec he).symm.trans h
  simp only [Result.ok.injEq] at hc
  rw [hc]

private theorem blobValueOf_unique {bs : List Std.U8} {v w : legacy_blob.BlobValue}
    (hv : LegacyBlob.BlobValueOf bs v) (hw : LegacyBlob.BlobValueOf bs w) : v = w := by
  cases v <;> cases w <;> simp only [LegacyBlob.BlobValueOf] at hv hw
  case PwEncrypted.PwEncrypted =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := hv
    obtain ⟨h1', h2', h3', h4', h5'⟩ := hw
    rw [h2] at h2'
    simp only [Option.some.injEq] at h2'
    congr 1
    · rw [alloc.vec.Vec.eq_iff]; exact h3.trans h3'.symm
    · rw [alloc.vec.Vec.eq_iff]; exact h4.trans h4'.symm
    · rw [alloc.vec.Vec.eq_iff]; exact h5.trans h5'.symm
    · rw [alloc.vec.Vec.eq_iff]; exact h2'
    · rw [UScalar.eq_equiv]; omega
  all_goals simp_all [alloc.vec.Vec.eq_iff]

private theorem badLen_not_headerOk {bs : List Std.U8} (h : LegacyBlob.BlobBadLen bs) :
    ¬ LegacyBlob.BlobHeaderOk bs := by
  unfold LegacyBlob.BlobBadLen at h
  unfold LegacyBlob.BlobHeaderOk
  omega

private theorem badLen_not_corrupted {bs : List Std.U8} (h : LegacyBlob.BlobBadLen bs) :
    ¬ LegacyBlob.BlobCorrupted bs := by
  rintro (⟨h1, h2⟩ | ⟨hh, _⟩)
  · unfold LegacyBlob.BlobBadLen at h
    omega
  · exact badLen_not_headerOk h hh

private theorem valueOf_not_corrupted {bs : List Std.U8} {v : legacy_blob.BlobValue}
    (hh : LegacyBlob.BlobHeaderOk bs) (hv : LegacyBlob.BlobValueOf bs v) :
    ¬ LegacyBlob.BlobCorrupted bs := by
  rintro (⟨_, h0⟩ | ⟨_, ⟨h1, hs⟩ | hu⟩)
  · exact h0 hh.2.1
  · cases v <;> simp only [LegacyBlob.BlobValueOf] at hv <;> simp_all
  · cases v <;> simp only [LegacyBlob.BlobValueOf] at hv <;> simp_all

private theorem kmPlain_no_value {bs : List Std.U8} {v : legacy_blob.BlobValue}
    (hk : LegacyBlob.BlobKmPlain bs) : ¬ LegacyBlob.BlobValueOf bs v := by
  obtain ⟨_, h1, h2⟩ := hk
  intro hv
  cases v <;> simp only [LegacyBlob.BlobValueOf] at hv <;> simp_all

private theorem kmPlain_not_badLen {bs : List Std.U8} (hk : LegacyBlob.BlobKmPlain bs) :
    ¬ LegacyBlob.BlobBadLen bs :=
  fun hb => badLen_not_headerOk hb hk.1

private theorem kmPlain_not_corrupted {bs : List Std.U8} (hk : LegacyBlob.BlobKmPlain bs) :
    ¬ LegacyBlob.BlobCorrupted bs := by
  obtain ⟨hh, h1, _⟩ := hk
  rintro (⟨_, h0⟩ | ⟨_, ⟨h2, _⟩ | hu⟩)
  · exact h0 hh.2.1
  · omega
  · simp [h1] at hu

open Classical in
/-- The model of reading a blob file with the bytes `bs`, with the conversion `zconv` of the value
of an unencrypted Keymaster blob. -/
private noncomputable def blobRead (zconv : LegacyBlob.ZVecConv) (bs : List Std.U8) :
    Result (core.result.Result (Option legacy_blob.Blob) ModelErr) :=
  if h : LegacyBlob.BlobHeaderOk bs ∧ ∃ v, LegacyBlob.BlobValueOf bs v then
    ok (.Ok (some { flags := bs.getD 2 0#u8, value := Classical.choose h.2 }))
  else if LegacyBlob.BlobKmPlain bs then
    match zconv (LegacyBlob.blobPayload bs) with
    | .Ok z => ok (.Ok (some { flags := bs.getD 2 0#u8, value := .Decrypted z }))
    | .Err _ => ok (.Err (.other, .unknown))
  else if LegacyBlob.BlobBadLen bs then ok (.Err (.other, .unknown)) else ok (.Err vcErr)

private theorem blobRead_spec (h64 : System.Platform.numBits = 64) (zconv : LegacyBlob.ZVecConv)
    (walks : ModelErr → Prop) (hw : ∀ e, walks e) (bs : List Std.U8) :
    LegacyBlob.BlobBytesRead h64 zconv Prod.fst walks bs (blobRead zconv bs) := by
  unfold blobRead
  by_cases h : LegacyBlob.BlobHeaderOk bs ∧ ∃ v, LegacyBlob.BlobValueOf bs v
  · rw [dite_eq_left h]
    have hnk : ¬ LegacyBlob.BlobKmPlain bs := fun hk =>
      kmPlain_no_value hk (Classical.choose_spec h.2)
    refine ⟨fun _ v hv => ?_, fun hk => absurd hk hnk, fun hk => absurd hk hnk,
      fun hb => absurd h.1 (badLen_not_headerOk hb),
      fun hc => absurd hc (valueOf_not_corrupted h.1 (Classical.choose_spec h.2))⟩
    rw [blobValueOf_unique (Classical.choose_spec h.2) hv]
  · rw [dite_eq_right h]
    by_cases hk : LegacyBlob.BlobKmPlain bs
    · rw [ite_eq_left hk]
      refine ⟨fun hh v hv => absurd ⟨hh, v, hv⟩ h, fun _ z hz => by simp [hz],
        fun _ x hx => ⟨(.other, .unknown), by simp [hx], rfl, hw _⟩,
        fun hb => absurd hb (kmPlain_not_badLen hk),
        fun hc => absurd hc (kmPlain_not_corrupted hk)⟩
    · rw [ite_eq_right hk]
      refine ⟨fun hh v hv => absurd ⟨hh, v, hv⟩ h, fun hk' => absurd hk' hk,
        fun hk' => absurd hk' hk, fun hb => ?_, fun hc rc hrc => ?_⟩
      · rw [ite_eq_left hb]
        exact ⟨_, rfl, rfl, hw _⟩
      · rw [ite_eq_right (fun hb => badLen_not_corrupted hb hc)]
        exact ⟨_, rfl, vcErr_spec hrc, hw _⟩

/-- The model of a step that runs a decryption `r` and builds a value from the plaintext with
`g`. -/
private noncomputable def outcomeWith {T : Type}
    (r : Result (core.result.Result keystore2_crypto.zvec.ZVec ModelErr))
    (g : keystore2_crypto.zvec.ZVec → Result T) : Result (core.result.Result T ModelErr) := do
  let x ← r
  match x with
  | .Ok z => do let t ← g z; ok (core.result.Result.Ok t)
  | .Err e => ok (core.result.Result.Err e)

private theorem outcomeWith_spec {T : Type} (walks : ModelErr → Prop)
    (r : Result (core.result.Result keystore2_crypto.zvec.ZVec ModelErr)) (flags : Std.U8)
    (mk : keystore2_crypto.zvec.ZVec → Slice Std.U8 → legacy_blob.BlobValue → Prop)
    (wrap : legacy_blob.Blob → T) (g : keystore2_crypto.zvec.ZVec → Result T)
    (hg : ∀ z s, LegacyBlob.zvecSlice z = ok s →
      ∃ v, mk z s v ∧ g z = ok (wrap { flags := flags, value := v })) :
    LegacyBlob.DecryptOutcome Prod.fst Prod.snd walks r flags mk wrap (outcomeWith r g) := by
  refine ⟨fun z s hr hs => ?_,
    fun x hr hwx => ⟨x, by simp [outcomeWith, hr], rfl, rfl, hwx⟩,
    fun er hr => by simp [outcomeWith, hr]⟩
  obtain ⟨v, hv, hgz⟩ := hg z s hs
  exact ⟨v, hv, by simp [outcomeWith, hr, hgz]⟩

/-- The model of building a value with `mkv` from the bytes of a plaintext. -/
private noncomputable def fromPlain {T : Type} (flags : Std.U8)
    (mkv : alloc.vec.Vec Std.U8 → legacy_blob.BlobValue) (wrap : legacy_blob.Blob → T)
    (z : keystore2_crypto.zvec.ZVec) : Result T := do
  let s ← LegacyBlob.zvecSlice z
  ok (wrap { flags := flags, value := mkv (alloc.vec.Vec.from s.val s.property) })

private theorem fromPlain_generic {T : Type} (flags : Std.U8) (wrap : legacy_blob.Blob → T)
    (z : keystore2_crypto.zvec.ZVec) (s : Slice Std.U8) (hs : LegacyBlob.zvecSlice z = ok s) :
    ∃ v, LegacyBlob.GenericOf s v ∧
      fromPlain flags .Generic wrap z = ok (wrap { flags := flags, value := v }) :=
  ⟨_, ⟨_, rfl, alloc.vec.Vec.from_val s.val s.property⟩, by simp [fromPlain, hs]⟩

private theorem fromPlain_chars {T : Type} (flags : Std.U8) (wrap : legacy_blob.Blob → T)
    (z : keystore2_crypto.zvec.ZVec) (s : Slice Std.U8) (hs : LegacyBlob.zvecSlice z = ok s) :
    ∃ v, LegacyBlob.CharacteristicsOf s v ∧
      fromPlain flags .Characteristics wrap z = ok (wrap { flags := flags, value := v }) :=
  ⟨_, ⟨_, rfl, alloc.vec.Vec.from_val s.val s.property⟩, by simp [fromPlain, hs]⟩

/-- `read_generic_blob` has a model for every observation of paths, files and conversions, with an
observation `walks` that holds of every error. -/
theorem read_generic_blob_satisfiable (h64 : System.Platform.numBits = 64)
    (pview : std.path.Path → List Std.U8)
    (file : List Std.U8 → Option LegacyBlob.FileRead) (zconv : LegacyBlob.ZVecConv)
    (walks : ModelErr → Prop) (hw : ∀ e, walks e) :
    ∃ rgb, LegacyBlob.ReadGenericBlobAssumption h64 pview file zconv
      (Prod.fst : ModelErr → ErrRoot) walks rgb := by
  refine ⟨fun p => match file (pview p) with
    | some .absent => ok (.Ok none)
    | some .failed => ok (.Err (.other, .unknown))
    | some (.bytes bs) => blobRead zconv bs
    | none => fail .panic,
    ⟨fun p => ⟨fun h => ?_, fun h => ?_, fun bs h => ?_⟩, fun p y hy => ?_⟩⟩
  · simp only [h]
  · simp only [h]
    exact ⟨_, rfl, rfl, hw _⟩
  · simp only [h]
    exact blobRead_spec h64 zconv walks hw bs
  · cases hf : file (pview p) with
    | none => simp [hf] at hy
    | some fr => exact ⟨fr, rfl⟩

/-- The model of `read_generic_blob_decrypt_with` on a value `v` of a blob file with the flags
`flags`: `EncryptedGeneric`, `Encrypted` and `PwEncrypted` call the closure, the others are
returned. -/
private noncomputable def valueWith {F : Type}
    (inst : ModelDecryptFn F)
    (f : F) (flags : Std.U8) :
    legacy_blob.BlobValue → Result (core.result.Result (Option legacy_blob.Blob) ModelErr)
  | .EncryptedGeneric iv tag d =>
    outcomeWith (inst.call_once f (alloc.vec.Vec.deref d, alloc.vec.Vec.deref iv,
      alloc.vec.Vec.deref tag, none, none)) (fromPlain flags .Generic some)
  | .Encrypted iv tag d =>
    outcomeWith (inst.call_once f (alloc.vec.Vec.deref d, alloc.vec.Vec.deref iv,
      alloc.vec.Vec.deref tag, none, none))
      (fun z => ok (some { flags := flags, value := .Decrypted z }))
  | .PwEncrypted iv tag d salt n =>
    outcomeWith (inst.call_once f (alloc.vec.Vec.deref d, alloc.vec.Vec.deref iv,
      alloc.vec.Vec.deref tag, some (alloc.vec.Vec.deref salt), some n))
      (fun z => ok (some { flags := flags, value := .Decrypted z }))
  | v => ok (.Ok (some { flags := flags, value := v }))

open Classical in
private noncomputable def blobReadWith {F : Type} (zconv : LegacyBlob.ZVecConv)
    (inst : ModelDecryptFn F)
    (f : F) (bs : List Std.U8) : Result (core.result.Result (Option legacy_blob.Blob) ModelErr) :=
  if h : LegacyBlob.BlobHeaderOk bs ∧ ∃ v, LegacyBlob.BlobValueOf bs v then
    valueWith inst f (bs.getD 2 0#u8) (Classical.choose h.2)
  else blobRead zconv bs

private theorem blobReadWith_value {F : Type} (zconv : LegacyBlob.ZVecConv)
    (inst : ModelDecryptFn F)
    (f : F) {bs : List Std.U8} {v : legacy_blob.BlobValue} (hh : LegacyBlob.BlobHeaderOk bs)
    (hv : LegacyBlob.BlobValueOf bs v) :
    blobReadWith zconv inst f bs = valueWith inst f (bs.getD 2 0#u8) v := by
  have h : LegacyBlob.BlobHeaderOk bs ∧ ∃ v, LegacyBlob.BlobValueOf bs v := ⟨hh, v, hv⟩
  unfold blobReadWith
  rw [dite_eq_left h, blobValueOf_unique (Classical.choose_spec h.2) hv]

private theorem blobReadWith_other {F : Type} (zconv : LegacyBlob.ZVecConv)
    (inst : ModelDecryptFn F)
    (f : F) {bs : List Std.U8}
    (hn : ¬ (LegacyBlob.BlobHeaderOk bs ∧ ∃ v, LegacyBlob.BlobValueOf bs v)) :
    blobReadWith zconv inst f bs = blobRead zconv bs := by
  unfold blobReadWith
  rw [dite_eq_right hn]

open Classical in
/-- The encrypted variants for which the reader invokes its closure. -/
noncomputable def modelDecryptCalled (file : Option LegacyBlob.FileRead) : Bool :=
  match file with
  | some (.bytes bs) => decide (LegacyBlob.BlobHeaderOk bs ∧
      ∃ v a, LegacyBlob.BlobValueOf bs v ∧ LegacyBlob.CallbackArgs v a)
  | _ => false

/-- `read_generic_blob_decrypt_with` has a model for every closure, every observation of paths,
files and closure drops, and every conversion of a plaintext Keymaster payload, with an observation
`walks` that holds of every error. -/
theorem read_generic_blob_decrypt_with_satisfiable (h64 : System.Platform.numBits = 64)
    (pview : std.path.Path → List Std.U8)
    (file : List Std.U8 → Option LegacyBlob.FileRead) (zconv : LegacyBlob.ZVecConv)
    (walks : ModelErr → Prop) (hw : ∀ e, walks e) (F : Type) (inst : ModelDecryptFn F) :
    ∃ rgbd, ∀ drops : F → Prop, LegacyBlob.ReadGenericBlobDecryptWithAssumption h64 inst pview file
      Prod.fst Prod.snd walks drops zconv
      (fun p _ => modelDecryptCalled (file (pview p))) rgbd := by
  classical
  refine ⟨fun p f => match file (pview p) with
    | some .absent => ok (.Ok none)
    | some .failed => ok (.Err (.other, .unknown))
    | some (.bytes bs) => blobReadWith zconv inst f bs
    | none => fail .panic,
    fun _ => ⟨fun p f => ⟨fun observed ho => ?_, fun _ => ⟨fun h => ?_, fun h => ?_,
      fun bs h => ⟨fun hb => ?_, fun hc rc hrc => ?_, fun hh v hv hi => ?_, fun hk => ?_⟩⟩,
      fun bs iv tag d h hh hv => ?_, fun bs iv tag d h hh hv => ?_,
      fun bs iv tag d salt n h hh hv => ?_⟩,
      fun p f y hy => ?_⟩⟩
  · cases observed <;> simp [ho, modelDecryptCalled]
  · simp only [h]
  · simp only [h]
    exact ⟨_, rfl, rfl, hw _⟩
  · simp only [h]
    rw [blobReadWith_other zconv inst f (fun h' => badLen_not_headerOk hb h'.1)]
    exact (blobRead_spec h64 zconv walks hw bs).2.2.2.1 hb
  · simp only [h]
    rw [blobReadWith_other zconv inst f (fun h' => valueOf_not_corrupted h'.1
      (Classical.choose_spec h'.2) hc)]
    exact (blobRead_spec h64 zconv walks hw bs).2.2.2.2 hc rc hrc
  · simp only [h]
    rw [blobReadWith_value zconv inst f hh hv]
    cases v <;> simp [LegacyBlob.blobValueIndex] at hi <;> rfl
  · simp only [h]
    rw [blobReadWith_other zconv inst f
      (fun h' => kmPlain_no_value hk (Classical.choose_spec h'.2))]
    have hn : ¬ (LegacyBlob.BlobHeaderOk bs ∧
        ∃ v a, LegacyBlob.BlobValueOf bs v ∧ LegacyBlob.CallbackArgs v a) := by
      rintro ⟨_, v, _, hv, _⟩
      exact kmPlain_no_value hk hv
    exact ⟨by simpa only [modelDecryptCalled, decide_eq_false_iff_not] using hn,
      (blobRead_spec h64 zconv walks hw bs).2.1 hk, (blobRead_spec h64 zconv walks hw bs).2.2.1 hk⟩
  · simp only [h]
    rw [blobReadWith_value zconv inst f hh hv]
    constructor
    · simp only [modelDecryptCalled, decide_eq_true_eq]
      exact ⟨hh, .EncryptedGeneric iv tag d, _, hv, rfl⟩
    · exact outcomeWith_spec walks _ _ _ some _ (fun z s hs => fromPlain_generic _ some z s hs)
  · simp only [h]
    rw [blobReadWith_value zconv inst f hh hv]
    constructor
    · simp only [modelDecryptCalled, decide_eq_true_eq]
      exact ⟨hh, .Encrypted iv tag d, _, hv, rfl⟩
    · exact outcomeWith_spec walks _ _ _ some _ (fun z _ _ => ⟨_, rfl, rfl⟩)
  · simp only [h]
    rw [blobReadWith_value zconv inst f hh hv]
    constructor
    · simp only [modelDecryptCalled, decide_eq_true_eq]
      exact ⟨hh, .PwEncrypted iv tag d salt n, _, hv, rfl⟩
    · exact outcomeWith_spec walks _ _ _ some _ (fun z _ _ => ⟨_, rfl, rfl⟩)
  · cases hf : file (pview p) with
    | none => simp [hf] at hy
    | some fr => exact ⟨fr, rfl⟩

/-- The model of `decrypt_if_required` with the decryption `dec`. -/
private noncomputable def dirModel {K : Type}
    (dec : K → Slice Std.U8 → Slice Std.U8 → Slice Std.U8 →
      Result (core.result.Result keystore2_crypto.zvec.ZVec ModelErr))
    (sk : Option K) (b : legacy_blob.Blob) :
    Result (core.result.Result legacy_blob.Blob ModelErr) :=
  match b.value, sk with
  | .EncryptedCharacteristics iv tag d, some k =>
    outcomeWith (dec k (alloc.vec.Vec.deref d) (alloc.vec.Vec.deref iv) (alloc.vec.Vec.deref tag))
      (fromPlain b.flags .Characteristics id)
  | .Encrypted iv tag d, some k =>
    outcomeWith (dec k (alloc.vec.Vec.deref d) (alloc.vec.Vec.deref iv) (alloc.vec.Vec.deref tag))
      (fun z => ok { flags := b.flags, value := .Decrypted z })
  | .EncryptedGeneric iv tag d, some k =>
    outcomeWith (dec k (alloc.vec.Vec.deref d) (alloc.vec.Vec.deref iv) (alloc.vec.Vec.deref tag))
      (fromPlain b.flags .Generic id)
  | .EncryptedCharacteristics _ _ _, none | .Encrypted _ _ _, none | .EncryptedGeneric _ _ _, none
  | .PwEncrypted _ _ _ _ _, _ => ok (.Err (.other, .legacy legacy_blob.Error.LockedComponent))
  | _, _ => ok (.Ok b)

/-- The model error for `Error::LockedComponent`. -/
private abbrev lockedErr : ModelErr := (.other, .legacy legacy_blob.Error.LockedComponent)

theorem decrypt_if_required_satisfiable (K : Type) (isKey : K → Prop)
    (dec : K → Slice Std.U8 → Slice Std.U8 → Slice Std.U8 →
      Result (core.result.Result keystore2_crypto.zvec.ZVec ModelErr))
    (walks : ModelErr → Prop) (hw : walks lockedErr) :
    ∃ dir, LegacyBlob.DecryptIfRequiredAssumption isKey dec Prod.fst Prod.snd walks dir := by
  refine ⟨dirModel dec, fun sk b hi => ?_, fun sk b hi => ?_, fun k flags iv tag d _ => ?_,
    fun k flags iv tag d _ => ?_, fun k flags iv tag d _ => ?_⟩
  · obtain ⟨flags, v⟩ := b
    cases v <;> cases sk <;> simp [LegacyBlob.blobValueIndex] at hi <;> rfl
  · obtain ⟨flags, v⟩ := b
    cases v <;> cases sk <;> simp [LegacyBlob.blobValueIndex] at hi <;>
      exact ⟨_, rfl, rfl, rfl, hw⟩
  · exact outcomeWith_spec walks _ _ _ id _ (fun z s hs => fromPlain_chars _ id z s hs)
  · exact outcomeWith_spec walks _ _ _ id _ (fun z _ _ => ⟨_, rfl, rfl⟩)
  · exact outcomeWith_spec walks _ _ _ id _ (fun z s hs => fromPlain_generic _ id z s hs)

private theorem frameParams_rest_le {bs : List Std.U8} {f : LegacyBlob.ParamSections}
    (h : LegacyBlob.frameParams bs = .ok f) : f.rest.length ≤ bs.length := by
  unfold LegacyBlob.frameParams at h
  split_ifs at h
  simp only [LegacyBlob.ParamFraming.ok.injEq] at h
  subst h
  simp only [List.length_drop]
  omega

private theorem le32_lt (bs : List Std.U8) : LegacyBlob.le32 bs < 4294967296 := by
  unfold LegacyBlob.le32 LegacyBlob.blobByte
  have h0 := (bs.getD 0 0#u8).hBounds
  have h1 := (bs.getD 1 0#u8).hBounds
  have h2 := (bs.getD 2 0#u8).hBounds
  have h3 := (bs.getD 3 0#u8).hBounds
  simp only [UScalarTy.numBits] at h0 h1 h2 h3
  omega

private theorem frameParams_count_lt {bs : List Std.U8} {f : LegacyBlob.ParamSections}
    (h : LegacyBlob.frameParams bs = .ok f) : f.count < 4294967296 := by
  unfold LegacyBlob.frameParams at h
  split_ifs at h
  simp only [LegacyBlob.ParamFraming.ok.injEq] at h
  subst h
  exact le32_lt _

private theorem decodeElems_length (ind : List Std.U8) :
    ∀ n el vals, LegacyBlob.decodeElems ind n el = .ok vals → vals.length ≤ n := by
  intro n
  induction n with
  | zero => intro el vals h; simp [LegacyBlob.decodeElems] at h; simp [← h]
  | succ n ih =>
    intro el vals h
    simp only [LegacyBlob.decodeElems] at h
    split at h
    · cases h
    · cases h
    · cases h
    · rename_i o w _
      split at h
      · rename_i vs hvs
        simp only [LegacyBlob.ElemsOutcome.ok.injEq] at h
        subst h
        have := ih _ _ hvs
        cases o <;> simp <;> omega
      · rename_i _ _ hne
        exact absurd h (hne vals)

/-- The model of `read_key_parameters`: a complete list gives the outcome of `decodeElems` on its
sections. -/
private noncomputable def rkpModel (s : Slice Std.U8) :
    Result (core.result.Result (alloc.vec.Vec key_parameter.KeyParameterValue) ModelErr ×
      Slice Std.U8) :=
  match LegacyBlob.frameParams s.val with
  | .ok f =>
    let rest := if h : f.rest.length ≤ Std.Usize.max then Slice.from f.rest h else s
    match LegacyBlob.decodeElems f.indirect f.count f.elements with
    | .ok vals => if h : vals.length ≤ Std.Usize.max
        then ok (.Ok (alloc.vec.Vec.from vals h), rest) else ok (.Err (.other, .unknown), rest)
    | .other => ok (.Err (.other, .unknown), rest)
    | .corrupted => ok (.Err vcErr, rest)
    | .overflow => ok (.Err (.other, .unknown), rest)
  | .short => ok (.Err (.other, .unknown), Slice.from [] (Nat.zero_le _))
  | .corrupted consumed =>
    ok (.Err vcErr, Slice.from (s.val.drop consumed) (by
      simp only [List.length_drop]
      exact Nat.le_trans (Nat.sub_le _ _) s.property))

/-- `read_key_parameters` has a model, with an observation `walks` that holds of every error. -/
theorem read_key_parameters_satisfiable (walks : ModelErr → Prop) (hw : ∀ e, walks e) :
    ∃ rkp, LegacyBlob.ReadKeyParametersAssumption (Err := ModelErr) Prod.fst walks rkp := by
  refine ⟨rkpModel, fun s f hf hno => ?_,
    fun s hf => ⟨(.other, .unknown), Slice.from [] (Nat.zero_le _), by simp [rkpModel, hf],
      Slice.from_val _ _, rfl, hw _⟩,
    fun s consumed hf rc hrc => ⟨vcErr, Slice.from (s.val.drop consumed) (by
      simp only [List.length_drop]
      exact Nat.le_trans (Nat.sub_le _ _) s.property), by simp [rkpModel, hf], Slice.from_val _ _,
      vcErr_spec hrc, hw _⟩⟩
  have hl : f.rest.length ≤ Std.Usize.max := by
    have := frameParams_rest_le hf
    have := s.property
    omega
  have hc := frameParams_count_lt hf
  have hu : 4294967295 ≤ Std.Usize.max := by scalar_tac
  cases hd : LegacyBlob.decodeElems f.indirect f.count f.elements with
  | ok vals =>
    have hlen : vals.length ≤ Std.Usize.max := by
      have := decodeElems_length _ _ _ _ hd
      omega
    exact ⟨.Ok (alloc.vec.Vec.from vals hlen), Slice.from f.rest hl,
      by simp [rkpModel, hf, hl, hd, hlen], Slice.from_val _ _,
      fun vals' hv => (by cases hv; exact ⟨_, rfl, alloc.vec.Vec.from_val _ _⟩),
      fun hv => (by cases hv), fun hv => (by cases hv)⟩
  | other =>
    exact ⟨.Err (.other, .unknown), Slice.from f.rest hl, by simp [rkpModel, hf, hl, hd],
      Slice.from_val _ _, fun _ hv => (by cases hv), fun _ => ⟨(.other, .unknown), rfl, rfl, hw _⟩,
      fun hv => (by cases hv)⟩
  | corrupted =>
    exact ⟨.Err vcErr, Slice.from f.rest hl, by simp [rkpModel, hf, hl, hd],
      Slice.from_val _ _, fun _ hv => (by cases hv), fun hv => (by cases hv),
      fun _ rc hrc => ⟨vcErr, rfl, vcErr_spec hrc, hw _⟩⟩
  | overflow => exact absurd hd hno

theorem is_keystore_alias_satisfiable : ∃ isk, LegacyBlob.IsKeystoreAliasAssumption isk :=
  ⟨fun t => ok (LegacyBlob.hasKnownPrefix t.val), fun _ => rfl⟩

private theorem passwordBytes_unique {pw : keystore2_crypto.Password} {b b' : List Std.U8}
    (h : LegacyBlob.PasswordBytes pw b) (h' : LegacyBlob.PasswordBytes pw b') : b = b' := by
  rcases h with ⟨s, rfl, rfl⟩ | ⟨z, s, rfl, hs, rfl⟩ <;>
    rcases h' with ⟨s', h1, rfl⟩ | ⟨z', s', h1, hs', rfl⟩ <;> cases h1
  · rfl
  · rw [hs] at hs'
    simp only [Result.ok.injEq] at hs'
    rw [hs']

/-- Apply the two length checks of crypto/lib.rs:209-216 before deriving the key. -/
def checkedPbkdf2 {P Z : Type}
    (valid : P → Slice Std.U8 → Std.Usize →
      Result (core.result.Result Z keystore2_crypto.error.Error))
    (pw : P) (salt : Slice Std.U8) (n : Std.Usize) :
    Result (core.result.Result Z keystore2_crypto.error.Error) :=
  if salt.length = 16 then
    if n.val = 16 ∨ n.val = 32 then valid pw salt n else ok (.Err .InvalidKeyLength)
  else ok (.Err .InvalidSaltLength)

theorem checkedPbkdf2_spec {P Z : Type} (slice : Z → Result (Slice Std.U8))
    (pwBytes : P → List Std.U8 → Prop) (kdf : List Std.U8 → List Std.U8 → Nat → List Std.U8)
    (valid : P → Slice Std.U8 → Std.Usize →
      Result (core.result.Result Z keystore2_crypto.error.Error))
    (hok : ∀ pw salt n z, valid pw salt n = ok (.Ok z) → ∃ s, slice z = ok s ∧
      s.val.length = n.val ∧ ∀ b, pwBytes pw b → s.val = kdf b salt.val n.val)
    (herr : ∀ pw salt n e, valid pw salt n = ok (.Err e) → ∃ ze, e = .ZVec ze) :
    LegacyBlob.DeriveKeyPbkdf2Assumption slice pwBytes kdf (checkedPbkdf2 valid) := by
  refine ⟨fun pw salt n z h => ?_, fun pw salt n e hs hn h => ?_,
    fun _ _ _ hs => by simp [checkedPbkdf2, hs],
    fun _ _ _ hs h1 h2 => by simp [checkedPbkdf2, hs, h1, h2]⟩
  · unfold checkedPbkdf2 at h
    split at h
    · split at h
      · exact hok pw salt n z h
      · simp at h
    · simp at h
  · exact herr pw salt n e (by simpa [checkedPbkdf2, hs, hn] using h)

open Classical in
/-- The key derivation of `load_super_key` and the conversion into a `ZVec` have models, for every
function `kdf` that gives as many bytes as requested (as PBKDF2 does); the model of a `ZVec` is its
slice. -/
theorem load_super_key_crypto_satisfiable (E : Type)
    (kdf : List Std.U8 → List Std.U8 → Nat → List Std.U8)
    (hkdf : ∀ b salt n, (kdf b salt n).length = n) :
    ∃ (slice : Slice Std.U8 → Result (Slice Std.U8))
      (derive : keystore2_crypto.Password → Slice Std.U8 → Std.Usize →
        Result (core.result.Result (Slice Std.U8) keystore2_crypto.error.Error))
      (tryFrom : alloc.vec.Vec Std.U8 → Result (core.result.Result (Slice Std.U8) E)),
      LegacyBlob.DeriveKeyPbkdf2Assumption slice LegacyBlob.PasswordBytes kdf derive ∧
      LegacyBlob.ZVecTryFromVecAssumption slice tryFrom ∧
      (∀ pw salt n, salt.length = 16 → (n.val = 16 ∨ n.val = 32) →
        ∃ z, derive pw salt n = ok (.Ok z)) ∧
      (∀ v, ∃ z, tryFrom v = ok (.Ok z)) := by
  have hn : ∀ (b salt : List Std.U8) (n : Std.Usize), (kdf b salt n.val).length ≤ Std.Usize.max :=
    fun b salt n => by rw [hkdf]; scalar_tac
  refine ⟨ok,
    checkedPbkdf2 (fun pw salt n =>
      let b := if h : ∃ b, LegacyBlob.PasswordBytes pw b then Classical.choose h else []
      ok (.Ok (Slice.from (kdf b salt.val n.val) (hn _ _ _)))),
    fun v => ok (.Ok (Slice.from v.val v.property)),
    checkedPbkdf2_spec _ _ _ _ (fun pw salt n z h => ?_) (fun _ _ _ _ h => ?_),
    fun v z h => ⟨z, rfl, ?_⟩, ?_, fun v => ⟨_, rfl⟩⟩
  · simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h
    subst h
    refine ⟨_, rfl, by simp [hkdf], fun b hpb => ?_⟩
    have hb : ∃ b, LegacyBlob.PasswordBytes pw b := ⟨b, hpb⟩
    simp only [Slice.from_val, dite_eq_left hb]
    rw [passwordBytes_unique (Classical.choose_spec hb) hpb]
  · simp at h
  · simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h
    subst h
    simp
  · intro pw salt n hs hn'
    simp only [checkedPbkdf2, hs, hn', ↓reduceIte]
    exact ⟨_, rfl⟩

theorem make_filename_closure_satisfiable : ∃ inst, LegacyBlob.MakeFilenameClosure inst :=
  ⟨⟨⟨⟨fun l a => legacy_blob.LegacyBlobLoader.make_blob_filename l a.1 a.2.1 a.2.2⟩,
      fun l a => Std.bind (legacy_blob.LegacyBlobLoader.make_blob_filename l a.1 a.2.1 a.2.2)
        (fun r => ok (r, l))⟩,
    fun l a => legacy_blob.LegacyBlobLoader.make_blob_filename l a.1 a.2.1 a.2.2⟩,
    Or.inl fun _ _ _ _ => rfl⟩

/-- The decryption closure of `import_one_legacy_entry` for a user without a super key: the shape
of `EntryDecryptClosure` admits it, with the model error of the legacy keystore crate (class
`other`, `legacyKeystore (some 4)`), for every decryption and every observation `walks` that holds
of that error. -/
theorem entry_decrypt_closure_satisfiable (K : Type)
    (dec : K → Slice Std.U8 → Slice Std.U8 → Slice Std.U8 →
      Result (core.result.Result keystore2_crypto.zvec.ZVec ModelErr))
    (walks : ModelErr → Prop) (hw : walks (.other, .legacyKeystore (some 4#i32))) :
    ∃ inst, LegacyBlob.EntryDecryptClosureShape dec Prod.fst Prod.snd walks inst ∧
      ∀ u a, ∃ x, inst.call_once u a = ok (.Err x) :=
  ⟨⟨fun _ _ => ok (.Err (.other, .legacyKeystore (some 4#i32)))⟩,
    fun _ => Or.inr (Or.inl fun _ => ⟨_, rfl, rfl, rfl, hw⟩), fun _ _ => ⟨_, rfl⟩⟩

/-- The `context` assumption seen through one observation `obs` of the errors of the input and of
the output, for the errors whose cause chain can be walked (`walks`), as
`LegacyBlob.AnyDetailCtxSpec` uses it for `anyhow::Error`: the context that returns its input
satisfies it. -/
theorem same_obs_context_satisfiable (T E C O : Type) (walks : E → Prop) (obs : E → O) :
    ∃ ctx : core.result.Result T E → C → Result (core.result.Result T E),
      WalkedContextAssumption walks obs obs ctx :=
  ⟨fun r _ => ok r, fun _ _ _ => rfl, fun x _ _ => ⟨x, rfl, rfl⟩⟩

/-- The four contracts of the legacy blob reader and the `context` assumptions seen through `root`
and `detail` hold together, with one type of errors, one pair of classifiers and one observation
`walks` of walkable errors that holds of every error, for every observation of paths, files,
conversions and closure drops, every decryption and every set of keys; one `context` (the one that
returns its input) satisfies both `context` assumptions. -/
theorem legacy_blob_reader_satisfiable (h64 : System.Platform.numBits = 64)
    (pview : std.path.Path → List Std.U8)
    (file : List Std.U8 → Option LegacyBlob.FileRead) (zconv : LegacyBlob.ZVecConv) (K : Type)
    (isKey : K → Prop)
    (dec : K → Slice Std.U8 → Slice Std.U8 → Slice Std.U8 →
      Result (core.result.Result keystore2_crypto.zvec.ZVec ModelErr))
    (walks : ModelErr → Prop) (hw : ∀ e, walks e) (T C : Type) :
    ∃ rgb, ∃ (rgbd : (F : Type) → ModelDecryptFn F →
        std.path.Path → F → Result (core.result.Result (Option legacy_blob.Blob) ModelErr)),
      ∃ dir rkp, ∃ ctx : core.result.Result T ModelErr → C →
        Result (core.result.Result T ModelErr),
      LegacyBlob.ReadGenericBlobAssumption h64 pview file zconv
        (Prod.fst : ModelErr → ErrRoot) walks rgb ∧
      (∀ F inst (drops : F → Prop), LegacyBlob.ReadGenericBlobDecryptWithAssumption h64 inst pview
        file Prod.fst Prod.snd walks drops zconv (fun p _ => modelDecryptCalled (file (pview p)))
          (rgbd F inst)) ∧
      LegacyBlob.DecryptIfRequiredAssumption isKey dec Prod.fst Prod.snd walks dir ∧
      LegacyBlob.ReadKeyParametersAssumption (Err := ModelErr) Prod.fst walks rkp ∧
      WalkedContextAssumption walks Prod.fst Prod.fst ctx ∧
      WalkedContextAssumption walks Prod.snd Prod.snd ctx := by
  obtain ⟨rgb, h1⟩ := read_generic_blob_satisfiable h64 pview file zconv walks hw
  obtain ⟨dir, h3⟩ := decrypt_if_required_satisfiable K isKey dec walks (hw _)
  obtain ⟨rkp, h4⟩ := read_key_parameters_satisfiable walks hw
  exact ⟨rgb, fun F inst => Classical.choose
      (read_generic_blob_decrypt_with_satisfiable h64 pview file zconv walks hw F inst), dir, rkp,
    fun r _ => ok r, h1, fun F inst => Classical.choose_spec
      (read_generic_blob_decrypt_with_satisfiable h64 pview file zconv walks hw F inst), h3, h4,
    ⟨fun _ _ _ => rfl, fun x _ _ => ⟨x, rfl, rfl⟩⟩, ⟨fun _ _ _ => rfl, fun x _ _ => ⟨x, rfl, rfl⟩⟩⟩

end Keystore2Verify.WitnessB5

namespace Keystore2Verify.WitnessB6
open Aeneas Aeneas.Std Result keystore2 Keystore2Verify.Externals Keystore2Verify.ExternalsMore

/-!
# Models for the assumptions and contracts of `enforcements.rs`, `maintenance.rs` and `service.rs`

Where an assumption or a contract is stated at an extracted symbol, the statement is about the
shape it instantiates, with the observations that the statements bind left free.
-/

/-- `Option::clone` that returns its argument satisfies the shape of the assumption at every
element type. -/
theorem option_clone_satisfiable (T : Type) : ∃ clone, OptionCloneAssumption (T := T) clone :=
  ⟨fun x => ok x, fun _ => rfl⟩

/-- For every closure instance and every observation `cell` of the value of a thread-local key, a
`with` that panics when `cell` gives `none` and calls the closure on the value otherwise satisfies
the shape of the assumption about `LocalKey::with`. The conjuncts of `DbWithSpec` are about
distinct functions, so this model covers them together with one `cell`. -/
theorem local_key_with_satisfiable (T F R : Type) (inst : core.ops.function.FnOnce F T R)
    (cell : std.thread.local.LocalKey T → Option T) :
    ∃ with_, LocalKeyWithAssumption inst cell with_ :=
  ⟨fun lk f => match cell lk with
    | none => fail .panic
    | some c => inst.call_once f c,
    fun lk f => ⟨fun h => by simp [h], fun c h => by simp [h]⟩⟩

/-- For every pre-state observation, obsolescence predicate, strong-count bound and drop-return
predicate, the map-transition model that updates the state per `AddReceiverTransition` and
panics on a poisoned lock satisfies `AddReceiverAssumption`. -/
theorem add_receiver_satisfiable
    (before : std.sync.poison.mutex.Mutex (Enforcements.ChallengeMap × Std.U8) →
      Enforcements.ReceiverMapState)
    (obsolete : enforcements.TokenReceiverMap → utils.Challenge → enforcements.TokenReceiver →
      utils.Challenge → Bool)
    (strong : enforcements.TokenReceiverMap → utils.Challenge → enforcements.TokenReceiver →
      alloc.sync.Weak enforcements.AuthRequest alloc.alloc.Global → Nat)
    (dropsReq : enforcements.TokenReceiverMap → utils.Challenge → enforcements.TokenReceiver →
      Prop) :
    ∃ (obs : Enforcements.AddReceiverObs) (add : enforcements.TokenReceiverMap → utils.Challenge →
        enforcements.TokenReceiver → Result Unit),
      obs.before = before ∧ Enforcements.AddReceiverAssumption obs add := by
  let nextState (m : enforcements.TokenReceiverMap) (c : utils.Challenge)
      (r : enforcements.TokenReceiver) : Enforcements.ReceiverMapState :=
    let pre := before m.map_and_cleanup_counter
    let inserted : utils.Challenge → Option enforcements.TokenReceiver :=
      fun k => if k = c then some r else pre.lookup k
    if pre.counter = 1#u8 then
      { lookup := fun k => match inserted k with
          | none => none
          | some v => if obsolete m c r k then none else some v
        counter := 26#u8 }
    else
      { lookup := inserted
        counter := Std.U8.ofNatCore (pre.counter.val - 1) (by scalar_tac) }
  let obs : Enforcements.AddReceiverObs :=
    { before := before, after := nextState, obsolete := obsolete, strong := strong,
      dropsReq := dropsReq }
  refine ⟨obs, fun m _ _ => do
    let g ← std.sync.poison.mutex.Mutex.lock m.map_and_cleanup_counter
    match g with
    | .Ok _ => ok ()
    | .Err _ => fail .panic, rfl, ?_⟩
  intro m c r
  refine ⟨fun pe h => by simp [h], fun er h => by simp [h], fun g h hcnt _ _ => ⟨by simp [h], ?_⟩⟩
  unfold Enforcements.AddReceiverTransition
  dsimp only [obs, nextState]
  split_ifs with h1
  · exact ⟨rfl, fun _ => rfl⟩
  · exact ⟨by rw [Std.U8.ofNatCore_val_eq], fun _ => rfl⟩

/-- For every flag pair, one model satisfies `TimestampSendAssumption` with a returning `send`,
`ExternalsMore.LogDispatchAssumption` and `ExternalsMore.LogCallReturnsAssumption` at target
`"keystore2::enforcements"` and level `Info`, sharing one `logFn`: a connected channel
(`openFlag = true`: returns `Ok ()` and records `[.queued r]`) or a disconnected one
(`openFlag = false`: returns `Err r` carrying the exact input payload and records
`[.discarded r]`), with `Info` logging enabled and returning (`logEnabled = true`) or disabled,
where `loc` and `log` would panic (`logEnabled = false`). So the premises of the inverted and the
forward statements about `timestamp_token_request` hold together on the open run, the hung-up run
with logging enabled and the hung-up run with logging disabled. `core.panic.location.Location` is
opaque in the translation; the location `loc0` that `loc` returns is a parameter. -/
theorem timestamp_send_and_log_satisfiable (loc0 : core.panic.location.Location)
    (openFlag logEnabled : Bool) :
    ∃ (obs : Enforcements.TimestampSendObs)
      (send : std.sync.mpsc.Sender Enforcements.TsResult → Enforcements.TsResult →
        Result (core.result.Result Unit (std.sync.mpsc.SendError Enforcements.TsResult)))
      (logged : Str → log.Level → Bool)
      (staticCmp : Result Bool) (maxLvl : Result log.LevelFilter)
      (dynCmp : log.LevelFilter → Result Bool)
      (locFn : Result core.panic.location.Location)
      (logFn : log.__private_api.GlobalLogger → core.fmt.Arguments → log.Level →
        (Str × Str × core.panic.location.Location) → Unit → Result Unit),
      Enforcements.TimestampSendAssumption obs send ∧
      ExternalsMore.LogDispatchAssumption logged logFn ∧
      ExternalsMore.LogCallReturnsAssumption (toStr "keystore2::enforcements") log.Level.Info
        staticCmp maxLvl dynCmp locFn logFn ∧
      (∀ s r, obs.receiverOpen s r = openFlag) ∧
      (∀ s r, ∃ res, send s r = ok res) ∧
      staticCmp = ok logEnabled ∧ maxLvl = ok log.LevelFilter.Info ∧
      dynCmp log.LevelFilter.Info = ok logEnabled := by
  let obs : Enforcements.TimestampSendObs :=
    { receiverOpen := fun _ _ => openFlag,
      attempts := fun _ r => if openFlag then [.queued r] else [.discarded r] }
  let sendFn : std.sync.mpsc.Sender Enforcements.TsResult → Enforcements.TsResult →
      Result (core.result.Result Unit (std.sync.mpsc.SendError Enforcements.TsResult)) :=
    fun _ r => ok (if openFlag then .Ok () else .Err r)
  refine ⟨obs, sendFn, fun _ _ => true, ok logEnabled, ok log.LevelFilter.Info,
    fun _ => ok logEnabled, if logEnabled then ok loc0 else fail .panic,
    fun _ _ _ _ _ => if logEnabled then ok () else fail .panic,
    ?_, fun _ _ _ _ _ => rfl, ?_, fun _ _ => rfl, fun _ _ => ⟨_, rfl⟩, rfl, rfl, rfl⟩
  · intro sender r res hsend
    simp only [sendFn, Result.ok.injEq] at hsend
    subst hsend
    cases openFlag <;> simp [obs]
  · cases logEnabled
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr ⟨rfl, ⟨log.LevelFilter.Info, rfl, rfl⟩, loc0, rfl, fun _ _ => rfl⟩

/-- For every calling uid, every outcome of the two permission checks and every observation of
walkable errors, the model of `get_key_descriptor_for_lookup` that follows service.rs:275-307
satisfies the contract (errors are their root classes). -/
theorem get_key_descriptor_for_lookup_satisfiable (uid : Std.U32)
    (getInfo : Permission.KeyDesc → core.result.Result Unit ErrRoot)
    (listPerm : core.result.Result Unit ErrRoot) (walks : ErrRoot → Prop) :
    ∃ lookup,
      Service.GetKeyDescriptorForLookupAssumption uid getInfo listPerm walks id lookup := by
  classical
  refine ⟨fun _ domain ns => match Service.lookupBase uid domain ns with
    | none => ok (.Err (.ks Permission.invalidArgumentError))
    | some k0 => match getInfo k0 with
      | .Ok () => ok (.Ok k0)
      | .Err e => if e = Permission.deniedRoot then
          (match listPerm with
            | .Ok () => ok (.Ok (Service.withNamespace k0 ns))
            | .Err e2 => ok (.Err e2))
        else ok (.Err e), fun self domain ns => ⟨?_, ?_⟩⟩
  · rintro k ⟨k0, hb, ⟨hg, rfl⟩ | ⟨e, hg, _, hd, hl, rfl⟩⟩
    · simp [hb, hg]
    · simp only [id] at hd
      simp [hb, hg, hd, hl]
  · rintro c (⟨hb, rfl⟩ | ⟨k0, e, hb, hg, _, ⟨hd, rfl⟩ | ⟨hd, e2, hl, _, rfl⟩⟩)
    · simp [hb]
    · simp only [id] at hd ⊢
      simp [hb, hg, hd]
    · simp only [id] at hd ⊢
      simp [hb, hg, hd, hl]

end Keystore2Verify.WitnessB6

namespace Keystore2Verify.WitnessB7
open Aeneas Aeneas.Std Result keystore2 Keystore2Verify.Externals Keystore2Verify.ExternalsMore

/-!
# Models for the assumptions and contracts of the metrics, utilities, entropy, key parameter, boot
level and super key statements

Each statement exhibits functions, and where a type of the contract is a parameter of its shape a
carrier type, that satisfy an assumption or a group of contracts that a statement assumes
together. A contract stated at an opaque symbol is covered by the statement about the shape it
instantiates.
-/

/-! ## Metrics -/

/-- The default atom of the model is a `KeysPerUid` atom with the count 0. -/
theorem keystore_atom_default_satisfiable :
    ∃ default, MetricsStore.KeystoreAtomDefaultAssumption default :=
  ⟨ok { payload := .KeysPerUid { uid := 0#i32, key_count := 0#i32 }, count := 0#i32 }, _, rfl,
    rfl⟩

/-- A model in which the property `keystore.crash_count` holds `7`: the call returns `Ok(Some(7))`
(and the classifier is the identity on `ErrRoot`). -/
theorem read_keystore_crash_count_satisfiable :
    ∃ (read : Str → Result (core.result.Result (Option String)
        rustutils.android.system_properties.PropertyWatcherError))
      (f : Result (core.result.Result (Option Std.I32) ErrRoot)),
      MetricsStore.ReadKeystoreCrashCountAssumption id read f ∧
      (∃ x, read metrics_store.KEYSTORE_CRASH_COUNT_PROPERTY = ok x) ∧
      (∃ o, f = ok (.Ok o)) := by
  refine ⟨fun _ => ok (.Ok (some "7")), ok (.Ok (some 7#i32)), ?_, ⟨_, rfl⟩, ⟨some 7#i32, rfl⟩⟩
  intro x hx
  simp only [Result.ok.injEq] at hx
  subst hx
  refine ⟨_, rfl, ?_, ?_⟩
  · intro c hc
    have h7 : MetricsStore.crashCountOf (some "7") = some (some 7) := by decide
    rw [h7] at hc
    cases hc
    exact ⟨_, rfl, rfl⟩
  · intro hc
    have h7 : MetricsStore.crashCountOf (some "7") = some (some 7) := by decide
    rw [h7] at hc
    cases hc

/-- The count of keys of the model for a row: the count capped at `i32::MAX`. -/
private def keysPerUidCount (n : Std.Usize) : Std.I32 :=
  Std.I32.ofIntCore ((min n.val (2 ^ 31 - 1) : Nat) : Int) (by constructor <;> scalar_tac)

/-- The atom of the model for a row `(uid, count)`. -/
private def keysPerUidAtom (row : Std.I32 × Std.Usize) : MetricsStore.Atom :=
  { payload := .KeysPerUid { uid := row.1, key_count := keysPerUidCount row.2 }, count := 0#i32 }

/-- The model maps the returned vector in order, or emits an empty vector on a query error.
The model supplies the observed cell for the query key. The vector size fits at either pointer width
because the successful query already returned a vector. The SQL row invariant for the observed
selection is required only on the supported store. -/
theorem pull_keys_per_uid_satisfiable {K C E : Type} (key : K) (cell : C)
    (outcome : core.result.Result (alloc.vec.Vec (Std.I32 × Std.Usize)) E)
    (table : MetricsStore.KeyEntryDomains)
    (selected : Option (List MetricsStore.SqlSelectedGroup)) (supported : Prop)
    (threshold : ∀ row ∈ MetricsStore.keysPerUidRowsOf outcome, 5 < row.2.val)
    (valid : ∀ queried, outcome = .Ok queried → supported →
      MetricsStore.ObservedUidRows table selected queried.val) :
    ∃ (observe : K → Option C)
      (f : Result (core.result.Result (alloc.vec.Vec MetricsStore.Atom) ErrRoot)),
      (∃ atoms, f = ok (.Ok atoms)) ∧
      MetricsStore.PullKeysPerUidAssumption observe key cell outcome table selected
        supported f := by
  have fits :
      ((MetricsStore.keysPerUidRowsOf outcome).map keysPerUidAtom).length ≤ Std.Usize.max := by
    rw [List.length_map]
    cases outcome with
    | Ok v => exact v.property
    | Err _ => exact Nat.zero_le _
  refine ⟨fun _ => some cell, ok (.Ok (alloc.vec.Vec.from _ fits)), ⟨_, rfl⟩, rfl, ?_⟩
  intro r hr
  simp only [Result.ok.injEq] at hr
  refine ⟨_, hr.symm, threshold, ?_, valid, ?_⟩
  · intro e he
    rw [alloc.vec.Vec.from_val]
    simp [he, MetricsStore.keysPerUidRowsOf]
  · rw [alloc.vec.Vec.from_val, List.forall₂_map_right_iff]
    refine List.forall₂_same.mpr fun row _ => ⟨rfl, _, rfl, ?_⟩
    rw [keysPerUidCount, Std.I32.ofInt_val_eq]

/-- On a table whose APP rows all lie in the group of `g`, SQLite selects exactly that group, with a
stored cell of one of its APP rows. -/
private theorem selected_single_group (table : MetricsStore.KeyEntryDomains)
    (g : MetricsStore.SqlSelectedGroup) (hpos : 0 < g.count)
    (hcount : g.count = MetricsStore.appNamespaceCount table g.key)
    (hrep : (some 0, g.rep) ∈ table) (hkey : g.rep.groupKey = g.key)
    (honly : ∀ row ∈ table, row.1 = some 0 → row.2.groupKey = g.key) :
    MetricsStore.SqlSelectedGroups table [g] := by
  refine ⟨by simp, ?_, by simp, by simp, ?_⟩
  · intro g' hg'
    rw [List.mem_singleton] at hg'
    subst hg'
    exact ⟨hpos, hcount, hrep, hkey⟩
  · intro gk hpos' hnot
    exfalso
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hnot
    obtain ⟨row, hrow, hp⟩ := List.countP_pos_iff.mp hpos'
    simp only [decide_eq_true_eq] at hp
    exact hnot (hp.2.symm.trans (honly row hrow hp.1))

private def sixKeysForUidZero : alloc.vec.Vec (Std.I32 × Std.Usize) :=
  alloc.vec.Vec.from [(0#i32, 6#usize)] (by scalar_tac)

/-- Six APP keys for UID zero yield one eligible group on the supported store. -/
private theorem six_keys_per_uid_satisfiable :
    ∃ (observe : Unit → Option Unit)
      (f : Result (core.result.Result (alloc.vec.Vec MetricsStore.Atom) ErrRoot)),
    (∃ atoms, f = ok (.Ok atoms)) ∧
    MetricsStore.PullKeysPerUidAssumption observe () () (.Ok (E := Unit) sixKeysForUidZero)
      (List.replicate 6 (some 0, .int 0)) (some [⟨.num 0, .int 0, 6⟩]) True f := by
  apply pull_keys_per_uid_satisfiable
  · intro row member
    simp only [MetricsStore.keysPerUidRowsOf, sixKeysForUidZero, alloc.vec.Vec.from_val,
      List.mem_singleton] at member
    subst row
    decide
  · intro queried same _
    cases same
    refine ⟨_, rfl, selected_single_group _ _ (by decide) (by decide) (by decide) rfl ?_,
      [(0#i32, 6#usize)], List.Forall₂.cons ⟨rfl, rfl⟩ List.Forall₂.nil,
      by simp [sixKeysForUidZero]⟩
    intro row hrow _
    rw [List.eq_of_mem_replicate hrow]
    rfl

/-- A query error is compatible with every observed table and selection, including on the supported
store: for example a NULL, out-of-range or integral REAL cell that SQLite returns fails decoding. -/
private theorem keys_per_uid_error_satisfiable (table : MetricsStore.KeyEntryDomains)
    (selected : Option (List MetricsStore.SqlSelectedGroup)) :
    ∃ (observe : Unit → Option Unit)
      (f : Result (core.result.Result (alloc.vec.Vec MetricsStore.Atom) ErrRoot)),
      (∃ atoms, f = ok (.Ok atoms)) ∧
      MetricsStore.PullKeysPerUidAssumption observe () () (.Err ()) table selected True f := by
  apply pull_keys_per_uid_satisfiable
  · simp [MetricsStore.keysPerUidRowsOf]
  · intro queried impossible
    cases impossible

/-- Three INTEGER `7` and three REAL `7.0` APP namespaces of the UID 7. -/
private def mixedSevenTable : MetricsStore.KeyEntryDomains :=
  List.replicate 3 (some 0, .int 7) ++ List.replicate 3 (some 0, .realInt 7)

private def sixKeysForUidSeven : alloc.vec.Vec (Std.I32 × Std.Usize) :=
  alloc.vec.Vec.from [(7#i32, 6#usize)] (by scalar_tac)

/-- Three INTEGER `7` and three REAL `7.0` APP keys form one SQLite group of six. When SQLite
returns the INTEGER cell for the group, the query gives the row `(7, 6)`. When it returns the REAL
cell, the selection is the same group, no successful query output is compatible with it, and the
query error gives an empty vector. -/
private theorem mixed_int_real_keys_per_uid_satisfiable :
    (∃ (observe : Unit → Option Unit)
        (f : Result (core.result.Result (alloc.vec.Vec MetricsStore.Atom) ErrRoot)),
      (∃ atoms, f = ok (.Ok atoms)) ∧
      MetricsStore.PullKeysPerUidAssumption observe () () (.Ok (E := Unit) sixKeysForUidSeven)
        mixedSevenTable (some [⟨.num 7, .int 7, 6⟩]) True f) ∧
    (∃ (observe : Unit → Option Unit)
        (f : Result (core.result.Result (alloc.vec.Vec MetricsStore.Atom) ErrRoot))
      (atoms : alloc.vec.Vec MetricsStore.Atom), f = ok (.Ok atoms) ∧ atoms.val = [] ∧
      MetricsStore.PullKeysPerUidAssumption observe () () (.Err ()) mixedSevenTable
        (some [⟨.num 7, .realInt 7, 6⟩]) True f) ∧
    MetricsStore.SqlSelectedGroups mixedSevenTable [⟨.num 7, .realInt 7, 6⟩] ∧
    ∀ rows, ¬ MetricsStore.ObservedUidRows mixedSevenTable
      (some [⟨.num 7, .realInt 7, 6⟩]) rows := by
  have honly : ∀ row ∈ mixedSevenTable, row.1 = some 0 →
      row.2.groupKey = MetricsStore.SqlNamespaceGroup.num 7 := by
    intro row hrow _
    simp only [mixedSevenTable, List.mem_append] at hrow
    rcases hrow with h | h <;> rw [List.eq_of_mem_replicate h] <;> rfl
  have hreal : MetricsStore.SqlSelectedGroups mixedSevenTable [⟨.num 7, .realInt 7, 6⟩] :=
    selected_single_group _ _ (by decide) (by decide) (by decide) rfl honly
  refine ⟨?_, ?_, hreal, ?_⟩
  · apply pull_keys_per_uid_satisfiable
    · intro row member
      simp only [MetricsStore.keysPerUidRowsOf, sixKeysForUidSeven, alloc.vec.Vec.from_val,
        List.mem_singleton] at member
      subst row
      decide
    · intro queried same _
      cases same
      exact ⟨_, rfl, selected_single_group _ _ (by decide) (by decide) (by decide) rfl honly,
        [(7#i32, 6#usize)], List.Forall₂.cons ⟨rfl, rfl⟩ List.Forall₂.nil,
        by simp [sixKeysForUidSeven]⟩
  · obtain ⟨observe, f, ⟨atoms, hf⟩, hp⟩ :=
      pull_keys_per_uid_satisfiable () () (.Err (E := Unit) ())
      mixedSevenTable (some [⟨.num 7, .realInt 7, 6⟩]) True
      (by simp [MetricsStore.keysPerUidRowsOf]) (fun _ h => by cases h)
    obtain ⟨v, hv, _, hempty, _⟩ := hp.2 _ hf
    cases hv
    exact ⟨observe, f, atoms, hf, hempty () rfl, hp⟩
  · rintro rows ⟨chosen, hsome, _, decoded, hdec, _⟩
    cases hsome
    cases hdec with
    | cons h _ => cases h.1

/-! ## Utilities and entropy -/

/-- The model returns `uid / 100000`. -/
theorem multiuser_get_user_id_satisfiable :
    ∃ f, Utils.MultiuserGetUserIdAssumption f :=
  ⟨fun uid => ok (Std.U32.ofNatCore (uid.val / 100000) (by scalar_tac)), fun uid =>
    ⟨_, rfl, by rw [Std.U32.ofNatCore_val_eq]⟩⟩

/-- The identity context function preserves `Err` and never turns `Err` into `Ok`. -/
theorem context_preserves_err_satisfiable (T E C : Type) :
    ∃ ctx : core.result.Result T E → C → Result (core.result.Result T E),
      ContextPreservesErrAssumption ctx ∧ ∀ x c, ∃ e, ctx (.Err x) c = ok (.Err e) :=
  ⟨fun r _ => ok r, fun _ _ _ h => by simp at h, fun x _ => ⟨x, rfl⟩⟩

/-- One `context` model at a `&str` and at a `String` message, on the error carrier `Bool`: the
error `true` can be walked and has the root `other`, the error `false` cannot and has another root.
The model keeps every `Ok` (`ContextPreservesOkAssumption`, the shape of `AnyStrCtxPreservesOkSpec`
and `AnyStringCtxPreservesOkSpec`), never turns an `Err` into an `Ok`
(`ContextPreservesErrAssumption`, the shape of `AnyStrCtxPreservesErrSpec`), and keeps the root of
the walkable error (`WalkedContextAssumption`, the shape of `AnyWalkedStrCtxSpec`). It wraps every
error as `true`, so it does not keep the root of the unwalkable `false`: the unrestricted assumption
`ResultContextAssumption` fails for it, and the walked assumption does not. -/
theorem walked_str_ctx_satisfiable (T : Type) :
    ∃ (root : Bool → ErrRoot)
      (ctxS : core.result.Result T Bool → Str → Result (core.result.Result T Bool))
      (ctxO : core.result.Result T Bool → String → Result (core.result.Result T Bool)),
      ContextPreservesOkAssumption ctxS ∧ ContextPreservesErrAssumption ctxS ∧
      WalkedContextAssumption (fun e => e = true) root root ctxS ∧
      (∀ x c, ∃ e, ctxS (.Err x) c = ok (.Err e)) ∧
      ContextPreservesOkAssumption ctxO ∧ ContextPreservesErrAssumption ctxO ∧
      WalkedContextAssumption (fun e => e = true) root root ctxO ∧
      (∀ x c, ∃ e, ctxO (.Err x) c = ok (.Err e)) ∧
      ¬ ResultContextAssumption root root ctxS := by
  let ctx {C : Type} : core.result.Result T Bool → C → Result (core.result.Result T Bool) :=
    fun r _ => match r with
      | .Ok v => ok (.Ok v)
      | .Err _ => ok (.Err true)
  refine ⟨fun b => if b then .other else .selinux .PermissionDenied, ctx, ctx,
    fun _ _ => rfl, fun _ _ _ h => by simp [ctx] at h,
    ⟨fun _ _ _ => rfl, fun x _ hx => ⟨true, rfl, by subst hx; rfl⟩⟩,
    fun _ _ => ⟨true, rfl⟩,
    fun _ _ => rfl, fun _ _ _ h => by simp [ctx] at h,
    ⟨fun _ _ _ => rfl, fun x _ hx => ⟨true, rfl, by subst hx; rfl⟩⟩,
    fun _ _ => ⟨true, rfl⟩, ?_⟩
  intro h
  obtain ⟨y, hy, hr⟩ := h.2 false (toStr "")
  simp only [ctx, Result.ok.injEq, core.result.Result.Err.injEq] at hy
  subst hy
  simp at hr

/-- Models satisfy the open assumptions: `GetpriorityAssumption` (`errno = 0` returning
`Some (-1)`, nonzero `errno` failure, and a nice value that another actor changed between entry
and the libc call, from 5 to 9, returning `Some 9`), `SetpriorityAssumption` (successful clamped
nice update, failure with `errno ≠ 0` leaving nice unchanged, and failure after the nice value
changed from 5 to 9 before the libc call), and, sharing one `logFn`,
`ExternalsMore.LogDispatchAssumption` with `ExternalsMore.LogCallReturnsAssumption` at target
`"keystore2::utils"` and level `Warn`, with `Warn` logging enabled and returning
(`logEnabled = true`) or disabled, where `loc` and `log` would panic (`logEnabled = false`). The
clauses are separate existentials; one interpretation shared by a successful `getpriority` and a
failing `setpriority` is `thread_priority_shared_read_satisfiable`.
`core.panic.location.Location` is opaque in the translation; the location `loc0` is a
parameter. -/
theorem thread_priority_and_log_satisfiable (loc0 : core.panic.location.Location)
    (prio : Std.I32) (logEnabled : Bool) :
    (∃ s0 s1 s2 clearFn prioConst getFn readFn,
      Utils.GetpriorityAssumption s0 s1 s2 clearFn prioConst getFn readFn ∧
      clearFn = ok () ∧ prioConst = ok 0#u32 ∧ getFn 0#u32 0#u32 = ok (-1)#i32 ∧
      readFn = ok 0#i32 ∧ s2.errno = 0#i32 ∧ s0.nice = -1) ∧
    (∃ s0 s1 s2 clearFn prioConst getFn readFn,
      Utils.GetpriorityAssumption s0 s1 s2 clearFn prioConst getFn readFn ∧
      clearFn = ok () ∧ prioConst = ok 0#u32 ∧ getFn 0#u32 0#u32 = ok (-1)#i32 ∧
      readFn = ok 13#i32 ∧ s2.errno ≠ 0#i32) ∧
    (∃ s0 s1 s2 clearFn prioConst getFn readFn,
      Utils.GetpriorityAssumption s0 s1 s2 clearFn prioConst getFn readFn ∧
      clearFn = ok () ∧ prioConst = ok 0#u32 ∧ getFn 0#u32 0#u32 = ok 9#i32 ∧
      readFn = ok 0#i32 ∧ s0.nice = 5 ∧ s1.nice = 9 ∧ s2.errno = 0#i32) ∧
    (∃ s0 s1 s2 canRaise clearFn prioConst setFn,
      Utils.SetpriorityAssumption s0 s1 s2 prio canRaise clearFn prioConst setFn ∧
      clearFn = ok () ∧ prioConst = ok 0#u32 ∧ setFn 0#u32 0#u32 prio = ok 0#i32 ∧
      s2.errno = 0#i32) ∧
    (∃ s0 s1 s2 canRaise clearFn prioConst setFn,
      Utils.SetpriorityAssumption s0 s1 s2 prio canRaise clearFn prioConst setFn ∧
      clearFn = ok () ∧ prioConst = ok 0#u32 ∧ setFn 0#u32 0#u32 prio = ok (-1)#i32 ∧
      s2.errno ≠ 0#i32) ∧
    (∃ s0 s1 s2 canRaise clearFn prioConst setFn,
      Utils.SetpriorityAssumption s0 s1 s2 prio canRaise clearFn prioConst setFn ∧
      clearFn = ok () ∧ prioConst = ok 0#u32 ∧ setFn 0#u32 0#u32 prio = ok (-1)#i32 ∧
      s0.nice = 5 ∧ s1.nice = 9 ∧ s2.nice = 9 ∧ s2.errno ≠ 0#i32) ∧
    (∃ logged staticCmp maxLvl dynCmp locFn logFn,
      ExternalsMore.LogDispatchAssumption logged logFn ∧
      ExternalsMore.LogCallReturnsAssumption (toStr "keystore2::utils") log.Level.Warn
        staticCmp maxLvl dynCmp locFn logFn ∧
      staticCmp = ok logEnabled ∧ maxLvl = ok log.LevelFilter.Warn ∧
      dynCmp log.LevelFilter.Warn = ok logEnabled) := by
  let s0 : Utils.ThreadPrioState := ⟨-1, 22#i32⟩
  let s1 : Utils.ThreadPrioState := ⟨-1, 0#i32⟩
  let s2Err : Utils.ThreadPrioState := ⟨-1, 13#i32⟩
  let s2Ok : Utils.ThreadPrioState := ⟨Utils.clampNice prio.val, 0#i32⟩
  let c0 : Utils.ThreadPrioState := ⟨5, 22#i32⟩
  let c1 : Utils.ThreadPrioState := ⟨9, 0#i32⟩
  let c2Err : Utils.ThreadPrioState := ⟨9, 13#i32⟩
  have hvalid : Utils.ValidNice s0.nice := by dsimp [s0, Utils.ValidNice]; omega
  have hc0 : Utils.ValidNice c0.nice := by dsimp [c0, Utils.ValidNice]; omega
  have hc1 : Utils.ValidNice c1.nice := by dsimp [c1, Utils.ValidNice]; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨s0, s1, s1, ok (), ok 0#u32, fun _ _ => ok (-1)#i32, ok 0#i32, ?_,
      rfl, rfl, rfl, rfl, rfl, rfl⟩
    intro p r e _ hp hr he
    simp only [Result.ok.injEq] at hp hr he
    subst hp; subst hr; subst he
    exact ⟨rfl, ⟨hvalid, hvalid, rfl, rfl, Or.inl ⟨rfl, rfl⟩, rfl⟩⟩
  · refine ⟨s0, s1, s2Err, ok (), ok 0#u32, fun _ _ => ok (-1)#i32, ok 13#i32, ?_,
      rfl, rfl, rfl, rfl, by decide⟩
    intro p r e _ hp hr he
    simp only [Result.ok.injEq] at hp hr he
    subst hp; subst hr; subst he
    exact ⟨rfl, ⟨hvalid, hvalid, rfl, rfl, Or.inr ⟨by decide, rfl⟩, rfl⟩⟩
  · refine ⟨c0, c1, c1, ok (), ok 0#u32, fun _ _ => ok 9#i32, ok 0#i32, ?_,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    intro p r e _ hp hr he
    simp only [Result.ok.injEq] at hp hr he
    subst hp; subst hr; subst he
    exact ⟨rfl, ⟨hc0, hc1, rfl, rfl, Or.inl ⟨rfl, rfl⟩, rfl⟩⟩
  · refine ⟨s0, s1, s2Ok, fun _ _ => True, ok (), ok 0#u32, fun _ _ _ => ok 0#i32, ?_,
      rfl, rfl, rfl, rfl⟩
    intro p r _ hp hr
    simp only [Result.ok.injEq] at hp hr
    subst hp; subst hr
    exact ⟨rfl, ⟨hvalid, hvalid, rfl, Or.inl ⟨rfl, fun _ => trivial, rfl, rfl⟩⟩⟩
  · refine ⟨s0, s1, s2Err, fun _ _ => False, ok (), ok 0#u32, fun _ _ _ => ok (-1)#i32, ?_,
      rfl, rfl, rfl, by decide⟩
    intro p r _ hp hr
    simp only [Result.ok.injEq] at hp hr
    subst hp; subst hr
    exact ⟨rfl, ⟨hvalid, hvalid, rfl, Or.inr ⟨rfl, rfl, by decide⟩⟩⟩
  · refine ⟨c0, c1, c2Err, fun _ _ => False, ok (), ok 0#u32, fun _ _ _ => ok (-1)#i32, ?_,
      rfl, rfl, rfl, rfl, rfl, rfl, by decide⟩
    intro p r _ hp hr
    simp only [Result.ok.injEq] at hp hr
    subst hp; subst hr
    exact ⟨rfl, ⟨hc0, hc1, rfl, Or.inr ⟨rfl, rfl, by decide⟩⟩⟩
  · refine ⟨fun _ _ => true, ok logEnabled, ok log.LevelFilter.Warn, fun _ => ok logEnabled,
      if logEnabled then ok loc0 else fail .panic,
      fun _ _ _ _ _ => if logEnabled then ok () else fail .panic,
      fun _ _ _ _ _ => rfl, ?_, rfl, rfl, rfl⟩
    cases logEnabled
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr ⟨rfl, ⟨log.LevelFilter.Warn, rfl, rfl⟩, loc0, rfl, fun _ _ => rfl⟩

/-- One shared `errno_clear`, `PRIO_PROCESS` and `errno_read`, as in the closed `GetprioritySpec`
and `SetprioritySpec`, satisfy a successful `getpriority` (`errno` 0) that returns a nice value
above the requested `prio` (`g2.nice > prio.val`, so `self_renice` goes on to call
`setpriority`), followed, on its post-state, by a failing `setpriority` (`errno ≠ 0`, nice
unchanged): the failing path of `self_renice` (utils.rs:873-879). The returning premises of the
closed wrappers hold in the same model (`clearFn = ok ()`, `prioConst = ok 0#u32`,
`getFn 0#u32 0#u32 = ok r` with `r.val = g2.nice`, `readFn = ok 0#i32`,
`setFn 0#u32 0#u32 prio = ok (-1)#i32`), together with `ExternalsMore.LogDispatchAssumption` and
`ExternalsMore.LogCallReturnsAssumption` at target `"keystore2::utils"` and level `Warn` on one
`logFn`, with `Warn` logging enabled and returning (`logEnabled = true`) or disabled
(`logEnabled = false`). So the premises of `getpriority_ok`, `getpriority_ok_returns`,
`setpriority_failed` and `setpriority_failed_returns` hold together in one interpretation. The
model's thread runs at nice 19, so every `prio` with `prio.val < 19` asks for a higher priority.
`core.panic.location.Location` is opaque in the translation; the location `loc0` is a
parameter. -/
theorem thread_priority_shared_read_satisfiable (loc0 : core.panic.location.Location)
    (prio : Std.I32) (hprio_lt : prio.val < 19) (logEnabled : Bool) :
    ∃ (g0 g1 g2 s1 s2 : Utils.ThreadPrioState) (canRaise : Int → Int → Prop)
      (clearFn : Result Unit) (prioConst : Result Std.U32)
      (getFn : Std.U32 → Std.U32 → Result Std.I32)
      (setFn : Std.U32 → Std.U32 → Std.I32 → Result Std.I32) (readFn : Result Std.I32)
      (logged : Str → log.Level → Bool)
      (staticCmp : Result Bool) (maxLvl : Result log.LevelFilter)
      (dynCmp : log.LevelFilter → Result Bool)
      (locFn : Result core.panic.location.Location)
      (logFn : log.__private_api.GlobalLogger → core.fmt.Arguments → log.Level →
        (Str × Str × core.panic.location.Location) → Unit → Result Unit),
      Utils.GetpriorityAssumption g0 g1 g2 clearFn prioConst getFn readFn ∧
      Utils.SetpriorityAssumption g2 s1 s2 prio canRaise clearFn prioConst setFn ∧
      ExternalsMore.LogDispatchAssumption logged logFn ∧
      ExternalsMore.LogCallReturnsAssumption (toStr "keystore2::utils") log.Level.Warn
        staticCmp maxLvl dynCmp locFn logFn ∧
      clearFn = ok () ∧ prioConst = ok 0#u32 ∧
      (∃ r, getFn 0#u32 0#u32 = ok r ∧ r.val = g2.nice) ∧
      readFn = ok 0#i32 ∧ setFn 0#u32 0#u32 prio = ok (-1)#i32 ∧
      g2.errno = 0#i32 ∧ s2.errno ≠ 0#i32 ∧ s2.nice = g2.nice ∧ g2.nice > prio.val ∧
      staticCmp = ok logEnabled ∧ maxLvl = ok log.LevelFilter.Warn ∧
      dynCmp log.LevelFilter.Warn = ok logEnabled := by
  let g : Utils.ThreadPrioState := ⟨19, 0#i32⟩
  let s2 : Utils.ThreadPrioState := ⟨19, 13#i32⟩
  have hvalid : Utils.ValidNice g.nice := by dsimp [g, Utils.ValidNice]; omega
  refine ⟨g, g, g, g, s2, fun _ _ => False, ok (), ok 0#u32, fun _ _ => ok 19#i32,
    fun _ _ _ => ok (-1)#i32, ok 0#i32, fun _ _ => true,
    ok logEnabled, ok log.LevelFilter.Warn, fun _ => ok logEnabled,
    if logEnabled then ok loc0 else fail .panic,
    fun _ _ _ _ _ => if logEnabled then ok () else fail .panic,
    ?_, ?_, fun _ _ _ _ _ => rfl, ?_, rfl, rfl, ⟨19#i32, rfl, rfl⟩, rfl, rfl, rfl, by decide, rfl,
    hprio_lt, rfl, rfl, rfl⟩
  · intro p r e _ hp hr he
    simp only [Result.ok.injEq] at hp hr he
    subst hp; subst hr; subst he
    exact ⟨rfl, ⟨hvalid, hvalid, rfl, rfl, Or.inl ⟨rfl, rfl⟩, rfl⟩⟩
  · intro p r _ hp hr
    simp only [Result.ok.injEq] at hp hr
    subst hp; subst hr
    exact ⟨rfl, ⟨hvalid, hvalid, rfl, Or.inr ⟨rfl, rfl, by decide⟩⟩⟩
  · cases logEnabled
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr ⟨rfl, ⟨log.LevelFilter.Warn, rfl, rfl⟩, loc0, rfl, fun _ _ => rfl⟩

/-- For every target, level and location, and for each outcome of the level guard of a `log`
macro (disabled by the static guard, disabled by the runtime guard, or enabled with `loc` and
`log` returning), one model of the guard, `loc` and `log` satisfies
`ExternalsMore.LogCallReturnsAssumption` together with `ExternalsMore.LogDispatchAssumption` on
the same `logFn`. When logging is disabled, `loc` and `log` panic in the model, which the
assumption allows because the macro does not call them. -/
theorem log_call_returns_satisfiable (target : Str) (lvl : log.Level)
    (loc0 : core.panic.location.Location) (staticOn dynOn : Bool) :
    ∃ logged staticCmp maxLvl dynCmp locFn logFn,
      ExternalsMore.LogDispatchAssumption logged logFn ∧
      ExternalsMore.LogCallReturnsAssumption target lvl staticCmp maxLvl dynCmp locFn logFn ∧
      staticCmp = ok staticOn ∧ maxLvl = ok log.LevelFilter.Trace ∧
      dynCmp log.LevelFilter.Trace = ok dynOn := by
  refine ⟨fun _ _ => true, ok staticOn, ok log.LevelFilter.Trace, fun _ => ok dynOn,
    if staticOn && dynOn then ok loc0 else fail .panic,
    fun _ _ _ _ _ => if staticOn && dynOn then ok () else fail .panic,
    fun _ _ _ _ _ => rfl, ?_, rfl, rfl, rfl⟩
  cases staticOn <;> cases dynOn
  · exact Or.inl (Or.inl rfl)
  · exact Or.inl (Or.inl rfl)
  · exact Or.inl (Or.inr ⟨rfl, log.LevelFilter.Trace, rfl, rfl⟩)
  · exact Or.inr ⟨rfl, ⟨log.LevelFilter.Trace, rfl, rfl⟩, loc0, rfl, fun _ _ => rfl⟩

/-- For every flag state `s` (both initial `false` and post-watch `true`), the monotonic
Release/Acquire model satisfies `BootFlagAssumption` with returning `awaitFn`, `bootStatic` and
`loadFn`. `core.sync.atomic.Atomic` has no constructor in the translation; the atomic flag `a0`
that `bootStatic` returns is a parameter. -/
theorem boot_flag_satisfiable
    (a0 : core.sync.atomic.Atomic Bool (core.sync.atomic.private.Align1 Std.U8))
    (s : Globals.BootFlagState) :
    ∃ obs bootStatic loadFn awaitFn,
      Globals.BootFlagAssumption obs s bootStatic loadFn awaitFn ∧
      awaitFn = ok () ∧ ∃ a b, bootStatic = ok a ∧
        loadFn a core.sync.atomic.Ordering.Acquire = ok b := by
  let obs : Globals.BootFlagObs :=
    { initial := Globals.BootFlagState.init,
      storeOrdering := core.sync.atomic.Ordering.Release,
      afterWatch := fun _ => { value := true, released := true },
      loadVal := fun st _ => st.value }
  refine ⟨obs, ok a0, fun _ _ => ok s.value, ok (), ⟨rfl, ?_, fun _ => rfl, ?_⟩, rfl,
    ⟨a0, s.value, rfl, rfl⟩⟩
  · intro _ _
    exact ⟨rfl, rfl⟩
  · intro a b _ hload
    simp only [Result.ok.injEq] at hload
    exact hload.symm

/-- The weak and strong tokens name the same allocation. This model returns None at count
zero and can exhibit a live or expired slot for any supplied count observation. -/
theorem weak_upgrade_satisfiable (count : Nat → Nat) :
    ∃ upgrade, ∀ w, Operation.WeakUpgradeAssumption ⟨count, id, id⟩ upgrade w := by
  refine ⟨fun w => if count w = 0 then ok none else ok (some w), ?_⟩
  intro w _
  by_cases h : count w = 0 <;> simp [Operation.UpgradeObservation.outcome, h]

/-- The model reads the observed exception and uses the matching payload of this status. -/
theorem map_binder_status_satisfiable (reads : Utils.BinderStatusReads) :
    ∃ mapStatus, Utils.MapBinderStatusAssumption reads mapStatus :=
  ⟨fun r => match r with
    | .Ok b => ok (.Ok b)
    | .Err s => ok (.Err (reads.failure s)), fun _ => rfl⟩

/-- For every observation `answer` of the permission controller, the model returns the outcome
that `permOutcome` gives (the classifier is the identity on `ErrRoot`). -/
theorem check_android_permission_satisfiable (reads : Utils.BinderStatusReads)
    (answer : Str → Utils.PermAnswer) :
    ∃ check : Str → error.Error → Result (core.result.Result Unit ErrRoot),
      Utils.CheckAndroidPermissionAssumption id reads answer check ∧
      ∀ perm err, ∃ r, check perm err = ok r := by
  refine ⟨fun perm err => ok (match Utils.permOutcome reads err (answer perm) with
      | none => .Ok ()
      | some c => .Err c), ?_, fun _ _ => ⟨_, rfl⟩⟩
  intro perm err r hr
  simp only [Result.ok.injEq] at hr
  subst hr
  split <;> simp_all

/-- The model returns `size` zero bytes. -/
theorem generate_random_data_satisfiable :
    ∃ gen, Entropy.GenerateRandomDataAssumption gen ∧ ∀ size, ∃ v, gen size = ok (.Ok v) := by
  refine ⟨fun size => ok (.Ok (alloc.vec.Vec.from (List.replicate size.val 0#u8)
    (by simp only [List.length_replicate]; scalar_tac))), ?_, fun _ => ⟨_, rfl⟩⟩
  intro size r hr
  simp only [Result.ok.injEq] at hr
  subst hr
  refine ⟨fun v hv => ?_, fun e he => by cases he⟩
  cases hv
  simp [alloc.vec.Vec.from_val]

/-! ## Key parameters -/

/-- The model builds the KeyMint parameter from the tag and the union arm of the variant, and
decodes a KeyMint parameter to a variant that it fits, or to `Invalid` when none fits. -/
theorem key_parameter_conversions_satisfiable :
    ∃ to_ from_, KeyParameter.KmParamFromValueAssumption to_ ∧
      KeyParameter.ValueFromKmParamAssumption from_ := by
  classical
  refine ⟨fun v => ok { tag := KeyParameter.tagNum v, value := KeyParameter.kmArm v },
    fun kp => ok (if h : ∃ w, KeyParameter.Fits kp w then Classical.choose h else .Invalid),
    fun _ => rfl, fun kp => ⟨_, rfl, ?_⟩⟩
  split
  · rename_i h
    exact Or.inl (Classical.choose_spec h)
  · rename_i h
    exact Or.inr ⟨rfl, fun w hw => h ⟨w, hw⟩⟩

/-! ## Boot level keys -/

/-- For every property read, the model of `lookup_level_zero_km_and_strategy` returns what
`levelStrategyOf` reads from the text, or an error of class `other` when the read fails. -/
theorem lookup_level_zero_satisfiable
    (read : Str → Result (core.result.Result (Option String)
      rustutils.android.system_properties.PropertyWatcherError)) :
    ∃ f, BootLevelKeysMore.LookupLevelZeroAssumption (Err := ErrRoot) id read f := by
  refine ⟨do
    let x ← read boot_level_keys.PROPERTY_NAME
    match x with
    | .Ok p => ok (.Ok (p.bind BootLevelKeysMore.levelStrategyOf))
    | .Err _ => ok (.Err .other), ?_, ?_⟩
  · intro x hx
    cases x <;> simp [hx]
  · intro r hr
    cases h : read boot_level_keys.PROPERTY_NAME with
    | ret x => exact ⟨x, rfl⟩
    | vis _ _ => simp [h] at hr
    | div => simp [h] at hr

open android_hardware_security_keymint.aidl.android.hardware.security.keymint in
/-- Model devices by their advertised version. Acquiring one stores that version and
the getter reads it, for any hardware lookup and any signed 32-bit version. -/
theorem km_version_satisfiable {Err : Type}
    (lookup : SecurityLevel.SecurityLevel → Result (core.result.Result Std.I32 Err)) :
    ∃ version get, BootLevelKeysMore.KmVersionAssumption id version lookup get := by
  refine ⟨fun d => ok d, lookup, fun _ => rfl, ?_⟩
  intro sl v
  constructor
  · intro h
    exact ⟨v, h, rfl⟩
  · rintro ⟨d, h, hd⟩
    exact hd ▸ h

open android_hardware_security_keymint.aidl.android.hardware.security.keymint in
/-- For every `get`, the model of `get_or_none` maps a device to `Some`, an error with the root
cause `HARDWARE_TYPE_UNAVAILABLE` to `None`, and returns any other error. -/
theorem km_get_or_none_satisfiable {D Err : Type} (walks : Err → Prop) (root : Err → ErrRoot)
    (get : SecurityLevel.SecurityLevel → Result (core.result.Result D Err)) :
    ∃ getOrNone, BootLevelKeysMore.KmGetOrNoneAssumption walks root get getOrNone := by
  classical
  refine ⟨fun sl => do
    let r ← get sl
    match r with
    | .Ok d => ok (.Ok (some d))
    | .Err e => (if root e = BootLevelKeysMore.hwUnavailable then ok (.Ok none)
        else ok (.Err e)), ?_, ?_, ?_⟩
  · intro sl d h
    simp [h]
  · intro sl e h _ hr
    simp [h, hr]
  · intro sl e h hw hr
    exact ⟨e, by simp [h, hr], hw, rfl⟩

/-! ## Super keys -/

/-- `BlobMetaData::new` is the shared assumption about an empty collection at the metadata type,
whose map is its field: a model of `HashMap::insert` and of a constructor of an empty map
satisfies both assumptions together, as `WitnessB2.hash_map_assumptions_satisfiable` shows; here the
metadata is the map itself. This witness instantiates the parameterised shape
(`EmptyCollectionAssumption` with a model constructor and carrier), not the closed contract
`SuperKey.BlobMetaDataNewSpec` on the opaque `BlobMetaData::new`, as the convention of this file
says. -/
theorem blob_metadata_new_satisfiable (V : Type) :
    ∃ (M : Type) (ents : M → List (Std.I64 × V))
      (insert : M → Std.I64 → V → Result (Option V × M)) (B : Type) (data : B → M) (new : Result B),
      Globals.HashMapInsertAssumption ents insert ∧
        EmptyCollectionAssumption (fun b => ents (data b) = []) new := by
  obtain ⟨M, ents, insert, mk, hins, hmk⟩ := WitnessB2.hash_map_assumptions_satisfiable Std.I64 V
  exact ⟨M, ents, insert, M, id, mk, hins, hmk⟩

/-- A super key of the model is its fields and its key bytes. -/
private inductive WKey where
  | mk (algorithm : super_key.SuperEncryptionAlgorithm) (id : super_key.SuperKeyIdentifier)
      (rw : Option WKey) (material : List Std.U8)

/-- The fields of a super key of the model. -/
private def WKey.fields : WKey → SuperKey.SuperKeyFields WKey
  | .mk a i r _ => ⟨a, i, r⟩

/-- The key bytes of a super key of the model. -/
private def WKey.material : WKey → List Std.U8
  | .mk _ _ _ m => m

/-- A map of the model: a list of entries with distinct keys. -/
private abbrev WMap (K V : Type) : Type := {l : List (K × V) // Globals.NodupKeys l}

open Classical in
/-- The map `m` with the key `k` bound to `v`. -/
private noncomputable def WMap.set {K V : Type} (m : WMap K V) (k : K) (v : V) : WMap K V :=
  ⟨(k, v) :: m.val.filter (fun e => decide (e.1 ≠ k)), by
    have h := m.property
    unfold Globals.NodupKeys at *
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, h.sublist (List.Sublist.map _ List.filter_sublist)⟩
    simp⟩

private theorem WMap.set_update {K V : Type} (m : WMap K V) (k : K) (v : V) :
    Globals.MapUpdate Subtype.val m (m.set k v) k v := by
  classical
  refine ⟨fun e => ?_, (m.set k v).property⟩
  simp only [WMap.set, List.mem_cons, List.mem_filter, decide_eq_true_eq]

/-- A manager of the model: the map of user keys (the credential-encrypted key of each user) and
the key index, which binds an id to the key that its weak reference points at. -/
private abbrev WState : Type := WMap utils.AndroidUserId (Option WKey) × WMap Std.I64 WKey

/-- The blob, salt, IV and tag of a password-protected entry are unique. -/
private theorem passwordParts_unique {entry : database.KeyEntry}
    {b s i t b' s' i' t' : List Std.U8} (h : SuperKey.PasswordParts entry b s i t)
    (h' : SuperKey.PasswordParts entry b' s' i' t') : b = b' ∧ s = s' ∧ i = i' ∧ t = t' := by
  obtain ⟨bb, md, ss, vv, tt, hk, -, hs, hv, ht, rfl, rfl, rfl, rfl⟩ := h
  obtain ⟨bb', md', ss', vv', tt', hk', -, hs', hv', ht', rfl, rfl, rfl, rfl⟩ := h'
  rw [hk] at hk'
  simp only [Option.some.injEq, Prod.mk.injEq] at hk'
  obtain ⟨rfl, rfl⟩ := hk'
  rw [hs] at hs'
  rw [hv] at hv'
  rw [ht] at ht'
  simp only [Result.ok.injEq, Option.some.injEq] at hs' hv' ht'
  subst hs' hv' ht'
  exact ⟨rfl, rfl, rfl, rfl⟩

private theorem passwordParts_blob {entry : database.KeyEntry} {b s i t : List Std.U8}
    (h : SuperKey.PasswordParts entry b s i t) : SuperKey.PasswordBlob entry := by
  obtain ⟨bb, md, ss, vv, tt, hk, he, hs, hv, ht, -⟩ := h
  exact ⟨bb, md, hk, he, ⟨ss, hs⟩, ⟨vv, hv⟩, tt, ht⟩

open Classical in
/-- The model of `extract_super_key_from_key_entry`: for an entry with the parts of a
password-protected blob and a password with bytes, the result of `passwordDecrypt`; an error with a
crypto root for another password-protected entry, and `VALUE_CORRUPTED` otherwise. -/
private noncomputable def extractModel (hkdf kdf : SuperKey.KdfFn) (gcmOpen : SuperKey.GcmOpenFn)
    (alg : super_key.SuperEncryptionAlgorithm) (entry : database.KeyEntry)
    (pw : keystore2_crypto.Password) (rw : Option WKey) :
    Result (core.result.Result WKey ErrRoot) :=
  if h : ∃ x : List Std.U8 × List Std.U8 × List Std.U8 × List Std.U8 × List Std.U8,
      LegacyBlob.PasswordBytes pw x.1 ∧
        SuperKey.PasswordParts entry x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 then
    match SuperKey.passwordDecrypt hkdf kdf gcmOpen (Classical.choose h).1
        (Classical.choose h).2.1 (Classical.choose h).2.2.1 (Classical.choose h).2.2.2.1
        (Classical.choose h).2.2.2.2 with
    | .Ok p => ok (.Ok (.mk alg (.DatabaseId entry.id) rw p))
    | .Err c => ok (.Err (.crypto c))
  else if SuperKey.PasswordBlob entry then ok (.Err (.crypto .DecryptionFailed))
  else ok (.Err SuperKey.valueCorrupted)

/-- The model of `extract_super_key_from_key_entry` satisfies its contract, for every `hkdf`, `kdf`
and `gcmOpen`, with every run free of operational failure. -/
private theorem extractModel_spec (hkdf kdf : SuperKey.KdfFn) (gcmOpen : SuperKey.GcmOpenFn) :
    SuperKey.ExtractSuperKeyAssumption WKey.fields WKey.material (fun _ => True) id hkdf kdf
      gcmOpen (fun _ _ _ _ => True) (extractModel hkdf kdf gcmOpen) := by
  classical
  intro alg entry pw rw r hr
  unfold extractModel at hr
  by_cases h : ∃ x : List Std.U8 × List Std.U8 × List Std.U8 × List Std.U8 × List Std.U8,
      LegacyBlob.PasswordBytes pw x.1 ∧
        SuperKey.PasswordParts entry x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2
  · rw [dite_eq_left h] at hr
    have hx := Classical.choose_spec h
    generalize Classical.choose h = x at hr hx
    obtain ⟨pwb0, b0, s0, i0, t0⟩ := x
    obtain ⟨hpb0, hpp0⟩ := hx
    have hpb : SuperKey.PasswordBlob entry := passwordParts_blob hpp0
    have huniq : ∀ pwb blob salt iv tag, LegacyBlob.PasswordBytes pw pwb →
        SuperKey.PasswordParts entry blob salt iv tag →
        pwb = pwb0 ∧ blob = b0 ∧ salt = s0 ∧ iv = i0 ∧ tag = t0 := by
      intro pwb blob salt iv tag h1 h2
      obtain ⟨e1, e2, e3, e4⟩ := passwordParts_unique h2 hpp0
      exact ⟨WitnessB5.passwordBytes_unique h1 hpb0, e1, e2, e3, e4⟩
    generalize hd : SuperKey.passwordDecrypt hkdf kdf gcmOpen pwb0 b0 s0 i0 t0 = d at hr
    cases d with
    | Ok p =>
      simp only [Result.ok.injEq] at hr
      subst hr
      refine ⟨fun k hk => ?_, fun e he => by simp at he, fun _ pwb blob salt iv tag h1 h2 => ?_⟩
      · cases hk
        exact ⟨hpb, rfl⟩
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := huniq pwb blob salt iv tag h1 h2
        refine ⟨fun k hk => ?_, fun e he _ => by simp at he⟩
        cases hk
        exact hd
    | Err c =>
      simp only [Result.ok.injEq] at hr
      subst hr
      refine ⟨fun k hk => by simp at hk, fun e he => ?_, fun _ pwb blob salt iv tag h1 h2 => ?_⟩
      · cases he
        exact ⟨trivial, fun hn => absurd hpb hn, fun _ => ⟨c, rfl⟩⟩
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := huniq pwb blob salt iv tag h1 h2
        refine ⟨fun k hk => by simp at hk, fun e he _ => ?_⟩
        cases he
        exact ⟨c, hd, rfl⟩
  · rw [dite_eq_right h] at hr
    have hno : ∀ pwb blob salt iv tag, LegacyBlob.PasswordBytes pw pwb →
        SuperKey.PasswordParts entry blob salt iv tag → False :=
      fun pwb blob salt iv tag h1 h2 => h ⟨(pwb, blob, salt, iv, tag), h1, h2⟩
    by_cases hpb : SuperKey.PasswordBlob entry
    · rw [ite_eq_left hpb] at hr
      simp only [Result.ok.injEq] at hr
      subst hr
      refine ⟨fun k hk => by simp at hk, fun e he => ?_,
        fun _ pwb blob salt iv tag h1 h2 => (hno pwb blob salt iv tag h1 h2).elim⟩
      cases he
      exact ⟨trivial, fun hn => absurd hpb hn, fun _ => ⟨_, rfl⟩⟩
    · rw [ite_eq_right hpb] at hr
      simp only [Result.ok.injEq] at hr
      subst hr
      refine ⟨fun k hk => by simp at hk, fun e he => ?_,
        fun _ pwb blob salt iv tag h1 h2 => (hno pwb blob salt iv tag h1 h2).elim⟩
      cases he
      exact ⟨trivial, fun _ => rfl, fun h' => absurd h' hpb⟩

/-- The contracts of `extract_super_key_from_key_entry`,
`install_credential_encrypted_key_for_user`, `create_super_key` and `lookup_key` hold together in a
model with live states, for every function `hkdf`, `kdf` and `gcmOpen` (so jointly with any model of
the assumptions about the three external functions, such as
`WitnessC6.password_crypto_satisfiable`): the extraction returns, for a password-protected blob, the
key whose bytes `passwordDecrypt` gives, with the identifier of the entry, and every run is free of
operational failure; the installation binds the key in both maps, the key index to the key that its
weak reference points at (the weak count of every key is 0 in the model, so the count premise holds,
and every run is one in which the drops that the installation makes return); the creation returns a
new key with a database identifier; and the lookup returns the indexed key while a user entry holds
it, and returns none after the last user reference disappears. -/
theorem super_key_contracts_satisfiable (hkdf kdf : SuperKey.KdfFn)
    (gcmOpen : SuperKey.GcmOpenFn) :
    ∃ (K S UK KI C V W R Err D G E : Type) (view : K → SuperKey.SuperKeyFields K)
      (material : K → List Std.U8) (walks : Err → Prop) (root : Err → ErrRoot)
      (userKeys : S → UK) (keyIndex : S → KI)
      (cache : S → C) (ukEnts : UK → List (utils.AndroidUserId × V)) (cred : V → Option K)
      (rest : V → R) (restEmpty : R) (kiEnts : KI → List (Std.I64 × W)) (weakTo : W → K → Prop)
      (weak : S → utils.AndroidUserId → K → Nat) (drops : S → utils.AndroidUserId → K → Prop)
      (ops : super_key.SuperEncryptionAlgorithm → database.KeyEntry → keystore2_crypto.Password →
        Option K → Prop) (held live : S → Std.I64 → K → Prop)
      (entryId : E → Std.I64)
      (load : D → super_key.SuperKeyType → utils.AndroidUserId →
        Result (core.result.Result (Option (G × E)) Err × D))
      (extract : super_key.SuperEncryptionAlgorithm → database.KeyEntry →
        keystore2_crypto.Password → Option K → Result (core.result.Result K Err))
      (install : S → utils.AndroidUserId → K → Result (core.result.Result Unit Err × S))
      (create : S → D → utils.AndroidUserId → super_key.SuperKeyType →
        keystore2_crypto.Password → Option K → Result (core.result.Result K Err × S × D))
      (lookup : S → super_key.SuperKeyIdentifier → Result (core.result.Result (Option K) Err)),
      SuperKey.ExtractSuperKeyAssumption view material walks root hkdf kdf gcmOpen ops extract ∧
      SuperKey.InstallCredentialKeyAssumption view walks root userKeys keyIndex cache ukEnts cred
        rest restEmpty kiEnts weakTo weak drops install ∧
      SuperKey.CreateSuperKeyAssumption view entryId load create ∧
      SuperKey.LookupKeyAssumption userKeys keyIndex ukEnts cred cred cred kiEnts weakTo held live
        lookup ∧
      (∀ alg entry pw rw, ∃ r, extract alg entry pw rw = ok r) ∧
      (∀ s db user kt pw rw, ∃ k s' db', create s db user kt pw rw = ok (.Ok k, s', db')) ∧
      (∀ s id, ∃ o, lookup s (.DatabaseId id) = ok (.Ok o)) := by
  classical
  let DB := super_key.SuperKeyType → utils.AndroidUserId → Option Std.I64
  let loadM : DB → super_key.SuperKeyType → utils.AndroidUserId →
      Result (core.result.Result (Option (Unit × Std.I64)) ErrRoot × DB) :=
    fun db kt u => ok (.Ok ((db kt u).map (fun id => ((), id))), db)
  let createM : WState → DB → utils.AndroidUserId → super_key.SuperKeyType →
      keystore2_crypto.Password → Option WKey →
      Result (core.result.Result WKey ErrRoot × WState × DB) :=
    fun s db user kt _ rw =>
      ok (.Ok (.mk kt.algorithm (.DatabaseId 0#i64) rw []), s,
        fun kt' u' => if kt' = kt ∧ u' = user then some 0#i64 else db kt' u')
  let live := fun (s : WState) (_ : Std.I64) (k : WKey) =>
    ∃ user, (user, some k) ∈ s.1.val
  let indexed := fun (s : WState) (id : Std.I64) (k : WKey) =>
    (id, k) ∈ s.2.val ∧ live s id k
  refine ⟨WKey, WState, WMap utils.AndroidUserId (Option WKey), WMap Std.I64 WKey, Unit,
    Option WKey, WKey, Unit, ErrRoot, DB, Unit, Std.I64, WKey.fields, WKey.material,
    fun _ => True, id,
    Prod.fst, Prod.snd, fun _ => (), Subtype.val, id, fun _ => (), (), Subtype.val,
    fun w k => w = k, fun _ _ _ => 0, fun _ _ _ => True, fun _ _ _ _ => True,
    fun _ _ _ => False, live, id, loadM,
    extractModel hkdf kdf gcmOpen,
    fun s user k => match k.fields.id with
      | .DatabaseId id => ok (.Ok (), (s.1.set user (some k), s.2.set id k))
      | .BootLevel _ => ok (.Err (.ks Keystore2Verify.Permission.sysError), s),
    createM,
    fun s ki => match ki with
      | .DatabaseId id =>
        ok (.Ok (if h : ∃ k, indexed s id k then some (Classical.choose h) else none))
      | .BootLevel _ => ok (.Ok none),
    extractModel_spec hkdf kdf gcmOpen, ?_, ?_, ?_, ?_, fun _ _ _ _ _ _ => ⟨_, _, _, rfl⟩,
    fun _ _ => ⟨_, rfl⟩⟩
  · intro s user k
    refine ⟨fun id hid _ _ => ?_, fun lv hlv _ => ?_⟩
    · refine ⟨(s.1.set user (some k), s.2.set id k), by simp [hid], rfl,
        ⟨k, WMap.set_update _ _ _, rfl⟩, some k, rfl, ?_, WMap.set_update _ _ _⟩
      by_cases h : ∃ old, (user, old) ∈ s.1.val
      · obtain ⟨old, hold⟩ := h
        exact Or.inl ⟨old, hold, rfl⟩
      · exact Or.inr ⟨fun old hold => h ⟨old, hold⟩, rfl⟩
    · exact ⟨_, by simp [hlv], trivial, rfl⟩
  · intro s db user kt pw rw r s' db' h
    simp only [createM, Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨hr, hs, hdb⟩ := h
    subst hr; subst hs; subst hdb
    refine ⟨rfl, fun k hk => ?_⟩
    cases hk
    refine ⟨rfl, ⟨0#i64, rfl, ?_⟩, rfl⟩
    intro r2 db2 hl opt hopt
    simp only [loadM, Result.ok.injEq, Prod.mk.injEq, and_self, ↓reduceIte, Option.map_some] at hl
    obtain ⟨rfl, -⟩ := hl
    cases hopt
    exact ⟨(), 0#i64, rfl, rfl⟩
  · intro s id r hr
    simp only [Result.ok.injEq] at hr
    subst hr
    refine ⟨?_, ?_, ?_⟩
    · rintro k (⟨u, v, hu, hv⟩ | he)
      · change v = some k ∨ v = some k ∨ v = some k at hv
        have h : v = some k := by simpa only [or_self] using hv
        subst v
        exact ⟨u, hu⟩
      · exact he.elim
    · intro k
      by_cases h : ∃ k', indexed s id k'
      · rw [dite_eq_left h]
        have hc := Classical.choose_spec h
        constructor
        · intro he
          cases he
          exact ⟨_, hc.1, rfl, hc.2⟩
        · rintro ⟨w, hw, rfl, _⟩
          have he := List.inj_on_of_nodup_map s.2.property hc.1 hw rfl
          have eqKey : Classical.choose h = w := congrArg Prod.snd he
          rw [eqKey]
      · rw [dite_eq_right h]
        constructor
        · intro he; cases he
        · rintro ⟨w, hw, rfl, hl⟩
          exact (h ⟨w, hw, hl⟩).elim
    · by_cases h : ∃ k, indexed s id k
      · rw [dite_eq_left h]
        obtain ⟨k, hw, hl⟩ := h
        constructor
        · intro he
          cases he
        · intro hn
          exact (hn ⟨k, k, hw, rfl, hl⟩).elim
      · rw [dite_eq_right h]
        exact ⟨fun _ ⟨w, _, hw, rfl, hl⟩ => h ⟨w, hw, hl⟩, fun _ => rfl⟩
  · intro alg entry pw rw
    unfold extractModel
    split
    · split <;> exact ⟨_, rfl⟩
    · split <;> exact ⟨_, rfl⟩

private def mkBlkSlice (l : List Std.U8) (h : l.length ≤ Std.Usize.max) : Slice Std.U8 :=
  Slice.from l h

private def repBlkSlice32 (b : Std.U8) : Slice Std.U8 :=
  mkBlkSlice (List.replicate 32 b) (by simp only [List.length_replicate]; scalar_tac)

private def blkDerefPure (l : List Std.U8) : Slice Std.U8 :=
  if h : l.length ≤ Std.Usize.max then mkBlkSlice l h else repBlkSlice32 0#u8

private def blkExpandPure (len : Std.Usize) (prk _info : Slice Std.U8) :
    core.result.Result (List Std.U8) keystore2_crypto.error.Error :=
  if prk.val = [] then .Err keystore2_crypto.error.Error.HKDFExpandFailed
  else .Ok (List.replicate len.val 1#u8)

private theorem blkDerefPure_val (l : List Std.U8) (h : l.length ≤ Std.Usize.max) :
    (blkDerefPure l).val = l := by
  unfold blkDerefPure
  rw [dite_eq_left h]
  simp [mkBlkSlice]

private def blkAdvanceModel :
    List Std.U8 → Nat → List (List Std.U8) × Option keystore2_crypto.error.Error
  | _, 0 => ([], none)
  | prev, n + 1 =>
    match blkExpandPure boot_level_keys.BootLevelKeyCache.HKDF_KEY_SIZE (blkDerefPure prev)
        boot_level_keys.BootLevelKeyCache.HKDF_ADVANCE with
    | .Ok next =>
      let p := blkAdvanceModel next n
      (next :: p.1, p.2)
    | .Err ce => ([], some ce)

private theorem blkAdvanceModel_ok {prev : List Std.U8} {n : Nat} {extra : List (List Std.U8)}
    (h : blkAdvanceModel prev n = (extra, none)) :
    BootLevelKeys.HkdfAdvanceChain (fun z => ok (blkDerefPure z))
      (fun l p i => ok (blkExpandPure l p i)) prev n extra := by
  induction n generalizing prev extra with
  | zero =>
    simp only [blkAdvanceModel, Prod.mk.injEq] at h
    rw [← h.1]
    exact BootLevelKeys.HkdfAdvanceChain.zero prev
  | succ n ih =>
    simp only [blkAdvanceModel] at h
    cases he : blkExpandPure boot_level_keys.BootLevelKeyCache.HKDF_KEY_SIZE (blkDerefPure prev)
        boot_level_keys.BootLevelKeyCache.HKDF_ADVANCE with
    | Ok next =>
      rw [he] at h; dsimp only at h
      cases hm : blkAdvanceModel next n with
      | mk rest err =>
        rw [hm] at h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact BootLevelKeys.HkdfAdvanceChain.succ rfl (congrArg ok he) (ih hm)
    | Err ce =>
      rw [he] at h; simp at h

private theorem blkAdvanceModel_err {prev : List Std.U8} {n : Nat} {extra : List (List Std.U8)}
    {ce : keystore2_crypto.error.Error}
    (h : blkAdvanceModel prev n = (extra, some ce)) :
    BootLevelKeys.HkdfAdvanceFail (fun z => ok (blkDerefPure z))
      (fun l p i => ok (blkExpandPure l p i)) prev n extra ce := by
  induction n generalizing prev extra with
  | zero => simp [blkAdvanceModel] at h
  | succ n ih =>
    simp only [blkAdvanceModel] at h
    cases he : blkExpandPure boot_level_keys.BootLevelKeyCache.HKDF_KEY_SIZE (blkDerefPure prev)
        boot_level_keys.BootLevelKeyCache.HKDF_ADVANCE with
    | Ok next =>
      rw [he] at h; dsimp only at h
      cases hm : blkAdvanceModel next n with
      | mk rest err =>
        rw [hm] at h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hlt, hch, sl', hsl', he'⟩ := ih hm
        refine ⟨by simp only [List.length_cons]; omega,
          BootLevelKeys.HkdfAdvanceChain.succ rfl (congrArg ok he) hch, sl', ?_, he'⟩
        simpa only [List.getLast_cons (List.cons_ne_nil _ _)] using hsl'
    | Err ce' =>
      rw [he] at h
      simp only [Prod.mk.injEq, Option.some.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨Nat.zero_lt_succ n, BootLevelKeys.HkdfAdvanceChain.zero prev, blkDerefPure prev, rfl,
        congrArg ok he⟩

/-- Joint satisfiability witness for `GetHkdfKeyAssumption` (exercising inaccessible `Ok none`,
accessible `Ok (some k)` with 0 and >0 advance steps, and failing advance step `Err` preserving
earlier pushed keys) together with `HkdfExpandLenAssumption`. -/
theorem get_hkdf_key_satisfiable :
    ∃ (C Q Z Err : Type) (current : C → boot_level_keys.BootLevel) (cache : C → Q)
      (view : Q → List Z) (walks : Err → Prop) (root : Err → ErrRoot)
      (deref : Z → Result (Slice Std.U8))
      (expand : Std.Usize → Slice Std.U8 → Slice Std.U8 →
        Result (core.result.Result Z keystore2_crypto.error.Error))
      (getKey : C → boot_level_keys.BootLevel →
        Result (core.result.Result (Option Z) Err × C)),
      BootLevelKeys.GetHkdfKeyAssumption current cache view walks root deref expand getKey ∧
      (∀ len prk info z, expand len prk info = ok (.Ok z) →
        ∃ s, deref z = ok s ∧ s.length = len.val) ∧
      (∃ s0 s1 k, view (cache s0) ≠ [] ∧ getKey s0 (current s0) = ok (.Ok (some k), s1)) ∧
      (∃ s0 s1 k, (view (cache s0)).length = 1 ∧ (current s0).val = 0 ∧
        getKey s0 2#usize = ok (.Ok (some k), s1) ∧ (view (cache s1)).length = 3) ∧
      (∃ s0 s1 e, view (cache s0) ≠ [] ∧ getKey s0 2#usize = ok (.Err e, s1)) := by
  let derefM : List Std.U8 → Result (Slice Std.U8) := fun z => ok (blkDerefPure z)
  let expandM : Std.Usize → Slice Std.U8 → Slice Std.U8 →
      Result (core.result.Result (List Std.U8) keystore2_crypto.error.Error) :=
    fun len prk info => ok (blkExpandPure len prk info)
  let getKeyM : (boot_level_keys.BootLevel × List (List Std.U8)) → boot_level_keys.BootLevel →
      Result (core.result.Result (Option (List Std.U8)) ErrRoot ×
        (boot_level_keys.BootLevel × List (List Std.U8))) :=
    fun s L =>
      if s.1.val ≤ L.val ∧ s.2 ≠ [] then
        match s.2.getLast? with
        | some last =>
          let need := L.val + 1 - s.1.val - s.2.length
          match blkAdvanceModel last need with
          | (extra, none) =>
            let full := s.2 ++ extra
            match full[L.val - s.1.val]? with
            | some k => ok (.Ok (some k), (s.1, full))
            | none => ok (.Err (.crypto .HKDFExpandFailed), (s.1, full))
          | (extra, some ce) => ok (.Err (.crypto ce), (s.1, s.2 ++ extra))
        | none => ok (.Ok none, s)
      else ok (.Ok none, s)
  refine ⟨boot_level_keys.BootLevel × List (List Std.U8), List (List Std.U8), List Std.U8,
    ErrRoot,
    Prod.fst, Prod.snd, id, fun _ => True, id, derefM, expandM, getKeyM, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun s L hna => by
      dsimp only [id] at hna
      dsimp only [getKeyM]; rw [ite_eq_right hna], ?_⟩
    intro s L r s1 hget hle last hlast
    dsimp only [id] at hlast
    have hne : s.2 ≠ [] := by intro h; rw [h] at hlast; cases hlast
    dsimp only [getKeyM] at hget
    rw [ite_eq_left ⟨hle, hne⟩, hlast] at hget
    dsimp only at hget
    cases hm : blkAdvanceModel last (L.val + 1 - s.1.val - s.2.length) with
    | mk extra err =>
      rw [hm] at hget
      cases err with
      | none =>
        dsimp only at hget
        have hch := blkAdvanceModel_ok hm
        have hlen_ex := BootLevelKeys.HkdfAdvanceChain_length hch
        have hlt : L.val - s.1.val < (s.2 ++ extra).length := by
          rw [List.length_append, hlen_ex]
          have hpos : 0 < s.2.length := List.length_pos_of_ne_nil hne
          omega
        obtain ⟨k, hk⟩ : ∃ k, (s.2 ++ extra)[L.val - s.1.val]? = some k :=
          ⟨(s.2 ++ extra)[L.val - s.1.val]'hlt, List.getElem?_eq_getElem hlt⟩
        rw [hk] at hget
        simp only [Result.ok.injEq, Prod.mk.injEq] at hget
        obtain ⟨rfl, rfl⟩ := hget
        exact ⟨rfl, extra, hch, rfl, hk⟩
      | some ce =>
        dsimp only at hget
        have hf := blkAdvanceModel_err hm
        simp only [Result.ok.injEq, Prod.mk.injEq] at hget
        obtain ⟨rfl, rfl⟩ := hget
        exact ⟨rfl, trivial, extra, ce, hf, rfl, rfl⟩
  · intro len prk info z h
    have h' := Result.ok_injective h
    dsimp only [blkExpandPure] at h'
    split at h'
    · cases h'
    · cases h'
      refine ⟨blkDerefPure (List.replicate len.val 1#u8), rfl, ?_⟩
      have hbd : (List.replicate len.val 1#u8).length ≤ Std.Usize.max := by
        simp only [List.length_replicate]; scalar_tac
      simp only [Slice.length, blkDerefPure_val _ hbd, List.length_replicate]
  · refine ⟨(0#usize, [[1#u8]]), (0#usize, [[1#u8]]), [1#u8], by decide, ?_⟩
    simp [getKeyM, blkAdvanceModel]
  · have h1 : ([1#u8] : List Std.U8).length ≤ Std.Usize.max := by
      simp only [List.length_cons, List.length_nil, zero_add]; scalar_tac
    have h32 : (List.replicate 32 1#u8 : List Std.U8).length ≤ Std.Usize.max := by
      simp only [List.length_replicate]; scalar_tac
    have hstep1 : blkExpandPure boot_level_keys.BootLevelKeyCache.HKDF_KEY_SIZE
        (blkDerefPure [1#u8]) boot_level_keys.BootLevelKeyCache.HKDF_ADVANCE =
        .Ok (List.replicate 32 1#u8) := by
      unfold blkExpandPure
      rw [blkDerefPure_val [1#u8] h1]
      simp only [List.cons_ne_nil, ↓reduceIte, boot_level_keys.BootLevelKeyCache.HKDF_KEY_SIZE]
      rfl
    have hstep2 : blkExpandPure boot_level_keys.BootLevelKeyCache.HKDF_KEY_SIZE
        (blkDerefPure (List.replicate 32 1#u8)) boot_level_keys.BootLevelKeyCache.HKDF_ADVANCE =
        .Ok (List.replicate 32 1#u8) := by
      unfold blkExpandPure
      rw [blkDerefPure_val (List.replicate 32 1#u8) h32]
      have hne32 : (List.replicate 32 1#u8 : List Std.U8) ≠ [] := by decide
      rw [ite_eq_right hne32]
      simp only [boot_level_keys.BootLevelKeyCache.HKDF_KEY_SIZE]
      rfl
    refine ⟨(0#usize, [[1#u8]]),
      (0#usize, [[1#u8], List.replicate 32 1#u8, List.replicate 32 1#u8]),
      List.replicate 32 1#u8, rfl, rfl, ?_, rfl⟩
    dsimp only [getKeyM]
    have hcond : (0#usize : boot_level_keys.BootLevel).val ≤
        (2#usize : boot_level_keys.BootLevel).val ∧
        ([[1#u8]] : List (List Std.U8)) ≠ [] := ⟨by scalar_tac, by decide⟩
    rw [ite_eq_left hcond]
    have hneed : (2#usize : boot_level_keys.BootLevel).val + 1 -
        (0#usize : boot_level_keys.BootLevel).val -
        ([[1#u8]] : List (List Std.U8)).length = 2 := by scalar_tac
    rw [List.getLast?_singleton]
    dsimp only
    rw [hneed]
    simp only [blkAdvanceModel, hstep1, hstep2]
    rfl
  · have h0 : ([] : List Std.U8).length ≤ Std.Usize.max := by
      simp only [List.length_nil, Nat.zero_le]
    have hfail : blkExpandPure boot_level_keys.BootLevelKeyCache.HKDF_KEY_SIZE (blkDerefPure [])
        boot_level_keys.BootLevelKeyCache.HKDF_ADVANCE =
        .Err keystore2_crypto.error.Error.HKDFExpandFailed := by
      unfold blkExpandPure
      rw [blkDerefPure_val [] h0]
      simp only [↓reduceIte]
    refine ⟨(0#usize, [[]]), (0#usize, [[]]), .crypto .HKDFExpandFailed, by decide, ?_⟩
    dsimp only [getKeyM]
    have hcond : (0#usize : boot_level_keys.BootLevel).val ≤
        (2#usize : boot_level_keys.BootLevel).val ∧
        ([[]] : List (List Std.U8)) ≠ [] := ⟨by scalar_tac, by decide⟩
    rw [ite_eq_left hcond]
    have hneed : (2#usize : boot_level_keys.BootLevel).val + 1 -
        (0#usize : boot_level_keys.BootLevel).val -
        ([[]] : List (List Std.U8)).length = 2 := by scalar_tac
    rw [List.getLast?_singleton]
    dsimp only
    rw [hneed]
    simp only [blkAdvanceModel, hfail, List.append_nil]

end Keystore2Verify.WitnessB7

namespace Keystore2Verify.WitnessB7fix
open Aeneas Aeneas.Std Result keystore2 Keystore2Verify.Externals Keystore2Verify.ExternalsMore

/-!
# Models for the assumptions added or changed by the follow-up to the metrics, boot level, super
key, globals and maintenance statements

As in the rest of this file, each statement exhibits functions, and where a type is a parameter of
the shape a carrier type, for the parameterised shape of an assumption; the closed assumptions on
the opaque or extracted functions are covered by the shapes they instantiate.
-/

/-- For every `Arc` type and every observation `strong` of the strong count during a call, a clone
and a `cloned` that return their argument satisfy the two shapes together. -/
theorem arc_clone_satisfiable (A : Type) (strong : A → Nat) :
    ∃ (clone : A → Result A) (cloned : Option A → Result (Option A)),
      SuperKey.ArcCloneAssumption strong clone ∧ SuperKey.OptionClonedArcAssumption strong cloned :=
  ⟨fun a => ok a, fun o => ok o, fun _ _ => rfl, fun _ _ => rfl⟩

/-- The crypto context assumptions (`Entropy.CryptoStrCtxAssumption`, `SuperKey.CryptoStrCtxSpec`)
are the shape `ResultContextAssumption` with the crypto root class, at `anyhow`'s `context`. This
witness, like `Externals.anyhow_assumptions_satisfiable`, instantiates the parameterised shape with
a model context function and the carrier `ErrRoot × Unit`, not the closed assumption on the opaque
`context`, as the convention of this file says. -/
theorem crypto_context_satisfiable (T C : Type) :
    ∃ (Err : Type) (root : Err → ErrRoot)
      (ctx : core.result.Result T keystore2_crypto.error.Error → C →
        Result (core.result.Result T Err)),
      ResultContextAssumption (fun x => ErrRoot.crypto x) root ctx := by
  obtain ⟨Err, root, _, ctx, h, -⟩ :=
    WitnessB2.context_assumptions_satisfiable T keystore2_crypto.error.Error C Unit
      (fun x => ErrRoot.crypto x) (fun _ => ())
  exact ⟨Err, root, ctx, h⟩

end Keystore2Verify.WitnessB7fix

namespace Keystore2Verify.WitnessReconW
open Aeneas Aeneas.Std Result keystore2 Keystore2Verify.Externals Keystore2Verify.ExternalsMore
open core.iter.adapters.map core.iter.traits.iterator core.ops.function

/-!
# Models for the shapes of the assumptions about the globals, super key, metrics, enforcements and
database statements that had no witness

As in the rest of this file, each statement exhibits functions, and where a type is a parameter of
the shape a carrier type, for the parameterised shape of an assumption; the closed assumptions on
the extracted functions are covered by the shapes they instantiate.
-/

/-- For every type, an `as_ref` and a `clone` that return their argument and a `default` that
returns `None` satisfy the three shapes together. -/
theorem option_and_clone_satisfiable (T : Type) :
    ∃ (as_ref : Option T → Result (Option T)) (default : Result (Option T))
      (clone : T → Result T),
      Globals.OptionAsRefAssumption as_ref ∧ Globals.OptionDefaultAssumption default ∧
        Globals.CloneIdAssumption clone :=
  ⟨fun o => ok o, ok none, fun x => ok x, fun _ => rfl, rfl, fun _ => rfl⟩

/-- Clones of an auth token and of an atom payload that return their argument satisfy the two
shapes together. -/
theorem token_and_payload_clone_satisfiable :
    ∃ tok pay, HardwareAuthTokenCloneAssumption tok ∧ MetricsStore.AtomPayloadCloneAssumption pay :=
  ⟨fun t => ok t, fun p => ok p, fun _ => rfl, fun _ => rfl⟩

/-- For every inner iterator and closure, a map of lists with `values` that lists the values,
`Iterator::map` that pairs the iterator with the closure and a `next` of the adapter that applies
the closure to the next item satisfy the three shapes together, with live states. -/
theorem devices_iteration_satisfiable (K V I F A B : Type) (it : Iterator I A)
    (fm : FnMut F A B) :
    ∃ (M Iv : Type) (ents : M → List (K × V)) (elems : Iv → List V) (values : M → Result Iv)
      (map : I → F → Result (Map I F)) (next : Map I F → Result (Option B × Map I F)),
      Globals.HashMapValuesAssumption ents elems values ∧ Globals.IteratorMapAssumption map ∧
        Globals.IterMapNextAssumption it fm next :=
  ⟨List (K × V), List V, id, id, fun m => ok (m.map Prod.snd), fun i f => ok ⟨i, f⟩,
    fun m => do
      let (o, i') ← it.next m.iter
      match o with
      | none => ok (none, ⟨i', m.f⟩)
      | some x => do
        let (y, f') ← fm.call_mut m.f x
        ok (some y, ⟨i', f'⟩),
    fun _ => ⟨_, rfl, List.Perm.refl _⟩, fun _ _ => rfl, fun _ _ => rfl⟩

/-- `⌊log₁₀ n⌋ < k` for `n < 2^k` and `0 < k`. -/
private theorem log10_lt {n k : Nat} (hk : 0 < k) (h : n < 2 ^ k) : Nat.log 10 n < k := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using hk
  · exact Nat.log_lt_of_lt_pow (by omega)
      (lt_of_lt_of_le h (Nat.pow_le_pow_left (by norm_num) k))

/-- `ilog10` that returns `⌊log₁₀ v⌋` and `pow` that returns `10^e` when it fits and fails
otherwise satisfy the four shapes of the rounding arithmetic together, and so does an
`Iterator::map` that pairs the iterator of an inner map with the closure of `get_atoms`. -/
theorem metrics_arithmetic_satisfiable :
    ∃ (ilog64 : Std.U64 → Result Std.U32) (pow64 : Std.U64 → Std.U32 → Result Std.U64)
      (ilog32 : Std.U32 → Result Std.U32) (pow32 : Std.U32 → Std.U32 → Result Std.U32)
      (map : MetricsStore.AtomIter → Unit → Result (Map MetricsStore.AtomIter Unit)),
      MetricsStore.U64Ilog10Assumption ilog64 ∧ MetricsStore.U64PowTenAssumption pow64 ∧
      MetricsStore.U32Ilog10Assumption ilog32 ∧ MetricsStore.U32PowTenAssumption pow32 ∧
      MetricsStore.IteratorMapAssumption map := by
  refine ⟨fun v => ok (Std.U32.ofNatCore (Nat.log 10 v.val)
      (by have := log10_lt (k := 64) (by norm_num) (show v.val < 2 ^ 64 by scalar_tac)
          scalar_tac)),
    fun _ e => if h : 10 ^ e.val < 2 ^ 64 then ok (Std.U64.ofNatCore (10 ^ e.val)
      (by scalar_tac)) else fail .integerOverflow,
    fun v => ok (Std.U32.ofNatCore (Nat.log 10 v.val)
      (by have := log10_lt (k := 32) (by norm_num) (show v.val < 2 ^ 32 by scalar_tac)
          scalar_tac)),
    fun _ e => if h : 10 ^ e.val < 2 ^ 32 then ok (Std.U32.ofNatCore (10 ^ e.val) h)
      else fail .integerOverflow,
    fun it _ => ok ⟨it, ()⟩, ?_, ?_, ?_, ?_, fun _ => rfl⟩
  · intro v _
    exact ⟨_, rfl, by simp⟩
  · intro e _ _
    refine ⟨fun h => ⟨Std.U64.ofNatCore (10 ^ e.val) (by scalar_tac),
      by simp only [h, _root_.dite_true], by simp⟩, fun h => ?_⟩
    have : ¬ (10 ^ e.val < 2 ^ 64) := by omega
    simp only [this, _root_.dite_false]
  · intro v _
    exact ⟨_, rfl, by simp⟩
  · intro e _ h2
    have h : 10 ^ e.val < 2 ^ 32 :=
      lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) h2) (by norm_num)
    exact ⟨Std.U32.ofNatCore (10 ^ e.val) h, by simp only [h, _root_.dite_true], by simp⟩

/-- For every observation `millis` of a duration whose values fit in a `u128` (the values of the
real observation are below `2^74`), an `as_millis` that returns that value satisfies the shape. -/
theorem duration_as_millis_satisfiable (millis : core.time.Duration → Nat)
    (h : ∀ d, millis d < 2 ^ 128) :
    ∃ as_millis, MetricsStore.DurationAsMillisAssumption millis as_millis :=
  ⟨fun d => ok (Std.U128.ofNatCore (millis d) (h d)), fun d => ⟨_, rfl, by simp⟩⟩

/-- A map that is its list of pairs, with an iterator that is the list it has left, satisfies the
shape of the assumption about `HashMap::iter` on an inner map, with live states. -/
theorem atom_map_iter_satisfiable :
    ∃ (M I : Type) (entries : M → List (MetricsStore.AtomPayload × Std.I32))
      (seqOf : I → List (MetricsStore.AtomPayload × Std.I32)) (iter : M → Result I),
      MetricsStore.HashMapIterAssumption entries seqOf iter :=
  ⟨List (MetricsStore.AtomPayload × Std.I32), List (MetricsStore.AtomPayload × Std.I32), id, id,
    fun m => ok m, fun _ => ⟨_, rfl, rfl⟩⟩

/-- With the carrier `ErrRoot`, a `msg` that returns the class `other` satisfies the shape of the
assumption about `anyhow::Error::msg`. -/
theorem anyhow_error_msg_satisfiable :
    ∃ (Err : Type) (root : Err → ErrRoot) (msg : String → Result Err),
      DatabaseKeystoreDb.AnyhowErrorMsgAssumption root msg :=
  ⟨ErrRoot, id, fun _ => ok .other, fun _ => ⟨_, rfl, rfl⟩⟩

end Keystore2Verify.WitnessReconW
namespace Keystore2Verify.WitnessRecon
open Aeneas Aeneas.Std Result keystore2 Keystore2Verify.Externals Keystore2Verify.ExternalsMore

/-!
# Models for the assumptions of the database, per-boot database, legacy blob, legacy importer and
utility statements

Each statement exhibits functions, and where a type of the assumption is a parameter of its shape
a carrier type, that satisfy an assumption or a group of assumptions that statements use together.
An assumption stated at an opaque symbol is covered by the statement about the shape it
instantiates.
-/

/-! ## Comparisons, defaults, equalities and clones -/

/-- The byte vectors and the arrays of 16 bytes compare lexicographically. -/
theorem byte_order_satisfiable :
    (∃ cmp, Database.VecU8CmpAssumption cmp) ∧ ∃ cmp, Database.ArrayU8Cmp16Assumption cmp :=
  ⟨⟨fun a b => ok (Database.lexCmp a.val b.val), fun _ _ => ⟨_, rfl, rfl⟩⟩,
    ⟨fun a b => ok (Database.lexCmp a.val b.val), fun _ _ => ⟨_, rfl, rfl⟩⟩⟩

/-- The default of an `Option` is `None` and the default of a vector is empty. -/
theorem empty_defaults_satisfiable (T : Type) :
    (∃ d, Database.OptionDefaultAssumption (T := T) d) ∧
      (∃ d, Utils.OptionDefaultAssumption (T := T) d) ∧
      (∃ d, Database.VecDefaultAssumption (T := T) d) ∧
      ∃ d, LegacyBlob.VecStringDefaultAssumption d :=
  ⟨⟨ok none, rfl⟩, ⟨ok none, rfl⟩,
    ⟨ok (alloc.vec.Vec.from ([] : List T) (by simp)), _, rfl, alloc.vec.Vec.from_val _ _⟩,
    ⟨ok (alloc.vec.Vec.from ([] : List String) (by simp)), _, rfl, alloc.vec.Vec.from_val _ _⟩⟩

/-- The equality of two options compares their values with the equality `pe` of the values; for a
type with a decidable equality it is that equality. -/
theorem option_eq_satisfiable (T : Type) (pe : core.cmp.PartialEq T T) [DecidableEq T] :
    (∃ eq, Database.OptionEqAssumption pe eq) ∧ ∃ eq, Utils.OptionEqAssumption (T := T) eq :=
  ⟨⟨fun a b => match a, b with
      | none, none => ok true
      | none, some _ => ok false
      | some _, none => ok false
      | some x, some y => pe.eq x y, rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩,
    ⟨fun a b => ok (decide (a = b)), fun _ _ => rfl⟩⟩

/-- The clone of an authentication token is the token: the three assumptions about it (one in
each module that uses it) hold together. -/
theorem token_clone_satisfiable :
    (∃ clone, ExternalsMore.HardwareAuthTokenCloneAssumption clone) ∧
      (∃ clone, Database.HardwareAuthTokenCloneAssumption clone) ∧
      ∃ clone, DatabasePerboot.HardwareAuthTokenCloneAssumption clone :=
  ⟨⟨ok, fun _ => rfl⟩, ⟨ok, fun _ => rfl⟩, ⟨ok, fun _ => rfl⟩⟩

open Classical in
/-- The equality of two authenticator types is the equality of their values. -/
theorem authenticator_type_eq_satisfiable :
    ∃ eq, DatabasePerboot.HardwareAuthenticatorTypeEqAssumption eq :=
  ⟨fun a b => ok (decide (a = b)), fun _ _ => ⟨_, rfl, decide_eq_true_iff⟩⟩

/-- The clone, the equality and the order of strings are those of Lean's `String`. -/
theorem string_traits_satisfiable :
    (∃ clone, LegacyImporter.StringCloneAssumption clone) ∧
      (∃ eq, LegacyImporter.StringEqAssumption eq) ∧
      ∃ cmp, LegacyImporter.StringCmpAssumption cmp :=
  ⟨⟨ok, fun _ => rfl⟩, ⟨fun a b => ok (decide (a = b)), fun _ _ => rfl⟩,
    ⟨fun a b => ok (compare a b), fun _ _ => rfl⟩⟩

open Classical in
/-- The equality of two kinds of `io::Error` is the equality of the kinds. -/
theorem io_kind_eq_satisfiable : ∃ eq, LegacyBlob.IoKindEqAssumption eq :=
  ⟨fun a b => ok (decide (a = b)), fun _ _ => ⟨_, rfl, decide_eq_true_iff⟩⟩

open Classical in
/-- For every observation `view` of a `ZVec`, an equality that compares the observations. -/
theorem zvec_eq_satisfiable (Z α : Type) (view : Z → α) :
    ∃ eq, LegacyBlob.ZVecEqAssumption view eq :=
  ⟨fun a b => ok (decide (view a = view b)), fun _ _ => ⟨_, rfl, decide_eq_true_iff⟩⟩

/-- For every comparison `c` of the elements, the lexicographic order of the vectors. -/
theorem vec_cmp_satisfiable (T : Type) (ecmp : T → T → Result Ordering) (c : T → T → Ordering) :
    ∃ cmp, LegacyBlob.VecCmpAssumption ecmp c cmp :=
  ⟨fun a b => ok (LegacyBlob.lexOrd c a.val b.val), fun _ _ _ => rfl⟩

/-! ## Maps of metadata and errors -/

/-- For every view `view` of the maps from `i64` and every equality `pe` of the values, `get`
reads the view and `eq` compares the two views key by key. -/
theorem meta_map_get_eq_satisfiable (V : Type) (view : Database.MetaView V)
    (pe : core.cmp.PartialEq V V) :
    (∃ get, Database.HashMapGetAssumption view get) ∧
      ∃ eq, Database.HashMapEqAssumption view pe eq := by
  classical
  exact ⟨⟨fun m k => ok (view m k), fun _ _ => rfl⟩,
    ⟨fun m n => ok (decide (∀ k, (view m k = none ∧ view n k = none) ∨
        ∃ a b, view m k = some a ∧ view n k = some b ∧ pe.eq a b = ok true)),
      fun _ _ _ => ⟨_, rfl, decide_eq_true_iff⟩⟩⟩

/-- An ad hoc error has the root cause `other`, and `must_use` returns its error. -/
theorem anyhow_new_must_use_satisfiable (A : Type) :
    (∃ (Err : Type) (root : Err → ErrRoot) (new : A → String → Result Err),
      Database.AnyhowAdhocNewAssumption root new) ∧
      (∃ must_use, Database.AnyhowMustUseAssumption must_use) ∧
      ∃ must_use, ExternalsMore.AnyhowMustUseAssumption must_use :=
  ⟨⟨ErrRoot, id, fun _ _ => ok .other, fun _ _ => ⟨_, rfl, rfl⟩⟩, ⟨ok, fun _ => rfl⟩,
    ⟨ok, fun _ => rfl⟩⟩

/-! ## Times and durations -/

/-- The bounds of a `SystemTime` on a Unix target, as numerals. -/
private theorem nanos_bounds :
    Database.unixNanosMin = -9223372036854775808000000000 ∧
      Database.unixNanosMax = 9223372036854775807999999999 := by
  unfold Database.unixNanosMin Database.unixNanosMax
  norm_num

/-- The times of the model: nanoseconds since the epoch, in the range of a `SystemTime`. -/
private abbrev MTime : Type :=
  {t : Int // Database.unixNanosMin ≤ t ∧ t ≤ Database.unixNanosMax}

/-- The durations of the model: nanoseconds, below `2^64` seconds as for a `Duration`. -/
private abbrev MDur : Type := {n : Nat // n < 18446744073709551616000000000}

private theorem since_bound (a b : MTime) :
    (a.val - b.val).toNat < 18446744073709551616000000000 := by
  have := a.property; have := b.property; have := nanos_bounds; omega

/-- `SystemTime::duration_since` of the model. -/
private def mSince (a b : MTime) : Result (core.result.Result MDur Unit) :=
  if b.val ≤ a.val then ok (.Ok ⟨(a.val - b.val).toNat, since_bound a b⟩) else ok (.Err ())

private theorem millis_bound (d : MDur) : d.val / 1000000 < 2 ^ UScalarTy.U128.numBits := by
  have := d.property
  rw [UScalarTy.U128_numBits_eq,
    show (2 : Nat) ^ 128 = 340282366920938463463374607431768211456 by norm_num]
  omega

/-- `Duration::as_millis` of the model. -/
private def mAsMillis (d : MDur) : Result Std.U128 :=
  ok (Std.U128.ofNatCore (d.val / 1000000) (millis_bound d))

private theorem from_millis_bound (m : Std.U64) :
    m.val * 1000000 < 18446744073709551616000000000 := by
  have h := UScalar.hBounds m
  rw [UScalarTy.U64_numBits_eq, show (2 : Nat) ^ 64 = 18446744073709551616 by norm_num] at h
  omega

/-- `Duration::from_millis` of the model. -/
private def mFromMillis (m : Std.U64) : Result MDur :=
  ok ⟨m.val * 1000000, from_millis_bound m⟩

/-- `Duration::checked_sub` of the model. -/
private def mDurSub (a b : MDur) : Result (Option MDur) :=
  if b.val ≤ a.val then ok (some ⟨a.val - b.val, by have := a.property; omega⟩) else ok none

/-- `SystemTime::checked_sub` of the model. -/
private def mTimeSub (t : MTime) (d : MDur) : Result (Option MTime) :=
  if h : Database.unixNanosMin ≤ t.val - (d.val : Int) ∧
      t.val - (d.val : Int) ≤ Database.unixNanosMax then ok (some ⟨_, h⟩) else ok none

/-- `SystemTime::checked_add` of the model. -/
private def mTimeAdd (t : MTime) (d : MDur) : Result (Option MTime) :=
  if h : Database.unixNanosMin ≤ t.val + (d.val : Int) ∧
      t.val + (d.val : Int) ≤ Database.unixNanosMax then ok (some ⟨_, h⟩) else ok none

/-- `i64::try_from(u128)` of the model. -/
private def mI64OfU128 (m : Std.U128) :
    Result (core.result.Result Std.I64 core.num.error.TryFromIntError) :=
  if h : (m.val : Int) ≤ Std.I64.max then ok (.Ok (Std.I64.ofIntCore m.val (by scalar_tac)))
  else ok (.Err (show core.num.error.TryFromIntError from ()))

/-- `u64::try_from(i64)` of the model. -/
private def mU64OfI64 (m : Std.I64) :
    Result (core.result.Result Std.U64 core.num.error.TryFromIntError) :=
  if h : 0 ≤ m.val then ok (.Ok (Std.U64.ofNatCore m.val.toNat (by scalar_tac)))
  else ok (.Err (show core.num.error.TryFromIntError from ()))

/-- The time assumptions hold together for one observation of the times and the durations in
nanoseconds: times are the integers between `unixNanosMin` and `unixNanosMax`, durations the
natural numbers below `2^64` seconds, and each function computes on them. -/
theorem time_assumptions_satisfiable :
    ∃ (Tm Du E : Type) (nanos : Tm → Int) (dnanos : Du → Nat) (epoch : Result Tm)
      (since : Tm → Tm → Result (core.result.Result Du E)) (as_millis : Du → Result Std.U128)
      (from_millis : Std.U64 → Result Du) (partial_cmp : Du → Du → Result (Option Ordering))
      (dsub : Du → Du → Result (Option Du)) (sub add : Tm → Du → Result (Option Tm))
      (i64_of_u128 : Std.U128 → Result (core.result.Result Std.I64 core.num.error.TryFromIntError))
      (u64_of_i64 : Std.I64 → Result (core.result.Result Std.U64 core.num.error.TryFromIntError)),
      Database.UnixEpochAssumption nanos epoch ∧
      Database.DurationSinceAssumption nanos dnanos since ∧
      Database.DurationAsMillisAssumption dnanos as_millis ∧
      Database.DurationFromMillisAssumption dnanos from_millis ∧
      Database.DurationPartialCmpAssumption dnanos partial_cmp ∧
      Database.DurationCheckedSubAssumption dnanos dsub ∧
      Database.SystemTimeCheckedSubAssumption nanos dnanos Database.unixNanosMin
        Database.unixNanosMax sub ∧
      Database.SystemTimeCheckedAddAssumption nanos dnanos Database.unixNanosMin
        Database.unixNanosMax add ∧
      Database.I64TryFromU128Assumption i64_of_u128 ∧
      Database.U64TryFromI64Assumption u64_of_i64 := by
  have hb := nanos_bounds
  refine ⟨MTime, MDur, Unit, Subtype.val, Subtype.val, ok ⟨0, by omega⟩, mSince, mAsMillis,
    mFromMillis, fun a b => ok (some (compare a.val b.val)), mDurSub, mTimeSub, mTimeAdd,
    mI64OfU128, mU64OfI64, ⟨_, rfl, rfl⟩, ?_, ?_, ?_, fun _ _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b
    refine ⟨fun h => ⟨⟨_, since_bound a b⟩, by simp only [mSince, h, ↓reduceIte], ?_⟩,
      fun h => ⟨(), ?_⟩⟩
    · change ((a.val - b.val).toNat : Int) = a.val - b.val
      omega
    · have : ¬ b.val ≤ a.val := by omega
      simp only [mSince, this, ↓reduceIte]
  · intro d
    exact ⟨_, rfl, Std.U128.ofNatCore_val_eq _⟩
  · intro m
    exact ⟨_, rfl, rfl⟩
  · intro a b
    refine ⟨fun h => ⟨⟨a.val - b.val, by have := a.property; omega⟩,
      by simp only [mDurSub, h, ↓reduceIte], ?_⟩, fun h => ?_⟩
    · change a.val - b.val + b.val = a.val
      omega
    · have : ¬ b.val ≤ a.val := by omega
      simp only [mDurSub, this, ↓reduceIte]
  · intro t d
    refine ⟨fun h => ⟨⟨_, h⟩, by simp only [mTimeSub, h, and_self, ↓reduceDIte], rfl⟩,
      fun h => ?_⟩
    have : ¬ (Database.unixNanosMin ≤ t.val - (d.val : Int) ∧
      t.val - (d.val : Int) ≤ Database.unixNanosMax) := by omega
    simp only [mTimeSub, this, ↓reduceDIte]
  · intro t d
    refine ⟨fun h => ⟨⟨_, h⟩, by simp only [mTimeAdd, h, and_self, ↓reduceDIte], rfl⟩,
      fun h => ?_⟩
    have : ¬ (Database.unixNanosMin ≤ t.val + (d.val : Int) ∧
      t.val + (d.val : Int) ≤ Database.unixNanosMax) := by omega
    simp only [mTimeAdd, this, ↓reduceDIte]
  · intro m
    refine ⟨fun h => ⟨Std.I64.ofIntCore m.val (by scalar_tac),
      by simp only [mI64OfU128, h, ↓reduceDIte], Std.I64.ofInt_val_eq _⟩, fun h => ⟨(), ?_⟩⟩
    have : ¬ (m.val : Int) ≤ Std.I64.max := by omega
    simp only [mI64OfU128, this, ↓reduceDIte]
  · intro m
    refine ⟨fun h => ⟨Std.U64.ofNatCore m.val.toNat (by scalar_tac),
      by simp only [mU64OfI64, h, ↓reduceDIte], ?_⟩, fun h => ⟨(), ?_⟩⟩
    · rw [Std.U64.ofNatCore_val_eq]
      omega
    · have : ¬ 0 ≤ m.val := by omega
      simp only [mU64OfI64, this, ↓reduceDIte]

/-! ## Strings, paths and the iterators of the legacy blob reader -/

/-- `next` of the model on a list: it pops the head. -/
private def listNext {T : Type} (l : List T) : Result (Option T × List T) :=
  match l with
  | [] => ok (none, [])
  | x :: xs => ok (some x, xs)

private theorem listNext_spec (T : Type) :
    LegacyBlob.NextAssumption (id : List T → List T) listNext := by
  intro it
  cases it with
  | nil => exact ⟨none, [], rfl, fun _ => ⟨rfl, rfl⟩, fun _ _ h => by simp at h⟩
  | cons x xs =>
    refine ⟨some x, xs, rfl, fun h => by simp at h, fun y ys h => ?_⟩
    simp only [id, List.cons.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl⟩

/-- The bytes of a `str` as a list with `next` popping the head: `bytes` and `next` hold together
for one observation of the iterator. -/
theorem str_bytes_next_satisfiable :
    ∃ (I : Type) (view : I → List Std.U8) (bytes : Str → Result I)
      (next : I → Result (Option Std.U8 × I)),
      LegacyBlob.StrBytesAssumption view bytes ∧ LegacyBlob.NextAssumption view next :=
  ⟨List Std.U8, id, fun s => ok s.val, listNext, fun _ => ⟨_, rfl, rfl⟩, listNext_spec _⟩

open Classical in
/-- `String::from_utf8` returns the string whose bytes are the vector when there is one, and an
error otherwise. -/
theorem string_from_utf8_satisfiable :
    ∃ (E : Type) (from_utf8 : alloc.vec.Vec Std.U8 → Result (core.result.Result String E)),
      LegacyBlob.StringFromUtf8Assumption from_utf8 := by
  refine ⟨Unit, fun v => if h : LegacyBlob.ValidUtf8 v.val then ok (.Ok (Classical.choose h))
    else ok (.Err ()), fun v => ?_⟩
  by_cases h : LegacyBlob.ValidUtf8 v.val
  · refine ⟨.Ok (Classical.choose h), by simp only [h, ↓reduceDIte], fun s hs => ?_,
      fun _ he => by simp at he⟩
    cases hs
    exact Classical.choose_spec h
  · exact ⟨.Err (), by simp only [h, ↓reduceDIte], fun _ hs => by simp at hs, fun _ _ => h⟩

/-- A path buffer as its bytes: `clone` copies them and `push` appends a component as `pathPush`
says; for every observation `bytes` of the pushed values. -/
theorem path_buf_clone_push_satisfiable (A : Type) (bytes : A → List Std.U8) :
    ∃ (B : Type) (view : B → List Std.U8) (clone : B → Result B) (push : B → A → Result B),
      LegacyBlob.PathBufCloneAssumption view clone ∧
        LegacyBlob.PathBufPushAssumption view bytes push :=
  ⟨List Std.U8, id, ok, fun p a => ok (LegacyBlob.pathPush p (bytes a)), fun p => ⟨p, rfl, rfl⟩,
    fun _ _ => ⟨_, rfl, rfl⟩⟩

/-- The iterator pipeline of `read_characteristics_file` on list carriers: each `map` adapter is
the list of the images of the items, the `Option` iterator the list of its value, `flatten` the
concatenation, `chain` the append, and `next` pops the head. The assumptions hold together for
every `FnMut` instance of the two closures. -/
theorem char_pipeline_satisfiable (A B Fh Fs : Type) (hwInst : core.ops.function.FnMut Fh A B)
    (swInst : core.ops.function.FnMut Fs A B) :
    ∃ (I Mh Ms O Fl Ch : Type) (viewIn : I → List A) (viewHw : Mh → List B) (viewSw : Ms → List B)
      (viewOpt : O → List Mh) (viewFlat : Fl → List B) (viewChain : Ch → List B)
      (mapHw : I → Fh → Result Mh) (mapSw : I → Fs → Result Ms) (into : Option Mh → Result O)
      (flatten : O → Result Fl) (chain : Fl → Ms → Result Ch) (next : Ch → Result (Option B × Ch)),
      LegacyBlob.MapAssumption hwInst viewIn viewHw mapHw ∧
      LegacyBlob.MapAssumption swInst viewIn viewSw mapSw ∧
      LegacyBlob.OptionIntoIterAssumption viewOpt into ∧
      LegacyBlob.FlattenAssumption viewOpt viewHw viewFlat flatten ∧
      LegacyBlob.ChainAssumption viewFlat viewSw viewChain chain ∧
      LegacyBlob.NextAssumption viewChain next := by
  classical
  -- the images of the items under a closure that keeps its state, when there is one
  let img : {F : Type} → core.ops.function.FnMut F A B → List A → F → List B :=
    fun inst l f => if h : ∃ g : A → B, ∀ a, inst.call_mut f a = ok (g a, f) then
      l.map (Classical.choose h) else []
  have himg : ∀ {F : Type} (inst : core.ops.function.FnMut F A B) (l : List A) (f : F)
      (g : A → B), (∀ a, inst.call_mut f a = ok (g a, f)) → img inst l f = l.map g := by
    intro F inst l f g hg
    have h : ∃ g : A → B, ∀ a, inst.call_mut f a = ok (g a, f) := ⟨g, hg⟩
    simp only [img, h, ↓reduceDIte]
    congr 1
    funext a
    have := (Classical.choose_spec h a).symm.trans (hg a)
    simp only [ok.injEq, Prod.mk.injEq] at this
    exact this.1
  refine ⟨List A, List A × Fh, List A × Fs, List (List A × Fh), List B, List B, id,
    fun m => img hwInst m.1 m.2, fun m => img swInst m.1 m.2, id,
    id, id, fun it f => ok (it, f), fun it f => ok (it, f), fun o => ok o.toList,
    fun o => ok (o.flatMap fun m => img hwInst m.1 m.2), fun a m => ok (a ++ img swInst m.1 m.2),
    listNext, fun it f g hg => ⟨_, rfl, himg hwInst it f g hg⟩,
    fun it f g hg => ⟨_, rfl, himg swInst it f g hg⟩,
    fun o => ⟨_, rfl, rfl⟩, fun _ => ⟨_, rfl, rfl⟩, fun _ _ => ⟨_, rfl, rfl⟩, listNext_spec _⟩

/-! ## The `map` adapter of the utilities -/

/-- `Iterator::map` of the utilities stores the source and the closure in the adapter, and `next`
calls the closure on the next item of the source: the two hold together for the observations
`iter` and `f` of the adapter. -/
theorem utils_map_satisfiable (A B F : Type) (call : F → A → Result (B × F)) :
    ∃ (mapFn : alloc.vec.into_iter.IntoIter A → F →
        Result (core.iter.adapters.map.Map (alloc.vec.into_iter.IntoIter A) F))
      (next : core.iter.adapters.map.Map (alloc.vec.into_iter.IntoIter A) F →
        Result (Option B × core.iter.adapters.map.Map (alloc.vec.into_iter.IntoIter A) F)),
      Utils.MapDefaultAssumption (fun m => m.iter) (fun m => m.f) mapFn ∧
        Utils.MapNextAssumption (fun m => m.iter) (fun m => m.f) call next := by
  obtain ⟨next, hnext⟩ := WitnessB2.iterator_adapters_satisfiable A B F call
  exact ⟨fun it f => ok ⟨it, f⟩, next, fun _ _ => ⟨_, rfl, rfl, rfl⟩, hnext⟩

end Keystore2Verify.WitnessRecon
namespace Keystore2Verify.WitnessB8
open Aeneas Aeneas.Std Result keystore2 Keystore2Verify.Externals Keystore2Verify.ExternalsMore

/-!
# Models for the assumptions of the remaining modules

Each statement exhibits functions, and where the type of the external function is opaque a carrier
type, that satisfy a group of assumptions together. Where an assumption is stated at an extracted
symbol, the statement is about the assumption it instantiates.
-/

/-- The assumption about `format_err` is stated on its returning path, so it holds for a formatter
that panics: the call on a value whose `Display` panics is in its domain. -/
theorem format_err_panics_satisfiable :
    ∃ (Err : Type) (root : Err → ErrRoot) (format_err : core.fmt.Arguments → Result Err),
      AnyhowFormatErrAssumption root format_err ∧ format_err () = fail .panic :=
  ⟨ErrRoot, id, fun _ => fail .panic, fun _ h => (fail_not_ok h).elim, rfl⟩

/-- `must_use` that returns its argument satisfies the three forms of the assumption about
`anyhow::__private::must_use`: the shared one, which the aliases in `Database`, `Operation`,
`DatabaseVersioning` and `MetricsStore` name, and the copies in `Database` and `Operation`. -/
theorem anyhow_must_use_satisfiable :
    (∃ mu, ExternalsMore.AnyhowMustUseAssumption mu) ∧ (∃ mu, Database.AnyhowMustUseAssumption mu) ∧
      (∃ mu, Operation.AnyhowMustUseAssumption mu) :=
  ⟨⟨ok, fun _ => rfl⟩, ⟨ok, fun _ => rfl⟩, ⟨ok, fun _ => rfl⟩⟩

/-- The two contracts of the helpers of `into_binder` and the assumption about
`Status::new_service_specific_error`, together, on one error type, `anyhow::Error`, as
`into_binder` passes the same error to both helpers (error.rs:245-247): for every class `root` of
the errors and every observation `formats`, a serializer that returns the wire code of the class of
every error, a message helper that gives no message, and a status that is its code. The cause
chain of every error is walked, and the message helper returns for every error that `formats`
holds of. -/
theorem into_binder_assumptions_satisfiable (formats : anyhow.Error → Prop)
    (root : anyhow.Error → ErrRoot) (M : Type) :
    ∃ (walks : anyhow.Error → Prop) (ser : anyhow.Error → Result Std.I32)
      (cstr : anyhow.Error → Result (Option alloc.ffi.c_str.CString)) (S : Type)
      (code : S → Std.I32) (new : Std.I32 → Option M → Result S),
      Error.AnyhowErrorToSerializedErrorAssumption walks root ser ∧ (∀ e, walks e) ∧
      Error.AnyhowErrorToCstringAssumption formats cstr ∧
      StatusServiceSpecificAssumption code new :=
  ⟨fun _ => True, fun e => ok (Error.wireCode (root e)), fun _ => ok none, Std.I32, id,
    fun c _ => ok c, fun _ _ => rfl, fun _ => trivial, fun _ _ _ _ _ _ => ⟨none, rfl⟩,
    fun c _ => ⟨c, rfl, rfl⟩⟩

/-- The shapes of the assumptions about `Duration::from_secs`, `Duration::checked_mul` and
`Duration * u32`, together with the shape of `Database.DurationCheckedSubAssumption` (written
out, since that one is stated at the opaque type `Duration`), on durations that are numbers of
nanoseconds. -/
theorem duration_assumptions_satisfiable :
    ∃ (Du : Type) (dnanos : Du → Nat) (from_secs : Std.U64 → Result Du)
      (checked_mul : Du → Std.U32 → Result (Option Du)) (mul : Du → Std.U32 → Result Du)
      (checked_sub : Du → Du → Result (Option Du)),
      DurationFromSecsAssumption dnanos from_secs ∧
      DurationCheckedMulAssumption dnanos checked_mul ∧ DurationMulU32Assumption dnanos mul ∧
      ∀ a b,
        (dnanos b ≤ dnanos a →
          ∃ d, checked_sub a b = ok (some d) ∧ dnanos d + dnanos b = dnanos a) ∧
        (dnanos a < dnanos b → checked_sub a b = ok none) := by
  refine ⟨Nat, id, fun s => ok (s.val * 1000000000),
    fun d m => if d * m.val ≤ durationNanosMax then ok (some (d * m.val)) else ok none,
    fun d m => if d * m.val ≤ durationNanosMax then ok (d * m.val) else fail .panic,
    fun a b => if b ≤ a then ok (some (a - b)) else ok none, fun s => ⟨_, rfl, rfl⟩, ?_, ?_, ?_⟩
  · intro d m
    refine ⟨fun h => ⟨_, by simp only [id] at *; simp [h], rfl⟩, fun h => ?_⟩
    simp only [id] at *
    simp [show ¬ (d * m.val ≤ durationNanosMax) by omega]
  · intro d m
    refine ⟨fun h => ⟨_, by simp only [id] at *; simp [h], rfl⟩, fun h => ?_⟩
    simp only [id] at *
    simp [show ¬ (d * m.val ≤ durationNanosMax) by omega]
  · intro a b
    refine ⟨fun h => ⟨a - b, by simp only [id] at *; simp [h], by simp only [id] at *; omega⟩,
      fun h => ?_⟩
    simp only [id] at *
    simp [show ¬ (b ≤ a) by omega]

/-- `u32::try_from(u128)` as the Aeneas library defines the checked conversions satisfies the
assumption about it. -/
theorem u32_try_from_u128_satisfiable :
    ∃ try_from, IdRotation.U32TryFromU128Assumption try_from := by
  refine ⟨core.num.tryFromUScalar .U32, fun m => ⟨fun h => ?_, fun h => ?_⟩⟩
  · unfold core.num.tryFromUScalar
    simp only [show m.val ≤ UScalar.max .U32 by scalar_tac, ↓reduceIte]
    refine ⟨_, rfl, ?_⟩
    have hcast := UScalar.cast_inBounds_spec (src_ty := .U128) (tgt_ty := .U32) m (by scalar_tac)
    simp only [lift, WP.spec_ok] at hcast
    exact hcast
  · unfold core.num.tryFromUScalar
    simp only [show ¬ (m.val ≤ UScalar.max .U32) by scalar_tac, ↓reduceIte]
    refine ⟨(), ?_⟩
    simp

/-- The assumptions that `had_factory_reset_ok` takes about times, together, on times that are
numbers of nanoseconds since the epoch and durations that are numbers of nanoseconds: the order of
times, `checked_add` on the Unix range, `from_secs`, `Duration * u32` and `u32::try_from`. -/
theorem id_rotation_time_assumptions_satisfiable :
    ∃ (Tm Du : Type) (nanos : Tm → Int) (dnanos : Du → Nat)
      (partial_cmp : Tm → Tm → Result (Option Ordering)) (add : Tm → Du → Result (Option Tm))
      (from_secs : Std.U64 → Result Du) (mul : Du → Std.U32 → Result Du)
      (try_from : Std.U128 → Result (core.result.Result Std.U32 core.num.error.TryFromIntError)),
      IdRotation.SystemTimePartialCmpAssumption nanos partial_cmp ∧
      Database.SystemTimeCheckedAddAssumption nanos dnanos Database.unixNanosMin
        Database.unixNanosMax add ∧
      DurationFromSecsAssumption dnanos from_secs ∧ DurationMulU32Assumption dnanos mul ∧
      IdRotation.U32TryFromU128Assumption try_from := by
  obtain ⟨try_from, htf⟩ := u32_try_from_u128_satisfiable
  refine ⟨Int, Nat, id, id, fun a b => ok (some (compare a b)),
    fun t d => if Database.unixNanosMin ≤ t + d ∧ t + d ≤ Database.unixNanosMax then
      ok (some (t + d)) else ok none,
    fun s => ok (s.val * 1000000000),
    fun d m => if d * m.val ≤ durationNanosMax then ok (d * m.val) else fail .panic, try_from,
    fun _ _ => rfl, ?_, fun s => ⟨_, rfl, rfl⟩, ?_, htf⟩
  · intro t d
    refine ⟨fun h => ⟨_, by simp only [id] at *; simp [h], rfl⟩, fun h => ?_⟩
    simp only [id] at *
    have : ¬ (Database.unixNanosMin ≤ t + d ∧ t + d ≤ Database.unixNanosMax) := by omega
    simp [this]
  · intro d m
    refine ⟨fun h => ⟨_, by simp only [id] at *; simp [h], rfl⟩, fun h => ?_⟩
    simp only [id] at *
    simp [show ¬ (d * m.val ≤ durationNanosMax) by omega]

/-- An identity parser satisfies the assumption about `parse_subject_from_certificate`, for the
observation that gives every byte slice as its own subject: a live model in which every input is
accepted. A parser that rejects every input satisfies it for the observation `none`. -/
theorem parse_subject_satisfiable :
    (∃ (subject : List Std.U8 → Option (List Std.U8))
      (parse : Slice Std.U8 →
        Result (core.result.Result (alloc.vec.Vec Std.U8) keystore2_crypto.error.Error)),
      AttestationKeyUtils.ParseSubjectAssumption subject parse ∧
        ∀ cert : Slice Std.U8, subject cert.val = some cert.val) ∧
    ∃ (parse : Slice Std.U8 →
        Result (core.result.Result (alloc.vec.Vec Std.U8) keystore2_crypto.error.Error)),
      AttestationKeyUtils.ParseSubjectAssumption (fun _ => none) parse := by
  classical
  refine ⟨⟨fun bs => if bs.length ≤ Std.Usize.max then some bs else none,
    fun cert => ok (.Ok (alloc.vec.Vec.from cert.val cert.property)), fun cert => ⟨?_, ?_⟩,
    fun cert => by simp [cert.property]⟩,
    ⟨fun _ => ok (.Err keystore2_crypto.error.Error.ExtractSubjectFailed),
      fun _ => ⟨fun _ h => by simp at h, fun _ => rfl⟩⟩⟩
  · intro s hs
    simp only [cert.property, ↓reduceIte, Option.some.injEq] at hs
    exact ⟨_, rfl, by rw [alloc.vec.Vec.from_val, hs]⟩
  · intro hs
    simp [cert.property] at hs

/-- The arguments of one call of `log_key_event`: the tag, the key descriptor, the calling uid and
the success flag. -/
private abbrev AuditCallArgs :=
  Std.U32 × android_system_keystore2.aidl.android.system.keystore2.KeyDescriptor.KeyDescriptor ×
    Std.U32 × Bool

open Classical in
/-- The job that the model pushes for the call `n` with the arguments `a`: the identifier `n`, and
the owner that `key_owner` gives for the calling uid read as an `i32` (0 when it fails). -/
private noncomputable def auditModelJob (n : Nat) (a : AuditCallArgs) : AuditLog.AuditJob :=
  let c : Std.I32 := { bv := a.2.2.1.bv }
  let o : Std.I32 :=
    if h : ∃ v, audit_log.key_owner a.2.1.domain a.2.1.nspace c = ok v then Classical.choose h
    else 0#i32
  { id := n, target := .security, event := AuditLog.keyEvent a.1 a.2.1 a.2.2.2 o,
    structuredLogCalls := 1, discardsMacroResult := true }

/-- The call `n` of the model with the arguments `a`: when `panics` is true it panics and pushes
nothing, otherwise it returns and pushes the job `n`. -/
private noncomputable def auditModelInvocation (n : Nat) (panics : Bool) (a : AuditCallArgs) :
    AuditLog.AuditInvocation :=
  if panics then ⟨a.1, a.2.1, a.2.2.1, a.2.2.2, fail .panic, []⟩
  else ⟨a.1, a.2.1, a.2.2.1, a.2.2.2, ok (), [auditModelJob n a]⟩

/-- The model observation of a trace: `calls n` gives the arguments of the call `n` (or `none`),
`panics n` says whether the call `n` panics, and the jobs created before the call `n` are those with
an identifier below `n`. -/
private noncomputable def auditModelObs (calls : Nat → Option AuditCallArgs)
    (panics : Nat → Bool) : AuditLog.AuditEnqueueObs where
  invocation n := (calls n).map (auditModelInvocation n (panics n))
  seenBefore n id := id < n

/-- Every call of a model trace obeys the enqueue rule of the contract: a returning call pushes one
fresh job of its own arguments, whose identifier is the index of the call, and a failing call
panics. So the contract holds at the call `occ` for every `log_key_event` that has the outcome of
that call at its arguments and fails only with a panic. -/
private theorem auditModelObs_assumption (calls : Nat → Option AuditCallArgs) (panics : Nat → Bool)
    (occ : Nat)
    (f : Std.U32 →
      android_system_keystore2.aidl.android.system.keystore2.KeyDescriptor.KeyDescriptor →
      Std.U32 → Bool → Result Unit)
    (hocc : ∃ inv, (auditModelObs calls panics).invocation occ = some inv ∧
      inv.outcome = f inv.tag inv.key inv.calling_app inv.success)
    (hpanic : ∀ tag key calling_app success e,
      f tag key calling_app success = fail e → e = Error.panic) :
    AuditLog.LogKeyEventAssumption (auditModelObs calls panics) occ f := by
  classical
  refine ⟨fun i inv hi => ?_, hocc, hpanic⟩
  simp only [auditModelObs, Option.map_eq_some_iff] at hi
  obtain ⟨a, hcall, rfl⟩ := hi
  cases hp : panics i
  · refine ⟨fun c o hcast ho _ => ?_, fun _ h => ?_⟩
    · have hc : (⟨a.2.2.1.bv⟩ : Std.I32) = c := by
        cases c
        exact congrArg Std.IScalar.mk hcast.symm
      have ho0 : audit_log.key_owner a.2.1.domain a.2.1.nspace ⟨a.2.2.1.bv⟩ = ok o := by
        rw [hc]
        simpa [auditModelInvocation, hp] using ho
      have hex : ∃ v, audit_log.key_owner a.2.1.domain a.2.1.nspace ⟨a.2.2.1.bv⟩ = ok v :=
        ⟨o, ho0⟩
      have hch : Classical.choose hex = o := by
        have h := (Classical.choose_spec hex).symm.trans ho0
        simpa [Result.ok.injEq] using h
      refine ⟨auditModelInvocation i false a, auditModelJob i a, ?_, rfl, rfl, rfl, rfl, rfl, rfl,
        Nat.lt_irrefl i, ?_, rfl, ?_, rfl, rfl⟩
      · simp [auditModelObs, hcall, hp]
      · intro occ' inv' job' hne hinv' hmem
        simp only [auditModelObs, Option.map_eq_some_iff] at hinv'
        obtain ⟨a', _, rfl⟩ := hinv'
        unfold auditModelInvocation at hmem
        split at hmem
        · simp at hmem
        · simp only [List.mem_singleton] at hmem
          subst hmem
          exact hne
      · simp [auditModelJob, auditModelInvocation, hex, hch]
    · simp only [auditModelInvocation, Bool.false_eq_true, ↓reduceIte] at h
      exact (ok_not_fail h).elim
  · refine ⟨fun _ _ _ _ h => ?_, fun _ h => ?_⟩
    · simp only [auditModelInvocation, ↓reduceIte] at h
      exact (fail_not_ok h).elim
    · simp only [auditModelInvocation, ↓reduceIte, Result.fail.injEq] at h
      exact h.symm

/-- The contract of `log_key_event` holds at every call `occ` of every model trace. The calls
`calls` may mix tags and keys of the domains `APP` and `SELINUX` (and of other domains), and may
repeat the same arguments; `panics` says which calls panic. When no call panics, every call returns
and pushes one fresh `LOG_ID_SECURITY` job whose identifier is the index of the call, so repeated
identical calls push distinct identifiers. When every call panics, no call pushes a job. Otherwise
the trace mixes returning and panicking calls, also with identical arguments. The model
`log_key_event` has the outcome of the call `occ`. -/
theorem log_key_event_satisfiable (calls : Nat → Option AuditCallArgs) (panics : Nat → Bool)
    (occ : Nat) (hocc : (calls occ).isSome) :
    ∃ f, AuditLog.LogKeyEventAssumption (auditModelObs calls panics) occ f := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hocc
  refine ⟨fun _ _ _ _ => if panics occ then fail .panic else ok (),
    auditModelObs_assumption calls panics occ _
      ⟨auditModelInvocation occ (panics occ) a, by simp [auditModelObs, ha], ?_⟩ ?_⟩
  · unfold auditModelInvocation
    cases panics occ <;> rfl
  · intro _ _ _ _ e h
    cases hp : panics occ
    · simp only [hp, Bool.false_eq_true, ↓reduceIte] at h
      exact (ok_not_fail h).elim
    · simp only [hp, ↓reduceIte, Result.fail.injEq] at h
      exact h.symm

/-- `String::is_empty` as the test for the empty string satisfies the assumption about it. -/
theorem string_is_empty_satisfiable :
    ∃ is_empty, RemoteProvisioning.StringIsEmptyAssumption is_empty :=
  ⟨fun s => ok (decide (s = "")), fun _ => rfl⟩

/-- A clone that returns its argument satisfies the assumption about `PathBuf::clone`, for every
observation of paths. -/
theorem path_buf_clone_satisfiable {β : Type} (view : std.path.PathBuf → β) :
    ∃ clone, IdRotation.PathBufCloneAssumption view clone :=
  ⟨ok, fun p => ⟨p, rfl, rfl⟩⟩

end Keystore2Verify.WitnessB8

namespace Keystore2Verify.WitnessReconS
open Aeneas Aeneas.Std Result keystore2 Keystore2Verify.Externals Keystore2Verify.ExternalsMore

/-!
# Models for the assumptions about equality, order, prefixes, clones and error conversions

Each statement exhibits functions, and where an error type is a parameter of the shape that type,
that satisfy one assumption or a group that the statements take together. Where an assumption is
stated at an extracted symbol, the statement is about the shape it instantiates.
-/

/-- An `eq` that decides the equality of its two arguments satisfies the shape of the assumptions
about the equality of the four codes that `keystore2::error::Error` wraps, at every type. -/
theorem eq_satisfiable (A : Type) : ∃ eq : A → A → Result Bool, Error.EqAssumption eq := by
  classical
  exact ⟨fun a b => ok (decide (a = b)), fun a b => ⟨_, rfl, by simp⟩⟩

/-- A clone that returns its argument satisfies the assumption about the clone of a
`HardwareAuthToken`. -/
theorem hardware_auth_token_clone_satisfiable :
    ∃ clone, HardwareAuthTokenCloneAssumption clone :=
  ⟨ok, fun _ => rfl⟩

/-- The three `context` assumptions of the statements about `had_factory_reset_since_id_rotation`
hold together, with one class `root` of the new errors and every classifier `rootIo` of an
`io::Error`: `Option::context`, which gives the class `other` for `None`, `context` on an
`io::Error`, which gives the class of its root cause, and `context` on a `SystemTimeError`, which
gives `other`. In the model an error is its class. -/
theorem id_rotation_context_assumptions_satisfiable (T₁ T₂ T₃ C : Type)
    (rootIo : core.io.error.Error → ErrRoot) (drops : C → Prop) :
    ∃ (Err : Type) (root : Err → ErrRoot)
      (optCtx : Option T₁ → C → Result (core.result.Result T₁ Err))
      (ioCtx : core.result.Result T₂ core.io.error.Error → C →
        Result (core.result.Result T₂ Err))
      (timeCtx : core.result.Result T₃ std.time.SystemTimeError → C →
        Result (core.result.Result T₃ Err)),
      IdRotation.OptionContextAssumption root drops optCtx ∧ IoContextAssumption rootIo root ioCtx ∧
        ResultContextAssumption (fun _ => ErrRoot.other) root timeCtx :=
  ⟨ErrRoot, id,
    fun o _ => match o with
      | some v => ok (.Ok v)
      | none => ok (.Err ErrRoot.other),
    fun r _ => match r with
      | .Ok v => ok (.Ok v)
      | .Err x => ok (.Err (rootIo x)),
    fun r _ => match r with
      | .Ok v => ok (.Ok v)
      | .Err _ => ok (.Err ErrRoot.other),
    ⟨fun _ _ _ => rfl, fun _ => ⟨_, rfl, rfl⟩⟩, ⟨fun _ _ _ => rfl, fun _ _ _ => ⟨_, rfl, rfl⟩⟩,
    ⟨fun _ _ => rfl, fun _ _ => ⟨_, rfl, rfl⟩⟩⟩

/-- The prefix test and the comparison of a slice with a vector that `unwrap_keyblob` calls: a
`starts_with` that decides the prefix relation and an `eq` that decides the equality of the bytes
satisfy the two assumptions. -/
theorem km_compat_byte_assumptions_satisfiable :
    (∃ f, KmCompat.CoreSliceStartsWithAssumption f) ∧ ∃ f, KmCompat.Shared0SliceEqAssumption f := by
  classical
  exact ⟨⟨fun s p => ok (decide (p.val <+: s.val)), fun s p => ⟨_, rfl, by simp⟩⟩,
    ⟨fun s v => ok (decide (s.val = v.val)), fun s v => ⟨_, rfl, by simp⟩⟩⟩

/-- The conversion of a keystore2 error by `anyhow!`: a `new` that returns an error of the class of
the keystore2 error satisfies the shape of the assumption, with the error type chosen as the
classes. -/
theorem anyhow_kind_trait_new_satisfiable :
    ∃ (Err : Type) (root : Err → ErrRoot) (new : anyhow.kind.Trait → error.Error → Result Err),
      Operation.AnyhowKindTraitNewAssumption root new :=
  ⟨ErrRoot, id, fun _ x => ok (ErrRoot.ks x), fun _ _ => ⟨_, rfl, rfl⟩⟩

/-- The two orders that the derived `Ord` of `SharedSecretParticipant` calls: the order of booleans
and the lexicographic order of pairs of `usize`. -/
theorem participant_order_assumptions_satisfiable :
    (∃ cmp, SharedSecretNegotiation.BoolCmpAssumption cmp) ∧
      ∃ cmp, SharedSecretNegotiation.PairCmpAssumption cmp :=
  ⟨⟨fun a b => ok (compare a b), fun _ _ => rfl⟩,
    ⟨fun p q => ok (SharedSecretNegotiation.pairOrd p q), fun _ _ => rfl⟩⟩

/-- An `eq` that decides the equality of two KeyMint parameters satisfies the assumption about
their equality. -/
theorem key_parameter_eq_satisfiable : ∃ eq, SwKeyblob.KeyParameterEqAssumption eq := by
  classical
  exact ⟨fun x y => ok (decide (x = y)), fun x y => ⟨_, rfl, by simp⟩⟩

end Keystore2Verify.WitnessReconS

namespace Keystore2Verify.WitnessB8fix
open Aeneas Aeneas.Std Result keystore2 Keystore2Verify.Externals Keystore2Verify.ExternalsMore

/-!
# Models for the updated Binder status and audit-log assumptions

Each statement exhibits a model satisfying the strengthened assumption on inputs that the
previous version left unrestricted.
-/

/-- A status constructor that keeps every code, including `0`, satisfies the strengthened
assumption about `Status::new_service_specific_error`. -/
theorem status_service_specific_zero_satisfiable (M : Type) :
    ∃ new : Std.I32 → Option M → Result Std.I32,
      StatusServiceSpecificAssumption id new ∧ new 0#i32 none = ok 0#i32 :=
  ⟨fun c _ => ok c, fun c _ => ⟨c, rfl, rfl⟩, rfl⟩

/-- `LogKeyEventAssumption` holds at call `occ` in a returning model trace for a total
`log_key_event` model over all key domains. -/
theorem log_key_event_other_domain_satisfiable (calls : Nat → Option WitnessB8.AuditCallArgs)
    (occ : Nat) (a : WitnessB8.AuditCallArgs) (hocc : calls occ = some a)
    (h0 : a.2.1.domain ≠ 0#i32) (h2 : a.2.1.domain ≠ 2#i32) :
    ∃ f, AuditLog.LogKeyEventAssumption (WitnessB8.auditModelObs calls fun _ => false) occ f ∧
      a.2.1.domain ≠ 0#i32 ∧ a.2.1.domain ≠ 2#i32 ∧
      ∀ tag
        (key : android_system_keystore2.aidl.android.system.keystore2.KeyDescriptor.KeyDescriptor)
        calling_app success, f tag key calling_app success = ok () := by
  refine ⟨fun _ _ _ _ => ok (),
    WitnessB8.auditModelObs_assumption calls _ occ _
      ⟨WitnessB8.auditModelInvocation occ false a, by simp [WitnessB8.auditModelObs, hocc], rfl⟩
      (fun _ _ _ _ _ h => (ok_not_fail h).elim),
    h0, h2, fun _ _ _ _ => rfl⟩

end Keystore2Verify.WitnessB8fix

namespace Keystore2Verify.WitnessC2
open Aeneas Aeneas.Std Result keystore2 Keystore2Verify.Externals Keystore2Verify.ExternalsMore
open Keystore2Verify.DatabaseKeystoreDb

/-!
# Models for the KeystoreDB assumptions of package C

Each statement exhibits functions that satisfy a group of assumptions together: the assumptions
about paths, with the lossy UTF-8 decoding of `to_string_lossy`; `is_locked_error` and
`with_transaction` over the same observations of the database; the contracts for
`load_key_entry_internal`, `do_table_size_query` and `load_blob_components` (the last one with the
row helpers of `WitnessB4`); `query_row`, `optional` and `Row::get` with one error type, its root
cause, and the error `QueryReturnedNoRows`, which no `Row::get` returns; and the `column_result` of
`String` over the column values of the database core. Where an assumption is stated at an
extracted symbol, the statement is about the assumption it instantiates.
-/

universe u

theorem descriptor_row_assumptions_satisfiable :
    ∃ (Er : Type) (noRows : Er) (walksSql : Er → Prop) (rootSql : Er → ErrRoot),
      rootSql noRows = ErrRoot.other ∧
      (∀ (Rw T V FE : Type) (cell : Rw → Std.Usize → Option V)
        (colName : Rw → Std.Usize → List Std.U8) (fsk : FE → FromSqlErrorKind)
        (cr : V → Result (core.result.Result T FE)),
        ∃ get, RowGetAssumption cell colName fsk walksSql rootSql cr get ∧
          RowGetNotNoRowsAssumption noRows get) ∧
      (∀ (C F Rw T : Type) (P : Type u)
        (inst : core.ops.function.FnOnce F Rw (core.result.Result T Er))
        (dom : C → Str → P → Prop) (found : C → Str → P → Option (QueryRowOutcome Rw Er)),
        ∃ query_row, QueryRowAssumption inst dom found noRows query_row) ∧
      (∀ T : Type, ∃ optional, OptionalAssumption (T := T) noRows optional) := by
  classical
  refine ⟨Bool, true, fun _ => True, fun _ => .other, rfl, ?_, ?_, ?_⟩
  · intro Rw T V FE cell colName fsk cr
    refine ⟨fun row i => match cell row i with
      | none => ok (.Err false)
      | some v => do
        let r ← cr v
        match r with
        | .Ok x => ok (.Ok x)
        | .Err fe => (if fsk fe = .invalidType ∧ ¬ Utf8Ok (colName row i) then fail .panic
            else ok (.Err false)), ?_, ?_⟩
    · intro row i
      refine ⟨fun h => ⟨false, by simp [h], trivial, rfl⟩,
        fun v hv => ⟨fun x hx => by simp [hv, hx],
        fun fe hfe _ hu => ⟨false, by simp [hv, hfe, hu], trivial, rfl⟩,
        fun fe hfe hk hu => by simp [hv, hfe, hk, hu],
        fun fe n hfe hk => ⟨false, by simp [hv, hfe, hk], trivial, rfl⟩,
        fun fe hfe hk => ⟨false, by simp [hv, hfe, hk]⟩, fun f hf => by simp [hv, hf],
        fun hdiv => by simp [hv, hdiv]⟩⟩
    · intro row i x
      cases hc : cell row i with
      | none => simp [hc]
      | some v =>
        cases hr : cr v with
        | ret c =>
          rcases c with y | fe
          · simp [hc, hr]
          · by_cases hk : fsk fe = .invalidType ∧ ¬ Utf8Ok (colName row i) <;> simp [hc, hr, hk]
        | vis i k => simp [hc, hr]
        | div => simp [hc, hr]
  · intro C F Rw T P inst dom found
    refine ⟨fun c sql p f => match found c sql p with
      | some (.row r) => inst.call_once f r
      | some (.failed x) => ok (.Err x)
      | some .noRow => ok (.Err true)
      | none => fail .panic, fun c sql p f _ =>
        ⟨fun r h => by simp [h], fun _ x h => by simp [h], fun _ h => by simp [h],
          fun h _ hy => by simp [h] at hy⟩⟩
  · intro T
    refine ⟨fun r => match r with
      | .Ok v => ok (.Ok (some v))
      | .Err e => if e = true then ok (.Ok none) else ok (.Err e),
      fun v => rfl, by simp, fun e he => by simp [he]⟩

theorem string_from_sql_satisfiable :
    ∃ cr, StringFromSqlAssumption (Subtype.val : WitnessB3.SqlCol → SqlValue)
      (id : FromSqlErrorKind → FromSqlErrorKind) cr := by
  classical
  refine ⟨fun v => match v with
      | ⟨.text bs, _⟩ =>
        if h : Utf8Ok bs then ok (.Ok (Classical.choose h)) else ok (.Err .other)
      | _ => ok (.Err .invalidType), ?_⟩
  rintro ⟨_ | i | _ | t | bs, hv⟩
  case text =>
    refine ⟨fun s hs => ?_, fun bs hb hn => ?_, fun h => absurd ⟨t, rfl⟩ h⟩
    · simp only [SqlValue.text.injEq] at hs; subst hs
      have h : Utf8Ok (utf8Bytes s) := ⟨s, rfl⟩
      simp only [h, _root_.dite_true]
      exact congrArg (fun x => ok (core.result.Result.Ok x))
        (WitnessB2.utf8Bytes_inj (Classical.choose_spec h))
    · simp only [SqlValue.text.injEq] at hb; subst hb
      simp only [hn, _root_.dite_false]
      exact ⟨_, rfl, rfl⟩
  all_goals exact ⟨fun s hs => by simp at hs, fun bs hb => by simp at hb, fun _ => ⟨_, rfl, rfl⟩⟩

/-- A path whose bytes are valid UTF-8 or whose lossy decoding is: every byte string, as Rust's
`from_utf8_lossy` always gives a `String`; the byte `FF` alone is one (its decoding is U+FFFD). -/
private abbrev LossyPath : Type :=
  {p : List Std.U8 // LegacyBlob.ValidUtf8 p ∨ LegacyBlob.ValidUtf8 (LegacyBlob.utf8LossyBytes p)}

theorem path_assumptions_satisfiable :
    ∃ (P B : Type) (pview : P → List Std.U8) (view : B → List Std.U8) (own : P → Result B)
      (deref : B → Result P) (lossy : P → Result (alloc.borrow.Cow Str String))
      (cowDeref : alloc.borrow.Cow Str String → Result Str),
      LegacyBlob.PathToPathBufAssumption pview view own ∧
      LegacyBlob.PathBufDerefAssumption pview view deref ∧
      LegacyBlob.PathToStringLossyAssumption pview lossy ∧
      LegacyBlob.CowStrDerefAssumption cowDeref := by
  classical
  refine ⟨LossyPath, LossyPath, Subtype.val, Subtype.val, fun p => ok p, fun b => ok b,
    fun p => if h : LegacyBlob.ValidUtf8 p.val ∧ p.val.length ≤ Std.Usize.max
      then ok (.Borrowed (Slice.from p.val h.2))
      else if h' : LegacyBlob.ValidUtf8 (LegacyBlob.utf8LossyBytes p.val)
      then ok (.Owned (Classical.choose h')) else fail .panic,
    fun c => match c with
      | .Borrowed t => ok t
      | .Owned s => if h : (utf8Bytes s).length ≤ Std.Usize.max
          then ok (Slice.from (utf8Bytes s) h) else fail .panic,
    fun p => ⟨p, rfl, rfl⟩, fun b => ⟨b, rfl, rfl⟩, fun p => ⟨?_, ?_⟩, fun _ => rfl, ?_⟩
  · intro hv hl
    exact ⟨Slice.from p.val hl, by simp [hv, hl], Slice.from_val _ _⟩
  · intro hv _
    have h' := p.property.resolve_left hv
    exact ⟨Classical.choose h', by simp [hv, h'], Classical.choose_spec h'⟩
  · intro s h
    exact ⟨Slice.from (utf8Bytes s) h, by simp [h], Slice.from_val _ _⟩

open Classical in
theorem transaction_assumptions_satisfiable (T F : Type)
    (inst : core.ops.function.Fn F rusqlite.transaction.Transaction
      (core.result.Result (Bool × T) anyhow.Error))
    (walks : anyhow.Error → Prop) (code : anyhow.Error → SqliteRootCode)
    (begin : database.KeystoreDB → database.TransactionBehavior →
      core.result.Result rusqlite.transaction.Transaction anyhow.Error)
    (commit : TxCommit) (drops : watchdog_rs.WatchPoint → Prop)
    (dropsTx : rusqlite.transaction.Transaction → Prop)
    (stock : rusqlite.Connection → Prop) (root : anyhow.Error → ErrRoot)
    (hbegin : ∀ self b tx, KeystoreConn stock self.conn → begin self b = .Ok tx →
      rusqlite.transaction.Transaction.Insts.CoreOpsDerefDerefConnection.deref tx =
        ok self.conn) :
    (∃ isLocked, IsLockedErrorAssumption walks code isLocked) ∧
    ∃ wt, WithTransactionAssumption inst walks code begin commit drops dropsTx stock root wt ∧
      ∀ self b f, ((∃ e, begin self b = .Err e) ∨
        (∃ tx r', begin self b = .Ok tx ∧
          rusqlite.transaction.Transaction.Insts.CoreOpsDerefDerefConnection.deref tx =
            ok self.conn ∧
          inst.call f tx = ok r')) →
        ∃ r self1, wt self b f = ok (r, self1) := by
  refine ⟨⟨fun e => ok (code e).isBusyOrLocked, fun _ _ => rfl⟩, ?_⟩
  refine ⟨fun self b f => match begin self b with
    | .Err e => ok (.Err e, self)
    | .Ok tx => if rusqlite.transaction.Transaction.Insts.CoreOpsDerefDerefConnection.deref tx =
        ok self.conn then do
        let r ← inst.call f tx
        match r with
        | .Err e => ok (.Err e, self)
        | .Ok (_, v) => match commit inst f tx with
          | .Err e => ok (.Err e, self)
          | .Ok () => ok (.Ok v, self)
      else fail .panic, ?_, ?_⟩
  · intro self b f hconn
    have hco : ∀ r : core.result.Result T anyhow.Error, ContextOutcome root r r :=
      fun r => ⟨fun x h => h, fun e h => ⟨e, h, rfl⟩⟩
    refine ⟨fun tx hb => hbegin self b tx hconn hb, fun r0 h r self1 hwt => ?_,
      fun r self1 hwt => ?_,
      fun tx err hb _ _ hc => by simp [hb, hbegin self b tx hconn hb, hc]⟩
    · rcases h with ⟨e, hb, _, rfl⟩ |
        ⟨tx, hb, hd, _,
          ⟨e, hc, _, rfl⟩ | ⟨g, v, hc, ⟨e, hcm, _, rfl⟩ | ⟨hcm, _, rfl⟩⟩⟩
      · simp only [hb, Result.ok.injEq, Prod.mk.injEq] at hwt
        obtain ⟨rfl, -⟩ := hwt
        exact hco _
      · simp only [hb, hd, ↓reduceIte, hc, bind_ok, Result.ok.injEq, Prod.mk.injEq] at hwt
        obtain ⟨rfl, -⟩ := hwt
        exact hco _
      · simp only [hb, hd, ↓reduceIte, hc, hcm, bind_ok, Result.ok.injEq, Prod.mk.injEq] at hwt
        obtain ⟨rfl, -⟩ := hwt
        exact hco _
      · simp only [hb, hd, ↓reduceIte, hc, hcm, bind_ok, Result.ok.injEq, Prod.mk.injEq] at hwt
        obtain ⟨rfl, -⟩ := hwt
        exact hco _
    · suffices hs : self1 = self by subst hs; exact ⟨rfl, rfl⟩
      dsimp only at hwt
      revert hwt
      cases hb : begin self b with
      | Err e =>
        simp only [Result.ok.injEq, Prod.mk.injEq]
        rintro ⟨-, rfl⟩; rfl
      | Ok tx =>
        simp only
        by_cases hd :
          rusqlite.transaction.Transaction.Insts.CoreOpsDerefDerefConnection.deref tx = ok self.conn
        · rw [ite_eq_left hd]
          cases hc : inst.call f tx with
          | ret r' =>
            rcases r' with ⟨g, v⟩ | e
            · cases hcm : commit inst f tx with
              | Err e =>
                simp only [bind_ok, Result.ok.injEq, Prod.mk.injEq]
                rintro ⟨-, rfl⟩; rfl
              | Ok u =>
                simp only [bind_ok, Result.ok.injEq, Prod.mk.injEq]
                rintro ⟨-, rfl⟩; rfl
            · simp only [bind_ok, Result.ok.injEq, Prod.mk.injEq]
              rintro ⟨-, rfl⟩; rfl
          | vis i k => simp
          | div => simp
        · rw [ite_eq_right hd]; simp
  · intro self b f h
    rcases h with ⟨e, hb⟩ | ⟨tx, r', hb, hd, hc⟩
    · exact ⟨.Err e, self, by simp [hb]⟩
    · rcases r' with ⟨_, v⟩ | e
      · cases hcm : commit inst f tx with
        | Err e => exact ⟨.Err e, self, by simp [hb, hd, hc, hcm]⟩
        | Ok u => exact ⟨.Ok v, self, by simp [hb, hd, hc, hcm]⟩
      · exact ⟨.Err e, self, by simp [hb, hd, hc]⟩

/-- A run of `bind x (fun r => ok (r, d))` that returns gives back `d`. -/
private theorem bind_pair_ok {α D : Type} {x : Result α} {d d1 : D} {r : α}
    (h : (do let v ← x; ok (v, d)) = ok (r, d1)) : x = ok r ∧ d1 = d := by
  revert h
  cases x with
  | ret v =>
    simp only [bind_ok, Result.ok.injEq, Prod.mk.injEq]; rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  | vis i k => simp
  | div => simp

private abbrev LRes : Type :=
  core.result.Result (database.KeyIdGuard × database.KeyEntry) anyhow.Error

private noncomputable abbrev txConn (tx : rusqlite.transaction.Transaction) :
    Result rusqlite.Connection :=
  rusqlite.transaction.Transaction.Insts.CoreOpsDerefDerefConnection.deref tx

open Classical in
/-- The model of reading the key components on `tx` and committing it. -/
private noncomputable def readCommit (commitTx : LoadEntryCommit) (self : database.KeystoreDB)
    (lb : database.KeyEntryLoadBits) (acc : database.KeyAccessInfo)
    (tx : rusqlite.transaction.Transaction) : Result LRes :=
  if txConn tx = ok self.conn then do
    let c ← database.KeystoreDB.load_key_components tx lb acc.key_id
    match c with
    | .Err e => ok (.Err e)
    | .Ok ent => match commitTx tx with
      | .Err e => ok (.Err e)
      | .Ok () => if ent.id = acc.key_id then ok (.Ok (acc.key_id, ent)) else fail .panic
  else fail .panic

private theorem readCommit_spec {commitTx : LoadEntryCommit} {self : database.KeystoreDB}
    {lb : database.KeyEntryLoadBits} {acc : database.KeyAccessInfo}
    {tx : rusqlite.transaction.Transaction} {r : LRes}
    (h : readCommit commitTx self lb acc tx = ok r) :
    txConn tx = ok self.conn ∧
    ((∃ e, database.KeystoreDB.load_key_components tx lb acc.key_id = ok (.Err e) ∧ r = .Err e) ∨
     (∃ ent, database.KeystoreDB.load_key_components tx lb acc.key_id = ok (.Ok ent) ∧
      ((∃ e, commitTx tx = .Err e ∧ r = .Err e) ∨
       (commitTx tx = .Ok () ∧ ent.id = acc.key_id ∧ r = .Ok (acc.key_id, ent))))) := by
  unfold readCommit at h
  by_cases hd : txConn tx = ok self.conn
  · rw [ite_eq_left hd] at h
    refine ⟨hd, ?_⟩
    revert h
    cases hc : database.KeystoreDB.load_key_components tx lb acc.key_id with
    | ret c =>
      rcases c with ent | e
      · cases hcm : commitTx tx with
        | Ok u =>
          by_cases hid : ent.id = acc.key_id
          · simp only [bind_ok, ite_eq_left hid, Result.ok.injEq]
            rintro rfl
            exact Or.inr ⟨ent, rfl, Or.inr ⟨by simp, hid, rfl⟩⟩
          · simp [hid]
        | Err e =>
          simp only [bind_ok, Result.ok.injEq]
          rintro rfl
          exact Or.inr ⟨ent, rfl, Or.inl ⟨e, by simp, rfl⟩⟩
      · simp only [bind_ok, Result.ok.injEq]
        rintro rfl
        exact Or.inl ⟨e, rfl, rfl⟩
    | vis i k => simp
    | div => simp
  · rw [ite_eq_right hd] at h
    simp at h

open Classical in
/-- The model of the steps after the permission callback accepted `acc`. -/
private noncomputable def afterCheck {access : LoadEntryAccess} (post : LoadEntryPost access)
    (commitTx : LoadEntryCommit) (self : database.KeystoreDB)
    (key : Keystore2Verify.Permission.KeyDesc)
    (kt : database.KeyType) (lb : database.KeyEntryLoadBits) (uid : utils.AppUid)
    (acc : database.KeyAccessInfo) : Result LRes :=
  match post self key kt uid with
  | .notReached => fail .panic
  | .restartFailed e => ok (.Err e)
  | .first tx => readCommit commitTx self lb acc tx
  | .restarted tx => do
    let a ← database.KeystoreDB.load_access_tuple tx (keyIdDescriptor acc.key_id) kt uid
    match a with
    | .Err e => if txConn tx = ok self.conn then ok (.Err e) else fail .panic
    | .Ok _ => readCommit commitTx self lb acc tx

private theorem afterCheck_spec {access : LoadEntryAccess} {post : LoadEntryPost access}
    {commitTx : LoadEntryCommit}
    {self : database.KeystoreDB} {key : Keystore2Verify.Permission.KeyDesc}
    {kt : database.KeyType} {lb : database.KeyEntryLoadBits} {uid : utils.AppUid}
    {acc : database.KeyAccessInfo} {r : LRes}
    (hacc : access self key kt uid = .Ok acc)
    (h : afterCheck post commitTx self key kt lb uid acc = ok r) :
    (∃ e, post self key kt uid = .restartFailed e ∧ r = .Err e) ∨
    (∃ tx e, post self key kt uid = .restarted tx ∧ txConn tx = ok self.conn ∧
      database.KeystoreDB.load_access_tuple tx (keyIdDescriptor acc.key_id) kt uid =
        ok (.Err e) ∧ r = .Err e) ∨
    (∃ tx, LoadEntryReadTx post self key kt uid acc tx ∧
      readCommit commitTx self lb acc tx = ok r) := by
  unfold afterCheck at h
  revert h
  cases hp : post self key kt uid with
  | notReached => simp
  | restartFailed e =>
    simp only [Result.ok.injEq]
    rintro rfl
    exact Or.inl ⟨e, rfl, rfl⟩
  | first tx =>
    intro h
    exact Or.inr (Or.inr ⟨tx, ⟨hacc, Or.inl hp⟩, h⟩)
  | restarted tx =>
    simp only
    cases ha : database.KeystoreDB.load_access_tuple tx (keyIdDescriptor acc.key_id) kt uid with
    | ret a =>
      rcases a with acc' | e
      · simp only [bind_ok]
        intro h
        exact Or.inr (Or.inr ⟨tx, ⟨hacc, Or.inr ⟨hp, acc', ha⟩⟩, h⟩)
      · by_cases hd : txConn tx = ok self.conn
        · simp only [bind_ok, ite_eq_left hd, Result.ok.injEq]
          rintro rfl
          exact Or.inr (Or.inl ⟨tx, e, rfl, hd, ha, rfl⟩)
        · simp [hd]
    | vis i k => simp
    | div => simp

private theorem readTx_unique {access : LoadEntryAccess} {post : LoadEntryPost access}
    {self : database.KeystoreDB}
    {key : Keystore2Verify.Permission.KeyDesc} {kt : database.KeyType} {uid : utils.AppUid}
    {acc : database.KeyAccessInfo} {tx tx' : rusqlite.transaction.Transaction}
    (h : LoadEntryReadTx post self key kt uid acc tx)
    (h' : LoadEntryReadTx post self key kt uid acc tx') : tx = tx' := by
  rcases h.2 with h | ⟨h, -⟩ <;> rcases h'.2 with h' | ⟨h', -⟩ <;> rw [h] at h' <;> cases h' <;> rfl

theorem load_key_entry_internal_satisfiable (T0 : Type)
    (inst : core.ops.function.Fn T0
      (Keystore2Verify.Permission.KeyDesc × Option permission.KeyPermSet)
      (core.result.Result Unit anyhow.Error))
    (access : LoadEntryAccess)
    (post : LoadEntryPost access) (commitTx : LoadEntryCommit)
    (root : anyhow.Error → ErrRoot) :
    ∃ internal, LoadKeyEntryInternalAssumption inst access post commitTx root internal ∧
      ∀ self key kt lb uid cp,
        ((∃ e, access self key kt uid = .Err e) ∨
         ∃ acc, access self key kt uid = .Ok acc ∧
          ((∃ e, inst.call cp (acc.descriptor, acc.vector) = ok (.Err e)) ∨
           (inst.call cp (acc.descriptor, acc.vector) = ok (.Ok ()) ∧
            ((∃ e, post self key kt uid = .restartFailed e) ∨
             (∃ tx e, post self key kt uid = .restarted tx ∧
                rusqlite.transaction.Transaction.Insts.CoreOpsDerefDerefConnection.deref tx =
                  ok self.conn ∧
                database.KeystoreDB.load_access_tuple tx (keyIdDescriptor acc.key_id) kt uid =
                  ok (.Err e)) ∨
             (∃ tx, LoadEntryReadTx post self key kt uid acc tx ∧
                rusqlite.transaction.Transaction.Insts.CoreOpsDerefDerefConnection.deref tx =
                  ok self.conn ∧
                ((∃ e, database.KeystoreDB.load_key_components tx lb acc.key_id = ok (.Err e)) ∨
                 (∃ ent, database.KeystoreDB.load_key_components tx lb acc.key_id = ok (.Ok ent) ∧
                  ((∃ e, commitTx tx = .Err e) ∨
                   (commitTx tx = .Ok () ∧ ent.id = acc.key_id))))))))) →
        ∃ r self1, internal self key kt lb uid cp = ok (r, self1) := by
  refine ⟨fun self key kt lb uid cp => do
    let r ← (match access self key kt uid with
      | core.result.Result.Err e => (ok (core.result.Result.Err e) : Result LRes)
      | core.result.Result.Ok acc => do
        let c ← inst.call cp (acc.descriptor, acc.vector)
        match c with
        | core.result.Result.Err e => ok (core.result.Result.Err e)
        | core.result.Result.Ok () => afterCheck post commitTx self key kt lb uid acc)
    ok (r, self), ?_, ?_⟩
  · intro self key kt lb uid cp r self1 h
    obtain ⟨h, hs⟩ := bind_pair_ok h
    refine ⟨⟨by rw [hs], by rw [hs]⟩, ?_⟩
    -- the run up to the callback
    have hX : (∃ e, access self key kt uid = .Err e ∧ r = .Err e) ∨
        (∃ acc, access self key kt uid = .Ok acc ∧
          ((∃ e, inst.call cp (acc.descriptor, acc.vector) = ok (.Err e) ∧ r = .Err e) ∨
           (inst.call cp (acc.descriptor, acc.vector) = ok (.Ok ()) ∧
            afterCheck post commitTx self key kt lb uid acc = ok r))) := by
      revert h
      cases ha : access self key kt uid with
      | Err e =>
        simp only [Result.ok.injEq]
        rintro rfl
        exact Or.inl ⟨e, rfl, rfl⟩
      | Ok acc =>
        simp only
        cases hc : inst.call cp (acc.descriptor, acc.vector) with
        | ret c =>
          rcases c with u | e
          · simp only [bind_ok]
            intro h
            exact Or.inr ⟨acc, rfl, Or.inr ⟨hc, h⟩⟩
          · simp only [bind_ok, Result.ok.injEq]
            rintro rfl
            exact Or.inr ⟨acc, rfl, Or.inl ⟨e, hc, rfl⟩⟩
        | vis i k => simp
        | div => simp
    refine ⟨fun x hx => ?_, fun e he => ?_, fun e he => ?_,
      fun acc ha => ⟨fun e he => ?_, fun hok => ?_⟩⟩
    · -- a success
      subst hx
      rcases hX with ⟨e, -, he⟩ | ⟨acc, ha, ⟨e, -, he⟩ | ⟨hc, haf⟩⟩
      · cases he
      · cases he
      rcases afterCheck_spec ha haf with ⟨e, -, he⟩ | ⟨tx, e, -, -, -, he⟩ | ⟨tx, hrt, hrc⟩
      · cases he
      · cases he
      obtain ⟨hd, ⟨e, -, he⟩ | ⟨ent, hcomp, ⟨e, -, he⟩ | ⟨hcm, hid, he⟩⟩⟩ := readCommit_spec hrc
      · cases he
      · cases he
      simp only [core.result.Result.Ok.injEq] at he
      subst he
      exact ⟨acc, ha, hc, rfl, hid, tx, hd, hrt, hcomp, hcm⟩
    · -- an error
      subst he
      rcases hX with ⟨e0, ha, he⟩ | ⟨acc, ha, ⟨e0, hc, he⟩ | ⟨hc, haf⟩⟩
      · simp only [core.result.Result.Err.injEq] at he; subst he
        exact Or.inl ⟨e, ha, rfl⟩
      · simp only [core.result.Result.Err.injEq] at he; subst he
        exact Or.inr ⟨acc, ha, Or.inl ⟨e, hc, rfl⟩⟩
      refine Or.inr ⟨acc, ha, Or.inr ⟨hc, ?_⟩⟩
      rcases afterCheck_spec ha haf with ⟨e0, hp, he⟩ | ⟨tx, e0, hp, hd, hl, he⟩ | ⟨tx, hrt, hrc⟩
      · simp only [core.result.Result.Err.injEq] at he; subst he
        exact Or.inl ⟨e, hp, rfl⟩
      · simp only [core.result.Result.Err.injEq] at he; subst he
        exact Or.inr (Or.inl ⟨tx, e, hp, hd, hl, rfl⟩)
      obtain ⟨hd, ⟨e0, hcomp, he⟩ | ⟨ent, hcomp, ⟨e0, hcm, he⟩ | ⟨-, -, he⟩⟩⟩ :=
        readCommit_spec hrc
      · simp only [core.result.Result.Err.injEq] at he; subst he
        exact Or.inr (Or.inr ⟨tx, hd, hrt, Or.inl ⟨e, hcomp, rfl⟩⟩)
      · simp only [core.result.Result.Err.injEq] at he; subst he
        exact Or.inr (Or.inr ⟨tx, hd, hrt, Or.inr ⟨ent, e, hcomp, hcm, rfl⟩⟩)
      · cases he
    · -- the access tuple fails
      rcases hX with ⟨e0, ha, hr⟩ | ⟨acc, ha', -⟩
      · rw [he] at ha
        simp only [core.result.Result.Err.injEq] at ha
        subst ha
        exact ⟨e, hr, rfl⟩
      · rw [he] at ha'
        cases ha'
    · -- the callback fails
      rcases hX with ⟨e0, ha', -⟩ | ⟨acc', ha', ⟨e0, hc, hr⟩ | ⟨hc, -⟩⟩
      · rw [ha] at ha'; cases ha'
      · rw [ha] at ha'
        simp only [core.result.Result.Ok.injEq] at ha'
        subst ha'
        rw [he] at hc
        simp only [Result.ok.injEq, core.result.Result.Err.injEq] at hc
        subst hc
        exact ⟨e, hr, rfl⟩
      · rw [ha] at ha'
        simp only [core.result.Result.Ok.injEq] at ha'
        subst ha'
        rw [he] at hc
        simp at hc
    · -- after the callback accepted the tuple
      have haf : afterCheck post commitTx self key kt lb uid acc = ok r := by
        rcases hX with ⟨e0, ha', -⟩ | ⟨acc', ha', ⟨e0, hc, -⟩ | ⟨-, haf⟩⟩
        · rw [ha] at ha'; cases ha'
        · rw [ha] at ha'
          simp only [core.result.Result.Ok.injEq] at ha'
          subst ha'
          rw [hok] at hc
          simp at hc
        · rw [ha] at ha'
          simp only [core.result.Result.Ok.injEq] at ha'
          subst ha'
          exact haf
      have hs := afterCheck_spec ha haf
      refine ⟨fun e hp => ?_, fun tx e hp hl => ?_,
        fun tx hrt => ⟨fun e hcomp => ?_, fun ent hcomp => ⟨fun e hcm => ?_, fun hcm => ?_⟩⟩⟩
      · rcases hs with ⟨e0, hp', hr⟩ | ⟨tx, e0, hp', -⟩ | ⟨tx, hrt, -⟩
        · rw [hp] at hp'
          simp only [LoadEntryTx.restartFailed.injEq] at hp'
          subst hp'
          exact ⟨e, hr, rfl⟩
        · rw [hp] at hp'; cases hp'
        · rcases hrt.2 with hp' | ⟨hp', -⟩ <;> rw [hp] at hp' <;> cases hp'
      · rcases hs with ⟨e0, hp', -⟩ | ⟨tx', e0, hp', -, hl', hr⟩ | ⟨tx', hrt, -⟩
        · rw [hp] at hp'; cases hp'
        · rw [hp] at hp'
          simp only [LoadEntryTx.restarted.injEq] at hp'
          subst hp'
          rw [hl] at hl'
          simp only [Result.ok.injEq, core.result.Result.Err.injEq] at hl'
          subst hl'
          exact ⟨e, hr, rfl⟩
        · rcases hrt.2 with hp' | ⟨hp', acc', hl'⟩
          · rw [hp] at hp'; cases hp'
          · rw [hp] at hp'
            simp only [LoadEntryTx.restarted.injEq] at hp'
            subst hp'
            rw [hl] at hl'
            simp at hl'
      all_goals
        rcases hs with ⟨e0, hp', -⟩ | ⟨tx', e0, hp', -, hl', -⟩ | ⟨tx', hrt', hrc⟩
        · rcases hrt.2 with hp | ⟨hp, -⟩ <;> rw [hp] at hp' <;> cases hp'
        · rcases hrt.2 with hp | ⟨hp, acc', hl⟩
          · rw [hp] at hp'; cases hp'
          · rw [hp] at hp'
            simp only [LoadEntryTx.restarted.injEq] at hp'
            subst hp'
            rw [hl] at hl'
            simp at hl'
        · have htx := readTx_unique hrt hrt'
          subst htx
          obtain ⟨-, ⟨e0, hcomp', hr⟩ | ⟨ent', hcomp', ⟨e0, hcm', hr⟩ | ⟨hcm', -, hr⟩⟩⟩ :=
            readCommit_spec hrc
          all_goals
            rw [hcomp] at hcomp'
            simp only [Result.ok.injEq, core.result.Result.Err.injEq,
              core.result.Result.Ok.injEq, reduceCtorEq] at hcomp'
          all_goals first
            | (subst hcomp'; exact ⟨_, hr, rfl⟩)
            | (rw [hcm] at hcm'; simp only [core.result.Result.Err.injEq] at hcm'; subst hcm';
                exact ⟨_, hr, rfl⟩)
            | (subst hcomp'; exact hr)
            | (rw [hcm] at hcm'; exact absurd hcm' (by simp))
  · intro self key kt lb uid cp h
    rcases h with ⟨e, ha⟩ | ⟨acc, ha, ⟨e, hc⟩ | ⟨hc, hp⟩⟩
    · exact ⟨.Err e, self, by simp [ha]⟩
    · exact ⟨.Err e, self, by simp [ha, hc]⟩
    · rcases hp with ⟨e, hpost⟩ | ⟨tx, e, hpost, hconn, hlat⟩ | ⟨tx, hrt, hconn, hrc⟩
      · exact ⟨.Err e, self, by simp [ha, hc, afterCheck, hpost]⟩
      · exact ⟨.Err e, self, by simp [ha, hc, afterCheck, hpost, hlat, hconn, txConn]⟩
      · have hread : ∃ r, readCommit commitTx self lb acc tx = ok r := by
          rcases hrc with ⟨e, hcomp⟩ | ⟨ent, hcomp, ⟨e, hcm⟩ | ⟨hcm, hid⟩⟩
          · exact ⟨.Err e, by simp [readCommit, txConn, hconn, hcomp]⟩
          · exact ⟨.Err e, by simp [readCommit, txConn, hconn, hcomp, hcm]⟩
          · exact ⟨.Ok (acc.key_id, ent), by simp [readCommit, txConn, hconn, hcomp, hcm, hid]⟩
        obtain ⟨r, hr⟩ := hread
        rcases hrt.2 with hpost | ⟨hpost, acc', hlat⟩
        · exact ⟨r, self, by simp [ha, hc, afterCheck, hpost, hr]⟩
        · exact ⟨r, self, by simp [ha, hc, afterCheck, hpost, hlat, hr]⟩

theorem do_table_size_query_satisfiable (walks : anyhow.Error → Prop)
    (code : anyhow.Error → SqliteRootCode) (first : TableSizeFirst) (root : anyhow.Error → ErrRoot)
    (wrap : rusqlite.error.Error → anyhow.Error)
    (faithful : ∀ sql, first.walksSql sql → walks (wrap sql) ∧ first.cause (wrap sql) = some sql ∧
      root (wrap sql) = first.rootSql sql ∧ code (wrap sql) = first.codeSql sql) :
    ∃ dtsq, DoTableSizeQueryAssumption walks code first root dtsq ∧
      ∀ self st q ps, ∃ r self1, dtsq self st q ps = ok (r, self1) := by
  let contextual : TableSizeFailure → anyhow.Error
    | .column sql => wrap sql
    | .transaction e => e
  refine ⟨fun self st q ps => match (first self q ps).outcome with
    | .Ok (a, b) => ok (.Ok { storage_type := st, size := a, unused_size := b }, self)
    | .Err failure => ok (.Err (contextual failure), self), ?_, ?_⟩
  · intro self st q ps r self1 h
    cases hf : (first self q ps).outcome with
    | Ok p =>
      obtain ⟨a, b⟩ := p
      simp only [hf, Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨⟨rfl, rfl⟩, fun a' b' hf' => by simp_all, fun e hf' _ => by simp at hf'⟩
    | Err failure =>
      simp only [hf, Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨⟨rfl, rfl⟩, fun a' b' hf' => by simp at hf', fun failure' hf' fin => ?_⟩
      simp only [core.result.Result.Err.injEq] at hf'
      subst failure'
      refine ⟨contextual failure, rfl, ?_⟩
      cases failure with
      | column sql => exact faithful sql fin.1
      | transaction e => rfl
  · intro self st q ps
    dsimp only
    cases (first self q ps).outcome <;> exact ⟨_, self, rfl⟩

open Keystore2Verify.WitnessB4 in
private theorem blob_component_rows_satisfiable (stock : rusqlite.Connection → Prop)
    (sqlOwn : rusqlite.transaction.Transaction → Prop)
    (rows : rusqlite.transaction.Transaction → Std.I64 → List BlobEntryRow)
    (scanOk decodes : rusqlite.transaction.Transaction → Std.I64 → Prop)
    (typeFails : BlobTypeReads decodes)
    (intact : rusqlite.transaction.Transaction → Prop) (root : anyhow.Error → ErrRoot) :
    ∃ lbc, LoadBlobComponentRows stock sqlOwn rows scanOk decodes typeFails intact root lbc ∧
      ∀ key_id lb tx km pub,
        database.KeyEntryLoadBits.load_km lb = ok km →
        database.KeyEntryLoadBits.load_public lb = ok pub →
        (¬ typeFails tx key_id →
          (∀ row ∈ rows tx key_id, KnownSubcomponent row.2.1) →
          LoadedBlobsPresent (rows tx key_id) km pub →
          (km = true → ∀ id b, NewestOf (rows tx key_id) database.SubComponentType.KEY_BLOB
              (id, database.SubComponentType.KEY_BLOB, some b) →
            ∃ md, database.BlobMetaData.load_from_db id tx = ok (.Ok md)) →
          ∃ res, lbc key_id lb tx = ok (.Ok res)) ∧
        ((∀ row ∈ rows tx key_id, KnownSubcomponent row.2.1) →
          LoadedBlobsPresent (rows tx key_id) km pub → km = true →
          ∀ id b x, NewestOf (rows tx key_id) database.SubComponentType.KEY_BLOB
              (id, database.SubComponentType.KEY_BLOB, some b) →
            database.BlobMetaData.load_from_db id tx = ok (.Err x) →
            ∃ e, lbc key_id lb tx = ok (.Err e)) ∧
        ((∃ row ∈ rows tx key_id, ¬ KnownSubcomponent row.2.1) →
          (∃ e, root e = ErrRoot.ks Keystore2Verify.Permission.sysError) →
          ∃ e, lbc key_id lb tx = ok (.Err e)) ∧
        ((∀ row ∈ rows tx key_id, KnownSubcomponent row.2.1) →
          ¬ LoadedBlobsPresent (rows tx key_id) km pub →
          (∃ e, root e = ErrRoot.other) →
          ∃ e, lbc key_id lb tx = ok (.Err e)) ∧
        (typeFails tx key_id →
          (∀ row ∈ rows tx key_id, KnownSubcomponent row.2.1) →
          LoadedBlobsPresent (rows tx key_id) km pub →
          (km = true → ∀ id b, NewestOf (rows tx key_id) database.SubComponentType.KEY_BLOB
              (id, database.SubComponentType.KEY_BLOB, some b) →
            ∃ md, database.BlobMetaData.load_from_db id tx = ok (.Ok md)) →
          (∃ e, root e = ErrRoot.other) →
          ∃ e, lbc key_id lb tx = ok (.Err e)) := by
  classical
  refine ⟨fun key_id lb tx => do
    let km ← database.KeyEntryLoadBits.load_km lb
    let pub ← database.KeyEntryLoadBits.load_public lb
    if ¬ ∀ r ∈ rows tx key_id, KnownSubcomponent r.2.1 then
      errOfClass root (ErrRoot.ks Keystore2Verify.Permission.sysError)
    else if ¬ LoadedBlobsPresent (rows tx key_id) km pub then errOfClass root ErrRoot.other
    else
      match certPart pub (rows tx key_id) database.SubComponentType.CERT,
        certPart pub (rows tx key_id) database.SubComponentType.CERT_CHAIN,
        keyPart km (rows tx key_id) with
      | some c1, some c2, none =>
        if typeFails tx key_id then errOfClass root ErrRoot.other
        else ok (.Ok (decide (∃ r ∈ rows tx key_id, r.2.1 = database.SubComponentType.KEY_BLOB),
          none, c1, c2))
      | some c1, some c2, some (id, _, some b) =>
        if hm : ∃ md, database.BlobMetaData.load_from_db id tx = ok (.Ok md) then
          if typeFails tx key_id then errOfClass root ErrRoot.other
          else ok (.Ok (decide (∃ r ∈ rows tx key_id, r.2.1 = database.SubComponentType.KEY_BLOB),
            some (b, Classical.choose hm), c1, c2))
        else if he : ∃ e, database.BlobMetaData.load_from_db id tx = ok (.Err e) then
          ok (.Err (Classical.choose he))
        else fail .panic
      | _, _, _ => fail .panic, ?_, ?_⟩
  · intro key_id lb tx km pub r _ _ _ hkm hpub h
    simp only [hkm, hpub, bind_ok] at h
    by_cases hk : ∀ r ∈ rows tx key_id, KnownSubcomponent r.2.1
    swap
    · rw [ite_eq_left hk] at h
      obtain ⟨e, rfl, he⟩ := errOfClass_spec h
      exact ⟨fun _ _ hr => (nomatch hr), fun _ _ _ hall => absurd hall hk, fun _ => ⟨e, rfl⟩,
        fun _ => ⟨e, rfl, fun _ _ _ => he⟩, fun _ _ hall => absurd hall hk,
        fun _ hall => absurd hall hk⟩
    rw [ite_eq_right (not_not_intro hk)] at h
    by_cases hp : LoadedBlobsPresent (rows tx key_id) km pub
    swap
    · rw [ite_eq_left hp] at h
      obtain ⟨e, rfl, he⟩ := errOfClass_spec h
      exact ⟨fun _ _ hr => (nomatch hr), fun _ _ _ _ hp' => absurd hp' hp, fun _ => ⟨e, rfl⟩,
        fun ⟨row, hrow, hu⟩ => absurd (hk row hrow) hu,
        fun _ _ _ _ => ⟨e, rfl, fun _ => he⟩, fun _ _ hp' => absurd hp' hp⟩
    rw [ite_eq_right (not_not_intro hp)] at h
    obtain ⟨c1, hc1⟩ := certPart_some database.SubComponentType.CERT hp (Or.inl rfl)
    obtain ⟨c2, hc2⟩ := certPart_some database.SubComponentType.CERT_CHAIN hp (Or.inr rfl)
    have s1 := certPart_spec hc1
    have s2 := certPart_spec hc2
    have hunk : ¬ ∃ row ∈ rows tx key_id, ¬ KnownSubcomponent row.2.1 :=
      fun ⟨row, hrow, hu⟩ => hu (hk row hrow)
    cases hkb : keyPart km (rows tx key_id) with
    | none =>
      simp only [hc1, hc2, hkb] at h
      -- no key blob is loaded, so no metadata is read
      have hnomd : km = true → ∀ id b, ¬ NewestOf (rows tx key_id)
          database.SubComponentType.KEY_BLOB (id, database.SubComponentType.KEY_BLOB, some b) := by
        intro hkmt id b hn
        rcases keyPart_eq_none.mp hkb with h0 | h0
        · rw [hkmt] at h0; cases h0
        · exact h0 ⟨_, hn.1, rfl⟩
      by_cases htf : typeFails tx key_id
      · rw [ite_eq_left htf] at h
        obtain ⟨e, rfl, -⟩ := errOfClass_spec h
        exact ⟨fun _ _ hr => (nomatch hr), fun _ _ htf' => absurd htf htf', fun _ => ⟨e, rfl⟩,
          fun hu => absurd hu hunk, fun _ _ _ hp' => absurd hp hp',
          fun _ _ _ hkmt id b x hn _ => absurd hn (hnomd hkmt id b)⟩
      · rw [ite_eq_right htf, Result.ok.injEq] at h
        subst h
        have hof : BlobComponentsOf (rows tx key_id) tx km pub
            (decide (∃ r ∈ rows tx key_id, r.2.1 = database.SubComponentType.KEY_BLOB),
              none, c1, c2) :=
          ⟨hk, decide_eq_true_iff, iff_of_true rfl (keyPart_eq_none.mp hkb),
            fun b md hb => by simp at hb, s1.1, s1.2, s2.1, s2.2⟩
        exact ⟨fun _ res hr => by cases hr; exact hof, fun _ _ _ _ _ _ => ⟨_, rfl, hof⟩,
          fun htf' => absurd htf' htf, fun hu => absurd hu hunk, fun _ _ _ hp' => absurd hp hp',
          fun _ _ _ hkmt id b x hn _ => absurd hn (hnomd hkmt id b)⟩
    | some kr =>
      obtain ⟨id, t, ob⟩ := kr
      have hn := keyPart_eq_some hkb
      have hno := newest_of_eq_some hn.2
      cases ob with
      | none => simp [hc1, hc2, hkb] at h
      | some b =>
      simp only [hc1, hc2, hkb] at h
      -- the newest key blob row of a metadata read is the one of the model
      have hid : ∀ id' b', NewestOf (rows tx key_id) database.SubComponentType.KEY_BLOB
          (id', database.SubComponentType.KEY_BLOB, some b') → id' = id :=
        fun id' b' hn' => newest_id_eq hn' hno
      by_cases hm : ∃ md, database.BlobMetaData.load_from_db id tx = ok (.Ok md)
      · rw [dite_eq_left hm] at h
        have hnomderr : ∀ id' b' x, NewestOf (rows tx key_id) database.SubComponentType.KEY_BLOB
            (id', database.SubComponentType.KEY_BLOB, some b') →
            database.BlobMetaData.load_from_db id' tx = ok (.Err x) → False := by
          intro id' b' x hn' hx
          rw [hid id' b' hn'] at hx
          obtain ⟨md, hmd⟩ := hm
          rw [hmd] at hx
          simp at hx
        by_cases htf : typeFails tx key_id
        · rw [ite_eq_left htf] at h
          obtain ⟨e, rfl, -⟩ := errOfClass_spec h
          exact ⟨fun _ _ hr => (nomatch hr), fun _ _ htf' => absurd htf htf', fun _ => ⟨e, rfl⟩,
            fun hu => absurd hu hunk, fun _ _ _ hp' => absurd hp hp',
            fun _ _ _ _ id' b' x hn' hx => (hnomderr id' b' x hn' hx).elim⟩
        · rw [ite_eq_right htf, Result.ok.injEq] at h
          subst h
          have hof : BlobComponentsOf (rows tx key_id) tx km pub
              (decide (∃ r ∈ rows tx key_id, r.2.1 = database.SubComponentType.KEY_BLOB),
                some (b, Classical.choose hm), c1, c2) := by
            refine ⟨hk, decide_eq_true_iff, iff_of_false (by simp) (fun hc => ?_),
              fun b' md hb => ?_, s1.1, s1.2, s2.1, s2.2⟩
            · have h0 := keyPart_eq_none.mpr hc
              rw [hkb] at h0
              simp at h0
            · simp only [Option.some.injEq, Prod.mk.injEq] at hb
              obtain ⟨rfl, rfl⟩ := hb
              exact ⟨id, hno, Classical.choose_spec hm⟩
          exact ⟨fun _ res hr => by cases hr; exact hof, fun _ _ _ _ _ _ => ⟨_, rfl, hof⟩,
            fun htf' => absurd htf' htf, fun hu => absurd hu hunk, fun _ _ _ hp' => absurd hp hp',
            fun _ _ _ _ id' b' x hn' hx => (hnomderr id' b' x hn' hx).elim⟩
      · rw [dite_eq_right hm] at h
        by_cases he : ∃ e, database.BlobMetaData.load_from_db id tx = ok (.Err e)
        · rw [dite_eq_left he, Result.ok.injEq] at h
          subst h
          refine ⟨fun _ _ hr => (nomatch hr), fun _ _ _ _ _ hmd => ?_, fun _ => ⟨_, rfl⟩,
            fun hu => absurd hu hunk, fun _ _ _ hp' => absurd hp hp',
            fun _ _ _ _ id' b' x hn' hx => ⟨_, rfl, fun _ => ?_⟩⟩
          · exact absurd (hmd hn.1 id b hno) hm
          · rw [hid id' b' hn'] at hx
            have hs := (Classical.choose_spec he).symm.trans hx
            simp only [Result.ok.injEq, core.result.Result.Err.injEq] at hs
            rw [hs]
        · rw [dite_eq_right he] at h
          simp at h
  · intro key_id lb tx km pub hkm hpub
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro hntf hk hp hmd
      obtain ⟨c1, hc1⟩ := certPart_some database.SubComponentType.CERT hp (Or.inl rfl)
      obtain ⟨c2, hc2⟩ := certPart_some database.SubComponentType.CERT_CHAIN hp (Or.inr rfl)
      dsimp only
      rw [hkm, bind_ok, hpub, bind_ok, ite_eq_right (not_not_intro hk),
        ite_eq_right (not_not_intro hp)]
      cases hkb : keyPart km (rows tx key_id) with
      | none =>
        simp only [hc1, hc2, ite_eq_right hntf]
        exact ⟨_, rfl⟩
      | some kr =>
        obtain ⟨id, t, ob⟩ := kr
        have hn := keyPart_eq_some hkb
        have hno := newest_of_eq_some hn.2
        have hsome := hp _ hno (Or.inl ⟨rfl, hn.1⟩)
        obtain ⟨b, hb⟩ : ∃ b, ob = some b := Option.isSome_iff_exists.mp hsome
        subst hb
        have hmd' := hmd hn.1 id b hno
        simp only [hc1, hc2, dite_eq_left hmd', ite_eq_right hntf]
        exact ⟨_, rfl⟩
    · intro hk hp hkmt id b x hno hmderr
      obtain ⟨c1, hc1⟩ := certPart_some database.SubComponentType.CERT hp (Or.inl rfl)
      obtain ⟨c2, hc2⟩ := certPart_some database.SubComponentType.CERT_CHAIN hp (Or.inr rfl)
      subst hkmt
      obtain ⟨t, b', hkb⟩ := keyPart_present hp hno
      have hnomd : ¬ ∃ md, database.BlobMetaData.load_from_db id tx = ok (.Ok md) := by
        rintro ⟨md, hmd⟩
        rw [hmd] at hmderr
        simp at hmderr
      have herr : ∃ e, database.BlobMetaData.load_from_db id tx = ok (.Err e) := ⟨x, hmderr⟩
      dsimp only
      rw [hkm, bind_ok, hpub, bind_ok, ite_eq_right (not_not_intro hk),
        ite_eq_right (not_not_intro hp)]
      simp only [hc1, hc2, hkb, dite_eq_right hnomd, dite_eq_left herr]
      exact ⟨_, rfl⟩
    · intro hunk herr
      have hnk : ¬ ∀ row ∈ rows tx key_id, KnownSubcomponent row.2.1 := fun h => by
        obtain ⟨row, hrow, hu⟩ := hunk
        exact hu (h row hrow)
      dsimp only
      rw [hkm, bind_ok, hpub, bind_ok, ite_eq_left hnk]
      simp only [errOfClass, dite_eq_left herr]
      exact ⟨_, rfl⟩
    · intro hk hnp herr
      dsimp only
      rw [hkm, bind_ok, hpub, bind_ok, ite_eq_right (not_not_intro hk), ite_eq_left hnp]
      simp only [errOfClass, dite_eq_left herr]
      exact ⟨_, rfl⟩
    · intro htf hk hp hmd herr
      obtain ⟨c1, hc1⟩ := certPart_some database.SubComponentType.CERT hp (Or.inl rfl)
      obtain ⟨c2, hc2⟩ := certPart_some database.SubComponentType.CERT_CHAIN hp (Or.inr rfl)
      dsimp only
      rw [hkm, bind_ok, hpub, bind_ok, ite_eq_right (not_not_intro hk),
        ite_eq_right (not_not_intro hp)]
      cases hkb : keyPart km (rows tx key_id) with
      | none =>
        simp only [hc1, hc2, ite_eq_left htf, errOfClass, dite_eq_left herr]
        exact ⟨_, rfl⟩
      | some kr =>
        obtain ⟨id, t, ob⟩ := kr
        have hn := keyPart_eq_some hkb
        have hno := newest_of_eq_some hn.2
        have hsome := hp _ hno (Or.inl ⟨rfl, hn.1⟩)
        obtain ⟨b, hb⟩ : ∃ b, ob = some b := Option.isSome_iff_exists.mp hsome
        subst hb
        have hmd' := hmd hn.1 id b hno
        simp only [hc1, hc2, dite_eq_left hmd', ite_eq_left htf, errOfClass, dite_eq_left herr]
        exact ⟨_, rfl⟩

open Keystore2Verify.WitnessB4 in
theorem load_blob_components_satisfiable (stock : rusqlite.Connection → Prop)
    (sqlOwn : rusqlite.transaction.Transaction → Prop)
    (rows : rusqlite.transaction.Transaction → Std.I64 → List BlobEntryRow)
    (scanOk decodes : rusqlite.transaction.Transaction → Std.I64 → Prop)
    (typeFails : BlobTypeReads decodes)
    (intact : rusqlite.transaction.Transaction → Prop) (root : anyhow.Error → ErrRoot)
    (wrap : rusqlite.error.Error → anyhow.Error)
    (faithful : ∀ tx key lb row sql, typeFails.reached tx key lb = some (row, sql) →
      typeFails.cause (wrap sql) = some sql ∧ root (wrap sql) = .other) :
    ∃ lbc, LoadBlobComponentsAssumption stock sqlOwn rows scanOk decodes typeFails intact root
      lbc ∧
      (∀ tx id lb row sql, typeFails.reached tx id lb = some (row, sql) →
        lbc id lb tx = ok (.Err (wrap sql))) ∧
      ∀ id lb tx km pub, typeFails.reached tx id lb = none →
        database.KeyEntryLoadBits.load_km lb = ok km →
        database.KeyEntryLoadBits.load_public lb = ok pub →
        (¬ typeFails tx id →
          (∀ row ∈ rows tx id, KnownSubcomponent row.2.1) →
          LoadedBlobsPresent (rows tx id) km pub →
          (km = true → ∀ bid b, NewestOf (rows tx id) database.SubComponentType.KEY_BLOB
              (bid, database.SubComponentType.KEY_BLOB, some b) →
            ∃ md, database.BlobMetaData.load_from_db bid tx = ok (.Ok md)) →
          ∃ res, lbc id lb tx = ok (.Ok res)) ∧
        ((∀ row ∈ rows tx id, KnownSubcomponent row.2.1) →
          LoadedBlobsPresent (rows tx id) km pub → km = true →
          ∀ bid b x, NewestOf (rows tx id) database.SubComponentType.KEY_BLOB
              (bid, database.SubComponentType.KEY_BLOB, some b) →
            database.BlobMetaData.load_from_db bid tx = ok (.Err x) →
            ∃ e, lbc id lb tx = ok (.Err e)) ∧
        ((∃ row ∈ rows tx id, ¬ KnownSubcomponent row.2.1) →
          (∃ e, root e = ErrRoot.ks Keystore2Verify.Permission.sysError) →
          ∃ e, lbc id lb tx = ok (.Err e)) ∧
        ((∀ row ∈ rows tx id, KnownSubcomponent row.2.1) →
          ¬ LoadedBlobsPresent (rows tx id) km pub →
          (∃ e, root e = ErrRoot.other) →
          ∃ e, lbc id lb tx = ok (.Err e)) ∧
        (typeFails tx id →
          (∀ row ∈ rows tx id, KnownSubcomponent row.2.1) →
          LoadedBlobsPresent (rows tx id) km pub →
          (km = true → ∀ bid b, NewestOf (rows tx id) database.SubComponentType.KEY_BLOB
              (bid, database.SubComponentType.KEY_BLOB, some b) →
            ∃ md, database.BlobMetaData.load_from_db bid tx = ok (.Ok md)) →
          (∃ e, root e = ErrRoot.other) →
          ∃ e, lbc id lb tx = ok (.Err e)) := by
  classical
  obtain ⟨base, baseSpec, baseRet⟩ := blob_component_rows_satisfiable stock sqlOwn rows scanOk
    decodes typeFails intact root
  refine ⟨fun id lb tx => match typeFails.reached tx id lb with
    | none => base id lb tx
    | some (_, sql) => ok (.Err (wrap sql)), ⟨?_, ?_⟩, ?_, ?_⟩
  · intro id lb tx km pub r hc ho hi hkm hpub hr
    cases hh : typeFails.reached tx id lb with
    | none =>
      simpa only [hh] using baseSpec id lb tx km pub r hc ho hi hkm hpub (by simpa [hh] using hr)
    | some p =>
      obtain ⟨row, sql⟩ := p
      have he : core.result.Result.Err (wrap sql) = r := by simpa [hh] using hr
      subst r
      let e := wrap sql
      have hd := (typeFails.read tx id lb row sql hh).2.1
      refine ⟨fun h => (hd h).elim, fun _ h => (hd h).elim, fun _ => ⟨e, rfl⟩,
        fun _ => ⟨e, rfl, fun _ h => (hd h).elim⟩, fun h => (hd h).elim,
        fun h => (hd h).elim⟩
  · intro id lb tx row sql r _ _ _ hh hr
    refine ⟨wrap sql, ?_, faithful tx id lb row sql hh⟩
    simpa [hh] using hr.symm
  · intro tx id lb row sql reached
    simp only [reached]
  · intro id lb tx km pub hnone hkm hpub
    simpa only [hnone] using baseRet id lb tx km pub hkm hpub

/-- The checked conversion of a successful sample satisfies the clock contract. -/
theorem boot_clock_satisfiable (clock : Database.BootClockRead) (success : clock.status.val = 0) :
    Database.BootClockAssumption clock (Database.bootClockMillis clock success) :=
  fun _ => rfl

/-- A model propagates the seed panic and constructs its empty map on successful seeding. -/
theorem map_seed_panic_satisfiable {S : Type} (seed : Result S) :
    Database.MapSeedPanicAssumption seed (seed >>= fun _ => ok ([] : List Nat)) := by
  intro h
  simp [h]

open database.perboot in
theorem token_replace_satisfiable :
    ∃ replace, DatabasePerboot.TokenReplaceAssumption
      (id : (AuthTokenId → Option AuthTokenEntryWrap) → _) replace ∧
      ∀ s e, ∃ old next, replace s e = ok (old, next) := by
  classical
  refine ⟨fun s e => ok (s (DatabasePerboot.idOf e.auth_token),
    fun k => if k = DatabasePerboot.idOf e.auth_token then some e else s k), ?_,
    fun _ _ => ⟨_, _, rfl⟩⟩
  intro s e old next h
  simp only [Result.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨rfl, by simp, fun k hk => by simp [hk]⟩

/-- The two cause-chain projections are compatible with the same string-context operation. -/
theorem blob_error_context_satisfiable (T E C : Type) (walks : E → Prop)
    (root : E → ErrRoot) (cause : E → Option rusqlite.error.Error) :
    ∃ ctx : core.result.Result T E → C → Result (core.result.Result T E),
      ExternalsMore.WalkedContextAssumption walks (fun e => (root e, cause e))
        (fun e => (root e, cause e)) ctx :=
  ⟨fun r _ => ok r, fun _ _ _ => rfl, fun e _ _ => ⟨e, rfl, rfl⟩⟩

theorem row_change_flag_satisfiable (n : Nat) :
    ∃ r : Result (core.result.Result Bool ErrRoot), RowChangeFlagAssumption n r ∧
      r = ok (.Ok (decide (0 < n))) :=
  ⟨_, fun _ h => by simpa using h.symm, rfl⟩

end Keystore2Verify.WitnessC2

namespace Keystore2Verify.WitnessC3
open Aeneas Aeneas.Std Result keystore2 Keystore2Verify.Externals Keystore2Verify.ExternalsMore

/-!
# Models for the database core assumptions of package C

The assumptions that the metadata readers take hold together with one observation `walksSql` of
the errors whose cause chain can be walked, shared by the assumption about `Row::get` and the
assumption about `with_context`; and the two shapes of the assumption about `Duration::as_millis`
hold for every observation of a duration.
-/

/-- The assumptions that `KeyMetaEntry::new_from_sql` and `BlobMetaEntry::new_from_sql` take hold
together: `Row::get` (with its panic for a column name that is not valid UTF-8), the five
`column_result` functions over one observation of the column values, and `with_context` at every
result type and metadata message, with the same `walksSql` and `rootSql` (the model of
`WitnessB3.sql_column_assumptions_satisfiable`, where every error can be walked and is its own root
cause of class `other`, and the `with_context` of `WitnessB2.with_context_satisfiable`). -/
theorem metadata_read_assumptions_satisfiable :
    ∃ (V FE Er : Type) (vref : V → SqlValue) (fsk : FE → FromSqlErrorKind)
      (walksSql : Er → Prop) (rootSql : Er → ErrRoot),
      (∀ (Rw T : Type) (cell : Rw → Std.Usize → Option V) (colName : Rw → Std.Usize → List Std.U8)
        (cr : V → Result (core.result.Result T FE)),
        ∃ get, RowGetAssumption cell colName fsk walksSql rootSql cr get) ∧
      (∃ cr, I32FromSqlAssumption vref fsk cr) ∧ (∃ cr, VecU8FromSqlAssumption vref fsk cr) ∧
      (∃ cr, Database.DateTimeFromSqlAssumption vref fsk cr) ∧
      (∃ cr, Database.EncryptedByFromSqlAssumption vref fsk cr) ∧
      (∃ cr, Database.UuidFromSqlAssumption vref fsk cr) ∧
      (∀ (T C : Type) (message : Result C), ∃ (Err : Type) (root : Err → ErrRoot)
        (ctx : core.result.Result T Er → Result (core.result.Result T Err)),
        Database.WithContextAssumption walksSql rootSql root ctx message) := by
  obtain ⟨V, FE, Er, vref, fsk, walksSql, rootSql, hg, h32, hvec, hdt, henc, huuid⟩ :=
    WitnessB3.sql_column_assumptions_satisfiable
  exact ⟨V, FE, Er, vref, fsk, walksSql, rootSql, hg, h32, hvec, hdt, henc, huuid,
    fun T C message => WitnessB2.with_context_satisfiable T Er C walksSql rootSql message⟩

private theorem u128_fits {n : Nat} (h : n ≤ Std.U128.max) :
    n < 2 ^ UScalarTy.U128.numBits := by
  rw [UScalarTy.U128_numBits_eq,
    show (2 : Nat) ^ 128 = 340282366920938463463374607431768211456 by norm_num]
  rw [Std.U128.max_eq] at h
  omega

/-- For every representable observation of a duration (`dnanos` in nanoseconds with whole
milliseconds at most `u128::MAX`, `millis` in whole milliseconds at most `u128::MAX`), an
`as_millis` that returns the observed number of whole milliseconds satisfies the shape of the
assumption about `Duration::as_millis` (in `Database` and in `MetricsStore`). -/
theorem duration_as_millis_shapes_satisfiable (Du : Type) (dnanos : Du → Nat)
    (hd : ∀ d, dnanos d / 1000000 ≤ Std.U128.max)
    (millis : core.time.Duration → Nat) (hm : ∀ d, millis d ≤ Std.U128.max) :
    (∃ as_millis, Database.DurationAsMillisAssumption dnanos as_millis) ∧
    (∃ as_millis, MetricsStore.DurationAsMillisAssumption millis as_millis) :=
  ⟨⟨fun d => ok (Std.U128.ofNatCore (dnanos d / 1000000) (u128_fits (hd d))),
    fun _ => ⟨_, rfl, Std.U128.ofNatCore_val_eq _⟩⟩,
   ⟨fun d => ok (Std.U128.ofNatCore (millis d) (u128_fits (hm d))),
    fun _ => ⟨_, rfl, Std.U128.ofNatCore_val_eq _⟩⟩⟩

end Keystore2Verify.WitnessC3

namespace Keystore2Verify.WitnessC4
open Aeneas Aeneas.Std Result keystore2 Keystore2Verify.Externals Keystore2Verify.ExternalsMore

/-!
# Models for the contracts of `maintenance.rs`, `service.rs` and `enforcements.rs` changed in this
group, and for the assumption that a `context` call keeps a cause chain that can be walked
-/

open android_hardware_security_keymint.aidl.android.hardware.security.keymint in
open ErrorCode.ErrorCode in
/-- The model stores committed observations in the returned state. Other keys keep their
observations. The observation of the initial state supplies the outcome of the first attempt. -/
theorem check_and_update_key_usage_count_satisfiable (C B : Type)
    (first : B → Std.I64 → Enforcements.UsageCountAttempt) (hasGc : B → Bool) :
    let DB := B × (Std.I64 → Enforcements.UsageCountEffects)
    let run : Enforcements.UsageCountObservation DB :=
      ⟨fun db id => first db.1 id, fun db id => db.2 id⟩
    ∃ (ctx : core.result.Result Unit ErrRoot → C → Result (core.result.Result Unit ErrRoot))
      (f : DB → Std.I64 → Result ((core.result.Result Unit ErrRoot) × DB)),
      WalkedContextAssumption (fun _ => True) id id ctx ∧
      Enforcements.CtxKeepsWalkAssumption (fun _ => True) (fun _ => True) ctx ∧
      Enforcements.CheckAndUpdateKeyUsageCountAssumption run (fun _ => True)
        (fun db => hasGc db.1) (fun _ => True) id f ∧
      ∀ db key_id, ∃ r db', f db key_id = ok (r, db') := by
  dsimp only
  let stepCell : Enforcements.SqlUsageCell → Enforcements.SqlUsageCell
    | .int n => .int (if n > 0 then n - 1 else n)
    | .null => .null
    | .other => .other
  let post (input : Enforcements.UsageCountCommit) (gc : Bool) : Enforcements.UsageCountEffects :=
    if input.selected.val = 1 then ⟨none, some [], decide (0 < input.deleted), true,
      decide (0 < input.deleted) && gc, []⟩
    else ⟨some (input.selected.val - 1), input.rows.map (List.map fun v => v.val - 1),
      false, false, false, input.sqlRows.map stepCell⟩
  let state (db : B × (Std.I64 → Enforcements.UsageCountEffects)) (k : Std.I64) :=
    match first db.1 k with
    | .committed input => (db.1, fun j => if j = k then post input (hasGc db.1) else db.2 j)
    | _ => db
  refine ⟨fun r _ => ok r, fun db k => match (first db.1 k).branch with
    | .noLimit | .exhausted => ok (.Err (.ks (.Km INVALID_KEY_BLOB)), state db k)
    | .failed c => ok (.Err c, state db k)
    | _ => ok (.Ok (), state db k), ⟨fun _ _ _ => rfl, fun x _ _ => ⟨x, rfl, rfl⟩⟩,
    fun _ _ _ _ _ => trivial, ?_, ?_⟩
  · intro db k r db' h
    dsimp only at *
    refine ⟨fun hr => ?_, fun hr => ?_, fun c hr => ?_, fun input _ hi => ?_⟩
    · rcases hr with hr | hr <;> simp only [hr, Result.ok.injEq, Prod.mk.injEq] at h <;>
        exact ⟨_, h.1.symm, trivial, rfl⟩
    · rcases hr with hr | hr <;> simp only [hr, Result.ok.injEq, Prod.mk.injEq] at h <;>
        exact h.1.symm
    · simp only [hr, Result.ok.injEq, Prod.mk.injEq] at h
      exact ⟨_, h.1.symm, trivial, rfl⟩
    · by_cases last : input.selected.val = 1
      · simp only [hi, Enforcements.UsageCountAttempt.branch, last, ↓reduceIte, state,
          Result.ok.injEq, Prod.mk.injEq] at h
        rw [← h.2]
        simp [Enforcements.UsageCommitLifecycle, Enforcements.UsageCommitRemoval, post, last]
      · simp only [hi, Enforcements.UsageCountAttempt.branch, last, ↓reduceIte, state,
          Result.ok.injEq, Prod.mk.injEq] at h
        rw [← h.2]
        simp only [Enforcements.UsageCommitLifecycle, Enforcements.UsageCommitRemoval, post, last,
          ↓reduceIte, true_and, and_true, List.forall₂_map_right_iff, List.forall₂_same]
        intro _ cell _
        cases cell <;> simp [stepCell, Enforcements.SqlUsageSignedStep]
  · intro db k
    dsimp only
    cases (first db.1 k).branch <;> exact ⟨_, _, rfl⟩

/-- For every observation of the connection, its class, the database file, the candidates (rows of
the user: the quotient of the namespace by 100000, rounded toward zero, is the user, as the query
selects them) and the parameter reads (a read can fail), with the stored rows that the successful
reads report (a key whose read fails is not bound in the model's rows), a model of
`get_app_uids_affected_by_sid` that keeps the candidates whose parameter read succeeded and found
the secure user id, without duplicates, and leaves out the candidates whose read fails, satisfies
the contract (with `()` as error, of class `other`, whose walk returns). -/
theorem get_app_uids_affected_by_sid_satisfiable (stock : rusqlite.Connection → Prop)
    (sqlOwn : database.KeystoreDB → Prop) (intact : database.KeystoreDB → Prop)
    (candidates : database.KeystoreDB → utils.AndroidUserId →
      Option (List (Std.I64 × utils.AppUid)))
    (bound : database.KeystoreDB → Std.I64 → utils.SecureUserId → Option Bool)
    (hc : ∀ db user ks, candidates db user = some ks →
      ∀ p ∈ ks, p.2.val.tdiv 100000 = user.val) :
    ∃ (storedBound : database.KeystoreDB → Std.I64 → utils.SecureUserId → Prop), ∃ f,
      Maintenance.GetAppUidsAffectedBySidAssumption (Err := Unit) stock sqlOwn intact
        (fun _ => True) (fun _ => ErrRoot.other) candidates bound storedBound f ∧
      ∀ db user sid, ∃ r db', f db user sid = ok (r, db') := by
  classical
  let sel : database.KeystoreDB → utils.SecureUserId → List (Std.I64 × utils.AppUid) →
      List utils.AppUid := fun db sid ks =>
    ((ks.filter (fun p => decide (bound db p.1 sid = some true))).map Prod.snd).dedup
  have hlen : ∀ db sid ks, (sel db sid ks).length ≤ ks.length := fun db sid ks =>
    (List.dedup_sublist _).length_le.trans
      ((List.length_map _).le.trans (List.length_filter_le _ _))
  refine ⟨fun db id sid => bound db id sid = some true, fun db user sid =>
    match candidates db user with
    | none => ok (.Err (), db)
    | some ks => if h : ks.length ≤ Std.Usize.max then
        ok (.Ok (alloc.vec.Vec.from (sel db sid ks) ((hlen db sid ks).trans h)), db)
      else ok (.Err (), db), ?_, ?_⟩
  · intro db user sid r db' hf
    refine ⟨fun hn => ?_, fun ks hk _ _ _ =>
      ⟨hc _ _ _ hk, fun id u b _ hb => by simp [hb], fun _ hl => ?_⟩⟩
    · simp only [hn, Result.ok.injEq, Prod.mk.injEq] at hf
      exact ⟨(), hf.1.symm, fun _ => ⟨trivial, rfl⟩⟩
    · simp only [hk, hl, _root_.dite_true, Result.ok.injEq, Prod.mk.injEq] at hf
      refine ⟨_, hf.1.symm, ?_, fun u => ?_⟩
      · rw [alloc.vec.Vec.from_val]
        exact List.nodup_dedup _
      · rw [alloc.vec.Vec.from_val]
        simp [sel, List.mem_dedup]
  · intro db user sid
    dsimp only
    cases candidates db user with
    | none => exact ⟨_, _, rfl⟩
    | some ks =>
      by_cases h : ks.length ≤ Std.Usize.max
      · simp only [dite_eq_left h]; exact ⟨_, _, rfl⟩
      · simp only [dite_eq_right h]; exact ⟨_, _, rfl⟩

/-- The error at which a listing or a count stops is determined by the two observations. -/
theorem phaseErr_unique {Err : Type} {l d : Option (core.result.Result Unit Err)} {e1 e2 : Err}
    (h1 : Service.PhaseErr l d e1) (h2 : Service.PhaseErr l d e2) : e1 = e2 := by
  rcases h1 with h1 | ⟨h1, h1'⟩ <;> rcases h2 with h2 | ⟨h2, h2'⟩ <;> simp_all

/-- For every observation of walkable errors, classifier, outcomes of the two phases and entries,
a model of `list_key_entries` that returns the error at which the phases stop when there is one
(`PhaseErr`), and otherwise every alias after the cursor when their descriptors fit the size limit
and at most `usize::MAX` of them remain, and else the first one (or nothing when none is left),
satisfies the contract: a page of all the remaining entries within the limit, and a page of one
descriptor, are intended pages. -/
theorem list_key_entries_satisfiable (walks : anyhow.Error → Prop)
    (root : anyhow.Error → ErrRoot)
    (legacy : database.KeystoreDB →
      android_system_keystore2.aidl.android.system.keystore2.Domain.Domain → Std.I64 →
      Option (core.result.Result Unit anyhow.Error))
    (dbList : database.KeystoreDB →
      android_system_keystore2.aidl.android.system.keystore2.Domain.Domain → Std.I64 →
      Option Str → Option (core.result.Result Unit anyhow.Error))
    (entries : database.KeystoreDB →
      android_system_keystore2.aidl.android.system.keystore2.Domain.Domain → Std.I64 →
      List String) :
    ∃ f, Service.ListKeyEntriesAssumption walks root legacy dbList entries f ∧
      ∀ db d ns cursor, ∃ r db', f db d ns cursor = ok (r, db') := by
  classical
  have hokPage : ∀ db d ns cursor,
      let all := (Service.pageAliases (entries db d ns) cursor).map (Service.descOf d ns)
      let res :=
        if h : Service.pageBytes all ≤ Service.responseSizeLimit ∧ all.length ≤ Std.Usize.max then
          alloc.vec.Vec.from all h.2
        else
          alloc.vec.Vec.from (((Service.pageAliases (entries db d ns) cursor).take 1).map
            (Service.descOf d ns)) (by simp only [List.length_map, List.length_take]; scalar_tac)
      Service.IntendedPage (entries db d ns) d ns cursor res.val := by
    intro db d ns cursor
    dsimp only
    split
    · rename_i hfit
      rw [alloc.vec.Vec.from_val]
      refine ⟨(Service.pageAliases (entries db d ns) cursor).length, by rw [List.take_length],
        fun hne => by simpa using hne, Or.inr hfit.1, fun _ _ => rfl⟩
    · rename_i hfit
      rw [alloc.vec.Vec.from_val]
      refine ⟨1, rfl, fun hne => ?_, Or.inl (by simp), fun hn hb => ?_⟩
      · obtain ⟨a, l, hl⟩ := List.exists_cons_of_ne_nil hne
        simp [hl]
      · exfalso
        apply hfit
        refine ⟨hb, ?_⟩
        simp only [List.length_map]
        exact hn.trans (by unfold Service.pastAliasRowLimit; scalar_tac)
  refine ⟨fun db d ns cursor =>
    if he : ∃ e, Service.PhaseErr (legacy db d ns) (dbList db d ns cursor) e then
      ok (.Err (Classical.choose he), db)
    else
    let all := (Service.pageAliases (entries db d ns) cursor).map (Service.descOf d ns)
    if h : Service.pageBytes all ≤ Service.responseSizeLimit ∧ all.length ≤ Std.Usize.max then
      ok (.Ok (alloc.vec.Vec.from all h.2), db)
    else
      ok (.Ok (alloc.vec.Vec.from (((Service.pageAliases (entries db d ns) cursor).take 1).map
        (Service.descOf d ns)) (by simp only [List.length_map, List.length_take]; scalar_tac)), db),
    ⟨?_, ?_, ?_⟩, ?_⟩
  · intro db d ns cursor v db' h
    simp only at h
    split at h
    · simp at h
    have hp := hokPage db d ns cursor
    dsimp only at hp
    split at h
    · rename_i hfit
      simp only [hfit] at hp
      simp only [Result.ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact hp
    · rename_i hfit
      simp only [hfit] at hp
      simp only [Result.ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact hp
  · intro db d ns cursor r db' e h he hw
    have hex : ∃ e, Service.PhaseErr (legacy db d ns) (dbList db d ns cursor) e := ⟨e, he⟩
    simp only [hex, _root_.dite_true, Result.ok.injEq, Prod.mk.injEq] at h
    rw [phaseErr_unique (Classical.choose_spec hex) he] at h
    exact ⟨e, h.1.symm, hw, rfl⟩
  · intro db d ns cursor r db' h hleg hdb
    have hno : ¬ ∃ e, Service.PhaseErr (legacy db d ns) (dbList db d ns cursor) e := by
      rintro ⟨e, he | ⟨_, he⟩⟩ <;> simp_all
    simp only [hno, ↓reduceDIte] at h
    have hp := hokPage db d ns cursor
    dsimp only at hp
    split at h
    · rename_i hfit
      simp only [hfit] at hp
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      exact ⟨_, h.1.symm, hp⟩
    · rename_i hfit
      simp only [hfit] at hp
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      exact ⟨_, h.1.symm, hp⟩
  · intro db d ns cursor
    dsimp only
    by_cases he : ∃ e, Service.PhaseErr (legacy db d ns) (dbList db d ns cursor) e
    · rw [dite_eq_left he]
      exact ⟨_, _, rfl⟩
    · rw [dite_eq_right he]
      split <;> exact ⟨_, _, rfl⟩

/-- For every observation of walkable errors, classifier, outcomes of the two phases and entries,
a model of `count_key_entries` that returns the error at which the phases stop when there is one
(`PhaseErr`), and otherwise the number of distinct aliases (0 above `i32::MAX`), satisfies the
contract. -/
theorem count_key_entries_satisfiable (walks : anyhow.Error → Prop)
    (root : anyhow.Error → ErrRoot)
    (legacy : database.KeystoreDB →
      android_system_keystore2.aidl.android.system.keystore2.Domain.Domain → Std.I64 →
      Option (core.result.Result Unit anyhow.Error))
    (dbCount : database.KeystoreDB →
      android_system_keystore2.aidl.android.system.keystore2.Domain.Domain → Std.I64 →
      Option (core.result.Result Unit anyhow.Error))
    (entries : database.KeystoreDB →
      android_system_keystore2.aidl.android.system.keystore2.Domain.Domain → Std.I64 →
      List String) :
    ∃ f, Service.CountKeyEntriesAssumption walks root legacy dbCount entries f ∧
      ∀ db d ns, ∃ r db', f db d ns = ok (r, db') := by
  classical
  refine ⟨fun db d ns =>
    if he : ∃ e, Service.PhaseErr (legacy db d ns) (dbCount db d ns) e then
      ok (.Err (Classical.choose he), db)
    else if h : ((entries db d ns).dedup.length : Int) ≤ Std.I32.max then
      ok (.Ok (Std.I32.ofIntCore ((entries db d ns).dedup.length : Int)
        (by constructor <;> scalar_tac)), db)
    else ok (.Ok 0#i32, db), ⟨?_, ?_, ?_⟩, ?_⟩
  · intro db d ns n db' hf hle
    simp only at hf
    split at hf
    · simp at hf
    simp only [Result.ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at hf
    rw [← hf.1, Std.I32.ofInt_val_eq]
  · intro db d ns r db' e h he hw
    have hex : ∃ e, Service.PhaseErr (legacy db d ns) (dbCount db d ns) e := ⟨e, he⟩
    simp only [hex, _root_.dite_true, Result.ok.injEq, Prod.mk.injEq] at h
    rw [phaseErr_unique (Classical.choose_spec hex) he] at h
    exact ⟨e, h.1.symm, hw, rfl⟩
  · intro db d ns r db' hf hleg hdb
    have hno : ¬ ∃ e, Service.PhaseErr (legacy db d ns) (dbCount db d ns) e := by
      rintro ⟨e, he | ⟨_, he⟩⟩ <;> simp_all
    simp only [hno, ↓reduceDIte] at hf
    split at hf
    · rename_i hle
      simp only [Result.ok.injEq, Prod.mk.injEq] at hf
      refine ⟨_, hf.1.symm, fun _ => ?_⟩
      rw [Std.I32.ofInt_val_eq]
    · rename_i hle
      simp only [Result.ok.injEq, Prod.mk.injEq] at hf
      exact ⟨0#i32, hf.1.symm, fun h => (hle h).elim⟩
  · intro db d ns
    dsimp only
    by_cases he : ∃ e, Service.PhaseErr (legacy db d ns) (dbCount db d ns) e
    · rw [dite_eq_left he]
      exact ⟨_, _, rfl⟩
    · rw [dite_eq_right he]
      split <;> exact ⟨_, _, rfl⟩

end Keystore2Verify.WitnessC4

namespace Keystore2Verify.WitnessC5
open Aeneas Aeneas.Std Result keystore2 Keystore2Verify.Externals

/-!
# Models for the key-size cases of the AES-GCM encryption and the contract of
`utils::check_key_permission`

Each statement exhibits a function that satisfies an assumption or a contract, for every value of
the observations it is stated over.
-/

/-- For every observation `ivGen` of the IV generation, the model returns the error
`RandomNumberGenerationFailed` when the IV is not generated, `InvalidKeyLength` for a key of
neither 16 nor 32 bytes, and otherwise vectors of zeros of the lengths that
`EcCrypto.AesGcmEncryptLenAssumption` asks for. So the key-size cases and the length assumption hold
together, and every call that the key-size cases allow to succeed succeeds. -/
theorem aes_gcm_encrypt_key_satisfiable (ivGen : Slice Std.U8 → Slice Std.U8 → Bool) :
    ∃ enc, Utils.AesGcmEncryptKeyAssumption ivGen enc ∧ EcCrypto.AesGcmEncryptLenAssumption enc ∧
      (∀ m k, ∃ r, enc m k = ok r) ∧
      ∀ m k, ivGen m k = true → (k.length = 16 ∨ k.length = 32) → ∃ v, enc m k = ok (.Ok v) := by
  have h16 : 16 ≤ Std.Usize.max := by scalar_tac
  have h12 : 12 ≤ Std.Usize.max := by scalar_tac
  let zs : ∀ n, n ≤ Std.Usize.max → Slice Std.U8 := fun n h =>
    Slice.from (List.replicate n 0#u8) (by simpa using h)
  let zv : ∀ n, n ≤ Std.Usize.max → alloc.vec.Vec Std.U8 := fun n h => ⟨zs n h⟩
  have hzv : ∀ n h, (zv n h).val = List.replicate n 0#u8 := fun _ _ => Slice.from_val _ _
  refine ⟨fun m k =>
    if ivGen m k = true then
      if k.length = 16 ∨ k.length = 32 then
        ok (.Ok (zv m.length m.property, zv 12 h12, zv 16 h16))
      else ok (.Err .InvalidKeyLength)
    else ok (.Err .RandomNumberGenerationFailed), ?_, ?_, ?_, ?_⟩
  · intro m k r h
    refine ⟨fun hg => ?_, fun hg h1 h2 => ?_⟩
    · simp only [hg, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at h
      exact h.symm
    · simp only [hg, h1, h2, or_self, ↓reduceIte, Result.ok.injEq] at h
      exact h.symm
  · intro m k ct iv tag h
    by_cases hg : ivGen m k = true <;> by_cases hk : k.length = 16 ∨ k.length = 32 <;>
      simp only [hg, hk, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq,
        core.result.Result.Ok.injEq, reduceCtorEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp [hzv, Slice.length]
  · intro m k
    by_cases hg : ivGen m k = true <;> by_cases hk : k.length = 16 ∨ k.length = 32 <;>
      simp [hg, hk]
  · intro m k hg hk
    exact ⟨(zv m.length m.property, zv 12 h12, zv 16 h16), by simp only [hg, hk, ↓reduceIte]⟩

/-- The witness uses the observed SYSTEM_ERROR when the Binder SID is absent and forwards
the inner result for a present SID, including failures of that check. -/
theorem check_key_permission_satisfiable (root : anyhow.Error → ErrRoot)
    (system : anyhow.Error) (hsystem : root system = .ks Permission.sysError)
    (uid : utils.AppUid) (sid : Option core.ffi.c_str.CStr)
    (ready : AttestationKeyUtils.PermissionInputsReady) :
    ∃ check, AttestationKeyUtils.CheckKeyPermissionAssumption root uid sid ready check := by
  cases sid with
  | none => exact ⟨fun _ _ _ => ok (.Err system), fun _ _ _ _ => ⟨system, rfl, hsystem⟩⟩
  | some ctx => exact ⟨permission.check_key_permission uid ctx, fun _ _ _ _ => rfl⟩

end Keystore2Verify.WitnessC5

namespace Keystore2Verify.WitnessC7
open Aeneas Aeneas.Std Result keystore2 Keystore2Verify.Externals Keystore2Verify.ExternalsMore

open android_security_metrics.aidl.android.security.metrics in
/-- For every outcome `stat` of the reads (the two sizes of each read that succeeded, `none` for a
failed read), the model returns the atoms `storageAtoms stat`: one atom per successful read, of the
storage type that was read, with its two sizes. -/
theorem pull_storage_stats_satisfiable (stat : Storage.Storage → Option (Std.I32 × Std.I32)) :
    ∃ f : Result (core.result.Result (alloc.vec.Vec MetricsStore.Atom) ErrRoot),
      MetricsStore.PullStorageStatsAssumption stat f ∧ ∃ v, f = ok (.Ok v) := by
  have hl : (MetricsStore.storageAtoms stat).length ≤ Std.Usize.max := by
    have h1 : (MetricsStore.storageAtoms stat).length ≤ 14 := by
      unfold MetricsStore.storageAtoms
      exact (List.length_filterMap_le _ _).trans (by simp [MetricsStore.pulledStorageTypes])
    have : (14 : Nat) ≤ Std.Usize.max := by scalar_tac
    omega
  refine ⟨ok (.Ok (alloc.vec.Vec.from (MetricsStore.storageAtoms stat) hl)), ?_, _, rfl⟩
  intro r hr
  simp only [Result.ok.injEq] at hr
  exact ⟨_, hr.symm, alloc.vec.Vec.from_val _ _⟩

/-- The witness records one predicate call after acquiring the lock. The observation `inserted`
selects a completed insertion or an unwind that drops the box before transfer. A lock failure
drops the original job and leaves the predicate trace empty. -/
theorem queue_if_satisfiable {F : Type} (inst : core.ops.function.FnOnce F async_task.Shelf Unit)
    (locked : AsyncTask.QueueLock) (inserted : async_task.AsyncTask → F → Bool → Bool) :
    ∃ calls q, (∀ self c f hi_prio, AsyncTask.QueueIfAssumption inst locked calls q self c f hi_prio
      (match locked self with
       | some _ => if inserted self f hi_prio then .movedToQueue else .boxedUnwindDropReturned
       | none => .unwindDropReturned)) ∧
      ∀ self c f hi_prio st, locked self = some st →
        q self c f hi_prio = (if inserted self f hi_prio then ok true else fail .panic) := by
  let q : async_task.AsyncTask → async_task.AsyncTask.queue.closure F → F → Bool → Result Bool :=
    fun self c f hi_prio => match locked self with
      | none => fail .panic
      | some st => do
        let r ← (AsyncTask.alwaysTrueCond inst).call_once c st
        if inserted self f hi_prio then ok r else fail .panic
  have hlocked (self c f hi_prio st) (hl : locked self = some st) :
      q self c f hi_prio = (if inserted self f hi_prio then ok true else fail .panic) := by
    simp only [q, hl]
    exact bind_ok true (fun r => if inserted self f hi_prio then ok r else fail .panic)
  refine ⟨fun self _ _ _ => ((locked self).map (fun st => (st, true))).toList, q,
    fun self c f hi_prio => ⟨?_, ?_⟩, hlocked⟩
  · intro r h
    cases hl : locked self with
    | none => simp [q, hl] at h
    | some st =>
      rw [hlocked self c f hi_prio st hl] at h
      cases hi : inserted self f hi_prio with
      | false => simp [hi] at h
      | true =>
        have hr : true = r := by simpa [hi, ok.injEq] using h
        exact ⟨rfl, st, rfl, by simp [hl], rfl, hr.symm⟩
  · intro e _ h
    cases hl : locked self with
    | none =>
      have he : Error.panic = e := by simpa [q, hl, fail.injEq] using h
      exact ⟨he.symm, Or.inl ⟨rfl, rfl, by simp [hl]⟩⟩
    | some st =>
      rw [hlocked self c f hi_prio st hl] at h
      cases hi : inserted self f hi_prio with
      | false =>
        have he : Error.panic = e := by simpa [hi, fail.injEq] using h
        exact ⟨he.symm, Or.inr ⟨Or.inl rfl, st, rfl, by simp [hl], rfl⟩⟩
      | true => simp [hi] at h

/-- `ErrorFromAssumption` holds for every input error type `E` and every classification `wrap` of
its values, with the error type and root classifier of `Externals.anyhow_assumptions_satisfiable`
(`ErrRoot` and `id`), so together with the other assumptions about `anyhow`: the model wraps the
class of the input. -/
theorem error_from_assumption_satisfiable (E : Type) (wrap : E → ErrRoot) :
    ∃ from_ : E → Result ErrRoot, ErrorFromAssumption id wrap from_ :=
  ⟨fun x => ok (wrap x), fun _ => ⟨_, rfl, rfl⟩⟩

/-- The instance of `ErrorFromAssumption` that `Globals.StatusCodeFromSpec` assumes: the input type
is the Binder `StatusCode` and every status code has the class `other`. The model wraps every status
code in an error of the class `other`, with the root classifier of the other assumptions about
`anyhow` (`error_from_assumption_satisfiable`). -/
theorem status_code_from_satisfiable :
    ∃ from_ : binder.StatusCode → Result ErrRoot,
      ErrorFromAssumption id (fun _ => ErrRoot.other) from_ :=
  error_from_assumption_satisfiable binder.StatusCode (fun _ => ErrRoot.other)

end Keystore2Verify.WitnessC7

namespace Keystore2Verify.WitnessC1
open Aeneas Aeneas.Std Result keystore2 Keystore2Verify.Externals

/-!
# A model for the assumption about authenticated decryption in `load_super_key`

The statement exhibits a decryption that satisfies the assumption about the bytes and the errors
of `aes_gcm_decrypt` (`LegacyBlob.AesGcmOpenAssumption`) and, with the same view of a `ZVec`, the
assumption about the length of its plaintext (`EcCrypto.AesGcmDecryptLenAssumption`), for every
function `gcmOpen` whose plaintext is as long as the ciphertext, as that of AES-GCM is. The model of
a `ZVec` is its slice.
-/

/-- The model of `aes_gcm_decrypt`: the plaintext of `gcmOpen`, or `DecryptionFailed`. -/
private def gcmModel
    (gcmOpen : List Std.U8 → List Std.U8 → List Std.U8 → List Std.U8 → Option (List Std.U8))
    (hlen : ∀ k iv c t m, gcmOpen k iv c t = some m → m.length = c.length)
    (data iv tag key : Slice Std.U8) :
    Result (core.result.Result (Slice Std.U8) keystore2_crypto.error.Error) :=
  match h : gcmOpen key.val (iv.val.take 12) data.val tag.val with
  | some m => ok (.Ok (Slice.from m (by rw [hlen _ _ _ _ _ h]; exact data.property)))
  | none => ok (.Err .DecryptionFailed)

theorem aes_gcm_open_satisfiable
    (gcmOpen : List Std.U8 → List Std.U8 → List Std.U8 → List Std.U8 → Option (List Std.U8))
    (hlen : ∀ k iv c t m, gcmOpen k iv c t = some m → m.length = c.length) :
    ∃ dec : Slice Std.U8 → Slice Std.U8 → Slice Std.U8 → Slice Std.U8 →
        Result (core.result.Result (Slice Std.U8) keystore2_crypto.error.Error),
      LegacyBlob.AesGcmOpenAssumption ok gcmOpen dec ∧
      EcCrypto.AesGcmDecryptLenAssumption ok dec ∧
      ∀ data iv tag key, ∃ r, dec data iv tag key = ok r := by
  refine ⟨gcmModel gcmOpen hlen, fun data iv tag key _ _ _ => ⟨fun p hp => ?_, fun e he _ => ?_⟩,
    fun data iv tag key p hp => ?_, ?_⟩
  · unfold gcmModel at hp
    split at hp
    · rename_i m hm
      simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at hp
      subst hp
      exact ⟨_, rfl, by simp only [Slice.from_val]; exact hm⟩
    · simp at hp
  · unfold gcmModel at he
    split at he
    · simp at he
    · rename_i hm
      simp only [Result.ok.injEq, core.result.Result.Err.injEq] at he
      exact Or.inl ⟨he.symm, hm⟩
  · unfold gcmModel at hp
    split at hp
    · rename_i m hm
      simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at hp
      subst hp
      exact ⟨_, rfl, by simp [Slice.length, hlen _ _ _ _ _ hm]⟩
    · simp at hp
  · intro data iv tag key
    unfold gcmModel
    split <;> exact ⟨_, rfl⟩

end Keystore2Verify.WitnessC1

namespace Keystore2Verify.WitnessC6
open Aeneas Aeneas.Std Result keystore2 Keystore2Verify.Externals

/-!
# A model for the assumptions about the password cryptography of the super keys

The statement exhibits functions `hkdf`, `kdf` and `gcmOpen` and models of `derive_key_hkdf`,
`derive_key_pbkdf2`, `aes_gcm_encrypt` and `aes_gcm_decrypt` that satisfy the assumptions about
the four external functions together: the bytes of the derived keys
(`SuperKey.DeriveKeyHkdfAssumption`, `LegacyBlob.DeriveKeyPbkdf2Assumption`), the encryption that
decrypts back to its plaintext (`SuperKey.AesGcmSealAssumption`) with the lengths of its result
(`EcCrypto.AesGcmEncryptLenAssumption`), and the authenticated decryption
(`LegacyBlob.AesGcmOpenAssumption`) with the length of its plaintext
(`EcCrypto.AesGcmDecryptLenAssumption`). The PBKDF2 model rejects invalid lengths in source order.
The other models and valid PBKDF2 inputs return `Ok`. The model of a `ZVec` is its slice. With
`WitnessB7.super_key_contracts_satisfiable`, which holds for every `hkdf`, `kdf` and `gcmOpen`, the
contract of `extract_super_key_from_key_entry` holds jointly with these assumptions.
-/

theorem password_crypto_satisfiable :
    ∃ (hkdf kdf : SuperKey.KdfFn) (gcmOpen : SuperKey.GcmOpenFn)
      (derive pbkdf2 : keystore2_crypto.Password → Slice Std.U8 → Std.Usize →
        Result (core.result.Result (Slice Std.U8) keystore2_crypto.error.Error))
      (enc : Slice Std.U8 → Slice Std.U8 → Result (core.result.Result
        (alloc.vec.Vec Std.U8 × alloc.vec.Vec Std.U8 × alloc.vec.Vec Std.U8)
        keystore2_crypto.error.Error))
      (dec : Slice Std.U8 → Slice Std.U8 → Slice Std.U8 → Slice Std.U8 →
        Result (core.result.Result (Slice Std.U8) keystore2_crypto.error.Error)),
      SuperKey.DeriveKeyHkdfAssumption ok LegacyBlob.PasswordBytes hkdf derive ∧
      LegacyBlob.DeriveKeyPbkdf2Assumption ok LegacyBlob.PasswordBytes kdf pbkdf2 ∧
      SuperKey.AesGcmSealAssumption gcmOpen enc ∧ EcCrypto.AesGcmEncryptLenAssumption enc ∧
      LegacyBlob.AesGcmOpenAssumption ok gcmOpen dec ∧ EcCrypto.AesGcmDecryptLenAssumption ok dec ∧
      (∀ pw salt n, ∃ z, derive pw salt n = ok (.Ok z)) ∧
      (∀ pw salt n, salt.length = 16 → (n.val = 16 ∨ n.val = 32) →
        ∃ z, pbkdf2 pw salt n = ok (.Ok z)) ∧
      (∀ m key, ∃ r, enc m key = ok (.Ok r)) ∧
      (∀ data iv tag key, ∃ p, dec data iv tag key = ok (.Ok p)) := by
  let zeros : keystore2_crypto.Password → Slice Std.U8 → Std.Usize →
      Result (core.result.Result (Slice Std.U8) keystore2_crypto.error.Error) :=
    fun _ _ n => ok (.Ok (Slice.from (List.replicate n.val 0#u8)
      (by simp only [List.length_replicate]; scalar_tac)))
  have hzeros : SuperKey.DeriveKeyHkdfAssumption ok LegacyBlob.PasswordBytes
      (fun _ _ n => List.replicate n 0#u8) zeros := by
    intro pw salt n z hz
    simp only [zeros, Result.ok.injEq, core.result.Result.Ok.injEq] at hz
    subst hz
    exact ⟨_, rfl, by simp [Slice.from_val], fun _ _ => by simp [Slice.from_val]⟩
  refine ⟨fun _ _ n => List.replicate n 0#u8, fun _ _ n => List.replicate n 0#u8,
    fun _ _ c _ => some c, zeros, WitnessB5.checkedPbkdf2 zeros,
    fun m _ => ok (.Ok (alloc.vec.Vec.from m.val m.property,
      alloc.vec.Vec.from (List.replicate 12 0#u8)
        (by simp only [List.length_replicate]; scalar_tac),
      alloc.vec.Vec.from (List.replicate 16 0#u8)
        (by simp only [List.length_replicate]; scalar_tac))),
    fun data _ _ _ => ok (.Ok data), hzeros,
    WitnessB5.checkedPbkdf2_spec _ _ _ _ hzeros (fun _ _ _ _ h => by simp [zeros] at h),
    ?_, ?_, fun data iv tag key _ _ _ => ⟨fun p hp => ?_, fun e he _ => by simp at he⟩, ?_,
    fun _ _ _ => ⟨_, rfl⟩,
    fun _ _ n hs hn => ⟨Slice.from (List.replicate n.val 0#u8)
        (by simp only [List.length_replicate]; scalar_tac),
      by simp [WitnessB5.checkedPbkdf2, hs, hn, zeros]⟩,
    fun _ _ => ⟨_, rfl⟩, fun data _ _ _ => ⟨data, rfl⟩⟩
  · intro m key ct iv tag h
    simp only [Result.ok.injEq, core.result.Result.Ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp [alloc.vec.Vec.from_val]
  · intro m key ct iv tag h
    simp only [Result.ok.injEq, core.result.Result.Ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp [alloc.vec.Vec.from_val, Slice.length]
  · simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at hp
    subst hp
    exact ⟨data, rfl, rfl⟩
  · intro data iv tag key p hp
    simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at hp
    subst hp
    exact ⟨data, rfl, rfl⟩

end Keystore2Verify.WitnessC6
