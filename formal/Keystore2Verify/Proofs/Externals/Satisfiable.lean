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

open Aeneas Aeneas.Std Result keystore2

namespace Keystore2Verify.Externals

/-!
# The laws about external functions can hold together

These are abstract model obligations for the queue, error and byte-reading laws. The queue
statement covers each element type; the error statement chooses one classifier across result
and context types. The crypto length laws are tested together by `ec_crypto_laws_satisfiable`.
Neither module supplies a joint model for all closed contracts on concrete extracted symbols.
Each statement here is proved by an explicit model.
-/

theorem vecdeque_laws_satisfiable (T : Type) :
    ∃ (Q : Type) (view : Q → List T) (new : Result Q) (len : Q → Result Std.Usize)
      (is_empty : Q → Result Bool) (clear : Q → Result Q) (push_back : Q → T → Result Q)
      (split_off : Q → Std.Usize → Result (Q × Q)),
      VecDequeNewLaw view new ∧ VecDequeLenLaw view len ∧ VecDequeIsEmptyLaw view is_empty ∧
      VecDequeClearLaw view clear ∧ VecDequePushBackLaw view push_back ∧
      VecDequeSplitOffLaw view split_off := by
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

theorem anyhow_laws_satisfiable :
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
      ErrorNewLaw root ErrRoot.ks newKs ∧ ErrorNewLaw root ErrRoot.selinux newSel ∧
      ErrorNewLaw root ErrRoot.crypto newCrypto ∧
      ErrorFromLaw root ErrRoot.ks fromKs ∧ ErrorFromLaw root ErrRoot.selinux fromSel ∧
      ErrorFromLaw root ErrRoot.crypto fromCrypto ∧
      ErrorContextLaw root context ∧ ExtContextErrorLaw root extError ∧
      ExtContextBlanketLaw root ErrRoot.ks extKs ∧
      ExtContextBlanketLaw root ErrRoot.selinux extSel ∧
      ExtContextBlanketLaw root ErrRoot.crypto extCrypto ∧
      ResultContextLaw root root resAny ∧ ResultContextLaw ErrRoot.ks root resKs ∧
      ResultContextLaw ErrRoot.selinux root resSel ∧
      ResultContextLaw ErrRoot.crypto root resCrypto := by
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

theorem std_laws_satisfiable :
    ∃ (u32 : Array Std.U8 4#usize → Result Std.U32) (i32 : Array Std.U8 4#usize → Result Std.I32)
      (i64 : Array Std.U8 8#usize → Result Std.I64),
      FromNeBytesLaw 4#usize (fun x => x.bv) u32 ∧ FromNeBytesLaw 4#usize (fun x => x.bv) i32 ∧
      FromNeBytesLaw 8#usize (fun x => x.bv) i64 := by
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

theorem string_laws_satisfiable :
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

theorem io_root_satisfiable : ∃ rootIo : core.io.error.Error → ErrRoot, IoRootSpec rootIo :=
  ⟨fun _ => .other, fun _ _ => rfl⟩

theorem context_laws_satisfiable (T E C O : Type) (rootE : E → ErrRoot) (obsE : E → O) :
    ∃ (Err : Type) (root : Err → ErrRoot) (obs : Err → O)
      (ctx : core.result.Result T E → C → Result (core.result.Result T Err)),
      ResultContextLaw rootE root ctx ∧ ResultContextObsAssumption obsE obs ctx :=
  ⟨ErrRoot × O, Prod.fst, Prod.snd, fun r _ => match r with
      | .Ok v => ok (.Ok v)
      | .Err x => ok (.Err (rootE x, obsE x)),
    ⟨fun _ _ => rfl, fun _ _ => ⟨_, rfl, rfl⟩⟩, fun _ _ => rfl, fun _ _ => ⟨_, rfl, rfl⟩⟩

theorem format_err_satisfiable :
    ∃ (Err : Type) (root : Err → ErrRoot) (format_err : core.fmt.Arguments → Result Err),
      ∀ site, AnyhowFormatErrAssumption root format_err site :=
  ⟨ErrRoot, id, fun _ => ok .other, fun _ => ⟨_, rfl, rfl⟩⟩

theorem aidl_const_satisfiable (α : Type) (v : α) : ∃ c, AidlConstAssumption c v :=
  ⟨ok v, rfl⟩

theorem option_helpers_satisfiable (T U F : Type) [DropSafe U] [DropSafe F]
    (inst : core.ops.function.FnOnce F T (Option U)) (call_once : F → T → Result U) :
    (∃ and_then, OptionAndThenAssumption inst and_then) ∧
      ∃ map_or, MetricsStore.OptionMapOrAssumption call_once map_or :=
  ⟨⟨fun o f => match o with
      | none => ok none
      | some x => inst.call_once f x, fun _ => rfl, fun _ _ => rfl⟩,
    ⟨fun o d f => match o with
      | none => ok d
      | some x => call_once f x, fun _ _ => rfl, fun _ _ _ => rfl⟩⟩

theorem hash_map_laws_satisfiable (K V S : Type) (seed : Result S) :
    ∃ (M : Type) (ents : M → List (K × V)) (insert : M → K → V → Result (Option V × M))
      (mk : Result M),
      Globals.HashMapInsertAssumption ents insert ∧
        Globals.HashMapEmptyAssumption ents seed mk := by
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

theorem meta_map_laws_satisfiable (V S : Type) (seed : Result S) :
    ∃ (M : Type) (view : M → Std.I64 → Option V)
      (insert : M → Std.I64 → V → Result (Option V × M)) (default : Result M),
      Database.HashMapInsertAssumption view insert ∧
      Database.HashMapDefaultAssumption view seed default := by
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

theorem strong_clone_satisfiable (H β : Type) (proxy : H → Prop) (ident : H → β) :
    ∃ clone, Globals.StrongCloneAssumption proxy ident clone :=
  ⟨fun d => ok d, fun d hd => ⟨d, rfl, hd, rfl⟩⟩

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
  exact ⟨any, key, key⟩

theorem system_time_laws_satisfiable (lo hi : Int) :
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

theorem with_context_satisfiable (T E F C : Type) (rootE : E → ErrRoot)
    (callOnce : F → Result C) :
    ∃ (Err : Type) (root : Err → ErrRoot)
      (ctx : core.result.Result T E → F → Result (core.result.Result T Err)),
      Database.WithContextAssumption rootE root ctx callOnce := by
  refine ⟨ErrRoot, id, fun r f => match r with
      | .Ok v => ok (.Ok v)
      | .Err x => do let _ ← callOnce f; ok (.Err (rootE x)), fun _ _ => rfl, ?_, ?_⟩
  · intro x f c hc
    exact ⟨_, by simp [hc], rfl⟩
  · intro x f err hc
    simp [hc]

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

theorem flat_map_next_satisfiable (A U F B : Type) (call : F → A → Result (U × F))
    (innerNext : U → Result (Option B × U)) :
    ∃ (M : Type) (src : M → alloc.vec.into_iter.IntoIter A) (fn : M → F) (front : M → Option U)
      (valid : M → Prop) (next : M → Result (Option B × M)),
      Utils.FlatMapNextAssumption src fn front valid call innerNext next := by
  refine ⟨alloc.vec.into_iter.IntoIter A × F × Option U, fun m => m.1, fun m => m.2.1,
    fun m => m.2.2, fun m => m.2.2 = none ∧ m.1.val = [], fun m => ok (none, m), ?_⟩
  · intro m hm
    have hnext : alloc.vec.into_iter.IteratorIntoIter.next m.1 = ok (none, m.1) := by
      unfold alloc.vec.into_iter.IteratorIntoIter.next
      split <;> simp_all
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j hj; simp_all
    · intro j hj; simp_all
    · intro j err hj; simp_all
    · intro _ i' hi
      rw [hnext] at hi
      simp only [ok.injEq, Prod.mk.injEq, true_and] at hi
      exact ⟨m, rfl, hi, rfl, hm.1, hm⟩
    · intro _ x i' err hi; rw [hnext] at hi; simp at hi
    · intro _ x i' hi; rw [hnext] at hi; simp at hi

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
    then ok (some (Slice.from (bytes os) h.2)) else ok none, fun os => ⟨?_, ?_⟩⟩
  · intro hv hl
    exact ⟨Slice.from (bytes os) hl, by simp [hv, hl], Slice.from_val _ _⟩
  · intro hv
    simp [hv]

theorem path_laws_satisfiable :
    ∃ (P B : Type) (pview : P → List Std.U8) (view : B → List Std.U8) (own : P → Result B)
      (deref : B → Result P) (lossy : P → Result (alloc.borrow.Cow Str String))
      (cowDeref : alloc.borrow.Cow Str String → Result Str),
      LegacyBlob.PathToPathBufAssumption pview view own ∧
      LegacyBlob.PathBufDerefAssumption pview view deref ∧
      LegacyBlob.PathToStringLossyAssumption pview lossy ∧
      LegacyBlob.CowStrDerefAssumption cowDeref := by
  classical
  refine ⟨List Std.U8, List Std.U8, id, id, fun p => ok p, fun b => ok b,
    fun p => if h : LegacyBlob.ValidUtf8 p ∧ p.length ≤ Std.Usize.max
      then ok (.Borrowed (Slice.from p h.2)) else ok (.Owned ""),
    fun c => match c with
      | .Borrowed t => ok t
      | .Owned s => if h : (utf8Bytes s).length ≤ Std.Usize.max
          then ok (Slice.from (utf8Bytes s) h) else fail .panic,
    fun p => ⟨p, rfl, rfl⟩, fun b => ⟨b, rfl, rfl⟩, fun p => ⟨?_, ?_⟩, fun _ => rfl, ?_⟩
  · intro hv hl
    simp only [id] at hv hl
    exact ⟨Slice.from p hl, by simp [hv, hl], Slice.from_val _ _⟩
  · intro hv
    simp only [id] at hv
    exact ⟨"", by simp [hv]⟩
  · intro s h
    exact ⟨Slice.from (utf8Bytes s) h, by simp [h], Slice.from_val _ _⟩

theorem cstring_laws_satisfiable :
    ∃ (S C : Type) (sBytes : S → List Std.U8) (cBytes : C → List Std.U8) (deref : S → Result C)
      (as_deref : Option S → Result (Option C)),
      Error.CStringDerefAssumption sBytes cBytes deref ∧ Error.AsDerefAssumption deref as_deref :=
  ⟨List Std.U8, List Std.U8, id, id, fun x => ok x, fun o => match o with
      | none => ok none
      | some x => ok (some x),
    fun x => ⟨x, rfl, rfl⟩, rfl, fun x y h => by simp only [ok.injEq] at h; subst h; rfl⟩

theorem container_laws_satisfiable (T S E : Type) (seed : Result S) :
    (∃ (inner : T → T) (new : T → Result T), ContainerNewAssumption inner new) ∧
      (∀ dflt : Result T, ∃ (inner : T → T) (mk : Result T),
        ContainerDefaultAssumption inner dflt mk) ∧
      ∃ (elems : List E → List E) (mk : Result (List E)),
        Enforcements.HashSetDefaultAssumption elems seed mk :=
  ⟨⟨id, ok, fun v => ⟨v, rfl, rfl⟩⟩,
   fun dflt => ⟨id, dflt, fun v h => ⟨v, h, rfl⟩⟩,
   ⟨id, ok [], fun _ => ⟨[], rfl, rfl⟩⟩⟩

theorem aidl_enum_traits_satisfiable :
    (∃ eq, AidlEqAssumption eq) ∧ (∃ clone, AidlCloneAssumption clone) ∧
      ∃ cmp, AidlCmpAssumption cmp :=
  ⟨⟨fun a b => ok (decide (a = b)), fun a b => ⟨decide (a = b), rfl, decide_eq_true_iff⟩⟩,
   ⟨ok, fun _ => rfl⟩, ⟨fun a b => ok (compare a.val b.val), fun _ _ => rfl⟩⟩

end Keystore2Verify.WitnessB2
