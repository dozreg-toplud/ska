import lemmas.Ska.OptTrimSim

/-!
# (BR): the bracket up to the keys that are not count-safe (track OPT, run three)

The plain bracket `TrimBr` is false at the join of a deferred `%mean` of `+soft-emit`; `TrimBrE E` (the hint ops
of the keys of `E` read as frames without key) is what the simulation of `+trim-trace-hints` needs, for any `E`
of keys the pass keeps (`trim_keepsE`, `lemmas/Ska/OptTrimSim.lean`).  This file gives a set that does not depend
on the walk of the pass:

* `cntOp`, `cntBody`, **`CntBr k bl`**: key `k` is COUNT-SAFE: a number of its open frames per block, `0` at
  block `0`, a push adds one, a pop takes one and never finds `0`, every way into a block brings the same
  number, and the number is `0` at every op that can crash and at every end that is not quiet.
* **`BrU bl`**: the trace hints are bracketed up to a set of keys none of which is count-safe.
* **`trimWalk_cnt`** (the one walk fact; it is what the sixth Hoon round bought): a key the walk of
  `+trim-trace-hints` leaves safe is count-safe, with the counts of the walk itself.  A key whose counts
  differ on two ways into a block is marked by the join rule (`Uns.rule`), a key popped at count `0` by the second
  line (`Uns.put` in `trimBody`), a key open at an op or an end that can crash by `Uns.add`.

WHY THE CRASH CLAUSES ARE IN `CntBr` (and not the counts alone): the passes of `+optimize-once` must keep "not
count-safe" (`lemmas/Ska/OptCntBack.lean`), and with the counts alone `+remove-useless-branching` does not.
THE COUNTEREXAMPLE (one blob at two labels, two counts): block `0` ends in a branch to `P` and `Q`; `P` pushes the
key and ends in a branch to `C1` and `D`; `Q` pushes nothing and ends in a branch to `C2` and `D`; `C1`, `C2`,
`D` are one blob, an empty body with an end that leaves the function.  The key comes to `D` with the counts 1
and 0, so it is not count-consistent.  The pass turns the two branches into hops to `C1` and to `C2`, `D` is not
reached, and every block has one count.  With the clauses the key is not count-safe before (count 1 at an end
that is not quiet, on the way through `P`) and not after (the same at `C1`): two blocks that are one blob have
one count, since the count behind the body is that of the next block, or `0` at an end that is not quiet, and a
body takes two counts to two counts (`cntBody_inj`).
* **`trim_keeps_brU`**: under `BrU`, `+trim-trace-hints` keeps the code.  No premise.

Rows (EXECUTED 2026-12-23, real Hoon in `nct`, a copy of `+optimize-once` with six check points per round, on set
m4, the six wide sets and set S: 2,258 n-ary and 377 mono straights; the other 18 recorded sets have no deferred
`%mean` join and were not run): the bracket up to the keys that are not count-CONSISTENT (the counts alone) 0
false at every point; every such key is marked by the rule or popped at count `0`.  A key that is not
count-consistent is not count-safe, so `BrU` holds wherever those rows hold.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Opt

open Nock

variable {Map : Type → Type} [HoonMap Map]

/-- The count of the open frames of key `k` over one op; `none` at a pop that finds no frame, and at an op that
can crash while a frame of the key is open (`notCrashing`, the walk's test). -/
def cntOp (k : TKey) (n : Nat) (op : Pole) : Option Nat :=
  match traceKey op with
  | some (true, k') => if k' = k then some (n + 1) else some n
  | some (false, k') => if k' = k then (if n = 0 then none else some (n - 1)) else some n
  | none => if notCrashing op = true ∨ n = 0 then some n else none

/-- `cntOp` along a body. -/
def cntBody (k : TKey) : Nat → List Pole → Option Nat
  | n, [] => some n
  | n, op :: l => (cntOp k n op).bind fun n' => cntBody k n' l

/-- **Key `k` is count-safe**: a count of its open frames at the start of every reachable block, `0` at block `0`,
that the body takes to the count of every jump target, with no pop at count `0`, no op that can crash at a
positive count, and count `0` at an end that is not quiet (`finQuiet`: an end that can crash or leave the
function).  It is what the walk of `+trim-trace-hints` checks of a key, read without the walk. -/
def CntBr (k : TKey) (bl : Map Blob) : Prop :=
  ∃ N : Nat → Nat, N 0 = 0 ∧ ∀ o b, Reach bl o → HoonMap.get bl o = some b →
    ∃ n, cntBody k (N o) b.body = some n ∧ (∀ j ∈ getJmps b.fin, N j.there = n) ∧
      (finQuiet b.fin = false → n = 0)

/-- **The trace hints are bracketed up to keys that are not count-safe.** -/
def BrU (bl : Map Blob) : Prop := ∃ E K, TrimBrE E bl K ∧ ∀ k, E k = true → ¬ CntBr k bl

/-- The plain bracket is the instance at no key. -/
theorem brU_of_trimBr {bl : Map Blob} (h : ∃ K, TrimBr bl K) : BrU bl :=
  let ⟨K, hK⟩ := h
  ⟨fun _ => false, K, trimBrE_false.mpr hK, fun _ h => by cases h⟩

/-! ## The body -/

theorem trimBody_none {op : Pole} (l : List Pole) (opn : Cnt) (uns : Uns) (e : traceKey op = none) :
    trimBody (op :: l) opn uns =
      if notCrashing op then trimBody l opn uns else trimBody l opn (uns.add opn) := by
  simp only [trimBody, e]

theorem trimBody_push {op : Pole} {k' : TKey} (l : List Pole) (opn : Cnt) (uns : Uns)
    (e : traceKey op = some (true, k')) :
    trimBody (op :: l) opn uns = trimBody l (opn.set k' (opn k' + 1)) uns := by
  simp only [trimBody, e]

theorem trimBody_pop {op : Pole} {k' : TKey} (l : List Pole) (opn : Cnt) (uns : Uns)
    (e : traceKey op = some (false, k')) :
    trimBody (op :: l) opn uns =
      trimBody l (if opn k' ≤ 1 then opn.set k' 0 else opn.set k' (opn k' - 1))
        (if opn k' = 0 then uns.put k' else uns) := by
  simp only [trimBody, e]

theorem trimBody_uns_false {l : List Pole} {opn : Cnt} {uns : Uns} {k : TKey}
    (h : (trimBody l opn uns).2 k = false) : uns k = false := by
  cases hu : uns k with
  | false => rfl
  | true => rw [trimBody_uns_mono l opn uns k hu] at h; cases h

/-- **A key the walk of a body leaves safe is counted by it**: from the count of the key at the start, `cntBody`
gives its count at the end (no pop at count `0`: the second line would mark the key). -/
theorem trimBody_cnt {k : TKey} : ∀ (l : List Pole) (opn : Cnt) (uns : Uns),
    (trimBody l opn uns).2 k = false → cntBody k (opn k) l = some ((trimBody l opn uns).1 k)
  | [], opn, uns, _ => rfl
  | op :: l, opn, uns, h => by
    cases e : traceKey op with
    | none =>
      rw [trimBody_none l opn uns e] at h ⊢
      by_cases hn : notCrashing op = true
      · have hc : cntOp k (opn k) op = some (opn k) := by simp [cntOp, e, hn]
        rw [if_pos hn] at h ⊢
        simp only [cntBody, hc, Option.bind_some]
        exact trimBody_cnt l opn uns h
      · rw [if_neg hn] at h ⊢
        have hu := trimBody_uns_false h
        have h0 : opn k = 0 := by
          simp only [Uns.add, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hu; omega
        have hc : cntOp k (opn k) op = some (opn k) := by simp [cntOp, e, h0]
        simp only [cntBody, hc, Option.bind_some]
        exact trimBody_cnt l opn _ h
    | some p =>
      obtain ⟨b, k'⟩ := p
      cases b with
      | true =>
        rw [trimBody_push l opn uns e] at h ⊢
        have ih := trimBody_cnt l _ uns h
        by_cases hk : k' = k
        · subst hk
          have hc : cntOp k' (opn k') op = some (opn k' + 1) := by simp only [cntOp, e, if_true]
          have hs : (opn.set k' (opn k' + 1)) k' = opn k' + 1 := by simp [Cnt.set]
          simp only [cntBody, hc, Option.bind_some]
          rw [hs] at ih; exact ih
        · have hc : cntOp k (opn k) op = some (opn k) := by simp only [cntOp, e, if_neg hk]
          have hs : (opn.set k' (opn k' + 1)) k = opn k := by
            simp only [Cnt.set, if_neg (fun e' : k = k' => hk e'.symm)]
          simp only [cntBody, hc, Option.bind_some]
          rw [hs] at ih; exact ih
      | false =>
        rw [trimBody_pop l opn uns e] at h ⊢
        have ih := trimBody_cnt l _ _ h
        have hu := trimBody_uns_false h
        by_cases hk : k' = k
        · subst hk
          have h0 : opn k' ≠ 0 := fun h0 => by rw [if_pos h0] at hu; simp [Uns.put] at hu
          have hc : cntOp k' (opn k') op = some (opn k' - 1) := by simp only [cntOp, e, if_true, if_neg h0]
          have hs : (if opn k' ≤ 1 then opn.set k' 0 else opn.set k' (opn k' - 1)) k' = opn k' - 1 := by
            split
            · simp [Cnt.set]; omega
            · simp [Cnt.set]
          simp only [cntBody, hc, Option.bind_some]
          rw [hs] at ih; exact ih
        · have hc : cntOp k (opn k) op = some (opn k) := by simp only [cntOp, e, if_neg hk]
          have hs : (if opn k' ≤ 1 then opn.set k' 0 else opn.set k' (opn k' - 1)) k = opn k := by
            split <;> simp only [Cnt.set, if_neg (fun e' : k = k' => hk e'.symm)]
          simp only [cntBody, hc, Option.bind_some]
          rw [hs] at ih; exact ih

/-! ## The walk -/

/-- The walk only adds to the unsafe keys. -/
theorem trimWalk_uns_false {bl : Map Blob} {rev : Map (List Nat)} {k : TKey} :
    ∀ (l : List Nat) (out : Map Cnt) (uns uf : Uns), trimWalk bl rev l out uns = some uf → uf k = false →
      uns k = false
  | [], out, uns, uf, h, hk => by
    simp only [trimWalk, Option.some.injEq] at h
    rw [h]; exact hk
  | o :: l, out, uns, uf, h, hk => by
    simp only [trimWalk, Option.bind_eq_some_iff] at h
    obtain ⟨b, hb, h⟩ := h
    have h1 := trimWalk_uns_false l _ _ uf h hk
    have h2 : (trimBody b.body (trimOpen rev out o) (uns.rule (trimPre rev out o) (trimOpen rev out o))).2 k
        = false := by
      by_cases hq : finQuiet b.fin = true
      · rw [if_pos hq] at h1; exact h1
      · rw [if_neg hq] at h1
        simp only [Uns.add, Bool.or_eq_false_iff] at h1
        exact h1.1
    have h3 := trimBody_uns_false h2
    cases hu : uns k with
    | false => rfl
    | true => rw [Uns.rule_mono _ _ hu] at h3; cases h3

/-- With no `out` anywhere, the counts at a block's start are `0`. -/
theorem trimOpen_none {rev : Map (List Nat)} {out : Map Cnt} (h : ∀ p, HoonMap.get out p = none) (o : Nat)
    (k : TKey) : trimOpen rev out o k = 0 := by
  have key : ∀ (l : List Nat) (acc : Cnt), acc k = 0 →
      (l.foldl (fun acc p => acc.join ((HoonMap.get out p).getD Cnt.empty)) acc) k = 0 := by
    intro l
    induction l with
    | nil => intro acc ha; exact ha
    | cons q l ih =>
      intro acc ha
      simp only [List.foldl_cons]
      exact ih _ (by simp [Cnt.join, h q, Cnt.empty, ha])
  exact key _ _ rfl

/-- The invariant of the walk for a key that stays safe: the counts of the key at the start (`N`) and the end
(`M`) of every walked block. -/
def CInv (bl : Map Blob) (k : TKey) (pre : List Nat) (out : Map Cnt) (N M : Nat → Nat) : Prop :=
  (∀ p, p ∉ pre → HoonMap.get out p = none) ∧
  (∀ p ∈ pre, ∀ b, HoonMap.get bl p = some b →
    ∃ c, HoonMap.get out p = some c ∧ c k = M p ∧ cntBody k (N p) b.body = some (M p) ∧
      (finQuiet b.fin = false → M p = 0)) ∧
  (∀ (i i' q o : Nat), i < i' → pre[i]? = some q → pre[i']? = some o → ∀ bq, HoonMap.get bl q = some bq →
    ∀ j ∈ getJmps bq.fin, j.there = o → N o = M q) ∧
  (∀ o, pre.head? = some o → N o = 0)

/-- **The walk, for a key it leaves safe**, from a prefix with the invariant. -/
theorem trimWalk_cntInv {bl : Map Blob} {rev : Map (List Nat)} {k : TKey} :
    ∀ (l pre : List Nat) (out : Map Cnt) (uns uf : Uns) (N M : Nat → Nat), (pre ++ l).Nodup →
    (∀ o b j, o ∈ pre ++ l → HoonMap.get bl o = some b → j ∈ getJmps b.fin → o ∈ getJa rev j.there) →
    trimWalk bl rev l out uns = some uf → uf k = false → CInv bl k pre out N M →
    ∃ out' N' M', CInv bl k (pre ++ l) out' N' M'
  | [], pre, out, uns, uf, N, M, _, _, _, _, hI => ⟨out, N, M, by rw [List.append_nil]; exact hI⟩
  | o :: l, pre, out, uns, uf, N, M, hnd, hrev, h, hk, hI => by
    simp only [trimWalk, Option.bind_eq_some_iff] at h
    obtain ⟨b, hb, h⟩ := h
    have hop : o ∉ pre := fun h => (List.nodup_append.mp hnd).2.2 o h o List.mem_cons_self rfl
    -- the key is safe behind this block
    have hu' := trimWalk_uns_false l _ _ uf h hk
    have h2 : (trimBody b.body (trimOpen rev out o) (uns.rule (trimPre rev out o) (trimOpen rev out o))).2 k
        = false := by
      by_cases hq : finQuiet b.fin = true
      · rw [if_pos hq] at hu'; exact hu'
      · rw [if_neg hq] at hu'
        simp only [Uns.add, Bool.or_eq_false_iff] at hu'
        exact hu'.1
    have h2q : finQuiet b.fin = false →
        (trimBody b.body (trimOpen rev out o) (uns.rule (trimPre rev out o) (trimOpen rev out o))).1 k = 0 := by
      intro hq
      rw [if_neg (by rw [hq]; simp)] at hu'
      simp only [Uns.add, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hu'
      omega
    have h3 := trimBody_uns_false h2
    have hrule : trimOpen rev out o k = 0 ∨ ∀ m ∈ trimPre rev out o, m k = trimOpen rev out o k := by
      simp only [Uns.rule, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not,
        Bool.not_eq_false', List.all_eq_true, decide_eq_true_eq] at h3
      rcases h3.2 with h4 | h4
      · exact Or.inl (by omega)
      · exact Or.inr h4
    obtain ⟨hI1, hI2, hI3, hI4⟩ := hI
    have hnd' : ((pre ++ [o]) ++ l).Nodup := by rw [List.append_assoc]; exact hnd
    have hrev' : ∀ o' b j, o' ∈ (pre ++ [o]) ++ l → HoonMap.get bl o' = some b → j ∈ getJmps b.fin →
        o' ∈ getJa rev j.there := fun o' b j h => hrev o' b j (by rw [List.append_assoc] at h; exact h)
    have hC : CInv bl k (pre ++ [o])
        (HoonMap.put out o
          (trimBody b.body (trimOpen rev out o) (uns.rule (trimPre rev out o) (trimOpen rev out o))).1)
        (fun x => if x = o then trimOpen rev out o k else N x)
        (fun x => if x = o then
          (trimBody b.body (trimOpen rev out o) (uns.rule (trimPre rev out o) (trimOpen rev out o))).1 k
          else M x) := by
      refine ⟨fun p hp => ?_, fun p hp bp hbp => ?_, fun i i' q o' hlt hq ho' bq hbq j hj hjo => ?_, fun o0 h0 => ?_⟩
      · have hpo : p ≠ o := fun e => hp (by simp [e])
        rw [HoonMap.get_put, if_neg hpo]
        exact hI1 p fun h => hp (List.mem_append_left _ h)
      · rcases List.mem_append.mp hp with hp | hp
        · have hpo : p ≠ o := fun e => hop (e ▸ hp)
          obtain ⟨c, hc, hck, hcb⟩ := hI2 p hp bp hbp
          exact ⟨c, by rw [HoonMap.get_put, if_neg hpo]; exact hc, by simp only [if_neg hpo]; exact hck,
            by simp only [if_neg hpo]; exact hcb⟩
        · simp only [List.mem_singleton] at hp
          subst hp
          rw [hb] at hbp; cases hbp
          exact ⟨_, by rw [HoonMap.get_put, if_pos rfl], by simp only [if_true],
            by simp only [if_true]; exact ⟨trimBody_cnt _ _ _ h2, h2q⟩⟩
      · have hi' : i' < (pre ++ [o]).length := (List.getElem?_eq_some_iff.mp ho').1
        simp only [List.length_append, List.length_singleton] at hi'
        by_cases hin : i' < pre.length
        · rw [List.getElem?_append_left hin] at ho'
          rw [List.getElem?_append_left (by omega)] at hq
          have hqo : q ≠ o := fun e => hop (e ▸ List.mem_of_getElem? hq)
          have hoo : o' ≠ o := fun e => hop (e ▸ List.mem_of_getElem? ho')
          simp only [if_neg hqo, if_neg hoo]
          exact hI3 i i' q o' hlt hq ho' bq hbq j hj hjo
        · have hie : i' = pre.length := by omega
          subst hie
          rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at ho'
          simp only [List.getElem?_cons_zero, Option.some.injEq] at ho'
          subst ho'
          rw [List.getElem?_append_left hlt] at hq
          have hqm : q ∈ pre := List.mem_of_getElem? hq
          have hqo : q ≠ o := fun e => hop (e ▸ hqm)
          simp only [if_true, if_neg hqo]
          obtain ⟨c, hc, hck, -⟩ := hI2 q hqm bq hbq
          have hqr : q ∈ getJa rev o := by
            have := hrev q bq j (List.mem_append_left _ hqm) hbq hj
            rw [hjo] at this; exact this
          have hle : c k ≤ trimOpen rev out o k := trimOpen_fold_mem out hc _ _ hqr k
          rw [← hck]
          rcases hrule with h0 | hall
          · omega
          · exact (hall c (List.mem_map.mpr ⟨q, hqr, by rw [hc]; rfl⟩)).symm
      · cases pre with
        | nil =>
          simp only [List.nil_append, List.head?_cons, Option.some.injEq] at h0
          subst h0
          simp only [if_true]
          exact trimOpen_none (fun p => hI1 p List.not_mem_nil) _ k
        | cons a pre' =>
          simp only [List.cons_append, List.head?_cons, Option.some.injEq] at h0
          subst h0
          have hao : a ≠ o := fun e => hop (e ▸ List.mem_cons_self)
          simp only [if_neg hao]
          exact hI4 a rfl
    obtain ⟨out', N', M', hF⟩ := trimWalk_cntInv l (pre ++ [o]) _ _ uf _ _ hnd' hrev' h hk hC
    exact ⟨out', N', M', by rw [List.append_assoc] at hF; exact hF⟩

/-- **THE WALK FACT: a key the walk of `+trim-trace-hints` leaves safe is count-safe.**  So a key that is
not count-safe is unsafe after the walk (marked by the join rule or popped at count `0`). -/
theorem trimWalk_cnt {bl : Map Blob} {rev : Map (List Nat)} {topo : List Nat} {uf : Uns} {k : TKey}
    (ht : TopoOK bl topo)
    (hrev : ∀ o b j, o ∈ topo → HoonMap.get bl o = some b → j ∈ getJmps b.fin → o ∈ getJa rev j.there)
    (h : trimWalk bl rev topo HoonMap.empty (fun _ => false) = some uf) (hk : uf k = false) : CntBr k bl := by
  obtain ⟨out', N, M, -, hI2, hI3, hI4⟩ := trimWalk_cntInv (k := k) topo [] HoonMap.empty _ uf (fun _ => 0)
    (fun _ => 0) ht.1 hrev h hk
    ⟨fun p _ => HoonMap.get_empty p, fun p hp => absurd hp List.not_mem_nil,
      fun i i' q o _ hq => by simp at hq, fun o h => by simp at h⟩
  simp only [List.nil_append] at hI2 hI3 hI4
  refine ⟨N, hI4 0 ht.2.1, fun o b hr hb => ?_⟩
  have hm := ht.2.2.2.1 o hr
  obtain ⟨c, -, -, hcb, hq⟩ := hI2 o hm b hb
  refine ⟨M o, hcb, fun j hj => ?_, hq⟩
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hm
  obtain ⟨i', hlt, hi'⟩ := ht.2.2.2.2 i o b j hi hb hj
  exact hI3 i i' o j.there hlt hi hi' b hb j hj rfl

section
variable [MapKeys Map]

/-- **`+trim-trace-hints` keeps the code under `BrU`**: the keys of the bracket's set are not count-safe, so
the walk marks them (`trimWalk_cnt`) and the pass keeps them (`trim_keepsE`). -/
theorem trim_keeps_brU' {c : Straight Map} {topo : List Nat} {rev : Map (List Nat)} {bl' : Map Blob}
    (hb : BrU c.blocks) (ht : TopoOK c.blocks topo)
    (hrev : ∀ o b j, o ∈ topo → HoonMap.get c.blocks o = some b → j ∈ getJmps b.fin → o ∈ getJa rev j.there)
    (h : trimTraceHints c.blocks topo rev = some bl') : Keeps c (withBlocks c bl') := by
  obtain ⟨E, K, TB, hE⟩ := hb
  refine trim_keepsE c ht hrev TB (fun uf hu k hk => ?_) h
  cases hf : uf k with
  | true => exact Or.inl rfl
  | false => exact absurd (trimWalk_cnt ht hrev hu hf) (hE k hk)

/-- `trim_keeps_brU'` at the `+rev-cfg` of the blocks. -/
theorem trim_keeps_brU {c : Straight Map} {topo : List Nat} {bl' : Map Blob} (hb : BrU c.blocks)
    (ht : TopoOK c.blocks topo) (h : trimTraceHints c.blocks topo (revCfg c.blocks topo) = some bl') :
    Keeps c (withBlocks c bl') :=
  trim_keeps_brU' hb ht (fun _ _ _ ho hb hj => revCfg_mem ho hb hj) h

end

end Opt
end SkaModel
end Formalization

#check @Formalization.SkaModel.Opt.trimWalk_cnt
#check @Formalization.SkaModel.Opt.trim_keeps_brU
#print axioms Formalization.SkaModel.Opt.trimWalk_cnt
#print axioms Formalization.SkaModel.Opt.trim_keeps_brU
