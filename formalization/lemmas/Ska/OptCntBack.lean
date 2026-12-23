import lemmas.Ska.OptTrimCnt
import lemmas.Ska.OptTrimBr
import lemmas.Ska.OptKidHops

/-!
# (BR): the passes of `+optimize-once` keep "not count-safe" (track OPT, run three)

`BrU` (`lemmas/Ska/OptTrimCnt.lean`) is the bracket of the trace hints up to a set of keys none of which is
count-safe (`CntBr`).  A pass keeps its second clause when count-safety goes BACKWARD through it: a key that is
count-safe in the code after was count-safe in the code before.  This file proves that for the five passes of
`+optimize-once` other than `+alias`:

* `dead_cntBack` (`+remove-dead-code`: the ops it drops count nothing and cannot crash),
* `trim_cntBack` (`+trim-trace-hints`: a key it keeps has all its ops; a key it leaves safe is count-safe by the
  walk fact `trimWalk_cnt`),
* `rub_cntBack` (`+remove-useless-branching`: the label it stops going to holds the blob of the label it keeps,
  and two labels with one blob have one count, `cntBr_twin`; the `%lob` it puts for a `%brn` asks count `0` as
  the end did),
* `mid_cntBack` (`+remove-empty-middle`: an empty block that is skipped has the count of where it leads),
* `hops_cntBack` (`+remove-hops`: a block merged into a chain has the count at its place in the merged body).

The tool is `cntBr_of_rel`: counts given as a relation that is single-valued on the reachable blocks.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace Opt

open Nock

variable {Map : Type → Type} [HoonMap Map]

/-! ## The count along a body -/

theorem cntBody_append (k : TKey) : ∀ (l1 l2 : List Pole) (n : Nat),
    cntBody k n (l1 ++ l2) = (cntBody k n l1).bind fun n' => cntBody k n' l2
  | [], _, _ => rfl
  | op :: l1, l2, n => by
    simp only [List.cons_append, cntBody]
    cases cntOp k n op with
    | none => rfl
    | some n' => simp only [Option.bind_some]; exact cntBody_append k l1 l2 n'

/-- An op that counts nothing: no trace hint, and it cannot crash. -/
def CntFree (op : Pole) : Prop := traceKey op = none ∧ notCrashing op = true

theorem cntOp_free {k : TKey} {n : Nat} {op : Pole} (h : CntFree op) : cntOp k n op = some n := by
  simp [cntOp, h.1, h.2]

theorem cntBody_free {k : TKey} : ∀ (l : List Pole) (n : Nat), (∀ op ∈ l, CntFree op) → cntBody k n l = some n
  | [], _, _ => rfl
  | op :: l, n, h => by
    simp only [cntBody, cntOp_free (h op List.mem_cons_self), Option.bind_some]
    exact cntBody_free l n fun o ho => h o (List.mem_cons_of_mem _ ho)

theorem cntFree_safe {op : Pole} {d : Nat} (h : safeAssign op = some d) : CntFree op := by
  cases op <;> simp_all [safeAssign, CntFree, traceKey, notCrashing]

/-- One op takes two counts to two counts. -/
theorem cntOp_inj {k : TKey} {op : Pole} {n n' g : Nat} (h : cntOp k n op = some g) (h' : cntOp k n' op = some g) :
    n = n' := by
  cases e : traceKey op with
  | none =>
    simp only [cntOp, e] at h h'
    split at h
    · split at h'
      · simp only [Option.some.injEq] at h h'; omega
      · cases h'
    · cases h
  | some p =>
    obtain ⟨b, k'⟩ := p
    cases b with
    | false =>
      simp only [cntOp, e] at h h'
      by_cases hk : k' = k
      · rw [if_pos hk] at h h'
        have hn : n ≠ 0 := fun h0 => by rw [if_pos h0] at h; cases h
        have hn' : n' ≠ 0 := fun h0 => by rw [if_pos h0] at h'; cases h'
        rw [if_neg hn] at h; rw [if_neg hn'] at h'
        simp only [Option.some.injEq] at h h'; omega
      · rw [if_neg hk] at h h'
        simp only [Option.some.injEq] at h h'; omega
    | true =>
      simp only [cntOp, e] at h h'
      by_cases hk : k' = k
      · rw [if_pos hk] at h h'
        simp only [Option.some.injEq] at h h'; omega
      · rw [if_neg hk] at h h'
        simp only [Option.some.injEq] at h h'; omega

/-- **A body takes two counts to two counts.** -/
theorem cntBody_inj {k : TKey} : ∀ (l : List Pole) {n n' g : Nat}, cntBody k n l = some g → cntBody k n' l = some g →
    n = n'
  | [], n, n', g, h, h' => by simp only [cntBody, Option.some.injEq] at h h'; omega
  | op :: l, n, n', g, h, h' => by
    simp only [cntBody, Option.bind_eq_some_iff] at h h'
    obtain ⟨m, hm, h⟩ := h
    obtain ⟨m', hm', h'⟩ := h'
    have e := cntBody_inj l h h'
    subst e
    exact cntOp_inj hm hm'

/-- An end without a jump is not quiet. -/
theorem finQuiet_jmps {f : Termin} (h : finQuiet f = true) : ∃ j, j ∈ getJmps f := by
  cases f <;> simp_all [finQuiet, getJmps]

/-- The clause of `CntBr` on the blocks, at given counts. -/
def CntAt (k : TKey) (bl : Map Blob) (N : Nat → Nat) : Prop :=
  ∀ o b, Reach bl o → HoonMap.get bl o = some b →
    ∃ n, cntBody k (N o) b.body = some n ∧ (∀ j ∈ getJmps b.fin, N j.there = n) ∧ (finQuiet b.fin = false → n = 0)

/-- **Two reachable labels with one blob have one count.** -/
theorem cntBr_twin {k : TKey} {bl : Map Blob} {N : Nat → Nat} (hN : CntAt k bl N) {y1 y2 : Nat} {m : Blob}
    (h1 : Reach bl y1) (h2 : Reach bl y2) (hb1 : HoonMap.get bl y1 = some m) (hb2 : HoonMap.get bl y2 = some m) :
    N y1 = N y2 := by
  obtain ⟨g1, hg1, hj1, hq1⟩ := hN y1 m h1 hb1
  obtain ⟨g2, hg2, hj2, hq2⟩ := hN y2 m h2 hb2
  have e : g1 = g2 := by
    cases hq : finQuiet m.fin with
    | true =>
      obtain ⟨j, hj⟩ := finQuiet_jmps hq
      rw [← hj1 j hj, ← hj2 j hj]
    | false => rw [hq1 hq, hq2 hq]
  subst e
  exact cntBody_inj _ hg1 hg2

/-- **Counts given as a relation**: single-valued on the reachable blocks, `0` at block `0`, and carried by
every reachable block. -/
theorem cntBr_of_rel {k : TKey} {bl : Map Blob} (I : Nat → Nat → Prop) (h0 : I 0 0)
    (hf : ∀ o n n', Reach bl o → I o n → I o n' → n = n')
    (hs : ∀ o b n, Reach bl o → I o n → HoonMap.get bl o = some b →
      ∃ n', cntBody k n b.body = some n' ∧ (∀ j ∈ getJmps b.fin, I j.there n') ∧
        (finQuiet b.fin = false → n' = 0)) : CntBr k bl := by
  classical
  have hex : ∀ o, Reach bl o → ∃ n, I o n := by
    intro o h
    induction h with
    | zero => exact ⟨0, h0⟩
    | jump hy hb hj ih =>
      obtain ⟨n, hn⟩ := ih
      obtain ⟨n', -, h2, -⟩ := hs _ _ n hy hn hb
      exact ⟨n', h2 _ hj⟩
  have hN : ∀ o, Reach bl o → I o (if h : ∃ n, I o n then Classical.choose h else 0) := by
    intro o ho
    have h := hex o ho
    rw [dif_pos h]; exact Classical.choose_spec h
  refine ⟨fun o => if h : ∃ n, I o n then Classical.choose h else 0, ?_, fun o b hr hb => ?_⟩
  · exact hf 0 _ _ Reach.zero (hN 0 Reach.zero) h0
  · obtain ⟨n', h1, h2, h3⟩ := hs o b _ hr (hN o hr) hb
    exact ⟨n', h1, fun j hj => hf _ _ _ (Reach.jump hr hb hj) (hN _ (Reach.jump hr hb hj)) (h2 j hj), h3⟩

/-! ## `+remove-dead-code` -/

theorem deadF_cnt (k : TKey) : ∀ (l : List Pole) (S : List Nat) (n : Nat),
    cntBody k n (deadF l S).1 = cntBody k n l
  | [], _, _ => rfl
  | p :: rest, S, n => by
    rcases deadF_cons p rest S with h | ⟨d, hd, -, h⟩
    · rw [h]
      simp only [cntBody]
      cases cntOp k n p with
      | none => rfl
      | some n' => exact deadF_cnt k rest S n'
    · rw [h, deadF_cnt k rest S n]
      simp only [cntBody, cntOp_free (cntFree_safe hd), Option.bind_some]

theorem dead_cntBack {bl bl' : Map Blob} {topo : List Nat} {k : TKey} (ht : TopoOK bl topo)
    (h : removeDeadCode bl topo.reverse = some bl') (hc : CntBr k bl') : CntBr k bl := by
  obtain ⟨Sf, DW⟩ := dead_walk ht h
  obtain ⟨N, hN0, hN⟩ := hc
  have hre : ∀ o, Reach bl o → Reach bl' o := by
    intro o ho
    induction ho with
    | zero => exact Reach.zero
    | jump hy hb hj ih =>
      obtain ⟨b0, hb0, hb1, -⟩ := DW.blk _ (ht.2.2.2.1 _ hy)
      rw [hb] at hb0; cases hb0
      exact Reach.jump ih hb1 hj
  refine ⟨N, hN0, fun o b ho hb => ?_⟩
  obtain ⟨b0, hb0, hb1, -⟩ := DW.blk o (ht.2.2.2.1 o ho)
  rw [hb] at hb0; cases hb0
  obtain ⟨n, hn, hj, hq⟩ := hN o _ (hre o ho) hb1
  have hn' : cntBody k (N o) (deadF b.body (Sf o)).1 = some n := hn
  rw [deadF_cnt] at hn'
  exact ⟨n, hn', hj, hq⟩

/-! ## `+trim-trace-hints` -/

/-- A key the pass keeps has all its ops, and the ops it drops are of other keys. -/
theorem trim_cntBody {k : TKey} {uns : Uns} {opened : List TKey} (hk : uns k = true) :
    ∀ (l : List Pole) (n : Nat), cntBody k n (l.filter (tkeep uns opened)) = cntBody k n l
  | [], _ => rfl
  | op :: l, n => by
    cases ht : tkeep uns opened op with
    | true =>
      rw [List.filter_cons_of_pos ht]
      simp only [cntBody]
      cases cntOp k n op with
      | none => rfl
      | some n' => exact trim_cntBody hk l n'
    | false =>
      rw [List.filter_cons_of_neg (by rw [ht]; simp)]
      obtain ⟨b, k', he, hd⟩ := trimDrop_true (uns := uns) (opened := opened) (op := op)
        (by simpa [tkeep] using ht)
      have hne : k' ≠ k := fun e => by subst e; rw [hd.1] at hk; cases hk
      have hc : cntOp k n op = some n := by cases b <;> simp [cntOp, he, hne]
      simp only [cntBody, hc, Option.bind_some]
      exact trim_cntBody hk l n

section
variable [MapKeys Map]

theorem trim_cntBack {bl bl' : Map Blob} {topo : List Nat} {rev : Map (List Nat)} {k : TKey} (ht : TopoOK bl topo)
    (hrev : ∀ o b j, o ∈ topo → HoonMap.get bl o = some b → j ∈ getJmps b.fin → o ∈ getJa rev j.there)
    (h : trimTraceHints bl topo rev = some bl') (hc : CntBr k bl') : CntBr k bl := by
  unfold trimTraceHints at h
  obtain ⟨uns, hu, rfl⟩ := Option.map_eq_some_iff.mp h
  cases hk : uns k with
  | false => exact trimWalk_cnt ht hrev hu hk
  | true =>
    obtain ⟨N, hN0, hN⟩ := hc
    have hget : ∀ o b, HoonMap.get bl o = some b → HoonMap.get (trimRun bl uns (trimOpened bl)) o =
        some { b with body := b.body.filter (tkeep uns (trimOpened bl)) } := by
      intro o b hb; rw [trimRun_get, hb]; rfl
    have hre : ∀ o, Reach bl o → Reach (trimRun bl uns (trimOpened bl)) o := by
      intro o ho
      induction ho with
      | zero => exact Reach.zero
      | jump hy hb hj ih => exact Reach.jump ih (hget _ _ hb) hj
    refine ⟨N, hN0, fun o b ho hb => ?_⟩
    obtain ⟨n, hn, hj, hq⟩ := hN o _ (hre o ho) (hget o b hb)
    have hn' : cntBody k (N o) (b.body.filter (tkeep uns (trimOpened bl))) = some n := hn
    rw [trim_cntBody hk] at hn'
    exact ⟨n, hn', hj, hq⟩

/-! ## `+remove-useless-branching` -/

theorem rub_cntBack {bl bl' : Map Blob} {ch : Bool} {k : TKey}
    (h : removeUselessBranching bl = some (ch, bl')) (hc : CntBr k bl') : CntBr k bl := by
  have H := rub_blocks h
  obtain ⟨N, hN0, hN⟩ := hc
  -- a label of the code before has the count of a label reachable after that holds its blob (itself, if it
  -- holds none)
  refine cntBr_of_rel (fun x n => ∃ y, Reach bl' y ∧ HoonMap.get bl y = HoonMap.get bl x ∧ N y = n ∧
      (HoonMap.get bl x = none → y = x))
    ⟨0, Reach.zero, rfl, hN0, fun _ => rfl⟩ (fun o n n' ho h1 h2 => ?_) (fun o b n ho h1 hb => ?_)
  · obtain ⟨y1, hy1, he1, rfl, hx1⟩ := h1
    obtain ⟨y2, hy2, he2, rfl, hx2⟩ := h2
    cases hb : HoonMap.get bl o with
    | none => rw [hx1 hb, hx2 hb]
    | some b =>
      rw [hb] at he1 he2
      obtain ⟨e, he, hbe1⟩ := (H y1).2 b he1
      obtain ⟨e', he', hbe2⟩ := (H y2).2 b he2
      rw [he] at he'; cases he'
      exact cntBr_twin hN hy1 hy2 hbe1 hbe2
  · obtain ⟨y, hy, hey, rfl, -⟩ := h1
    rw [hb] at hey
    obtain ⟨e, he, hbe⟩ := (H y).2 b hey
    obtain ⟨g, hg, hK, hQ⟩ := hN y _ hy hbe
    have hg' : cntBody k (N y) (b.body ++ e.1) = some g := hg
    rw [cntBody_append] at hg'
    obtain ⟨n', hn', hg2⟩ := Option.bind_eq_some_iff.mp hg'
    rcases rubFin_cases he with rfl | ⟨z, o', nz, -, -, hz, hoz, h2, hf⟩
    · simp only [cntBody, Option.some.injEq] at hg2
      subst hg2
      exact ⟨n', hn', fun j hj => ⟨j.there, Reach.jump hy hbe hj, rfl, hK j hj, fun _ => rfl⟩, hQ⟩
    · have hzr : Reach bl' z.there ∧ N z.there = g := by
        have hm : (⟨[], z.there⟩ : Jmp) ∈ getJmps (rubBlob b e).fin := by
          show _ ∈ getJmps e.2; rw [h2]; simp [getJmps]
        exact ⟨Reach.jump (j := ⟨[], z.there⟩) hy hbe hm, hK ⟨[], z.there⟩ hm⟩
      have key : n' = g ∧ (finQuiet b.fin = false → n' = 0) ∧ ∀ j ∈ getJmps b.fin, j = z ∨ j = o' := by
        rcases hf with ⟨s, hf, h1⟩ | ⟨s, hf, h1⟩ | ⟨l, r, hf, h1⟩ | ⟨s, hf, h1⟩ <;> rw [h1] at hg2 <;> rw [hf] <;>
          simp [cntBody, cntOp, traceKey, notCrashing, finQuiet, getJmps] at hg2 ⊢ <;> omega
      obtain ⟨rfl, hq, hjs⟩ := key
      refine ⟨n', hn', fun j hj => ?_, hq⟩
      rcases hjs j hj with rfl | rfl
      · exact ⟨j.there, hzr.1, rfl, hzr.2, fun _ => rfl⟩
      · exact ⟨z.there, hzr.1, hz.trans hoz.symm, hzr.2, fun hn => by rw [hoz] at hn; cases hn⟩

/-! ## `+remove-empty-middle` -/

/-- The count of a label of the code before: that of a label reachable after, or of where an empty block
leads. -/
inductive MidC (bl bl' : Map Blob) (N : Nat → Nat) : Nat → Nat → Prop
  | keep {x : Nat} : Reach bl' x → MidC bl bl' N x (N x)
  | skip {x : Nat} {b : Blob} {t : Jmp} {n : Nat} : HoonMap.get bl x = some b → b.body = [] →
      b.fin = Termin.hop t → MidC bl bl' N t.there n → MidC bl bl' N x n

theorem rewriteJump_midC {bl bl' : Map Blob} {N : Nat → Nat} : ∀ (m : Nat) (j j' : Jmp) (g : Nat),
    rewriteJump bl m j = some j' → MidC bl bl' N j'.there g → MidC bl bl' N j.there g
  | 0, _, _, _, h, _ => by simp [rewriteJump] at h
  | m + 1, j, j', g, h, hc => by
    simp only [rewriteJump] at h
    split at h
    · cases h; exact hc
    · obtain ⟨nex, hnex, h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      · cases h
      · split at h
        · cases h; exact hc
        · rename_i hbody
          have hbody' : nex.body = [] := by simpa using hbody
          split at h
          · rename_i t hfin
            split at h
            · cases h; exact hc
            · exact MidC.skip hnex hbody' hfin (rewriteJump_midC m t j' g h hc)
          · cases h; exact hc

theorem rewriteHop_midC {bl bl' : Map Blob} {rd : Nat → List Nat} {N : Nat → Nat} :
    ∀ (m : Nat) (j j' : Jmp) (g : Nat),
    rewriteHop bl rd m j = some j' → MidC bl bl' N j'.there g → MidC bl bl' N j.there g
  | 0, _, _, _, h, _ => by simp [rewriteHop] at h
  | m + 1, j, j', g, h, hc => by
    simp only [rewriteHop] at h
    obtain ⟨nex, hnex, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h; exact hc
    · rename_i hbody
      have hbody' : nex.body = [] := by simpa using hbody
      split at h
      · rename_i t hfin
        split at h
        · cases h; exact hc
        · obtain ⟨s, -, h⟩ := Option.bind_eq_some_iff.mp h
          exact MidC.skip hnex hbody' hfin (rewriteHop_midC m ⟨t.args.map (passArg s), t.there⟩ j' g h hc)
      · cases h; exact hc

/-- Every jump of an end leads, through empty blocks, to a jump of the new end; the new end is as quiet. -/
theorem middleFin_midC {bl bl' : Map Blob} {rd : Nat → List Nat} {fuel : Nat} {N : Nat → Nat} {f f' : Termin}
    (h : middleFin bl rd fuel f = some f') :
    (∀ j ∈ getJmps f, ∃ j' ∈ getJmps f', ∀ g, MidC bl bl' N j'.there g → MidC bl bl' N j.there g) ∧
      finQuiet f' = finQuiet f := by
  have two : ∀ (z o z' o' : Jmp), rewriteJump bl fuel z = some z' → rewriteJump bl fuel o = some o' →
      ∀ j ∈ [z, o], ∃ j' ∈ [z', o'], ∀ g, MidC bl bl' N j'.there g → MidC bl bl' N j.there g := by
    intro z o z' o' hz ho j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl
    · exact ⟨z', by simp, fun g => rewriteJump_midC fuel _ _ g hz⟩
    · exact ⟨o', by simp, fun g => rewriteJump_midC fuel _ _ g ho⟩
  cases f with
  | clq s z o =>
    simp only [middleFin, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨z', hz, o', ho, rfl⟩ := h
    exact ⟨two z o z' o' hz ho, rfl⟩
  | eqq l r z o =>
    simp only [middleFin, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨z', hz, o', ho, rfl⟩ := h
    exact ⟨two z o z' o' hz ho, rfl⟩
  | brn s z o =>
    simp only [middleFin, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨z', hz, o', ho, rfl⟩ := h
    exact ⟨two z o z' o' hz ho, rfl⟩
  | brz s z o =>
    simp only [middleFin, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨z', hz, o', ho, rfl⟩ := h
    exact ⟨two z o z' o' hz ho, rfl⟩
  | hop t =>
    simp only [middleFin, Option.map_eq_some_iff] at h
    obtain ⟨t', ht', rfl⟩ := h
    refine ⟨fun j hj => ?_, rfl⟩
    simp only [getJmps, List.mem_singleton] at hj
    subst hj
    exact ⟨t', by simp [getJmps], fun g => rewriteHop_midC fuel _ _ g ht'⟩
  | lti n s z o =>
    simp only [middleFin, Option.some.injEq] at h; subst h
    exact ⟨fun j hj => ⟨j, hj, fun g h => h⟩, rfl⟩
  | jmp => simp only [middleFin, Option.some.injEq] at h; subst h; exact ⟨fun j hj => ⟨j, hj, fun g h => h⟩, rfl⟩
  | jmf => simp only [middleFin, Option.some.injEq] at h; subst h; exact ⟨fun j hj => ⟨j, hj, fun g h => h⟩, rfl⟩
  | jsp => simp only [middleFin, Option.some.injEq] at h; subst h; exact ⟨fun j hj => ⟨j, hj, fun g h => h⟩, rfl⟩
  | jsf => simp only [middleFin, Option.some.injEq] at h; subst h; exact ⟨fun j hj => ⟨j, hj, fun g h => h⟩, rfl⟩
  | don => simp only [middleFin, Option.some.injEq] at h; subst h; exact ⟨fun j hj => ⟨j, hj, fun g h => h⟩, rfl⟩
  | bom => simp only [middleFin, Option.some.injEq] at h; subst h; exact ⟨fun j hj => ⟨j, hj, fun g h => h⟩, rfl⟩

/-- An empty block with a hop that is reachable after has the count of where its new hop leads, and that
place gives its count back along the empty blocks. -/
theorem mid_skip_eq {fuel : Nat} {bl bl' : Map Blob} {k : TKey} {N : Nat → Nat} (hM : MidBlocks fuel bl bl')
    (hN : CntAt k bl' N) {x : Nat} {b : Blob} {t : Jmp} (hx : Reach bl' x) (hb : HoonMap.get bl x = some b)
    (hbody : b.body = []) (hfin : b.fin = Termin.hop t) : MidC bl bl' N t.there (N x) := by
  obtain ⟨f', hf', hb'⟩ := (hM x).2 b hb
  rw [hfin] at hf'
  simp only [middleFin, Option.map_eq_some_iff] at hf'
  obtain ⟨t', ht', rfl⟩ := hf'
  obtain ⟨g, hg, hK, -⟩ := hN x _ hx hb'
  have hg' : cntBody k (N x) b.body = some g := hg
  rw [hbody] at hg'
  simp only [cntBody, Option.some.injEq] at hg'
  have ht : t' ∈ getJmps ({ b with fin := Termin.hop t' } : Blob).fin := by simp [getJmps]
  have e : N t'.there = N x := by rw [hK t' ht, hg']
  exact rewriteHop_midC fuel _ _ _ ht' (e ▸ MidC.keep (Reach.jump hx hb' ht))

/-- The counts of `MidC` are single-valued (by the rank of an acyclic code). -/
theorem midC_fun {fuel : Nat} {bl bl' : Map Blob} {k : TKey} {N : Nat → Nat} (hM : MidBlocks fuel bl bl')
    (hN : CntAt k bl' N) {ρ : Nat → Nat}
    (hρ : ∀ o b j, HoonMap.get bl o = some b → j ∈ getJmps b.fin → ρ j.there < ρ o) :
    ∀ (r x n n' : Nat), ρ x < r → MidC bl bl' N x n → MidC bl bl' N x n' → n = n'
  | 0, _, _, _, hr, _, _ => by omega
  | r + 1, x, n, n', hr, h1, h2 => by
    cases h1 with
    | keep hx =>
      cases h2 with
      | keep _ => rfl
      | @skip _ b t _ hb hbody hfin hc =>
        have hlt : ρ t.there < ρ x := hρ x b t hb (by rw [hfin]; simp [getJmps])
        exact midC_fun hM hN hρ r _ _ _ (by omega) (mid_skip_eq hM hN hx hb hbody hfin) hc
    | @skip _ b t _ hb hbody hfin hc =>
      have hlt : ρ t.there < ρ x := hρ x b t hb (by rw [hfin]; simp [getJmps])
      cases h2 with
      | keep hx =>
        exact midC_fun hM hN hρ r _ _ _ (by omega) hc (mid_skip_eq hM hN hx hb hbody hfin)
      | skip hb2 hbody2 hfin2 hc2 =>
        rw [hb] at hb2; cases hb2
        rw [hfin] at hfin2; cases hfin2
        exact midC_fun hM hN hρ r _ _ _ (by omega) hc hc2

theorem mid_cntBack {fuel : Nat} {bl bl' : Map Blob} {ch : Bool} {k : TKey} (hA : Acyclic bl)
    (h : removeEmptyMiddle fuel bl = some (ch, bl')) (hc : CntBr k bl') : CntBr k bl := by
  have hM := mid_blocks h
  obtain ⟨N, hN0, hN⟩ := hc
  obtain ⟨ρ, hρ⟩ := hA
  have h00 : MidC bl bl' N 0 0 := by
    have := MidC.keep (bl := bl) (N := N) (Reach.zero (bl := bl'))
    rw [hN0] at this; exact this
  refine cntBr_of_rel (MidC bl bl' N) h00
    (fun o n n' _ h1 h2 => midC_fun hM hN hρ _ o n n' (Nat.lt_succ_self _) h1 h2) (fun o b n ho h1 hb => ?_)
  cases h1 with
  | keep hx =>
    obtain ⟨f', hf', hb'⟩ := (hM o).2 b hb
    obtain ⟨g, hg, hK, hQ⟩ := hN o _ hx hb'
    obtain ⟨hJ, hq⟩ := middleFin_midC (bl' := bl') (N := N) hf'
    refine ⟨g, hg, fun j hj => ?_, fun hqq => hQ (by show finQuiet f' = false; rw [hq]; exact hqq)⟩
    obtain ⟨j', hj', hcj⟩ := hJ j hj
    exact hcj g (hK j' hj' ▸ MidC.keep (Reach.jump hx hb' hj'))
  | skip hb2 hbody hfin hc =>
    rw [hb] at hb2; cases hb2
    refine ⟨n, by rw [hbody]; rfl, fun j hj => ?_, fun hq => by rw [hfin] at hq; simp [finQuiet] at hq⟩
    rw [hfin] at hj
    simp only [getJmps, List.mem_singleton] at hj
    subst hj
    exact hc

end

/-! ## `+remove-hops` -/

section
variable [MapKeys Map] {bl bl' : Map Blob} {rev : Map (List Nat)} {topo : List Nat}

/-- The count of a label of the code before: that of a block reachable after, or the count behind the body of
the block that merges it (the moves of a merged hop count nothing). -/
inductive HopC (bl bl' : Map Blob) (rev : Map (List Nat)) (k : TKey) (N : Nat → Nat) : Nat → Nat → Prop
  | head {o : Nat} : Reach bl' o → HopC bl bl' rev k N o (N o)
  | step {p x : Nat} {bp : Blob} {n n' : Nat} : HopC bl bl' rev k N p n → HkMerges bl rev p x →
      HoonMap.get bl p = some bp → cntBody k n bp.body = some n' → HopC bl bl' rev k N x n'

theorem hopSeg_free : ∀ (as : List (Option Nat)) (ps : List Nat) (acc ops : List Pole),
    (∀ op ∈ acc, CntFree op) → hopSeg as ps acc = some ops → ∀ op ∈ ops, CntFree op
  | [], [], acc, ops, h, e => by simp only [hopSeg, Option.some.injEq] at e; subst e; exact h
  | [], _ :: _, _, _, _, e => by simp [hopSeg] at e
  | _ :: _, [], _, _, _, e => by simp [hopSeg] at e
  | a :: as, p :: ps, acc, ops, h, e => by
    simp only [hopSeg] at e
    refine hopSeg_free as ps _ ops (fun op hop => ?_) e
    rcases List.mem_cons.mp hop with rfl | hop
    · cases a <;> simp [CntFree, traceKey, notCrashing]
    · exact h op hop

theorem hopC_reach {k : TKey} {N : Nat → Nat} (hB : HopsBlocks bl rev topo bl') {x n : Nat}
    (h : HopC bl bl' rev k N x n) : Reach bl x := by
  induction h with
  | head ho => exact hk_reach_back hB ho
  | step _ hm _ _ ih =>
    obtain ⟨bp, t, hbp, hf, ht, -⟩ := hm
    exact ht ▸ Reach.jump ih hbp (by rw [hf]; simp [getJmps])

theorem hopC_fun {k : TKey} {N : Nat → Nat} (hB : HopsBlocks bl rev topo bl') (hT : TopoInv bl topo rev)
    (hA : Acyclic bl) {x n : Nat} (h : HopC bl bl' rev k N x n) :
    ∀ n', HopC bl bl' rev k N x n' → n = n' := by
  induction h with
  | head ho =>
    intro n' h'
    cases h' with
    | head _ => rfl
    | step hp hm _ _ => exact (hk_no_merged hB hT hA ho hm (hopC_reach hB hp)).elim
  | @step p x bp n n1 hp hm hbp hn ih =>
    intro n' h'
    cases h' with
    | head ho => exact (hk_no_merged hB hT hA ho hm (hopC_reach hB hp)).elim
    | @step p' _ bp' m m1 hp' hm' hbp' hm1 =>
      obtain ⟨-, -, -, -, -, hpre⟩ := hm
      obtain ⟨-, -, -, -, -, hpre'⟩ := hm'
      rw [hpre] at hpre'
      have e : p = p' := by simpa using hpre'
      subst e
      rw [hbp] at hbp'; cases hbp'
      have e := ih m hp'
      subst e
      rw [hn] at hm1; exact Option.some.inj hm1

/-- A block reachable after is there. -/
theorem hops_reach_blk (hB : HopsBlocks bl rev topo bl') (hT : TopoInv bl topo rev) (hA : Acyclic bl) {o : Nat}
    (ho : Reach bl' o) : ∃ m, HoonMap.get bl' o = some m := by
  obtain ⟨o0, m, ho0, hm, hmem⟩ := kh_cover hB hT (hk_reach_back hB ho)
  have e := hk_disj hB hT hA ho0 ho hmem HkMem.refl
  subst e
  exact ⟨m, hm⟩

/-- **From a count of `HopC`, the rest of the merged body runs to the count of the code after.** -/
theorem hopC_tail {k : TKey} {N : Nat → Nat} (hB : HopsBlocks bl rev topo bl') (hT : TopoInv bl topo rev)
    (hA : Acyclic bl) (hN : CntAt k bl' N) {x n : Nat} (h : HopC bl bl' rev k N x n) :
    ∀ b, HoonMap.get bl x = some b → ∃ T F g, MTail bl rev x b T F ∧ cntBody k n (b.body ++ T) = some g ∧
      (∀ j ∈ getJmps F, N j.there = g ∧ Reach bl' j.there) ∧ (finQuiet F = false → g = 0) := by
  induction h with
  | @head o ho =>
    intro b hb
    obtain ⟨m, hm⟩ := hops_reach_blk hB hT hA ho
    obtain ⟨b0, T, F, hb0, hmt, rfl⟩ := hB.back o m hm
    rw [hb] at hb0; cases hb0
    obtain ⟨g, hg, hK, hQ⟩ := hN o _ ho hm
    exact ⟨T, F, g, hmt, hg, fun j hj => ⟨hK j hj, Reach.jump ho hm hj⟩, hQ⟩
  | @step p x bp n n1 hp hm hbp hn ih =>
    intro b hb
    obtain ⟨T, F, g, hmt, hg, hJ, hQ⟩ := ih bp hbp
    obtain ⟨bp', t, hbp', hf, ht, hpre⟩ := hm
    rw [hbp] at hbp'; cases hbp'
    cases hmt with
    | stop hs => exact absurd (ht ▸ hpre) (hs t hf)
    | @link _ _ t' b1 ops T' _ hf' hpre' hb1 hseg hmt' =>
      rw [hf] at hf'; cases hf'
      subst ht
      rw [hb] at hb1; cases hb1
      refine ⟨T', F, g, hmt', ?_, hJ, hQ⟩
      rw [cntBody_append, hn, Option.bind_some, List.append_assoc, cntBody_append,
        cntBody_free ops n1 (hopSeg_free _ _ [] ops (fun _ h => absurd h List.not_mem_nil) hseg),
        Option.bind_some] at hg
      exact hg

theorem hops_cntBack {fuel : Nat} {ch : Bool} {k : TKey} (hT : TopoInv bl topo rev) (hA : Acyclic bl)
    (h : removeHops fuel bl rev topo = some (ch, bl')) (hc : CntBr k bl') : CntBr k bl := by
  have hB := hops_blocks hT.1.1 hT.1.2.1 h
  obtain ⟨N, hN0, hN⟩ := hc
  have h00 : HopC bl bl' rev k N 0 0 := by
    have := HopC.head (bl := bl) (rev := rev) (k := k) (N := N) (Reach.zero (bl := bl'))
    rw [hN0] at this; exact this
  refine cntBr_of_rel (HopC bl bl' rev k N)
    h00 (fun o n n' _ h1 h2 => hopC_fun hB hT hA h1 n' h2)
    (fun o b n ho h1 hb => ?_)
  obtain ⟨T, F, g, hmt, hg, hJ, hQ⟩ := hopC_tail hB hT hA hN h1 b hb
  rw [cntBody_append] at hg
  obtain ⟨n', hn', hg2⟩ := Option.bind_eq_some_iff.mp hg
  cases hmt with
  | stop hs =>
    simp only [cntBody, Option.some.injEq] at hg2
    subst hg2
    exact ⟨n', hn', fun j hj => (hJ j hj).1 ▸ HopC.head (hJ j hj).2, hQ⟩
  | @link _ _ t b1 ops T' _ hf hpre hb1 hseg hmt' =>
    refine ⟨n', hn', fun j hj => ?_, fun hq => by rw [hf] at hq; simp [finQuiet] at hq⟩
    rw [hf] at hj
    simp only [getJmps, List.mem_singleton] at hj
    subst hj
    exact HopC.step h1 ⟨b, j, hb, hf, rfl, hpre⟩ hb hn'

end

end Opt
end SkaModel
end Formalization

#print axioms Formalization.SkaModel.Opt.dead_cntBack
#print axioms Formalization.SkaModel.Opt.trim_cntBack
#print axioms Formalization.SkaModel.Opt.rub_cntBack
#print axioms Formalization.SkaModel.Opt.mid_cntBack
#print axioms Formalization.SkaModel.Opt.hops_cntBack
