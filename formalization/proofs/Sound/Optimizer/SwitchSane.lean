import proofs.Sound.Optimizer.PreSw
import proofs.Sound.Optimizer.OptSwitchWalkAll
import proofs.Sound.Optimizer.OptSwitchRets
import proofs.Sound.Optimizer.SafeStruct

/-!
# `+switch-chains` keeps what `+eval-sane` checks

`+switch-chains` takes the blocks that the loop of `+optimize` hands it (`PreSw`, `PreSw.lean`) to blocks with
the static invariant of `+eval-sane` (`SaneInv`, `SaneInv.lean`), where the blocks after have `PartsOK`.

Two clauses of `EndsOK` are about products in parts: a `%dox` has at most eight registers and the index of a
`%rtl` is below eight (`PartsOK`).  The pass does not change them, and the invariant of the walk has the two
other clauses only (`EndsJ`).  `PartsOK` of the blocks after follows from the clause `RetsWf`, which the pass
keeps (`switchChains_retsWf`), where no shape of the table and not the shape of the function has more than eight
registers (`retsWf_parts`).  That the straights of the caches are well formed at such shapes is
`proofs/Total/RetsBound.lean`: `rets-max` is 6 and `retsTrim_size_le` bounds one entry of `rets.cache`.

The walk of `+switch-chains` already has an invariant, `SWI` (`OptSwitchWalkAll.lean`), which says where the
blocks so far differ from the blocks before.  It does not say that the jumps of a tree go to labels that have
blocks, nor bound the constant of a `%lti`, nor give a rank or one definition for each register.  `SWE` is the
invariant that does, about the blocks so far alone:

* `ends`: every block ends in exits that the runtime takes (`EndsJ`);
* `rank`: a rank falls along every jump of every block;
* `zero`: block `0` is there;
* `nd`, `dj`: the registers that a block defines are distinct, and two blocks define no register in common;
* `back`: every register that a block defines, a block before the pass defines.

The parts:

* `stree_sane`: what `stree` makes.  Every node has no parameters and at most one op, the `%imm` of one case; its
  jumps pass nothing and go to a node that `stree` put, of a smaller height, to the hit of a case or to the miss;
  the constant of its `%lti` is the constant of a case; and two nodes hold the `%imm` of different cases.
* `swe_step`: the step of the invariant for a chain of either kind, from what the step does to the map: the
  head keeps its parameters, the labels of a region lose their blocks, some get nodes, no other block changes.
* `swe_tag_step`, `swe_plain_step`: the two kinds of chain are such steps.
* `switchWalk_sane`: the walk, with `SWI` beside `SWE`; `SWI` gives the chain's own facts at the blocks so far
  (`tagHyp_outG`, `plainHyp_outG`) and that no block outside a chain jumps into it.
* **`switchChains_saneP`**: the pass, from `PreSw` to `SaneInv`, given `PartsOK` of the blocks after;
  `switchChains_sane`: the same at shapes of eight registers at most.
* **`optArm_saneP`**, `optArm_sane`: the arm of the poke model returns code with `SaneInv`, on a straight with
  `OptPre`, `ArgsFree` and `RetsWf`, given `PartsOK` of the code or the bound on the shapes.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Opt

open Nock

/-! ## Lists -/

/-- In a list whose images under `f` are distinct, two places with the same image are one place. -/
theorem nodup_filterMap_idx {α β : Type} {f : α → Option β} : ∀ {l : List α}, (l.filterMap f).Nodup →
    ∀ {i i' : Nat} {a a' : α} {r : β}, l[i]? = some a → l[i']? = some a' → f a = some r → f a' = some r → i = i'
  | [], _, i, i', a, a', r, h1, _, _, _ => by simp at h1
  | x :: t, hnd, i, i', a, a', r, h1, h2, f1, f2 => by
    have hnt : (t.filterMap f).Nodup := by
      cases hfx : f x with
      | none => simpa [List.filterMap_cons, hfx] using hnd
      | some y =>
        have h3 := hnd
        simp only [List.filterMap_cons, hfx, List.nodup_cons] at h3
        exact h3.2
    cases i with
    | zero =>
      cases i' with
      | zero => rfl
      | succ i' =>
        exfalso
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h1
        simp only [List.getElem?_cons_succ] at h2
        subst h1
        simp only [List.filterMap_cons, f1, List.nodup_cons] at hnd
        exact hnd.1 (List.mem_filterMap.mpr ⟨a', List.mem_of_getElem? h2, f2⟩)
    | succ i =>
      cases i' with
      | zero =>
        exfalso
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h2
        simp only [List.getElem?_cons_succ] at h1
        subst h2
        simp only [List.filterMap_cons, f2, List.nodup_cons] at hnd
        exact hnd.1 (List.mem_filterMap.mpr ⟨a, List.mem_of_getElem? h1, f1⟩)
      | succ i' =>
        simp only [List.getElem?_cons_succ] at h1 h2
        rw [nodup_filterMap_idx hnt h1 h2 f1 f2]

/-- The converse: where two places with the same image are one place, the images are distinct. -/
theorem nodup_filterMap_of_idx {α β : Type} {f : α → Option β} : ∀ {l : List α},
    (∀ (i i' : Nat) (a a' : α) (r : β), l[i]? = some a → l[i']? = some a' → f a = some r → f a' = some r →
      i = i') → (l.filterMap f).Nodup
  | [], _ => List.nodup_nil
  | x :: t, h => by
    have ih : (t.filterMap f).Nodup := nodup_filterMap_of_idx fun i i' a a' r h1 h2 f1 f2 =>
      Nat.succ.inj (h (i + 1) (i' + 1) a a' r (by simpa using h1) (by simpa using h2) f1 f2)
    cases hfx : f x with
    | none => simpa [List.filterMap_cons, hfx] using ih
    | some y =>
      simp only [List.filterMap_cons, hfx, List.nodup_cons]
      refine ⟨fun hm => ?_, ih⟩
      obtain ⟨a', ha', fa'⟩ := List.mem_filterMap.mp hm
      obtain ⟨i', hi'⟩ := List.getElem?_of_mem ha'
      have h0 := h 0 (i' + 1) x a' y (by simp) (by simpa using hi') hfx fa'
      omega

/-- Cases sorted strictly by their constants, of which two with one register have one constant, have distinct
registers. -/
theorem pairwise_map_nodup {cas : List SCase} (hpw : cas.Pairwise (fun a b => a.c < b.c))
    (hr : ∀ x ∈ cas, ∀ x' ∈ cas, x.r = x'.r → x.c = x'.c) : (cas.map SCase.r).Nodup := by
  induction cas with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    rw [List.pairwise_cons] at hpw
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, ih hpw.2 (fun x hx x' hx' =>
      hr x (List.mem_cons_of_mem _ hx) x' (List.mem_cons_of_mem _ hx'))⟩
    obtain ⟨x, hx, e⟩ := List.mem_map.mp hm
    have h1 := hr a List.mem_cons_self x (List.mem_cons_of_mem _ hx) e.symm
    have h2 := hpw.1 x hx
    omega

section
variable {Map : Type → Type} [HoonMap Map] [MapKeys Map]

/-! ## Definition sites and `blockDefs` -/

theorem site_of {bl : Map Blob} {k r : Nat} {b : Blob} (hb : HoonMap.get bl k = some b) (hr : r ∈ blockDefs b) :
    ∃ x, DefSite bl r (k, x) := by
  rcases mem_blockDefs hr with hp | ⟨i, op, hi, hd⟩
  · exact ⟨none, b, hb, hp⟩
  · exact ⟨some i, b, op, hb, hi, hd⟩

theorem site_mem {bl : Map Blob} {k r : Nat} {x : Option Nat} (h : DefSite bl r (k, x)) :
    ∃ b, HoonMap.get bl k = some b ∧ r ∈ blockDefs b := by
  cases x with
  | none =>
    obtain ⟨b, hb, hp⟩ := h
    exact ⟨b, hb, List.mem_append_left _ hp⟩
  | some i =>
    obtain ⟨b, op, hb, hi, hd⟩ := h
    exact ⟨b, hb, List.mem_append_right _ (List.mem_filterMap.mpr ⟨op, List.mem_of_getElem? hi, hd⟩)⟩

/-- The clauses of `EndsOK` that are not about products in parts: the constant of a `%lti` is a direct atom, and
every exit goes to a block and passes as many arguments as that block has parameters, none if the block ends in
a test. -/
def EndsJ (bl : Map Blob) (b : Blob) : Prop :=
  (∀ n s z o, b.fin = Termin.lti n s z o → n < 2147483648) ∧
  ∀ j ∈ getJmps b.fin, ∃ t, HoonMap.get bl j.there = some t ∧ j.args.length = t.par.length ∧
    ((∃ t', b.fin = Termin.hop t') ∨ j.args = [])

/-- **The index of a `%rtl` is below eight** in a body where every `%rtl` stands right behind its call, at a
table of shapes of eight registers at most. -/
theorem rtlGo_bound (R : Shapes) (hR : ∀ a, (R a).size ≤ 8) : ∀ (l : List Pole) (i n : Nat),
    rtlGo R i n l = true → (n = 0 ∨ i + n ≤ 8) → ∀ j d, Pole.rtl j d ∈ l → j < 8
  | [], _, _, _, _, _, _, hm => absurd hm List.not_mem_nil
  | p :: l, i, n, h, hb, j, d, hm => by
    rw [rtlGo_cons] at h
    cases e : rtlNext R i n (opCls p) with
    | none => rw [e] at h; cases h
    | some x =>
      rw [e] at h
      have h' : rtlGo R x.1 x.2 l = true := h
      have key : (x.2 = 0 ∨ x.1 + x.2 ≤ 8) ∧ (∀ j d, p = Pole.rtl j d → j < 8) := by
        cases n with
        | zero =>
          cases hc : opCls p with
          | call a =>
            rw [hc] at e
            simp only [rtlNext, Option.some.injEq] at e
            subst e
            refine ⟨?_, fun j d ep => ?_⟩
            · show (R a).size - 1 = 0 ∨ 1 + ((R a).size - 1) ≤ 8
              have := hR a
              omega
            · subst ep; simp [opCls] at hc
          | rtl k => rw [hc] at e; simp [rtlNext] at e
          | plain =>
            rw [hc] at e
            simp only [rtlNext, Option.some.injEq] at e
            subst e
            exact ⟨Or.inl rfl, fun j d ep => by subst ep; simp [opCls] at hc⟩
        | succ m =>
          cases hc : opCls p with
          | call a => rw [hc] at e; simp [rtlNext] at e
          | rtl k =>
            rw [hc] at e
            simp only [rtlNext] at e
            split at e
            · rename_i hk
              simp only [Option.some.injEq] at e
              subst e
              refine ⟨?_, fun j d ep => ?_⟩
              · show m = 0 ∨ i + 1 + m ≤ 8
                omega
              · subst ep
                simp only [opCls, OpCls.rtl.injEq] at hc
                omega
            · cases e
          | plain => rw [hc] at e; simp [rtlNext] at e
      rcases List.mem_cons.mp hm with ep | hm'
      · exact key.2 j d ep.symm
      · exact rtlGo_bound R hR l x.1 x.2 h' key.1 j d hm'

/-- **The clauses of `EndsOK` about products in parts**, of every block: a `%dox` has eight registers at most and
the index of a `%rtl` is below eight. -/
def PartsOK (bl : Map Blob) : Prop :=
  ∀ o b, HoonMap.get bl o = some b →
    (∀ v n, b.fin = Termin.dox v n → v.length < 9) ∧ (∀ i d, Pole.rtl i d ∈ b.body → i < 8)

/-- **`PartsOK` of blocks with `RetsWf` at shapes of eight registers at most.** -/
theorem retsWf_parts {R : Shapes} {r : Rets} {bl : Map Blob} (hw : RetsWf R r bl) (hR : ∀ a, (R a).size ≤ 8)
    (hr : r.size ≤ 8) : PartsOK bl := by
  intro o b hb
  obtain ⟨h1, h2⟩ := hw o b hb
  refine ⟨fun v n e => ?_, rtlGo_bound R hR b.body 1 0 h1 (Or.inl rfl)⟩
  have h3 : retsFin R r b.fin = true := h2
  rw [e] at h3
  simp [retsFin] at h3
  obtain ⟨h4, h5⟩ := h3
  rw [h4] at h5
  omega

/-- The target of an exit that passes nothing is a block without parameters. -/
theorem ends_tgt {M : Map Blob} {b : Blob} (he : EndsJ M b) {x : Nat} (hj : (⟨[], x⟩ : Jmp) ∈ getJmps b.fin) :
    ∃ tb, HoonMap.get M x = some tb ∧ tb.par = [] := by
  obtain ⟨t, ht, hl, -⟩ := he.2 _ hj
  exact ⟨t, ht, List.eq_nil_of_length_eq_zero hl.symm⟩

/-! ## The constants of the tests are direct atoms -/

theorem testOf_small {bl : Map Blob} {rev : Map (List Nat)} {p : Nat} {t : STest}
    (h : testOf bl rev p = some (some t)) : t.c < 2147483648 := by
  unfold testOf at h
  obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  all_goals try (simp at h; done)
  rename_i s y n heq
  split at h
  · simp at h
  rename_i hrev
  obtain ⟨yb, hyb, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · simp at h
  rename_i hpar
  split at h
  all_goals try (simp at h; done)
  rename_i l r hit n' heq2
  split at h
  · simp at h
  rename_i hnn
  split at h
  all_goals try (simp at h; done)
  rename_i i0 i1 heq3
  split at h
  all_goals try (simp at h; done)
  rename_i hs hd mn md e1 e2
  split at h
  · simp at h
  rename_i hhs
  split at h
  all_goals try (simp at h; done)
  rename_i cc e3
  split at h
  · simp at h
  rename_i hlr
  split at h
  · simp at h
  rename_i hu
  simp only [Option.some.injEq] at h
  subst h
  simpa using (smallAtom_eq e3).2

theorem plainOf_small {bl : Map Blob} {p : Nat} {t : SPlain} (h : plainOf bl p = some (some t)) :
    t.c < 2147483648 := by
  unfold plainOf at h
  obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  all_goals try (simp at h; done)
  rename_i l r hit miss heq
  split at h
  · simp at h
  rename_i mn md himm
  split at h
  · simp at h
  rename_i c hc
  split at h
  · simp at h
  rename_i hlr
  split at h
  · simp at h
  rename_i hu
  simp only [Option.some.injEq] at h
  subst h
  simpa using (smallAtom_eq hc).2

/-! ## The tree -/

/-- A node of the tree of `stree` over the cases `cas`, whose other nodes are at the labels `used` with the
heights `h`: no parameters, no op or the `%imm` of a case, the constant of a `%lti` that of a case, and jumps
that pass nothing, to a node lower than `m`, to the hit of a case or to `mis`. -/
def TNode (mis : Nat) (cas : List SCase) (used : List Nat) (h : Nat → Nat) (m : Nat) (b : Blob) : Prop :=
  b.par = [] ∧ (b.body = [] ∨ ∃ x ∈ cas, b.body = [Pole.imm (A x.c) x.r]) ∧
  (∀ c s z o, b.fin = Termin.lti c s z o → ∃ x ∈ cas, c = x.c) ∧
  ∀ j ∈ getJmps b.fin, j.args = [] ∧
    ((j.there ∈ used ∧ h j.there < m) ∨ (∃ x ∈ cas, j.there = x.hit) ∨ j.there = mis)

theorem tnode_mono {mis : Nat} {cas cas' : List SCase} {used used' : List Nat} {h h' : Nat → Nat} {m m' : Nat}
    {b : Blob} (H : TNode mis cas used h m b) (hc : ∀ x ∈ cas, x ∈ cas')
    (hu : ∀ k ∈ used, k ∈ used' ∧ h' k = h k) (hm : m ≤ m') : TNode mis cas' used' h' m' b := by
  refine ⟨H.1, ?_, fun c s z o e => ?_, fun j hj => ⟨(H.2.2.2 j hj).1, ?_⟩⟩
  · rcases H.2.1 with e | ⟨x, hx, e⟩
    · exact Or.inl e
    · exact Or.inr ⟨x, hc x hx, e⟩
  · obtain ⟨x, hx, e'⟩ := H.2.2.1 c s z o e
    exact ⟨x, hc x hx, e'⟩
  · rcases (H.2.2.2 j hj).2 with ⟨a1, a2⟩ | ⟨x, hx, e⟩ | e
    · exact Or.inl ⟨(hu _ a1).1, by rw [(hu _ a1).2]; omega⟩
    · exact Or.inr (Or.inl ⟨x, hc x hx, e⟩)
    · exact Or.inr (Or.inr e)

/-- A node defines at most the register of one case. -/
theorem tnode_defs {mis : Nat} {cas : List SCase} {used : List Nat} {h : Nat → Nat} {m : Nat} {b : Blob}
    (H : TNode mis cas used h m b) : (blockDefs b).Nodup ∧ ∀ r ∈ blockDefs b, r ∈ cas.map SCase.r := by
  rcases H.2.1 with e | ⟨x, hx, e⟩
  · refine ⟨by simp [blockDefs, H.1, e], fun r hr => ?_⟩
    simp [blockDefs, H.1, e] at hr
  · refine ⟨by simp [blockDefs, H.1, e, aliasDst], fun r hr => ?_⟩
    simp [blockDefs, H.1, e, aliasDst] at hr
    rw [hr]; exact List.mem_map_of_mem hx

/-- **What `stree` makes**, for the static invariant.  `used` are the labels it took, `h` the heights of the
nodes there and `own` the node that holds the `%imm` of a register. -/
theorem stree_sane (d mis : Nat) :
    ∀ (n : Nat) (cas : List SCase) (ids : List Nat) (out : Map Blob) (nb : List Pole) (nf : Termin)
      (ids' : List Nat) (out' : Map Blob),
    stree d mis n cas ids out = some (nb, nf, ids', out') → ids.Nodup → (cas.map SCase.r).Nodup →
    ∃ (used : List Nat) (h own : Nat → Nat), ids = used ++ ids' ∧
      (∀ k, k ∉ used → HoonMap.get out' k = HoonMap.get out k) ∧
      (∀ k ∈ used, h k < n ∧ ∃ b, HoonMap.get out' k = some b ∧ TNode mis cas used h (h k) b ∧
        ∀ r ∈ blockDefs b, own r = k) ∧
      TNode mis cas used h n ⟨[], nb, nf⟩ ∧ ∀ r ∈ blockDefs (⟨[], nb, nf⟩ : Blob), own r ∉ used
  | 0, cas, ids, out, nb, nf, ids', out', h, _, _ => by simp [stree] at h
  | n + 1, [], ids, out, nb, nf, ids', out', h, _, _ => by simp [stree] at h
  | n + 1, [x], ids, out, nb, nf, ids', out', h, _, _ => by
    simp only [stree, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    refine ⟨[], fun _ => 0, fun _ => 0, by simp, fun _ _ => rfl, fun k hk => absurd hk List.not_mem_nil,
      ⟨rfl, Or.inr ⟨x, List.mem_cons_self, rfl⟩, (fun c s z o e => by cases e), fun j hj => ?_⟩,
      fun _ _ => List.not_mem_nil⟩
    simp only [getJmps, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl
    · exact ⟨rfl, Or.inr (Or.inl ⟨x, List.mem_cons_self, rfl⟩)⟩
    · exact ⟨rfl, Or.inr (Or.inr rfl)⟩
  | n + 1, x :: y :: t, ids, out, nb, nf, ids', out', h, hnd, hrn => by
    rw [stree.eq_def] at h
    simp only at h
    generalize hall : x :: y :: t = all at h hrn ⊢
    generalize (all.length / 2) = haf at h
    cases hdr : List.drop haf all with
    | nil => rw [hdr] at h; simp at h
    | cons h0 tl =>
    rw [hdr] at h
    rcases ids with _ | ⟨lid, _ | ⟨rid, rest⟩⟩
    · simp at h
    · simp at h
    simp only at h
    cases hL : stree d mis n (all.take haf) rest out with
    | none => simp [hL] at h
    | some L =>
    obtain ⟨lb, lf, lids, lout⟩ := L
    simp only [hL, Option.bind_some] at h
    cases hR : stree d mis n (h0 :: tl) lids (HoonMap.put lout lid ⟨[], lb, lf⟩) with
    | none => simp [hR] at h
    | some R =>
    obtain ⟨rb, rf, rids, rout⟩ := R
    simp only [hR, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    have e0 : all.take haf ++ (h0 :: tl) = all := by rw [← hdr]; exact List.take_append_drop haf all
    have hrn' : ((all.take haf).map SCase.r ++ (h0 :: tl).map SCase.r).Nodup := by
      rw [← List.map_append, e0]; exact hrn
    obtain ⟨hrL, hrR, hrD⟩ := List.nodup_append.mp hrn'
    have hmT : ∀ x ∈ all.take haf, x ∈ all := fun x hx => List.mem_of_mem_take hx
    have hmD : ∀ x ∈ h0 :: tl, x ∈ all := fun x hx => List.mem_of_mem_drop (hdr ▸ hx : x ∈ all.drop haf)
    have hnd1 := List.nodup_cons.mp hnd
    have hnd2 := List.nodup_cons.mp hnd1.2
    obtain ⟨usedL, hL', ownL, eL, frL, ndL, rootL, rownL⟩ :=
      stree_sane d mis n _ rest out lb lf lids lout hL hnd2.2 hrL
    subst eL
    have hndl := List.nodup_append.mp hnd2.2
    obtain ⟨usedR, hR', ownR, eR, frR, ndR, rootR, rownR⟩ :=
      stree_sane d mis n _ lids _ rb rf rids rout hR hndl.2.1 hrR
    subst eR
    have hlr : lid ≠ rid := fun e => hnd1.1 (by rw [e]; simp)
    have hlL : lid ∉ usedL := fun hk => hnd1.1 (by simp [hk])
    have hlR : lid ∉ usedR := fun hk => hnd1.1 (by simp [hk])
    have hrL' : rid ∉ usedL := fun hk => hnd2.1 (by simp [hk])
    have hrR' : rid ∉ usedR := fun hk => hnd2.1 (by simp [hk])
    have hLR : ∀ k ∈ usedL, k ∉ usedR := fun k hk hk' =>
      hndl.2.2 k hk k (List.mem_append_left _ hk') rfl
    obtain ⟨H, hH⟩ : ∃ H : Nat → Nat, ∀ k, H k = if k = lid ∨ k = rid then n else if k ∈ usedL then hL' k
        else hR' k := ⟨_, fun _ => rfl⟩
    obtain ⟨OWN, hOWN⟩ : ∃ OWN : Nat → Nat, ∀ r, OWN r =
        if r ∈ (all.take haf).map SCase.r then (if r ∈ blockDefs (⟨[], lb, lf⟩ : Blob) then lid else ownL r)
        else (if r ∈ blockDefs (⟨[], rb, rf⟩ : Blob) then rid else ownR r) := ⟨_, fun _ => rfl⟩
    have hHl : H lid = n := by rw [hH]; simp
    have hHr : H rid = n := by rw [hH]; simp
    have hHL : ∀ k ∈ usedL, H k = hL' k := fun k hk => by
      have h1 : k ≠ lid := fun e => hlL (e ▸ hk)
      have h2 : k ≠ rid := fun e => hrL' (e ▸ hk)
      rw [hH]; simp [h1, h2, hk]
    have hHR : ∀ k ∈ usedR, H k = hR' k := fun k hk => by
      have h1 : k ≠ lid := fun e => hlR (e ▸ hk)
      have h2 : k ≠ rid := fun e => hrR' (e ▸ hk)
      have h3 : k ∉ usedL := fun hk' => hLR k hk' hk
      rw [hH]; simp [h1, h2, h3]
    have monoL : ∀ m b, TNode mis (all.take haf) usedL hL' m b →
        TNode mis all (lid :: rid :: (usedL ++ usedR)) H m b := fun m b T =>
      tnode_mono T hmT (fun k hk => ⟨by simp [hk], hHL k hk⟩) (Nat.le_refl _)
    have monoR : ∀ m b, TNode mis (h0 :: tl) usedR hR' m b →
        TNode mis all (lid :: rid :: (usedL ++ usedR)) H m b := fun m b T =>
      tnode_mono T hmD (fun k hk => ⟨by simp [hk], hHR k hk⟩) (Nat.le_refl _)
    have inT : ∀ r ∈ (h0 :: tl).map SCase.r, r ∉ (all.take haf).map SCase.r := fun r hr hr' =>
      hrD r hr' r hr rfl
    refine ⟨lid :: rid :: (usedL ++ usedR), H, OWN, by simp, fun k hk => ?_, fun k hk => ?_, ?_,
      fun r hr => by simp [blockDefs] at hr⟩
    · simp only [List.mem_cons, List.mem_append, not_or] at hk
      rw [HoonMap.get_put, ite_eq_right hk.2.1, frR k hk.2.2.2, HoonMap.get_put, ite_eq_right hk.1,
        frL k hk.2.2.1]
    · simp only [List.mem_cons, List.mem_append] at hk
      rcases hk with e | e | hk | hk
      · -- the left root
        rw [e]
        refine ⟨by rw [hHl]; omega, ⟨[], lb, lf⟩, ?_, by rw [hHl]; exact monoL _ _ rootL, fun r hr => ?_⟩
        · rw [HoonMap.get_put, ite_eq_right hlr, frR lid hlR, HoonMap.get_put, ite_eq_left rfl]
        · have h1 := (tnode_defs rootL).2 r hr
          rw [hOWN, ite_eq_left h1, ite_eq_left hr]
      · -- the right root
        rw [e]
        refine ⟨by rw [hHr]; omega, ⟨[], rb, rf⟩, ?_, by rw [hHr]; exact monoR _ _ rootR, fun r hr => ?_⟩
        · rw [HoonMap.get_put, ite_eq_left rfl]
        · have h1 := (tnode_defs rootR).2 r hr
          have h2 := inT r h1
          rw [hOWN, ite_eq_right h2, ite_eq_left hr]
      · -- a node of the left tree
        obtain ⟨hlt, b, hb, tn, ow⟩ := ndL k hk
        have h1 : k ≠ lid := fun e => hlL (e ▸ hk)
        have h2 : k ≠ rid := fun e => hrL' (e ▸ hk)
        refine ⟨by rw [hHL k hk]; omega, b, ?_, by rw [hHL k hk]; exact monoL _ _ tn, fun r hr => ?_⟩
        · rw [HoonMap.get_put, ite_eq_right h2, frR k (hLR k hk), HoonMap.get_put, ite_eq_right h1]
          exact hb
        · have h3 := (tnode_defs tn).2 r hr
          have h4 : r ∉ blockDefs (⟨[], lb, lf⟩ : Blob) := fun h' => rownL r h' (by rw [ow r hr]; exact hk)
          rw [hOWN, ite_eq_left h3, ite_eq_right h4]; exact ow r hr
      · -- a node of the right tree
        obtain ⟨hlt, b, hb, tn, ow⟩ := ndR k hk
        have h2 : k ≠ rid := fun e => hrR' (e ▸ hk)
        refine ⟨by rw [hHR k hk]; omega, b, ?_, by rw [hHR k hk]; exact monoR _ _ tn, fun r hr => ?_⟩
        · rw [HoonMap.get_put, ite_eq_right h2]
          exact hb
        · have h3 := inT r ((tnode_defs tn).2 r hr)
          have h4 : r ∉ blockDefs (⟨[], rb, rf⟩ : Blob) := fun h' => rownR r h' (by rw [ow r hr]; exact hk)
          rw [hOWN, ite_eq_right h3, ite_eq_right h4]; exact ow r hr
    · refine ⟨rfl, Or.inl rfl, fun c s z o e => ?_, fun j hj => ?_⟩
      · simp only [Termin.lti.injEq] at e
        exact ⟨h0, hmD h0 List.mem_cons_self, e.1.symm⟩
      · simp only [getJmps, List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl
        · exact ⟨rfl, Or.inl ⟨by simp, by rw [hHl]; omega⟩⟩
        · exact ⟨rfl, Or.inl ⟨by simp, by rw [hHr]; omega⟩⟩

/-- **No node of `stree` ends an activation**: the end of the root is no end of an activation, and a block of the
map it returns is a block of the map it was given or ends in no end of an activation. -/
theorem stree_ends (d mis : Nat) :
    ∀ (n : Nat) (cas : List SCase) (ids : List Nat) (out : Map Blob) (nb : List Pole) (nf : Termin)
      (ids' : List Nat) (out' : Map Blob),
    stree d mis n cas ids out = some (nb, nf, ids', out') →
    endsAct nf = false ∧
      ∀ k b, HoonMap.get out' k = some b → HoonMap.get out k = some b ∨ endsAct b.fin = false
  | 0, cas, ids, out, nb, nf, ids', out', h => by simp [stree] at h
  | n + 1, [], ids, out, nb, nf, ids', out', h => by simp [stree] at h
  | n + 1, [x], ids, out, nb, nf, ids', out', h => by
    simp only [stree, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    exact ⟨rfl, fun k b hb => Or.inl hb⟩
  | n + 1, x :: y :: t, ids, out, nb, nf, ids', out', h => by
    rw [stree.eq_def] at h
    simp only at h
    generalize hall : x :: y :: t = all at h
    generalize (all.length / 2) = haf at h
    cases hdr : List.drop haf all with
    | nil => rw [hdr] at h; simp at h
    | cons h0 tl =>
    rw [hdr] at h
    rcases ids with _ | ⟨lid, _ | ⟨rid, rest⟩⟩
    · simp at h
    · simp at h
    simp only at h
    cases hL : stree d mis n (all.take haf) rest out with
    | none => simp [hL] at h
    | some L =>
    obtain ⟨lb, lf, lids, lout⟩ := L
    simp only [hL, Option.bind_some] at h
    cases hR : stree d mis n (h0 :: tl) lids (HoonMap.put lout lid ⟨[], lb, lf⟩) with
    | none => simp [hR] at h
    | some R =>
    obtain ⟨rb, rf, rids, rout⟩ := R
    simp only [hR, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    obtain ⟨eL, aL⟩ := stree_ends d mis n _ rest out lb lf lids lout hL
    obtain ⟨eR, aR⟩ := stree_ends d mis n _ lids _ rb rf rids rout hR
    refine ⟨rfl, fun k b hb => ?_⟩
    rw [HoonMap.get_put] at hb
    split at hb
    · cases hb; exact Or.inr eR
    · rcases aR k b hb with hb2 | he
      · rw [HoonMap.get_put] at hb2
        split at hb2
        · cases hb2; exact Or.inr eL
        · exact aL k b hb2
      · exact Or.inr he

/-! ## The invariant -/

/-- **What the blocks so far have**, of what `+eval-sane` checks. -/
structure SWE (bl out : Map Blob) : Prop where
  ends : ∀ k b, HoonMap.get out k = some b → EndsJ out b
  rank : ∃ ρ : Nat → Nat, ∀ k b j, HoonMap.get out k = some b → j ∈ getJmps b.fin → ρ j.there < ρ k
  zero : (HoonMap.get out 0).isSome
  nd : ∀ k b, HoonMap.get out k = some b → (blockDefs b).Nodup
  dj : ∀ k k' b b' r, k ≠ k' → HoonMap.get out k = some b → HoonMap.get out k' = some b' → r ∈ blockDefs b →
    r ∉ blockDefs b'
  back : ∀ k b r, HoonMap.get out k = some b → r ∈ blockDefs b →
    ∃ k0 b0, HoonMap.get bl k0 = some b0 ∧ r ∈ blockDefs b0
  /-- the static bracket of the hints (`proofs/Sound/Interpreter/PairOf.lean`) at block `0`, if the blocks
  before the pass have it -/
  safe : SkaModel.Safe bl 0 [] → SkaModel.Safe out 0 []

/-- The blocks before the pass have the invariant. -/
theorem swe_init {n : Nat} {R : Shapes} {r : Rets} {bl : Map Blob} (hp : PreSw n R r bl) : SWE bl bl := by
  obtain ⟨ρ, L, hI⟩ := hp.st
  have hD : DInv bl := hp.tot.1.1
  have hO : DefOnceR bl := hp.tot.2.2.2
  have hN : NoLti bl := hp.tot.2.2.1
  have reach : ∀ k b, HoonMap.get bl k = some b → Reach bl k := fun k b hb => hp.all k (by rw [hb]; rfl)
  refine ⟨fun k b hb => ⟨fun c s z o e => absurd e (hN k b hb c s z o), fun j hj => ?_⟩, ⟨ρ, hI.rank⟩, hI.zero,
    fun k b hb => ?_, fun k k' b b' r hne hb hb' hr hr' => ?_, fun k b r hb hr => ⟨k, b, hb, hr⟩, fun h => h⟩
  · obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp (hI.closed k b j hb hj)
    refine ⟨t, ht, hI.arity k b j t hb hj ht, ?_⟩
    cases hf : b.fin
    all_goals first
      | exact Or.inl ⟨_, rfl⟩
      | exact absurd hf (hN k b hb _ _ _ _)
      | (rw [hf] at hj; simp [getJmps] at hj; done)
      | exact Or.inr (hI.two k b j hb (by simp [hf, TotOpt.twoWay]) hj)
  · show (b.par ++ b.body.filterMap aliasDst).Nodup
    refine List.nodup_append.mpr ⟨hD.1.1 k b hb, nodup_filterMap_of_idx fun i i' a a' r h1 h2 f1 f2 => ?_,
      fun x hx y hy e => ?_⟩
    · have h3 := hO r (k, some i) (k, some i') (reach k b hb) ⟨b, a, hb, h1, f1⟩ (reach k b hb)
        ⟨b, a', hb, h2, f2⟩
      simpa using h3
    · subst e
      obtain ⟨a, ha, fa⟩ := List.mem_filterMap.mp hy
      obtain ⟨i, hi⟩ := List.getElem?_of_mem ha
      have h3 := hO x (k, none) (k, some i) (reach k b hb) ⟨b, hb, hx⟩ (reach k b hb) ⟨b, a, hb, hi, fa⟩
      simp at h3
  · obtain ⟨s, hs⟩ := site_of hb hr
    obtain ⟨s', hs'⟩ := site_of hb' hr'
    have h3 := hO r (k, s) (k', s') (reach k b hb) hs (reach k' b' hb') hs'
    exact hne (congrArg Prod.fst h3)

/-- **The invariant is what `+eval-sane` checks.** -/
theorem swe_sane {n : Nat} {bl out : Map Blob} (E : SWE bl out) (hA : ArgsFree n bl) (hall : AllReach bl)
    (hparts : PartsOK out) : SaneInv n out := by
  obtain ⟨ρ, hρ⟩ := E.rank
  have closed : ∀ o, Reach out o → (HoonMap.get out o).isSome := by
    intro o ho
    induction ho with
    | zero => exact E.zero
    | @jump o' b j _ hb hj _ =>
      obtain ⟨t, ht, -⟩ := (E.ends o' b hb).2 j hj
      rw [ht]; rfl
  refine ⟨fun o b hb => ⟨(E.ends o b hb).1, (hparts o b hb).1, (hparts o b hb).2, (E.ends o b hb).2⟩,
    ⟨ρ, fun o b j _ hb hj => hρ o b j hb hj⟩, closed, fun o b _ hb => ?_, ?_, fun o b _ hb r hr => ?_⟩
  · have h1 : (b.par ++ b.body.filterMap aliasDst).Nodup := E.nd o b hb
    exact (List.nodup_append.mp h1).1
  · intro r s s' _ hs _ hs'
    obtain ⟨k, x⟩ := s
    obtain ⟨k', x'⟩ := s'
    obtain ⟨b, hb, hr⟩ := site_mem hs
    obtain ⟨b', hb', hr'⟩ := site_mem hs'
    by_cases hk : k = k'
    · subst hk
      have h1 : (b.par ++ b.body.filterMap aliasDst).Nodup := E.nd k b hb
      obtain ⟨-, h2, h3⟩ := List.nodup_append.mp h1
      cases x with
      | none =>
        cases x' with
        | none => rfl
        | some i' =>
          exfalso
          obtain ⟨b1, hb1, hp⟩ := hs
          obtain ⟨b2, op, hb2, hi, hd⟩ := hs'
          rw [hb] at hb1 hb2; cases hb1; cases hb2
          exact h3 r hp r (List.mem_filterMap.mpr ⟨op, List.mem_of_getElem? hi, hd⟩) rfl
      | some i =>
        cases x' with
        | none =>
          exfalso
          obtain ⟨b1, hb1, hp⟩ := hs'
          obtain ⟨b2, op, hb2, hi, hd⟩ := hs
          rw [hb] at hb1 hb2; cases hb1; cases hb2
          exact h3 r hp r (List.mem_filterMap.mpr ⟨op, List.mem_of_getElem? hi, hd⟩) rfl
        | some i' =>
          obtain ⟨b1, op, hb1, hi, hd⟩ := hs
          obtain ⟨b2, op', hb2, hi', hd'⟩ := hs'
          rw [hb] at hb1 hb2; cases hb1; cases hb2
          rw [nodup_filterMap_idx h2 hi hi' hd hd']
    · exact absurd hr' (E.dj k k' b b' r hk hb hb' hr)
  · obtain ⟨k0, b0, hb0, hr0⟩ := E.back o b r hb hr
    exact hA.defs (hall k0 (by rw [hb0]; rfl)) hb0 r hr0

/-! ## One chain -/

/-- **The step of the invariant for a chain of either kind.**  The head `o` keeps its parameters; the labels
`Del` lose their blocks, those of `N` get nodes with the heights `hh` below `B`; no other block changes.  The
nodes and the head jump, passing nothing, to nodes and to the exits `X`, which are blocks without parameters
outside `Del`, below the head in every rank.  The nodes define registers of `RG` only, which the blocks before
define at the head or in `Del`, and `own` says which node defines one. -/
theorem swe_step {bl out out' : Map Blob} {o : Nat} {bo bo' : Blob} (E : SWE bl out)
    (Del X RG : Nat → Prop) (N : List Nat) (hh own : Nat → Nat) (B : Nat)
    (hbo : HoonMap.get out o = some bo) (hbo' : HoonMap.get out' o = some bo') (hpar : bo'.par = bo.par)
    (hoD : ¬ Del o) (h0 : ¬ Del 0)
    (hfr : ∀ k, k ≠ o → ¬ Del k → HoonMap.get out' k = HoonMap.get out k)
    (hdel : ∀ k, Del k → k ∉ N → HoonMap.get out' k = none)
    (hN : ∀ k ∈ N, Del k ∧ hh k < B ∧ ∃ b, HoonMap.get out' k = some b ∧ b.par = [] ∧
      (∀ c s z o', b.fin = Termin.lti c s z o' → c < 2147483648) ∧
      (∀ j ∈ getJmps b.fin, j.args = [] ∧ ((j.there ∈ N ∧ hh j.there < hh k) ∨ X j.there)) ∧
      (blockDefs b).Nodup ∧ ∀ r ∈ blockDefs b, RG r ∧ own r = k ∧ r ∉ blockDefs bo')
    (hH : (∀ c s z o', bo'.fin = Termin.lti c s z o' → c < 2147483648) ∧
      (∀ j ∈ getJmps bo'.fin, j.args = [] ∧ (j.there ∈ N ∨ X j.there)) ∧
      (blockDefs bo').Nodup ∧ ∀ r ∈ blockDefs bo', r ∈ blockDefs bo ∨ RG r)
    (hX : ∀ x, X x → ¬ Del x ∧ x ≠ o ∧ ∃ tb, HoonMap.get out x = some tb ∧ tb.par = [])
    (hXr : ∀ ρ : Nat → Nat, (∀ k b j, HoonMap.get out k = some b → j ∈ getJmps b.fin → ρ j.there < ρ k) →
      ∀ x, X x → ρ x < ρ o)
    (hXne : ∃ x, X x)
    (hinto : ∀ k b j, HoonMap.get out k = some b → k ≠ o → ¬ Del k → j ∈ getJmps b.fin → ¬ Del j.there)
    (hRG : ∀ r, RG r → (∀ k b, HoonMap.get out k = some b → r ∈ blockDefs b → k = o ∨ Del k) ∧
      ∃ k b, HoonMap.get out k = some b ∧ r ∈ blockDefs b)
    (hS : (∀ h : List Hin, stepHin bo'.body h = stepHin bo.body h) ∧ endsAct bo'.fin = false ∧
      (∀ k ∈ N, ∀ b, HoonMap.get out' k = some b → (∀ p ∈ b.body, QuietOp p) ∧ endsAct b.fin = false) ∧
      ∀ (Q : Nat → List Hin → Prop) (h : List Hin), (∀ j ∈ getJmps bo.fin, SafeQ Q out j.there h) →
        ∀ x, X x → SafeQ Q out x h) :
    SWE bl out' := by
  have cls : ∀ k b, HoonMap.get out' k = some b →
      (k = o ∧ b = bo') ∨ k ∈ N ∨ (k ≠ o ∧ ¬ Del k ∧ k ∉ N ∧ HoonMap.get out k = some b) := by
    intro k b hb
    by_cases hk : k = o
    · rw [hk, hbo'] at hb
      exact Or.inl ⟨hk, (Option.some.inj hb).symm⟩
    by_cases hkN : k ∈ N
    · exact Or.inr (Or.inl hkN)
    by_cases hkD : Del k
    · rw [hdel k hkD hkN] at hb; cases hb
    · exact Or.inr (Or.inr ⟨hk, hkD, hkN, by rw [← hfr k hk hkD]; exact hb⟩)
  have nodeB : ∀ k ∈ N, ∀ b, HoonMap.get out' k = some b → Del k ∧ hh k < B ∧ b.par = [] ∧
      (∀ c s z o', b.fin = Termin.lti c s z o' → c < 2147483648) ∧
      (∀ j ∈ getJmps b.fin, j.args = [] ∧ ((j.there ∈ N ∧ hh j.there < hh k) ∨ X j.there)) ∧
      (blockDefs b).Nodup ∧ ∀ r ∈ blockDefs b, RG r ∧ own r = k ∧ r ∉ blockDefs bo' := by
    intro k hk b hb
    obtain ⟨h1, h2, b1, hb1, h3⟩ := hN k hk
    rw [hb] at hb1
    rw [← Option.some.inj hb1] at h3
    exact ⟨h1, h2, h3⟩
  have unRG : ∀ k b, k ≠ o → ¬ Del k → HoonMap.get out k = some b → ∀ r ∈ blockDefs b, ¬ RG r :=
    fun k b hk hkD hb r hr hrg => ((hRG r hrg).1 k b hb hr).elim hk hkD
  have tN : ∀ k ∈ N, ∃ tb, HoonMap.get out' k = some tb ∧ tb.par = [] := fun k hk => by
    obtain ⟨-, -, b, hb, hp, -⟩ := hN k hk
    exact ⟨b, hb, hp⟩
  have tX : ∀ x, X x → ∃ tb, HoonMap.get out' x = some tb ∧ tb.par = [] := fun x hx => by
    obtain ⟨h1, h2, tb, htb, hp⟩ := hX x hx
    exact ⟨tb, by rw [hfr x h2 h1]; exact htb, hp⟩
  have xN : ∀ x, X x → x ∉ N := fun x hx hxN => (hX x hx).1 (hN x hxN).1
  have ends : ∀ k b, HoonMap.get out' k = some b → EndsJ out' b := by
    intro k b hb
    rcases cls k b hb with ⟨e1, e2⟩ | hkN | ⟨hk, hkD, hkN, hbk⟩
    · rw [e2]
      refine ⟨hH.1, fun j hj => ?_⟩
      obtain ⟨ha, ht⟩ := hH.2.1 j hj
      obtain ⟨tb, htb, hp⟩ := ht.elim (tN _) (tX _)
      exact ⟨tb, htb, by simp [ha, hp], Or.inr ha⟩
    · obtain ⟨-, -, -, hl, hj1, -⟩ := nodeB k hkN b hb
      refine ⟨hl, fun j hj => ?_⟩
      obtain ⟨ha, ht⟩ := hj1 j hj
      obtain ⟨tb, htb, hp⟩ := ht.elim (fun h => tN _ h.1) (tX _)
      exact ⟨tb, htb, by simp [ha, hp], Or.inr ha⟩
    · obtain ⟨hl, hj1⟩ := E.ends k b hbk
      refine ⟨hl, fun j hj => ?_⟩
      obtain ⟨t, ht, hlen, hor⟩ := hj1 j hj
      have hjD := hinto k b j hbk hk hkD hj
      by_cases hjo : j.there = o
      · rw [hjo, hbo] at ht
        rw [← Option.some.inj ht] at hlen
        exact ⟨bo', by rw [hjo]; exact hbo', by rw [hpar]; exact hlen, hor⟩
      · exact ⟨t, by rw [hfr _ hjo hjD]; exact ht, hlen, hor⟩
  have rank : ∃ ρ : Nat → Nat, ∀ k b j, HoonMap.get out' k = some b → j ∈ getJmps b.fin →
      ρ j.there < ρ k := by
    obtain ⟨ρ, hρ⟩ := E.rank
    have hx := hXr ρ hρ
    obtain ⟨x0, hx0⟩ := hXne
    obtain ⟨m, hm⟩ : ∃ m, ρ o = m + 1 := ⟨ρ o - 1, by have := hx x0 hx0; omega⟩
    have hB1 : ∀ a c : Nat, a < c → a * (B + 1) + (B + 1) ≤ c * (B + 1) := fun a c h => by
      have h1 : (a + 1) * (B + 1) ≤ c * (B + 1) := Nat.mul_le_mul_right (B + 1) h
      rw [Nat.add_mul, Nat.one_mul] at h1
      exact h1
    have hB2 : ∀ a : Nat, a ≤ m → a * (B + 1) ≤ m * (B + 1) := fun a h => Nat.mul_le_mul_right (B + 1) h
    have hmo : ρ o * (B + 1) = m * (B + 1) + (B + 1) := by rw [hm, Nat.add_mul, Nat.one_mul]
    obtain ⟨R, hR⟩ : ∃ R : Nat → Nat, ∀ k, R k = if k ∈ N then m * (B + 1) + 1 + hh k else ρ k * (B + 1) :=
      ⟨_, fun _ => rfl⟩
    have rN : ∀ k ∈ N, R k = m * (B + 1) + 1 + hh k := fun k hk => by rw [hR, ite_eq_left hk]
    have rO : ∀ k, k ∉ N → R k = ρ k * (B + 1) := fun k hk => by rw [hR, ite_eq_right hk]
    have hoN : o ∉ N := fun h => hoD (hN o h).1
    have rX : ∀ x, X x → R x ≤ m * (B + 1) := fun x hxX => by
      rw [rO x (xN x hxX)]
      exact hB2 _ (by have := hx x hxX; omega)
    refine ⟨R, fun k b j hb hj => ?_⟩
    rcases cls k b hb with ⟨e1, e2⟩ | hkN | ⟨hk, hkD, hkN, hbk⟩
    · rw [e2] at hj
      rw [e1, rO o hoN, hmo]
      rcases (hH.2.1 j hj).2 with h1 | h1
      · rw [rN _ h1]
        have := (hN _ h1).2.1
        omega
      · have := rX _ h1
        omega
    · rw [rN k hkN]
      obtain ⟨-, -, -, -, hj1, -⟩ := nodeB k hkN b hb
      rcases (hj1 j hj).2 with ⟨h1, h2⟩ | h1
      · rw [rN _ h1]; omega
      · have := rX _ h1
        omega
    · have hjD := hinto k b j hbk hk hkD hj
      have hjN : j.there ∉ N := fun h => hjD (hN _ h).1
      rw [rO k hkN, rO _ hjN]
      have := hB1 _ _ (hρ k b j hbk hj)
      omega
  have zero : (HoonMap.get out' 0).isSome := by
    by_cases h : (0 : Nat) = o
    · rw [show HoonMap.get out' 0 = some bo' from h ▸ hbo']; rfl
    · rw [hfr 0 h h0]; exact E.zero
  have nd : ∀ k b, HoonMap.get out' k = some b → (blockDefs b).Nodup := by
    intro k b hb
    rcases cls k b hb with ⟨e1, e2⟩ | hkN | ⟨hk, hkD, hkN, hbk⟩
    · rw [e2]; exact hH.2.2.1
    · exact (nodeB k hkN b hb).2.2.2.2.2.1
    · exact E.nd k b hbk
  have nodeF : ∀ k ∈ N, ∀ b, HoonMap.get out' k = some b → ∀ r ∈ blockDefs b,
      RG r ∧ own r = k ∧ r ∉ blockDefs bo' := fun k hk b hb => (nodeB k hk b hb).2.2.2.2.2.2
  have dj : ∀ k k' b b' r, k ≠ k' → HoonMap.get out' k = some b → HoonMap.get out' k' = some b' →
      r ∈ blockDefs b → r ∉ blockDefs b' := by
    intro k k' b b' r hne hb hb' hr hr'
    rcases cls k b hb with ⟨e1, e2⟩ | hkN | ⟨hk, hkD, hkN, hbk⟩ <;>
      rcases cls k' b' hb' with ⟨e1', e2'⟩ | hkN' | ⟨hk', hkD', hkN', hbk'⟩
    · exact hne (e1.trans e1'.symm)
    · rw [e2] at hr
      exact (nodeF k' hkN' b' hb' r hr').2.2 hr
    · rw [e2] at hr
      rcases hH.2.2.2 r hr with h1 | h1
      · exact E.dj o k' bo b' r (fun e => hk' e.symm) hbo hbk' h1 hr'
      · exact unRG k' b' hk' hkD' hbk' r hr' h1
    · rw [e2'] at hr'
      exact (nodeF k hkN b hb r hr).2.2 hr'
    · have h1 := (nodeF k hkN b hb r hr).2.1
      have h2 := (nodeF k' hkN' b' hb' r hr').2.1
      exact hne (h1.symm.trans h2)
    · exact unRG k' b' hk' hkD' hbk' r hr' (nodeF k hkN b hb r hr).1
    · rw [e2'] at hr'
      rcases hH.2.2.2 r hr' with h1 | h1
      · exact E.dj k o b bo r hk hbk hbo hr h1
      · exact unRG k b hk hkD hbk r hr h1
    · exact unRG k b hk hkD hbk r hr (nodeF k' hkN' b' hb' r hr').1
    · exact E.dj k k' b b' r hne hbk hbk' hr hr'
  have back : ∀ k b r, HoonMap.get out' k = some b → r ∈ blockDefs b →
      ∃ k0 b0, HoonMap.get bl k0 = some b0 ∧ r ∈ blockDefs b0 := by
    intro k b r hb hr
    have viaRG : RG r → ∃ k0 b0, HoonMap.get bl k0 = some b0 ∧ r ∈ blockDefs b0 := fun h => by
      obtain ⟨k1, b1, hb1, hr1⟩ := (hRG r h).2
      exact E.back k1 b1 r hb1 hr1
    rcases cls k b hb with ⟨e1, e2⟩ | hkN | ⟨hk, hkD, hkN, hbk⟩
    · rw [e2] at hr
      rcases hH.2.2.2 r hr with h1 | h1
      · exact E.back o bo r hbo h1
      · exact viaRG h1
    · exact viaRG (nodeF k hkN b hb r hr).1
    · exact E.back k b r hbk hr
  have safe : SkaModel.Safe bl 0 [] → SkaModel.Safe out' 0 [] := by
    intro hs0
    have key : SafeQ (fun k h => ¬ Del k → SkaModel.Safe out' k h) out 0 [] := by
      refine Safe.deco (fun k b h h' hb h1 h2 h3 hkD => ?_) (E.safe hs0)
      by_cases hk : k = o
      · rw [hk] at hb ⊢
        rw [hbo] at hb; cases hb
        have hX' : ∀ x, X x → SkaModel.Safe out' x h' := fun x hx =>
          (hS.2.2.2 _ h' h3 x hx).inv.1 (hX x hx).1
        have hNs : ∀ (m n : Nat), n ∈ N → hh n < m → SkaModel.Safe out' n h' := by
          intro m
          induction m with
          | zero => intro n _ hlt; omega
          | succ m ih =>
            intro n hn hlt
            obtain ⟨-, -, bn, hbn, -, -, hj, -⟩ := hN n hn
            obtain ⟨hq, he⟩ := hS.2.2.1 n hn bn hbn
            refine SkaModel.Safe.mk hbn (stepHin_quiet _ hq h') (fun hx => by rw [he] at hx; cases hx)
              (fun j hjm => ?_)
            rcases (hj j hjm).2 with ⟨a1, a2⟩ | a
            · exact ih _ a1 (by omega)
            · exact hX' _ a
        refine SkaModel.Safe.mk hbo' (h' := h') (by rw [hS.1]; exact h1)
          (fun hx => by rw [hS.2.1] at hx; cases hx) (fun j hjm => ?_)
        rcases (hH.2.1 j hjm).2 with a | a
        · exact hNs (hh j.there + 1) _ a (Nat.lt_succ_self _)
        · exact hX' _ a
      · have hb' : HoonMap.get out' k = some b := by rw [hfr k hk hkD]; exact hb
        exact SkaModel.Safe.mk hb' h1 h2 (fun j hj => (h3 j hj).inv.1 (hinto k b j hb hk hkD hj))
    exact key.inv.1 h0
  exact ⟨ends, rank, zero, nd, dj, back, safe⟩

/-! ## The blocks of a chain -/

theorem tagBlocks_mem {M : Map Blob} {s mis : Nat} : ∀ (cs : List STest), TagBlocks M s mis cs → ∀ t ∈ cs,
    ∃ l r body, HoonMap.get M t.y = some ⟨[], body, Termin.eqq l r ⟨[], t.hit⟩ ⟨[], t.miss⟩⟩ ∧
      (body = [Pole.hed s t.d, Pole.imm (A t.c) t.r] ∨ body = [Pole.imm (A t.c) t.r, Pole.hed s t.d])
  | [], h, _, _ => False.elim h
  | t :: rest, ⟨_, _, _, _, ⟨l, r, body, hb, _, hbody⟩, _, hr⟩, t', ht' => by
    rcases List.mem_cons.mp ht' with e | h
    · subst e; exact ⟨l, r, body, hb, hbody⟩
    · exact tagBlocks_mem rest (hr (List.ne_nil_of_mem h)) t' h

theorem tagBlocks_last {M : Map Blob} {s mis : Nat} : ∀ (cs : List STest), TagBlocks M s mis cs →
    ∃ t ∈ cs, t.miss = mis
  | [], h => False.elim h
  | [t], ⟨_, _, _, _, _, hm, _⟩ => ⟨t, List.mem_cons_self, hm⟩
  | t :: t2 :: rest, ⟨_, _, _, _, _, _, hr⟩ => by
    obtain ⟨t', ht', e⟩ := tagBlocks_last (t2 :: rest) (hr (List.cons_ne_nil _ _))
    exact ⟨t', List.mem_cons_of_mem _ ht', e⟩

/-- A rank that falls along the jumps is, at every hit of a chain and at its final miss, below any bound of
the two sides of its first test. -/
theorem tagBlocks_rank {M : Map Blob} {s mis : Nat} (ρ : Nat → Nat)
    (hρ : ∀ k b j, HoonMap.get M k = some b → j ∈ getJmps b.fin → ρ j.there < ρ k) :
    ∀ (cs : List STest) (p : Nat), TagBlocks M s mis cs →
      (∀ t, cs.head? = some t → ρ t.y < p ∧ ρ t.miss < p) → (∀ t ∈ cs, ρ t.hit < p) ∧ ρ mis < p
  | [], _, h, _ => False.elim h
  | [t], p, ⟨_, _, _, _, ⟨l, r, body, hb, _, _⟩, hm, _⟩, hp => by
    have h1 := hp t rfl
    have h2 : ρ t.hit < ρ t.y := hρ _ _ ⟨[], t.hit⟩ hb (by simp [getJmps])
    have hm' : t.miss = mis := hm
    refine ⟨fun t' ht' => ?_, by rw [← hm']; exact h1.2⟩
    rw [List.mem_singleton] at ht'
    rw [ht']; omega
  | t :: t2 :: rest, p, ⟨_, _, _, _, ⟨l, r, body, hb, _, _⟩, hm, hr⟩, hp => by
    have h1 := hp t rfl
    have h2 : ρ t.hit < ρ t.y := hρ _ _ ⟨[], t.hit⟩ hb (by simp [getJmps])
    have hm' : HoonMap.get M t.miss = some ⟨[], [], Termin.clq s ⟨[], t2.y⟩ ⟨[], t2.miss⟩⟩ := hm
    have h3 : ρ t2.y < ρ t.miss := hρ _ _ ⟨[], t2.y⟩ hm' (by simp [getJmps])
    have h4 : ρ t2.miss < ρ t.miss := hρ _ _ ⟨[], t2.miss⟩ hm' (by simp [getJmps])
    obtain ⟨ih1, ih2⟩ := tagBlocks_rank ρ hρ (t2 :: rest) p (hr (List.cons_ne_nil _ _)) (fun t' e => by
      simp only [List.head?_cons, Option.some.injEq] at e
      rw [← e]; omega)
    refine ⟨fun t' ht' => ?_, ih2⟩
    rcases List.mem_cons.mp ht' with e | h
    · rw [e]; omega
    · exact ih1 t' h

theorem plainBlocks_mem {M : Map Blob} {d mis : Nat} : ∀ (ps : List (Nat × SPlain)), PlainBlocks M d mis ps →
    ∀ t ∈ ps, ∃ l r, HoonMap.get M t.1 =
      some ⟨[], [Pole.imm (A t.2.c) t.2.r], Termin.eqq l r ⟨[], t.2.hit⟩ ⟨[], t.2.miss⟩⟩
  | [], h, _, _ => False.elim h
  | t :: rest, ⟨_, ⟨l, r, hb, _⟩, _, hr⟩, t', ht' => by
    rcases List.mem_cons.mp ht' with e | h
    · subst e; exact ⟨l, r, hb⟩
    · exact plainBlocks_mem rest (hr (List.ne_nil_of_mem h)) t' h

theorem plainBlocks_last {M : Map Blob} {d mis : Nat} : ∀ (ps : List (Nat × SPlain)), PlainBlocks M d mis ps →
    ∃ t ∈ ps, t.2.miss = mis
  | [], h => False.elim h
  | [t], ⟨_, _, hm, _⟩ => ⟨t, List.mem_cons_self, hm⟩
  | t :: t2 :: rest, ⟨_, _, _, hr⟩ => by
    obtain ⟨t', ht', e⟩ := plainBlocks_last (t2 :: rest) (hr (List.cons_ne_nil _ _))
    exact ⟨t', List.mem_cons_of_mem _ ht', e⟩

theorem plainBlocks_rank {M : Map Blob} {d mis : Nat} (ρ : Nat → Nat)
    (hρ : ∀ k b j, HoonMap.get M k = some b → j ∈ getJmps b.fin → ρ j.there < ρ k) :
    ∀ (ps : List (Nat × SPlain)) (p : Nat), PlainBlocks M d mis ps →
      (∀ t, ps.head? = some t → ρ t.1 < p) → (∀ t ∈ ps, ρ t.2.hit < p) ∧ ρ mis < p
  | [], _, h, _ => False.elim h
  | [t], p, ⟨_, ⟨l, r, hb, _⟩, hm, _⟩, hp => by
    have h1 := hp t rfl
    have h2 : ρ t.2.hit < ρ t.1 := hρ _ _ ⟨[], t.2.hit⟩ hb (by simp [getJmps])
    have h3 : ρ t.2.miss < ρ t.1 := hρ _ _ ⟨[], t.2.miss⟩ hb (by simp [getJmps])
    have hm' : t.2.miss = mis := hm
    refine ⟨fun t' ht' => ?_, by rw [← hm']; omega⟩
    rw [List.mem_singleton] at ht'
    rw [ht']; omega
  | t :: t2 :: rest, p, ⟨_, ⟨l, r, hb, _⟩, hm, hr⟩, hp => by
    have h1 := hp t rfl
    have h2 : ρ t.2.hit < ρ t.1 := hρ _ _ ⟨[], t.2.hit⟩ hb (by simp [getJmps])
    have h3 : ρ t.2.miss < ρ t.1 := hρ _ _ ⟨[], t.2.miss⟩ hb (by simp [getJmps])
    have hm' : t.2.miss = t2.1 := hm
    obtain ⟨ih1, ih2⟩ := plainBlocks_rank ρ hρ (t2 :: rest) p (hr (List.cons_ne_nil _ _)) (fun t' e => by
      simp only [List.head?_cons, Option.some.injEq] at e
      rw [← e, ← hm']; omega)
    refine ⟨fun t' ht' => ?_, ih2⟩
    rcases List.mem_cons.mp ht' with e | h
    · rw [e]; omega
    · exact ih1 t' h

/-- The hits of a tagged chain and its final miss are entered with the stack of the two sides of its first
test: the blocks between have no hint op. -/
theorem tagBlocks_safeQ {M : Map Blob} {s mis : Nat} {Q : Nat → List Hin → Prop} {h : List Hin} :
    ∀ (cs : List STest), TagBlocks M s mis cs →
      (∀ t, cs.head? = some t → SafeQ Q M t.y h ∧ SafeQ Q M t.miss h) →
      (∀ t ∈ cs, SafeQ Q M t.hit h) ∧ SafeQ Q M mis h
  | [], hT, _ => False.elim hT
  | [t], ⟨_, _, _, _, ⟨l, r, body, hb, _, hbody⟩, hm, _⟩, hp => by
    obtain ⟨hy, hmiss⟩ := hp t rfl
    have hm' : t.miss = mis := hm
    obtain ⟨-, b', h', hb', h1, -, h3⟩ := hy.inv
    rw [hb] at hb'; cases hb'
    have hq : stepHin body h = some h := by rcases hbody with e | e <;> rw [e] <;> rfl
    have e : some h = some h' := hq.symm.trans h1
    cases e
    refine ⟨fun t' ht' => ?_, by rw [← hm']; exact hmiss⟩
    rw [List.mem_singleton.mp ht']; exact h3 ⟨[], t.hit⟩ (by simp [getJmps])
  | t :: t2 :: rest, ⟨_, _, _, _, ⟨l, r, body, hb, _, hbody⟩, hm, hr⟩, hp => by
    obtain ⟨hy, hmiss⟩ := hp t rfl
    have hm' : HoonMap.get M t.miss = some ⟨[], [], Termin.clq s ⟨[], t2.y⟩ ⟨[], t2.miss⟩⟩ := hm
    obtain ⟨-, b', h', hb', h1, -, h3⟩ := hy.inv
    rw [hb] at hb'; cases hb'
    have hq : stepHin body h = some h := by rcases hbody with e | e <;> rw [e] <;> rfl
    have e : some h = some h' := hq.symm.trans h1
    cases e
    obtain ⟨-, b2, h2, hb2, e2, -, j2⟩ := hmiss.inv
    rw [hm'] at hb2; cases hb2
    have e3 : some h = some h2 := e2
    cases e3
    obtain ⟨ih1, ih2⟩ := tagBlocks_safeQ (t2 :: rest) (hr (List.cons_ne_nil _ _)) (fun t' e => by
      simp only [List.head?_cons, Option.some.injEq] at e
      rw [← e]; exact ⟨j2 ⟨[], t2.y⟩ (by simp [getJmps]), j2 ⟨[], t2.miss⟩ (by simp [getJmps])⟩)
    refine ⟨fun t' ht' => ?_, ih2⟩
    rcases List.mem_cons.mp ht' with e | h'
    · rw [e]; exact h3 ⟨[], t.hit⟩ (by simp [getJmps])
    · exact ih1 t' h'

/-- The hits of a plain chain behind its head and its final miss are entered with the stack of its first
block. -/
theorem plainBlocks_safeQ {M : Map Blob} {d mis : Nat} {Q : Nat → List Hin → Prop} {h : List Hin} :
    ∀ (ps : List (Nat × SPlain)), PlainBlocks M d mis ps →
      (∀ t, ps.head? = some t → SafeQ Q M t.1 h) → (∀ t ∈ ps, SafeQ Q M t.2.hit h) ∧ SafeQ Q M mis h
  | [], hT, _ => False.elim hT
  | [t], ⟨_, ⟨l, r, hb, _⟩, hm, _⟩, hp => by
    have hy := hp t rfl
    have hm' : t.2.miss = mis := hm
    obtain ⟨-, b', h', hb', h1, -, h3⟩ := hy.inv
    rw [hb] at hb'; cases hb'
    have e : some h = some h' := h1
    cases e
    refine ⟨fun t' ht' => ?_, by rw [← hm']; exact h3 ⟨[], t.2.miss⟩ (by simp [getJmps])⟩
    rw [List.mem_singleton.mp ht']; exact h3 ⟨[], t.2.hit⟩ (by simp [getJmps])
  | t :: t2 :: rest, ⟨_, ⟨l, r, hb, _⟩, hm, hr⟩, hp => by
    have hy := hp t rfl
    have hm' : t.2.miss = t2.1 := hm
    obtain ⟨-, b', h', hb', h1, -, h3⟩ := hy.inv
    rw [hb] at hb'; cases hb'
    have e : some h = some h' := h1
    cases e
    obtain ⟨ih1, ih2⟩ := plainBlocks_safeQ (t2 :: rest) (hr (List.cons_ne_nil _ _)) (fun t' e => by
      simp only [List.head?_cons, Option.some.injEq] at e
      rw [← e, ← hm']; exact h3 ⟨[], t.2.miss⟩ (by simp [getJmps]))
    refine ⟨fun t' ht' => ?_, ih2⟩
    rcases List.mem_cons.mp ht' with e | h'
    · rw [e]; exact h3 ⟨[], t.2.hit⟩ (by simp [getJmps])
    · exact ih1 t' h'

/-! ## A tagged chain -/

/-- **One tagged chain keeps the invariant.**  `hinto`: no block outside the chain jumps into it. -/
theorem swe_tag_step {bl out out' : Map Blob} {fuel o : Nat} {t0 : STest} {tl : List STest}
    {done done' : List Nat} (E : SWE bl out) (H : TagHyp out o t0 tl)
    (hsm : ∀ t ∈ t0 :: tl, t.c < 2147483648)
    (hinto : ∀ k b j, HoonMap.get out k = some b → k ≠ o → ¬ TagIn t0 tl k → j ∈ getJmps b.fin →
      ¬ TagIn t0 tl j.there)
    (h : switchTag out out fuel o (t0 :: tl) done = some (out', done')) : SWE bl out' := by
  rw [switchTag] at h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨cas, hc, ⟨nb, nf, ids2, nout⟩, hs, b, hb, he⟩ := h
  simp only [Prod.mk.injEq] at he
  obtain ⟨hout, -⟩ := he
  have hc' : casesOf ((t0 :: tl).map tagCase) = some cas := hc
  obtain ⟨hpw, hsp⟩ := cases_spec hc'
  have hct : ∀ x ∈ cas, ∃ t ∈ t0 :: tl, x = tagCase t := by
    intro x hx
    have hf := (hsp x.c x).mp ⟨hx, rfl⟩
    obtain ⟨t, ht, e⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hf)
    exact ⟨t, ht, e.symm⟩
  have tyIn : ∀ t ∈ t0 :: tl, TagIn t0 tl t.y := by
    intro t ht
    rcases List.mem_cons.mp ht with e | ht
    · exact Or.inl (by rw [e])
    · exact Or.inr (show t.y ∈ tl.map STest.y ++ (t0 :: tl).dropLast.map STest.miss from
        List.mem_append_left _ (List.mem_map_of_mem ht))
  -- the yes side of a test: its registers, its exits, its constant
  have thome : ∀ t ∈ t0 :: tl, ∃ yb, HoonMap.get out t.y = some yb ∧ t.d ∈ blockDefs yb ∧ t.r ∈ blockDefs yb ∧
      (⟨[], t.hit⟩ : Jmp) ∈ getJmps yb.fin ∧ (⟨[], t.miss⟩ : Jmp) ∈ getJmps yb.fin ∧
      Pole.imm (A t.c) t.r ∈ yb.body ∧ ∀ c r, Pole.imm (A c) r ∈ yb.body → c = t.c := by
    intro t ht
    obtain ⟨l, r, body, hyb, hbody⟩ := tagBlocks_mem _ H.blocks t ht
    refine ⟨_, hyb, ?_, ?_, by simp [getJmps], by simp [getJmps], ?_, ?_⟩
    · rcases hbody with e | e <;> simp [blockDefs, e, aliasDst]
    · rcases hbody with e | e <;> simp [blockDefs, e, aliasDst]
    · rcases hbody with e | e <;> simp [e]
    · intro c r' hm
      rcases hbody with e | e
      · subst e
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with h1 | h1
        · cases h1
        · exact Noun.atom.inj (Pole.imm.inj h1).1
      · subst e
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with h1 | h1
        · exact Noun.atom.inj (Pole.imm.inj h1).1
        · cases h1
  have rhome : ∀ r ∈ tagRegs (t0 :: tl), ∃ t ∈ t0 :: tl, ∃ yb, HoonMap.get out t.y = some yb ∧
      r ∈ blockDefs yb := by
    intro r hr
    obtain ⟨t, ht, hm⟩ := List.mem_flatMap.mp hr
    obtain ⟨yb, hyb, hd, hr', -⟩ := thome t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with e | e
    · exact ⟨t, ht, yb, hyb, by rw [e]; exact hd⟩
    · exact ⟨t, ht, yb, hyb, by rw [e]; exact hr'⟩
  have rone : ∀ r ∈ tagRegs (t0 :: tl), ∀ k bk, HoonMap.get out k = some bk → r ∈ blockDefs bk →
      TagIn t0 tl k := by
    intro r hr k bk hbk hrk
    obtain ⟨t, ht, yb, hyb, hry⟩ := rhome r hr
    by_cases e : k = t.y
    · rw [e]; exact tyIn t ht
    · exact absurd hry (E.dj k t.y bk yb r e hbk hyb hrk)
  have hoIn : ¬ TagIn t0 tl o := fun e => e.elim H.hoy H.ho
  have headDefs : ∀ r ∈ tagRegs (t0 :: tl), r ∉ blockDefs b := fun r hr hrb => hoIn (rone r hr o b hb hrb)
  have caseReg : ∀ r ∈ cas.map SCase.r, r ∈ tagRegs (t0 :: tl) ∧ r ≠ t0.d := by
    intro r hr
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
    obtain ⟨t, ht, e⟩ := hct x hx
    rw [e]
    exact ⟨List.mem_flatMap.mpr ⟨t, ht, by simp [tagCase]⟩, H.hr t ht⟩
  have ltiC : ∀ x ∈ cas, x.c < 2147483648 := by
    intro x hx
    obtain ⟨t, ht, e⟩ := hct x hx
    rw [e]; exact hsm t ht
  have hrn : (cas.map SCase.r).Nodup := by
    refine pairwise_map_nodup hpw fun x hx x' hx' e => ?_
    obtain ⟨t, ht, e1⟩ := hct x hx
    obtain ⟨t', ht', e2⟩ := hct x' hx'
    rw [e1, e2] at e
    rw [e1, e2]
    have e' : t.r = t'.r := e
    obtain ⟨yb, hyb, -, hr1, -, -, -, hc1⟩ := thome t ht
    obtain ⟨yb', hyb', -, hr2, -, -, himm', -⟩ := thome t' ht'
    have hy : t'.y = t.y := by
      by_cases ey : t'.y = t.y
      · exact ey
      · exact absurd hr1 (E.dj t'.y t.y yb' yb t.r ey hyb' hyb (by rw [e']; exact hr2))
    rw [hy, hyb] at hyb'
    cases hyb'
    exact (hc1 _ _ himm').symm
  have hs' : stree t0.d (tagMiss t0 tl) fuel cas (tagIds (t0 :: tl))
      ((tagIds (t0 :: tl)).foldl HoonMap.del out) = some (nb, nf, ids2, nout) := hs
  obtain ⟨used, hh, own, eu, fr, nodes, root, rown⟩ :=
    stree_sane _ _ fuel cas _ _ nb nf ids2 nout hs' H.nd hrn
  have hus : ∀ k ∈ used, k ∈ tagIds (t0 :: tl) := fun k hk => by
    rw [eu]; exact List.mem_append_left _ hk
  have huo : ∀ k ∈ used, k ≠ o := fun k hk e => H.ho (by rw [← e]; exact hus k hk)
  have huy : ∀ k ∈ used, k ≠ t0.y := fun k hk e => H.hy (by rw [← e]; exact hus k hk)
  -- the blocks after
  have G_o : HoonMap.get out' o = some ⟨b.par, b.body, Termin.clq t0.s ⟨[], t0.y⟩ ⟨[], tagMiss t0 tl⟩⟩ := by
    rw [← hout, HoonMap.get_put, ite_eq_left rfl]
    rfl
  have G_y : HoonMap.get out' t0.y = some ⟨[], Pole.hed t0.s t0.d :: nb, nf⟩ := by
    rw [← hout, HoonMap.get_put, ite_eq_right (Ne.symm H.hoy), HoonMap.get_put, ite_eq_left rfl]
  have G_u : ∀ k ∈ used, HoonMap.get out' k = HoonMap.get nout k := fun k hk => by
    rw [← hout, HoonMap.get_put, ite_eq_right (huo k hk), HoonMap.get_put, ite_eq_right (huy k hk)]
  have G_fr : ∀ k, k ≠ o → ¬ TagIn t0 tl k → HoonMap.get out' k = HoonMap.get out k := by
    intro k k1 k2
    have k3 : k ≠ t0.y := fun e => k2 (Or.inl e)
    have k4 : k ∉ tagIds (t0 :: tl) := fun e => k2 (Or.inr e)
    have k5 : k ∉ used := fun hk => k4 (hus k hk)
    rw [← hout, HoonMap.get_put, ite_eq_right k1, HoonMap.get_put, ite_eq_right k3, fr k k5, get_foldl_del,
      ite_eq_right k4]
  have G_del : ∀ k, TagIn t0 tl k → k ∉ t0.y :: used → HoonMap.get out' k = none := by
    intro k hk hkN
    have k3 : k ≠ t0.y := fun e => hkN (by rw [e]; exact List.mem_cons_self)
    have k5 : k ∉ used := fun e => hkN (List.mem_cons_of_mem _ e)
    have k4 : k ∈ tagIds (t0 :: tl) := hk.resolve_left k3
    have k1 : k ≠ o := fun e => H.ho (by rw [← e]; exact k4)
    rw [← hout, HoonMap.get_put, ite_eq_right k1, HoonMap.get_put, ite_eq_right k3, fr k k5, get_foldl_del,
      ite_eq_left k4]
  -- the heights and the owners, with the root at the yes side of the first test
  obtain ⟨HH, hHH⟩ : ∃ HH : Nat → Nat, ∀ k, HH k = if k = t0.y then fuel else hh k := ⟨_, fun _ => rfl⟩
  obtain ⟨OWN, hOWN⟩ : ∃ OWN : Nat → Nat, ∀ r, OWN r =
      if r = t0.d ∨ r ∈ blockDefs (⟨[], nb, nf⟩ : Blob) then t0.y else own r := ⟨_, fun _ => rfl⟩
  have eHy : HH t0.y = fuel := by rw [hHH, ite_eq_left rfl]
  have eHu : ∀ k ∈ used, HH k = hh k := fun k hk => by rw [hHH, ite_eq_right (huy k hk)]
  have nodeJ : ∀ (m : Nat) (bk : Blob), TNode (tagMiss t0 tl) cas used hh m bk →
      (∀ c s z o', bk.fin = Termin.lti c s z o' → c < 2147483648) ∧
      ∀ j ∈ getJmps bk.fin, j.args = [] ∧ ((j.there ∈ t0.y :: used ∧ HH j.there < m) ∨
        ((∃ t ∈ t0 :: tl, j.there = t.hit) ∨ j.there = tagMiss t0 tl)) := by
    intro m bk T
    refine ⟨fun c s z o' e => ?_, fun j hj => ⟨(T.2.2.2 j hj).1, ?_⟩⟩
    · obtain ⟨x, hx, e'⟩ := T.2.2.1 c s z o' e
      rw [e']; exact ltiC x hx
    · rcases (T.2.2.2 j hj).2 with ⟨a1, a2⟩ | ⟨x, hx, e⟩ | e
      · exact Or.inl ⟨List.mem_cons_of_mem _ a1, by rw [eHu _ a1]; exact a2⟩
      · obtain ⟨t, ht, e'⟩ := hct x hx
        exact Or.inr (Or.inl ⟨t, ht, by rw [e, e']; rfl⟩)
      · exact Or.inr (Or.inr e)
  have rootDefs := tnode_defs root
  have hN : ∀ k ∈ t0.y :: used, TagIn t0 tl k ∧ HH k < fuel + 1 ∧ ∃ bk, HoonMap.get out' k = some bk ∧
      bk.par = [] ∧ (∀ c s z o', bk.fin = Termin.lti c s z o' → c < 2147483648) ∧
      (∀ j ∈ getJmps bk.fin, j.args = [] ∧ ((j.there ∈ t0.y :: used ∧ HH j.there < HH k) ∨
        ((∃ t ∈ t0 :: tl, j.there = t.hit) ∨ j.there = tagMiss t0 tl))) ∧
      (blockDefs bk).Nodup ∧ ∀ r ∈ blockDefs bk, r ∈ tagRegs (t0 :: tl) ∧ OWN r = k ∧
        r ∉ blockDefs (⟨b.par, b.body, Termin.clq t0.s ⟨[], t0.y⟩ ⟨[], tagMiss t0 tl⟩⟩ : Blob) := by
    intro k hk
    rcases List.mem_cons.mp hk with e | hk
    · subst e
      have hd0 : t0.d ∈ tagRegs (t0 :: tl) := List.mem_flatMap.mpr ⟨t0, List.mem_cons_self, by simp⟩
      refine ⟨Or.inl rfl, by rw [eHy]; omega, _, G_y, rfl, (nodeJ fuel _ root).1, ?_, ?_, ?_⟩
      · rw [eHy]; exact (nodeJ fuel _ root).2
      · show (t0.d :: blockDefs (⟨[], nb, nf⟩ : Blob)).Nodup
        exact List.nodup_cons.mpr ⟨fun hm => (caseReg _ (rootDefs.2 _ hm)).2 rfl, rootDefs.1⟩
      · intro r hr
        have hr' : r ∈ t0.d :: blockDefs (⟨[], nb, nf⟩ : Blob) := hr
        rcases List.mem_cons.mp hr' with e | hr2
        · have hrg : r ∈ tagRegs (t0 :: tl) := by rw [e]; exact hd0
          exact ⟨hrg, by rw [hOWN, ite_eq_left (Or.inl e)], headDefs r hrg⟩
        · have hrg := (caseReg r (rootDefs.2 r hr2)).1
          exact ⟨hrg, by rw [hOWN, ite_eq_left (Or.inr hr2)], headDefs r hrg⟩
    · obtain ⟨hlt, bk, hbk, tn, ow⟩ := nodes k hk
      refine ⟨Or.inr (hus k hk), by rw [eHu k hk]; omega, bk, by rw [G_u k hk]; exact hbk, tn.1,
        (nodeJ _ _ tn).1, ?_, (tnode_defs tn).1, fun r hr => ?_⟩
      · rw [eHu k hk]; exact (nodeJ _ _ tn).2
      · have hcr := caseReg r ((tnode_defs tn).2 r hr)
        have hneg : ¬ (r = t0.d ∨ r ∈ blockDefs (⟨[], nb, nf⟩ : Blob)) := fun h' =>
          h'.elim hcr.2 (fun h2 => rown r h2 (by rw [ow r hr]; exact hk))
        exact ⟨hcr.1, by rw [hOWN, ite_eq_right hneg]; exact ow r hr, headDefs r hcr.1⟩
  have hH : (∀ c s z o', (⟨b.par, b.body, Termin.clq t0.s ⟨[], t0.y⟩ ⟨[], tagMiss t0 tl⟩⟩ : Blob).fin =
        Termin.lti c s z o' → c < 2147483648) ∧
      (∀ j ∈ getJmps (⟨b.par, b.body, Termin.clq t0.s ⟨[], t0.y⟩ ⟨[], tagMiss t0 tl⟩⟩ : Blob).fin,
        j.args = [] ∧ (j.there ∈ t0.y :: used ∨ ((∃ t ∈ t0 :: tl, j.there = t.hit) ∨
          j.there = tagMiss t0 tl))) ∧
      (blockDefs (⟨b.par, b.body, Termin.clq t0.s ⟨[], t0.y⟩ ⟨[], tagMiss t0 tl⟩⟩ : Blob)).Nodup ∧
      ∀ r ∈ blockDefs (⟨b.par, b.body, Termin.clq t0.s ⟨[], t0.y⟩ ⟨[], tagMiss t0 tl⟩⟩ : Blob),
        r ∈ blockDefs b ∨ r ∈ tagRegs (t0 :: tl) := by
    refine ⟨(fun c s z o' e => by cases e), fun j hj => ?_, E.nd o b hb, fun r hr => Or.inl hr⟩
    simp only [getJmps, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with e | e
    · rw [e]; exact ⟨rfl, Or.inl List.mem_cons_self⟩
    · rw [e]; exact ⟨rfl, Or.inr (Or.inr rfl)⟩
  obtain ⟨tL, htL, hmL⟩ := tagBlocks_last _ H.blocks
  have hX : ∀ x, ((∃ t ∈ t0 :: tl, x = t.hit) ∨ x = tagMiss t0 tl) → ¬ TagIn t0 tl x ∧ x ≠ o ∧
      ∃ tb, HoonMap.get out x = some tb ∧ tb.par = [] := by
    intro x hx
    rcases hx with ⟨t, ht, e⟩ | e
    · obtain ⟨yb, hyb, -, -, hj, -⟩ := thome t ht
      rw [e]
      exact ⟨(H.hits t ht).2.1, (H.hits t ht).2.2, ends_tgt (E.ends _ _ hyb) hj⟩
    · obtain ⟨yb, hyb, -, -, -, hj, -⟩ := thome tL htL
      rw [hmL] at hj
      rw [e]
      exact ⟨H.miss.2.1, H.miss.2.2, ends_tgt (E.ends _ _ hyb) hj⟩
  have hXr : ∀ ρ : Nat → Nat,
      (∀ k b j, HoonMap.get out k = some b → j ∈ getJmps b.fin → ρ j.there < ρ k) →
      ∀ x, ((∃ t ∈ t0 :: tl, x = t.hit) ∨ x = tagMiss t0 tl) → ρ x < ρ o := by
    intro ρ hρ x hx
    obtain ⟨bo, hbo, hfin⟩ := H.headFin
    have h1 : ρ t0.y < ρ o := hρ o bo ⟨[], t0.y⟩ hbo (by rw [hfin]; simp [getJmps])
    have h2 : ρ t0.miss < ρ o := hρ o bo ⟨[], t0.miss⟩ hbo (by rw [hfin]; simp [getJmps])
    obtain ⟨r1, r2⟩ := tagBlocks_rank ρ hρ (t0 :: tl) (ρ o) H.blocks (fun t e => by
      simp only [List.head?_cons, Option.some.injEq] at e
      rw [← e]; exact ⟨h1, h2⟩)
    rcases hx with ⟨t, ht, e⟩ | e
    · rw [e]; exact r1 t ht
    · rw [e]; exact r2
  have hRG : ∀ r, r ∈ tagRegs (t0 :: tl) →
      (∀ k bk, HoonMap.get out k = some bk → r ∈ blockDefs bk → k = o ∨ TagIn t0 tl k) ∧
      ∃ k bk, HoonMap.get out k = some bk ∧ r ∈ blockDefs bk := by
    intro r hr
    refine ⟨fun k bk hbk hrk => Or.inr (rone r hr k bk hbk hrk), ?_⟩
    obtain ⟨t, ht, yb, hyb, hry⟩ := rhome r hr
    exact ⟨t.y, yb, hyb, hry⟩
  have hS : (∀ h : List Hin, stepHin (⟨b.par, b.body, Termin.clq t0.s ⟨[], t0.y⟩ ⟨[], tagMiss t0 tl⟩⟩ : Blob).body h =
        stepHin b.body h) ∧
      endsAct (⟨b.par, b.body, Termin.clq t0.s ⟨[], t0.y⟩ ⟨[], tagMiss t0 tl⟩⟩ : Blob).fin = false ∧
      (∀ k ∈ t0.y :: used, ∀ bk, HoonMap.get out' k = some bk →
        (∀ p ∈ bk.body, QuietOp p) ∧ endsAct bk.fin = false) ∧
      ∀ (Q : Nat → List Hin → Prop) (h : List Hin), (∀ j ∈ getJmps b.fin, SafeQ Q out j.there h) →
        ∀ x, ((∃ t ∈ t0 :: tl, x = t.hit) ∨ x = tagMiss t0 tl) → SafeQ Q out x h := by
    obtain ⟨eroot, eall⟩ := stree_ends _ _ fuel cas _ _ nb nf ids2 nout hs'
    have nbq : ∀ p ∈ nb, QuietOp p := by
      intro p hp
      rcases root.2.1 with e | ⟨x, -, e⟩
      · rw [show nb = [] from e] at hp; cases hp
      · rw [show nb = [Pole.imm (A x.c) x.r] from e] at hp
        rw [List.mem_singleton.mp hp]; exact fun _ => rfl
    refine ⟨fun _ => rfl, rfl, fun k hk bk hbk => ?_, fun Q h hj x hx => ?_⟩
    · rcases List.mem_cons.mp hk with e | hk
      · subst e
        rw [G_y] at hbk; cases hbk
        refine ⟨fun p hp => ?_, eroot⟩
        rcases List.mem_cons.mp hp with e | hp
        · rw [e]; exact fun _ => rfl
        · exact nbq p hp
      · obtain ⟨-, bk', hbk', tn, -⟩ := nodes k hk
        rw [G_u k hk, hbk'] at hbk; cases hbk
        refine ⟨fun p hp => ?_, ?_⟩
        · rcases tn.2.1 with e | ⟨x, -, e⟩
          · rw [e] at hp; cases hp
          · rw [e] at hp; rw [List.mem_singleton.mp hp]; exact fun _ => rfl
        · rcases eall k _ hbk' with hold | he
          · rw [get_foldl_del, ite_eq_left (hus k hk)] at hold; cases hold
          · exact he
    · obtain ⟨bo, hbo, hfin⟩ := H.headFin
      rw [hb] at hbo; cases hbo
      obtain ⟨r1, r2⟩ := tagBlocks_safeQ (Q := Q) (h := h) (t0 :: tl) H.blocks (fun t e => by
        simp only [List.head?_cons, Option.some.injEq] at e
        rw [← e]
        exact ⟨hj ⟨[], t0.y⟩ (by rw [hfin]; simp [getJmps]), hj ⟨[], t0.miss⟩ (by rw [hfin]; simp [getJmps])⟩)
      rcases hx with ⟨t, ht, e⟩ | e
      · rw [e]; exact r1 t ht
      · rw [e]; exact r2
  exact swe_step E (TagIn t0 tl) (fun x => (∃ t ∈ t0 :: tl, x = t.hit) ∨ x = tagMiss t0 tl)
    (fun r => r ∈ tagRegs (t0 :: tl)) (t0.y :: used) HH OWN (fuel + 1) hb G_o rfl hoIn H.zero G_fr G_del hN hH
    hX hXr ⟨_, Or.inr rfl⟩ hinto hRG hS

/-! ## A plain chain -/

/-- **One plain chain keeps the invariant.**  `hab`: no block is at a label from `nex` up; `hinto`: no block
outside the chain jumps into it. -/
theorem swe_plain_step {bl out out' : Map Blob} {fuel o nex nex' : Nat} {p0 : Nat × SPlain}
    {pl : List (Nat × SPlain)} {done done' : List Nat} (E : SWE bl out) (H : PlainHyp out o nex p0 pl)
    (hsm : ∀ t ∈ p0 :: pl, t.2.c < 2147483648) (hab : ∀ k, nex ≤ k → HoonMap.get out k = none)
    (hinto : ∀ k b j, HoonMap.get out k = some b → k ≠ o → ¬ PlainIn nex pl k → j ∈ getJmps b.fin →
      ¬ PlainIn nex pl j.there)
    (h : switchPlain out out fuel o (p0 :: pl) done nex = some (out', done', nex')) : SWE bl out' := by
  unfold switchPlain at h
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨cas, hc, h⟩ := h
  generalize hf : freshIds (2 * cas.length - 2 + 1) ((pl.map Prod.fst).take (2 * cas.length - 2))
    (2 * cas.length - 2) nex = fr at h
  obtain ⟨ids, nex2⟩ := fr
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨⟨nb, nf, ids2, nout⟩, hs, b, hb, he⟩ := h
  simp only [Prod.mk.injEq] at he
  obtain ⟨hout, -, -⟩ := he
  obtain ⟨hle, new, eids, hnnd, hnew⟩ := freshIds_spec _ _ _ _ _ _ hf
  have hc' : casesOf ((p0 :: pl).map plainCase) = some cas := hc
  obtain ⟨hpw, hsp⟩ := cases_spec hc'
  have hct : ∀ x ∈ cas, ∃ t ∈ p0 :: pl, x = plainCase t := by
    intro x hx
    have hf2 := (hsp x.c x).mp ⟨hx, rfl⟩
    obtain ⟨t, ht, e⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hf2)
    exact ⟨t, ht, e.symm⟩
  have hids : ∀ k ∈ ids, (nex ≤ k) ∨ k ∈ pl.map Prod.fst := by
    intro k hk
    rw [eids] at hk
    rcases List.mem_append.mp hk with hk | hk
    · exact Or.inl (hnew k hk).1
    · exact Or.inr (List.mem_of_mem_take hk)
  have hnd2 : ids.Nodup := by
    rw [eids]
    refine List.nodup_append.mpr ⟨hnnd, H.nd.sublist (List.take_sublist _ _), fun a ha c hc e => ?_⟩
    have h1 := (hnew a ha).1
    have h2 := H.old c (List.mem_of_mem_take hc)
    omega
  obtain ⟨b1, l0, r0, hb1, hfin0, hlr0, himm0, huniq0, hpar0, -⟩ := H.headB
  rw [hb] at hb1
  cases hb1
  have tailNo : ∀ t ∈ pl, t.1 ≠ o := fun t ht e => H.ho' (by rw [← e]; exact List.mem_map_of_mem ht)
  -- the block of a test: its register, its constant
  have thome : ∀ t ∈ p0 :: pl, ∃ k yb, HoonMap.get out k = some yb ∧ t.2.r ∈ blockDefs yb ∧
      Pole.imm (A t.2.c) t.2.r ∈ yb.body ∧ (∀ c, Pole.imm (A c) t.2.r ∈ yb.body → c = t.2.c) ∧
      ((k = o ∧ t.2.r = p0.2.r) ∨ (k ≠ o ∧ k ∈ pl.map Prod.fst)) := by
    intro t ht
    rcases List.mem_cons.mp ht with e | ht'
    · rw [e]
      exact ⟨o, b, hb, List.mem_append_right _ (List.mem_filterMap.mpr ⟨_, himm0, rfl⟩), himm0,
        fun c hc => Noun.atom.inj (huniq0 _ _ hc himm0), Or.inl ⟨rfl, rfl⟩⟩
    · obtain ⟨l, r, hyb⟩ := plainBlocks_mem _ H.blocks t ht'
      refine ⟨t.1, _, hyb, by simp [blockDefs, aliasDst], by simp, fun c hc => ?_,
        Or.inr ⟨tailNo t ht', List.mem_map_of_mem ht'⟩⟩
      exact Noun.atom.inj (Pole.imm.inj (List.mem_singleton.mp hc)).1
  have regT : ∀ r ∈ plainRegs (p0 :: pl), ∃ t ∈ p0 :: pl, r = t.2.r := by
    intro r hr
    obtain ⟨t, ht, e⟩ := List.mem_map.mp hr
    exact ⟨t, ht, e.symm⟩
  have rone : ∀ r ∈ plainRegs (p0 :: pl), ∀ k bk, HoonMap.get out k = some bk → r ∈ blockDefs bk →
      k = o ∨ PlainIn nex pl k := by
    intro r hr k bk hbk hrk
    obtain ⟨t, ht, e⟩ := regT r hr
    obtain ⟨k0, yb, hyb, hry, -, -, hk0⟩ := thome t ht
    have ek : k = k0 := by
      by_cases ek : k = k0
      · exact ek
      · exact absurd hry (E.dj k k0 bk yb t.2.r ek hbk hyb (by rw [← e]; exact hrk))
    rw [ek]
    rcases hk0 with ⟨h1, -⟩ | ⟨-, h1⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
  have hnd0 : (b.par ++ b.body.filterMap aliasDst).Nodup := E.nd o b hb
  -- the registers of the tests are not defined by what the head keeps
  have filtDefs : ∀ r ∈ plainRegs (p0 :: pl),
      r ∉ (b.body.filter (plainKeep p0.2.r)).filterMap aliasDst := by
    intro r hr hm
    obtain ⟨op, hop, hd⟩ := List.mem_filterMap.mp hm
    obtain ⟨hopb, hkeep⟩ := List.mem_filter.mp hop
    have hrb : r ∈ blockDefs b := List.mem_append_right _ (List.mem_filterMap.mpr ⟨op, hopb, hd⟩)
    obtain ⟨t, ht, e⟩ := regT r hr
    obtain ⟨k0, yb, hyb, hry, himm, -, hk0⟩ := thome t ht
    rcases hk0 with ⟨h1, h2⟩ | ⟨h1, -⟩
    · rw [h1, hb] at hyb
      cases hyb
      obtain ⟨i, hi⟩ := List.getElem?_of_mem hopb
      obtain ⟨i', hi'⟩ := List.getElem?_of_mem himm
      have hii := nodup_filterMap_idx (List.nodup_append.mp hnd0).2.1 hi hi' hd (by rw [e]; rfl)
      rw [hii, hi'] at hi
      cases hi
      rw [h2] at hkeep
      simp [plainKeep] at hkeep
    · exact E.dj o k0 b yb r (Ne.symm h1) hb hyb hrb (by rw [e]; exact hry)
  have parNo : ∀ r ∈ plainRegs (p0 :: pl), r ∉ b.par := fun r hr hp => hpar0 r hp hr
  have caseReg : ∀ r ∈ cas.map SCase.r, r ∈ plainRegs (p0 :: pl) := by
    intro r hr
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
    obtain ⟨t, ht, e⟩ := hct x hx
    rw [e]
    exact List.mem_map_of_mem ht
  have ltiC : ∀ x ∈ cas, x.c < 2147483648 := by
    intro x hx
    obtain ⟨t, ht, e⟩ := hct x hx
    rw [e]; exact hsm t ht
  have hrn : (cas.map SCase.r).Nodup := by
    refine pairwise_map_nodup hpw fun x hx x' hx' e => ?_
    obtain ⟨t, ht, e1⟩ := hct x hx
    obtain ⟨t', ht', e2⟩ := hct x' hx'
    rw [e1, e2] at e
    rw [e1, e2]
    have e' : t.2.r = t'.2.r := e
    obtain ⟨k0, yb, hyb, hr1, -, hc1, -⟩ := thome t ht
    obtain ⟨k1, yb', hyb', hr2, himm', -, -⟩ := thome t' ht'
    have hy : k1 = k0 := by
      by_cases ey : k1 = k0
      · exact ey
      · exact absurd hr1 (E.dj k1 k0 yb' yb t.2.r ey hyb' hyb (by rw [e']; exact hr2))
    rw [hy, hyb] at hyb'
    cases hyb'
    rw [← e'] at himm'
    exact (hc1 _ himm').symm
  have hs' : stree p0.2.d (plainMiss p0 pl) fuel cas ids ((pl.map Prod.fst).foldl HoonMap.del out) =
      some (nb, nf, ids2, nout) := hs
  obtain ⟨used, hh, own, eu, fr, nodes, root, rown⟩ :=
    stree_sane _ _ fuel cas _ _ nb nf ids2 nout hs' hnd2 hrn
  have hus : ∀ k ∈ used, (nex ≤ k) ∨ k ∈ pl.map Prod.fst := fun k hk =>
    hids k (by rw [eu]; exact List.mem_append_left _ hk)
  have huo : ∀ k ∈ used, k ≠ o := by
    intro k hk e
    rcases hus k hk with h1 | h1
    · have := H.ho; omega
    · exact H.ho' (by rw [← e]; exact h1)
  have huIn : ∀ k ∈ used, PlainIn nex pl k := fun k hk => (hus k hk).elim Or.inr Or.inl
  have hoIn : ¬ PlainIn nex pl o := fun e => e.elim H.ho' (fun h1 => by have := H.ho; omega)
  -- the blocks after
  have G_o : HoonMap.get out' o = some ⟨b.par, b.body.filter (plainKeep p0.2.r) ++ nb, nf⟩ := by
    rw [← hout, HoonMap.get_put, ite_eq_left rfl]
    refine congrArg some (congrArg (fun B => (⟨b.par, B ++ nb, nf⟩ : Blob)) (List.filter_congr fun op _ => ?_))
    cases op <;> rfl
  have G_u : ∀ k ∈ used, HoonMap.get out' k = HoonMap.get nout k := fun k hk => by
    rw [← hout, HoonMap.get_put, ite_eq_right (huo k hk)]
  have G_fr : ∀ k, k ≠ o → ¬ PlainIn nex pl k → HoonMap.get out' k = HoonMap.get out k := by
    intro k k1 k2
    have k3 : k ∉ pl.map Prod.fst := fun e => k2 (Or.inl e)
    have k5 : k ∉ used := fun hk => k2 (huIn k hk)
    rw [← hout, HoonMap.get_put, ite_eq_right k1, fr k k5, get_foldl_del, ite_eq_right k3]
  have G_del : ∀ k, PlainIn nex pl k → k ∉ used → HoonMap.get out' k = none := by
    intro k hk hkN
    have k1 : k ≠ o := fun e => hoIn (by rw [← e]; exact hk)
    rw [← hout, HoonMap.get_put, ite_eq_right k1, fr k hkN, get_foldl_del]
    by_cases k3 : k ∈ pl.map Prod.fst
    · rw [ite_eq_left k3]
    · rw [ite_eq_right k3]; exact hab k (hk.resolve_left k3)
  have nodeJ : ∀ (m : Nat) (bk : Blob), TNode (plainMiss p0 pl) cas used hh m bk →
      (∀ c s z o', bk.fin = Termin.lti c s z o' → c < 2147483648) ∧
      ∀ j ∈ getJmps bk.fin, j.args = [] ∧ ((j.there ∈ used ∧ hh j.there < m) ∨
        ((∃ t ∈ p0 :: pl, j.there = t.2.hit) ∨ j.there = plainMiss p0 pl)) := by
    intro m bk T
    refine ⟨fun c s z o' e => ?_, fun j hj => ⟨(T.2.2.2 j hj).1, ?_⟩⟩
    · obtain ⟨x, hx, e'⟩ := T.2.2.1 c s z o' e
      rw [e']; exact ltiC x hx
    · rcases (T.2.2.2 j hj).2 with ⟨a1, a2⟩ | ⟨x, hx, e⟩ | e
      · exact Or.inl ⟨a1, a2⟩
      · obtain ⟨t, ht, e'⟩ := hct x hx
        exact Or.inr (Or.inl ⟨t, ht, by rw [e, e']; rfl⟩)
      · exact Or.inr (Or.inr e)
  have rootDefs := tnode_defs root
  -- the definitions of the head after
  have eHB : blockDefs (⟨b.par, b.body.filter (plainKeep p0.2.r) ++ nb, nf⟩ : Blob) =
      b.par ++ ((b.body.filter (plainKeep p0.2.r)).filterMap aliasDst ++ blockDefs (⟨[], nb, nf⟩ : Blob)) := by
    show b.par ++ List.filterMap aliasDst (b.body.filter (plainKeep p0.2.r) ++ nb) = _
    rw [List.filterMap_append]
    rfl
  have fsub : ∀ r ∈ (b.body.filter (plainKeep p0.2.r)).filterMap aliasDst, r ∈ b.body.filterMap aliasDst := by
    intro r hr
    obtain ⟨op, hop, hd⟩ := List.mem_filterMap.mp hr
    exact List.mem_filterMap.mpr ⟨op, (List.mem_filter.mp hop).1, hd⟩
  have hN : ∀ k ∈ used, PlainIn nex pl k ∧ hh k < fuel + 1 ∧ ∃ bk, HoonMap.get out' k = some bk ∧
      bk.par = [] ∧ (∀ c s z o', bk.fin = Termin.lti c s z o' → c < 2147483648) ∧
      (∀ j ∈ getJmps bk.fin, j.args = [] ∧ ((j.there ∈ used ∧ hh j.there < hh k) ∨
        ((∃ t ∈ p0 :: pl, j.there = t.2.hit) ∨ j.there = plainMiss p0 pl))) ∧
      (blockDefs bk).Nodup ∧ ∀ r ∈ blockDefs bk, r ∈ plainRegs (p0 :: pl) ∧ own r = k ∧
        r ∉ blockDefs (⟨b.par, b.body.filter (plainKeep p0.2.r) ++ nb, nf⟩ : Blob) := by
    intro k hk
    obtain ⟨hlt, bk, hbk, tn, ow⟩ := nodes k hk
    refine ⟨huIn k hk, by omega, bk, by rw [G_u k hk]; exact hbk, tn.1, (nodeJ _ _ tn).1, (nodeJ _ _ tn).2,
      (tnode_defs tn).1, fun r hr => ?_⟩
    have hcr := caseReg r ((tnode_defs tn).2 r hr)
    refine ⟨hcr, ow r hr, fun hm => ?_⟩
    rw [eHB] at hm
    rcases List.mem_append.mp hm with h1 | h1
    · exact parNo r hcr h1
    · rcases List.mem_append.mp h1 with h2 | h2
      · exact filtDefs r hcr h2
      · exact rown r h2 (by rw [ow r hr]; exact hk)
  have hH : (∀ c s z o', (⟨b.par, b.body.filter (plainKeep p0.2.r) ++ nb, nf⟩ : Blob).fin =
        Termin.lti c s z o' → c < 2147483648) ∧
      (∀ j ∈ getJmps (⟨b.par, b.body.filter (plainKeep p0.2.r) ++ nb, nf⟩ : Blob).fin,
        j.args = [] ∧ (j.there ∈ used ∨ ((∃ t ∈ p0 :: pl, j.there = t.2.hit) ∨
          j.there = plainMiss p0 pl))) ∧
      (blockDefs (⟨b.par, b.body.filter (plainKeep p0.2.r) ++ nb, nf⟩ : Blob)).Nodup ∧
      ∀ r ∈ blockDefs (⟨b.par, b.body.filter (plainKeep p0.2.r) ++ nb, nf⟩ : Blob),
        r ∈ blockDefs b ∨ r ∈ plainRegs (p0 :: pl) := by
    refine ⟨(nodeJ fuel _ root).1, fun j hj => ?_, ?_, fun r hr => ?_⟩
    · obtain ⟨ha, ht⟩ := (nodeJ fuel _ root).2 j hj
      exact ⟨ha, ht.elim (fun h1 => Or.inl h1.1) Or.inr⟩
    · rw [eHB]
      obtain ⟨hp1, hp2, hp3⟩ := List.nodup_append.mp hnd0
      refine List.nodup_append.mpr ⟨hp1, List.nodup_append.mpr ⟨?_, rootDefs.1, fun a ha c hc e => ?_⟩,
        fun a ha c hc e => ?_⟩
      · exact hp2.sublist (List.Sublist.filterMap aliasDst List.filter_sublist)
      · exact filtDefs c (caseReg c (rootDefs.2 c hc)) (by rw [← e]; exact ha)
      · rcases List.mem_append.mp hc with h1 | h1
        · exact hp3 a ha c (fsub c h1) e
        · exact parNo c (caseReg c (rootDefs.2 c h1)) (by rw [← e]; exact ha)
    · rw [eHB] at hr
      rcases List.mem_append.mp hr with h1 | h1
      · exact Or.inl (List.mem_append_left _ h1)
      · rcases List.mem_append.mp h1 with h2 | h2
        · exact Or.inl (List.mem_append_right _ (fsub r h2))
        · exact Or.inr (caseReg r (rootDefs.2 r h2))
  obtain ⟨t1, rest1, epl, em0⟩ := H.miss0
  obtain ⟨tL, htL, hmL⟩ := plainBlocks_last _ H.blocks
  have hX : ∀ x, ((∃ t ∈ p0 :: pl, x = t.2.hit) ∨ x = plainMiss p0 pl) → ¬ PlainIn nex pl x ∧ x ≠ o ∧
      ∃ tb, HoonMap.get out x = some tb ∧ tb.par = [] := by
    intro x hx
    rcases hx with ⟨t, ht, e⟩ | e
    · rw [e]
      refine ⟨(H.hits t ht).2.1, (H.hits t ht).2.2, ?_⟩
      rcases List.mem_cons.mp ht with e1 | ht'
      · rw [e1]
        exact ends_tgt (E.ends _ _ hb) (by rw [hfin0]; simp [getJmps])
      · obtain ⟨l, r, hyb⟩ := plainBlocks_mem _ H.blocks t ht'
        exact ends_tgt (E.ends _ _ hyb) (by simp [getJmps])
    · rw [e]
      obtain ⟨l, r, hyb⟩ := plainBlocks_mem _ H.blocks tL htL
      exact ⟨H.miss.2.1, H.miss.2.2, ends_tgt (E.ends _ _ hyb) (by rw [← hmL]; simp [getJmps])⟩
  have hXr : ∀ ρ : Nat → Nat,
      (∀ k b j, HoonMap.get out k = some b → j ∈ getJmps b.fin → ρ j.there < ρ k) →
      ∀ x, ((∃ t ∈ p0 :: pl, x = t.2.hit) ∨ x = plainMiss p0 pl) → ρ x < ρ o := by
    intro ρ hρ x hx
    have h1 : ρ p0.2.hit < ρ o := hρ o b ⟨[], p0.2.hit⟩ hb (by rw [hfin0]; simp [getJmps])
    have h2 : ρ p0.2.miss < ρ o := hρ o b ⟨[], p0.2.miss⟩ hb (by rw [hfin0]; simp [getJmps])
    obtain ⟨r1, r2⟩ := plainBlocks_rank ρ hρ pl (ρ o) H.blocks (fun t e => by
      rw [epl] at e
      simp only [List.head?_cons, Option.some.injEq] at e
      rw [← e, ← em0]; exact h2)
    rcases hx with ⟨t, ht, e⟩ | e
    · rw [e]
      rcases List.mem_cons.mp ht with e1 | ht'
      · rw [e1]; exact h1
      · exact r1 t ht'
    · rw [e]; exact r2
  have hRG : ∀ r, r ∈ plainRegs (p0 :: pl) →
      (∀ k bk, HoonMap.get out k = some bk → r ∈ blockDefs bk → k = o ∨ PlainIn nex pl k) ∧
      ∃ k bk, HoonMap.get out k = some bk ∧ r ∈ blockDefs bk := by
    intro r hr
    refine ⟨rone r hr, ?_⟩
    obtain ⟨t, ht, e⟩ := regT r hr
    obtain ⟨k0, yb, hyb, hry, -⟩ := thome t ht
    exact ⟨k0, yb, hyb, by rw [e]; exact hry⟩
  have hS : (∀ h : List Hin, stepHin (⟨b.par, b.body.filter (plainKeep p0.2.r) ++ nb, nf⟩ : Blob).body h =
        stepHin b.body h) ∧
      endsAct (⟨b.par, b.body.filter (plainKeep p0.2.r) ++ nb, nf⟩ : Blob).fin = false ∧
      (∀ k ∈ used, ∀ bk, HoonMap.get out' k = some bk → (∀ p ∈ bk.body, QuietOp p) ∧ endsAct bk.fin = false) ∧
      ∀ (Q : Nat → List Hin → Prop) (h : List Hin), (∀ j ∈ getJmps b.fin, SafeQ Q out j.there h) →
        ∀ x, ((∃ t ∈ p0 :: pl, x = t.2.hit) ∨ x = plainMiss p0 pl) → SafeQ Q out x h := by
    obtain ⟨eroot, eall⟩ := stree_ends _ _ fuel cas _ _ nb nf ids2 nout hs'
    have nbq : ∀ p ∈ nb, QuietOp p := by
      intro p hp
      rcases root.2.1 with e | ⟨x, -, e⟩
      · rw [show nb = [] from e] at hp; cases hp
      · rw [show nb = [Pole.imm (A x.c) x.r] from e] at hp
        rw [List.mem_singleton.mp hp]; exact fun _ => rfl
    have filt : ∀ (l : List Pole) (h : List Hin), stepHin (l.filter (plainKeep p0.2.r)) h = stepHin l h := by
      intro l
      induction l with
      | nil => intro h; rfl
      | cons p l ih =>
        intro h
        by_cases hk : plainKeep p0.2.r p = true
        · rw [List.filter_cons_of_pos hk]
          simp only [stepHin]
          cases evalPairN p h with
          | none => rfl
          | some h1 => simp only [Option.bind_some]; exact ih h1
        · rw [List.filter_cons_of_neg hk, ih h]
          have hq : QuietOp p := by
            cases p <;> first | (exact fun _ => rfl) | (exact absurd rfl hk)
          rw [stepHin_cons_quiet hq]
    refine ⟨fun h => ?_, eroot, fun k hk bk hbk => ?_, fun Q h hj x hx => ?_⟩
    · show stepHin (b.body.filter (plainKeep p0.2.r) ++ nb) h = stepHin b.body h
      rw [stepHin_append, filt]
      cases stepHin b.body h with
      | none => rfl
      | some h1 => exact stepHin_quiet nb nbq h1
    · obtain ⟨-, bk', hbk', tn, -⟩ := nodes k hk
      rw [G_u k hk, hbk'] at hbk; cases hbk
      refine ⟨fun p hp => ?_, ?_⟩
      · rcases tn.2.1 with e | ⟨x, -, e⟩
        · rw [e] at hp; cases hp
        · rw [e] at hp; rw [List.mem_singleton.mp hp]; exact fun _ => rfl
      · rcases eall k _ hbk' with hold | he
        · rw [get_foldl_del] at hold
          by_cases k3 : k ∈ pl.map Prod.fst
          · rw [ite_eq_left k3] at hold; cases hold
          · rw [ite_eq_right k3, hab k ((hus k hk).resolve_right k3)] at hold; cases hold
        · exact he
    · have h1 := hj ⟨[], p0.2.hit⟩ (by rw [hfin0]; simp [getJmps])
      have h2 := hj ⟨[], p0.2.miss⟩ (by rw [hfin0]; simp [getJmps])
      obtain ⟨r1, r2⟩ := plainBlocks_safeQ (Q := Q) (h := h) pl H.blocks (fun t e => by
        rw [epl] at e
        simp only [List.head?_cons, Option.some.injEq] at e
        rw [← e, ← em0]; exact h2)
      rcases hx with ⟨t, ht, e⟩ | e
      · rw [e]
        rcases List.mem_cons.mp ht with e1 | ht'
        · rw [e1]; exact h1
        · exact r1 t ht'
      · rw [e]; exact r2
  exact swe_step E (PlainIn nex pl) (fun x => (∃ t ∈ p0 :: pl, x = t.2.hit) ∨ x = plainMiss p0 pl)
    (fun r => r ∈ plainRegs (p0 :: pl)) used hh own (fuel + 1) hb G_o rfl hoIn H.zero G_fr G_del hN hH
    hX hXr ⟨_, Or.inr rfl⟩ hinto hRG hS

/-! ## The walk -/

section
variable {bl : Map Blob} {topo : List Nat} {fuel : Nat} {G : List GC} {out : Map Blob} {done : List Nat}
  {nex : Nat}

/-- No block outside a tagged chain jumps into it, in the blocks so far. -/
theorem tag_into (W : SWI bl topo G out done nex) (ht : TopoOK bl topo)
    (hall : ∀ k, (HoonMap.get bl k).isSome → k ∈ topo) {o : Nat} {u0 : STest} {ul : List STest}
    (h : chainOf bl (revCfg bl topo) fuel o = some (u0 :: ul)) (ho : o ∈ topo)
    (hrk : ∀ g ∈ G, rk topo g.o < rk topo o) (hoR : ∀ g ∈ G, o ∉ g.R) :
    ∀ k b j, HoonMap.get out k = some b → k ≠ o → ¬ TagIn u0 ul k → j ∈ getJmps b.fin →
      ¬ TagIn u0 ul j.there := by
  have HY := tagGC_ok ht ho h
  have D := fun g (hg : g ∈ G) => gc_disj ht (W.ok g hg) HY (hrk g hg) (hoR g hg)
  intro k b j hb hko hkI hj hjI
  have hjR : j.there ∈ (tagGC bl o u0 ul).R := (tagIn_iff o u0 ul _).mp hjI
  rcases swi_cases W hb with ⟨g, hg, hJ, -⟩ | ⟨hbl, hnot⟩
  · exact (D g hg).2.1 _ (hJ j hj) hjR
  · have hkT : k ∈ topo := hall k (by rw [hbl]; rfl)
    rcases List.mem_cons.mp (HY.into k b j hkT hbl hj hjR) with e | e
    · exact hko e
    · exact hkI ((tagIn_iff o u0 ul k).mpr e)

/-- No block outside a plain chain jumps into it, in the blocks so far. -/
theorem plain_into (W : SWI bl topo G out done nex) (ht : TopoOK bl topo)
    (hall : ∀ k, (HoonMap.get bl k).isSome → k ∈ topo) {o : Nat} {p0 : Nat × SPlain}
    {pl : List (Nat × SPlain)} (h : plainsOf bl (revCfg bl topo) fuel o = some (p0 :: pl)) (ho : o ∈ topo)
    (hrk : ∀ g ∈ G, rk topo g.o < rk topo o) (hoR : ∀ g ∈ G, o ∉ g.R) :
    ∀ k b j, HoonMap.get out k = some b → k ≠ o → ¬ PlainIn nex pl k → j ∈ getJmps b.fin →
      ¬ PlainIn nex pl j.there := by
  have HY := plainGC_ok ht ho h W.nb (nex' := nex)
  have D := fun g (hg : g ∈ G) => gc_disj ht (W.ok g hg) HY (hrk g hg) (hoR g hg)
  intro k b j hb hko hkI hj hjI
  rcases swi_cases W hb with ⟨g, hg, hJ, -⟩ | ⟨hbl, hnot⟩
  · rcases hjI with hjI | hjI
    · exact (D g hg).2.1 _ (hJ j hj) hjI
    · have := gJ_lt ht W hg (hJ j hj); omega
  · have hkT : k ∈ topo := hall k (by rw [hbl]; rfl)
    rcases hjI with hjI | hjI
    · rcases List.mem_cons.mp (HY.into k b j hkT hbl hj hjI) with e | e
      · exact hko e
      · exact hkI (Or.inl e)
    · have := topo_lt ht (topo_jump ht hkT hbl hj).1
      have := W.nb
      omega

end

section
variable {bl : Map Blob} {topo : List Nat} {fuel : Nat}

/-- **The walk keeps the invariant**: from any point of `topo`, with `SWI` and the invariant so far. -/
theorem switchWalk_sane (c : Straight Map) (ht : TopoOK bl topo)
    (hall : ∀ k, (HoonMap.get bl k).isSome → k ∈ topo) {R : Shapes} {s : Rets} (hw0 : RetsWf R s bl) :
    ∀ (rest pre : List Nat) (G : List GC) (out : Map Blob) (done : List Nat) (nex : Nat) (outF : Map Blob),
      topo = pre ++ rest → (∀ g ∈ G, g.o ∈ pre) → SWI bl topo G out done nex → Keeps c (withBlocks c out) →
      RetsWf R s out →
      SWE bl out → switchWalk bl (revCfg bl topo) fuel rest out done nex = some outF → SWE bl outF
  | [], _, _, out, _, _, outF, _, _, _, _, _, E, h => by
    simp only [switchWalk, Option.some.injEq] at h; subst h; exact E
  | o :: rest, pre, G, out, done, nex, outF, htp, hpre, W, K, hw, E, h => by
    have hoT : o ∈ topo := by rw [htp]; simp
    have htp' : topo = (pre ++ [o]) ++ rest := by rw [htp]; simp
    have hpre' : ∀ g ∈ G, g.o ∈ pre ++ [o] := fun g hg => List.mem_append_left _ (hpre g hg)
    have hnd : (pre ++ o :: rest).Nodup := by rw [← htp]; exact ht.1
    have hop : o ∉ pre := fun hm => (List.nodup_append.mp hnd).2.2 o hm o List.mem_cons_self rfl
    have hrk : ∀ g ∈ G, rk topo g.o < rk topo o := fun g hg => by
      rw [htp]; exact rk_pre pre (hpre g hg) hop
    unfold switchWalk at h
    split at h
    · exact switchWalk_sane c ht hall hw0 rest (pre ++ [o]) G out done nex outF htp' hpre' W K hw E h
    rename_i hod
    have hY : ∀ g ∈ G, o ∈ g.R → YShape bl o := fun g hg hR => (W.dn g hg o hR).resolve_left hod
    obtain ⟨cs, hcs, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · rename_i hlen
      cases cs with
      | nil => simp at hlen
      | cons u0 ul =>
      have hul : ul ≠ [] := by rintro rfl; simp at hlen
      cases hst : switchTag bl out fuel o (u0 :: ul) done with
      | none => simp [hst] at h
      | some r =>
      obtain ⟨out', done'⟩ := r
      simp only [hst, Option.bind_some] at h
      have hoR : ∀ g ∈ G, o ∉ g.R := fun g hg hR => yshape_not_tag (hY g hg hR) hcs
      obtain ⟨W', K'⟩ := swi_tag_step c W K ht hcs hul hoT hrk hoR hst
      have H := tagHyp_outG W ht hcs hoT hrk hoR
      have HY := tagGC_ok ht hoT hcs
      have hob : HoonMap.get bl o = HoonMap.get out o :=
        (swi_out ht W HY hrk hoR o (Or.inl List.mem_cons_self)).symm
      have hst' : switchTag out out fuel o (u0 :: ul) done = some (out', done') := by
        rw [← switchTag_out hob]; exact hst
      have hsm : ∀ t ∈ u0 :: ul, t.c < 2147483648 := fun t ht' => by
        obtain ⟨q, hq⟩ := chainR_test (chainOf_rev fuel o _ hcs) t ht'
        exact testOf_small hq
      have E' := swe_tag_step E H hsm (tag_into W ht hall hcs hoT hrk hoR) hst'
      refine switchWalk_sane c ht hall hw0 rest (pre ++ [o]) _ out' done' nex outF htp' (fun g hg => ?_) W' K'
        (switchTag_retsWf hst hw0 hw) E' h
      rcases List.mem_append.mp hg with hg | hg
      · exact hpre' g hg
      · simp only [List.mem_singleton] at hg; rw [hg]; simp [tagGC]
    · obtain ⟨ps, hps, h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      · exact switchWalk_sane c ht hall hw0 rest (pre ++ [o]) G out done nex outF htp' hpre' W K hw E h
      · rename_i hl
        cases ps with
        | nil => simp at hl
        | cons p0 pl =>
        have hpl : pl ≠ [] := by rintro rfl; simp at hl
        cases hsp : switchPlain bl out fuel o (p0 :: pl) done nex with
        | none => simp [hsp] at h
        | some r =>
        obtain ⟨out', done', nex'⟩ := r
        simp only [hsp, Option.bind_some] at h
        have hoR : ∀ g ∈ G, o ∉ g.R := fun g hg hR => yshape_not_plain (hY g hg hR) hps hpl
        obtain ⟨W', K'⟩ := swi_plain_step c W K ht hps hpl hoT hrk hoR hsp (RetsWf.rtlAdj hw)
        have H := plainHyp_outG W ht hps hoT hpl hrk hoR
        have HY := plainGC_ok ht hoT hps W.nb (nex' := nex')
        have hob : HoonMap.get bl o = HoonMap.get out o :=
          (swi_out ht W HY hrk hoR o (Or.inl List.mem_cons_self)).symm
        have hsp' : switchPlain out out fuel o (p0 :: pl) done nex = some (out', done', nex') := by
          rw [← switchPlain_out hob]; exact hsp
        have hsm : ∀ t ∈ p0 :: pl, t.2.c < 2147483648 := fun t ht' =>
          plainOf_small (plainR_mem (plainsOf_rev fuel o _ hps) t ht')
        have E' := swe_plain_step E H hsm W.above (plain_into W ht hall hps hoT hrk hoR) hsp'
        refine switchWalk_sane c ht hall hw0 rest (pre ++ [o]) _ out' done' nex' outF htp' (fun g hg => ?_) W' K'
          (switchPlain_retsWf hsp hw0 hw) E' h
        rcases List.mem_append.mp hg with hg | hg
        · exact hpre' g hg
        · simp only [List.mem_singleton] at hg; rw [hg]; simp [plainGC]

end

/-- **`+switch-chains` takes blocks with `PreSw` to blocks with `SaneInv`**, where the blocks after have
`PartsOK`. -/
theorem switchChains_saneP {n fuel : Nat} {R : Shapes} {r : Rets} {bl bl' : Map Blob} (hp : PreSw n R r bl)
    (h : switchChains fuel bl = some bl') (hparts : PartsOK bl') : SaneInv n bl' := by
  obtain ⟨topo, htopo, h⟩ := Option.bind_eq_some_iff.mp h
  have hD : DInv bl := hp.tot.1.1
  have ht := bbTopo_ok hD.2.1 htopo
  have hall : ∀ k, (HoonMap.get bl k).isSome → k ∈ topo := fun k hk => ht.2.2.2.1 k (hp.all k hk)
  let c : Straight Map := ⟨NeedOrd.none, n, bl⟩
  have K0 : Keeps c (withBlocks c bl) := keeps_refl c
  have E := switchWalk_sane c ht hall hp.rets topo [] [] bl [] _ bl' rfl (fun g hg => absurd hg List.not_mem_nil)
    (swi_nil _ _) K0 hp.rets (swe_init hp) h
  exact swe_sane E hp.args hp.all hparts

/-- **`+switch-chains` keeps the static bracket of the hints** at block `0`, on blocks with `PreSw`. -/
theorem switchChains_safe {n fuel : Nat} {R : Shapes} {r : Rets} {bl bl' : Map Blob} (hp : PreSw n R r bl)
    (h : switchChains fuel bl = some bl') (hs : SkaModel.Safe bl 0 []) : SkaModel.Safe bl' 0 [] := by
  obtain ⟨topo, htopo, h⟩ := Option.bind_eq_some_iff.mp h
  have hD : DInv bl := hp.tot.1.1
  have ht := bbTopo_ok hD.2.1 htopo
  have hall : ∀ k, (HoonMap.get bl k).isSome → k ∈ topo := fun k hk => ht.2.2.2.1 k (hp.all k hk)
  let c : Straight Map := ⟨NeedOrd.none, n, bl⟩
  have K0 : Keeps c (withBlocks c bl) := keeps_refl c
  have E := switchWalk_sane c ht hall hp.rets topo [] [] bl [] _ bl' rfl (fun g hg => absurd hg List.not_mem_nil)
    (swi_nil _ _) K0 hp.rets (swe_init hp) h
  exact E.safe hs

/-- **`+switch-chains` takes blocks with `PreSw` to blocks with `SaneInv`**, at shapes of eight registers at
most: the pass keeps `RetsWf` (`switchChains_retsWf`), which gives `PartsOK` at such shapes. -/
theorem switchChains_sane {n fuel : Nat} {R : Shapes} {r : Rets} {bl bl' : Map Blob} (hp : PreSw n R r bl)
    (hR : ∀ a, (R a).size ≤ 8) (hr : r.size ≤ 8)
    (h : switchChains fuel bl = some bl') : SaneInv n bl' :=
  switchChains_saneP hp h (retsWf_parts (switchChains_retsWf h hp.rets) hR hr)

end

open Formalization.SkaModel.Raw.RawStGenCheck in
/-- **The arm of the poke model returns code with `SaneInv`**, on a straight with `OptPre`, `ArgsFree` and the
clause of products in parts, where the code it returns has `PartsOK`. -/
theorem optArm_saneP {s s' : Straight TM} (hok : Total.OptPre s) {R : Shapes} {r : Rets}
    (hW : RetsWf R r s.blocks) (hA : ArgsFree s.nargs s.blocks)
    (ho : Total.optArm Total.passesH s = some s') (hparts : PartsOK s'.blocks) : SaneInv s'.nargs s'.blocks := by
  obtain ⟨sf, bl, hP, hsw, hn⟩ := optArm_parts hok hW hA ho
  rw [hn]
  exact switchChains_saneP hP hsw hparts

open Formalization.SkaModel.Raw.RawStGenCheck in
/-- **The arm of the poke model returns code with `SaneInv`**, on a straight with `OptPre`, `ArgsFree` and the
clause of products in parts at shapes of eight registers at most. -/
theorem optArm_sane {s s' : Straight TM} (hok : Total.OptPre s) {R : Shapes} {r : Rets}
    (hW : RetsWf R r s.blocks) (hR : ∀ a, (R a).size ≤ 8) (hr : r.size ≤ 8) (hA : ArgsFree s.nargs s.blocks)
    (ho : Total.optArm Total.passesH s = some s') : SaneInv s'.nargs s'.blocks := by
  obtain ⟨sf, bl, hP, hsw, hn⟩ := optArm_parts hok hW hA ho
  rw [hn]
  exact switchChains_sane hP hR hr hsw

end Opt
end SkaModel
end Formalization
