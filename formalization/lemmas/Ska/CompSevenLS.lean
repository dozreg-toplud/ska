import lemmas.Ska.CompCallTreeTop

/-!
# `[7 p q]` under a flat lazy goal: `LOKS` of the composition

README Gaps 12.27.  `runOKLB_seven` (`CompLBSeven.lean`) composes `q` under
`%next L th` with `p` under `q`'s result; here the fronts at the state
level compose too (`frontS_seven`: `p`'s ops in front of `q`'s at an entry
both see, `frontS_seven_bunt`: `q`'s alone at an entry `q`'s result does
not have, which `p` keeps), so `RunOKLS` composes (`runOKLS_seven`), and
`LOKS` of `[7 p q]` follows from `LOKS` of the parts (`lokS_seven`): `q`'s
result is flat with clean entries and its jump at no entry, which are the
premises of `LOKS.run` for `p`.

* `frontS_seven`, `frontS_seven_bunt`, `frontsS_seven`, `runOKLS_seven`.
* `lokS_seven`: `LOKS x` of `q` (on the products of `p`) and `LOKS false`
  of `p` give `LOKS x` of `[7 p q]`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-! ## The fronts -/

/-- **The state-level fronts compose** (`frontLB_seven` for `FrontS`):
`p`'s ops `Fp` (reading no goal register) in front of `q`'s `Fq`. -/
theorem frontS_seven {Qp Qq : Wit} {E : Need} {lo0 lo1 lo2 : Nat} {Lp Lq M : Sure S} {Fp Fq : List Pole}
    (hdp : ∀ s v d w r, Qp s v d w → NMem d r → lo1 ≤ r ∧ r < lo2)
    (hdq : ∀ s v d w r, Qq s v d w → NMem d r → lo0 ≤ r ∧ r < lo1) (h01 : lo0 ≤ lo1) (h12 : lo1 ≤ lo2)
    (hE : ∀ r, NMem E r → r < lo1 ∧ ¬ NMem Lq.ned r)
    (FP : FrontS (Map := Map) Qp Need.none lo1 lo2 Lp Fp Lq) (FQ : FrontS (Map := Map) Qq E lo0 lo1 Lq Fq M) :
    FrontS (Map := Map) (sevenWit Qp Qq) E lo0 lo2 Lp (Fp ++ Fq) M where
  loc := fun r hr => by
    obtain ⟨a, b⟩ := FP.loc r hr
    exact ⟨a, fun h => (FQ.loc r (b (by omega))).2 h⟩
  dis := fun s v d w hq r hr => by
    obtain ⟨u, dp, wp, dq, wq, hp, hqq, rfl, rfl⟩ := hq
    rcases hr with hr | hr
    · exact FP.dis s u dp wp hp r hr
    · intro hm
      have := hdq u v dq wq r hqq hr
      exact FQ.dis u v dq wq hqq r hr ((FP.loc r hm).2 (by omega))
  fit := fun s v d w hq hf => by
    obtain ⟨u, dp, wp, dq, wq, hp, hqq, rfl, rfl⟩ := hq
    exact FP.fit s u dp wp hp (FQ.fit u v dq wq hqq hf)
  run := fun lib σ O c gul st t R s v d w hq hs hd hE' => by
    obtain ⟨u, dp, wp, dq, wq, hp, hqq, rfl, rfl⟩ := hq
    obtain ⟨hdp', hdq'⟩ := hd
    have P1 := FP.run lib σ O c gul st t R s u dp wp hp hs hdp' trivial
    refine ⟨fun fv => ?_, fun nf => ?_⟩
    · have fu := FQ.fit u v dq wq hqq fv
      obtain ⟨R1, r1, h1, k1⟩ := P1.1 fu
      have dq1 : HoldsN dq R1 wq := HoldsN.agree dq (fun x hx => by
        have := hdq u v dq wq x hqq hx
        exact k1 x (Or.inl (by omega)) (FQ.dis u v dq wq hqq x hx)) hdq'
      have E1 : HoldsN E R1 v := HoldsN.agree E (fun x hx => k1 x (Or.inl (hE x hx).1) (hE x hx).2) hE'
      obtain ⟨R2, r2, h2, k2⟩ := (FQ.run lib σ O c gul st t R1 u v dq wq hqq h1 dq1 E1).1 fv
      refine ⟨R2, r1.append r2, h2, fun x hx hn => ?_⟩
      have hnq : ¬ NMem Lq.ned x := fun hm => by
        have lq := FQ.loc x hm
        rcases hx with hx | hx | hx | hx
        · exact hn (lq.2 hx)
        · have := lq.1; omega
        · have := hdp s u dp wp x hp hx; omega
        · exact FQ.dis u v dq wq hqq x hx hm
      have a1 : x < lo1 ∨ lo2 ≤ x ∨ NMem dp x := by
        rcases hx with hx | hx | hx | hx
        · exact Or.inl (by omega)
        · exact Or.inr (Or.inl hx)
        · exact Or.inr (Or.inr hx)
        · exact Or.inl (hdq u v dq wq x hqq hx).2
      have a2 : x < lo0 ∨ lo1 ≤ x ∨ NMem dq x := by
        rcases hx with hx | hx | hx | hx
        · exact Or.inl hx
        · exact Or.inr (Or.inl (by omega))
        · exact Or.inr (Or.inl (hdp s u dp wp x hp hx).1)
        · exact Or.inr (Or.inr hx)
      rw [k2 x a2 hn, k1 x a1 hnq]
    · by_cases fu : FitsS Lq u
      · obtain ⟨R1, r1, h1, k1⟩ := P1.1 fu
        have dq1 : HoldsN dq R1 wq := HoldsN.agree dq (fun x hx => by
          have := hdq u v dq wq x hqq hx
          exact k1 x (Or.inl (by omega)) (FQ.dis u v dq wq hqq x hx)) hdq'
        have E1 : HoldsN E R1 v := HoldsN.agree E (fun x hx => k1 x (Or.inl (hE x hx).1) (hE x hx).2) hE'
        exact Crashes.append_right r1 ((FQ.run lib σ O c gul st t R1 u v dq wq hqq h1 dq1 E1).2 nf)
      · exact Crashes.append_left (P1.2 fu)

/-- **A front of `q` at an entry that `q`'s result does not have**: `p`
keeps the block, the front is `q`'s alone. -/
theorem frontS_seven_bunt {Qp Qq : Wit} {E : Need} {lo0 lo1 lo2 : Nat} {M : Sure S} {Fq : List Pole}
    (hdp : ∀ s v d w r, Qp s v d w → NMem d r → lo1 ≤ r ∧ r < lo2) (h12 : lo1 ≤ lo2)
    (FQ : FrontS (Map := Map) Qq E lo0 lo1 Sure.bunt Fq M) :
    FrontS (Map := Map) (sevenWit Qp Qq) E lo0 lo2 Sure.bunt Fq M where
  loc := fun r hr => hr.elim
  dis := fun s v d w hq r hr hm => hm.elim
  fit := fun s v d w hq hf => fitsS_bunt s
  run := fun lib σ O c gul st t R s v d w hq hs hd hE' => by
    obtain ⟨u, dp, wp, dq, wq, hp, hqq, rfl, rfl⟩ := hq
    obtain ⟨hdp', hdq'⟩ := hd
    have K := FQ.run lib σ O c gul st t R u v dq wq hqq (holdsS_bunt R u) hdq' hE'
    refine ⟨fun fv => ?_, K.2⟩
    obtain ⟨R2, r2, h2, k2⟩ := K.1 fv
    refine ⟨R2, r2, h2, fun x hx hn => k2 x ?_ hn⟩
    rcases hx with hx | hx | hx | hx
    · exact Or.inl hx
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inl (hdp s u dp wp x hp hx).1)
    · exact Or.inr (Or.inr hx)

/-- **`FrontsS` of `[7 p q]`**: at a goal entry that `q`'s result has, `p`'s
front in front of `q`'s (`frontS_seven`); at one it has not, `q`'s alone
(`frontS_seven_bunt`), the block kept by `p`. -/
theorem frontsS_seven {Qp Qq : Wit} {x : Bool} {L : Lazy S} {g0 g1 g2 : Gen Map} {nx nex : NextL S}
    (Fq : FrontsS (Map := Map) Qq x g0 g1 L nx) (Fp : FrontsS (Map := Map) Qp false g1 g2 nx.laz nex)
    (hdp : ∀ s v d w r, Qp s v d w → NMem d r → g1.re ≤ r ∧ r < g2.re)
    (hdq : ∀ s v d w r, Qq s v d w → NMem d r → g0.re ≤ r ∧ r < g1.re)
    (h01 : g0.re ≤ g1.re) (h12 : g1.re ≤ g2.re)
    (hcf : ∀ k, k < g1.re → HoonMap.get g2.cond k = HoonMap.get g1.cond k)
    (hE : ∀ e ∈ entries nx.laz, ∀ r, NMem (gsE x L) r → r < g1.re ∧ ¬ NMem e.2.sure.ned r)
    (hnd : ((entries nx.laz).map Prod.fst).Nodup)
    (hlab : ∀ e ∈ entries L, e.1 < g1.bo)
    (keep : ∀ o, o < g1.bo → o ∉ (entries nx.laz).map Prod.fst → HoonMap.get g2.blocks o = HoonMap.get g1.blocks o)
    (plab : ∀ o, o ∈ (entries nex.laz).map Prod.fst → o ∈ (entries nx.laz).map Prod.fst ∨ g1.bo ≤ o) :
    FrontsS (Map := Map) (sevenWit Qp Qq) x g0 g2 L nex := by
  intro e he
  obtain ⟨Fq', hbq, Sq⟩ := Fq e he
  have cf1 : ∀ cf : Map (Nat × List Nat), (∀ k, k < g2.re → HoonMap.get cf k = HoonMap.get g2.cond k) →
      ∀ k, k < g1.re → HoonMap.get cf k = HoonMap.get g1.cond k := fun cf h k hk => by
    rw [h k (by omega), hcf k hk]
  by_cases hm : e.1 ∈ (entries nx.laz).map Prod.fst
  · obtain ⟨⟨l1, Lq⟩, hLq0, e1⟩ := List.mem_map.mp hm
    have hLq : (e.1, Lq) ∈ entries nx.laz := by simp only at e1; rw [← e1]; exact hLq0
    obtain ⟨Fp', hbp, Sp⟩ := Fp (e.1, Lq) hLq
    refine ⟨Fp' ++ Fq', fun B fin hb => ?_, fun cf hcf2 => ?_⟩
    · have := hbp (Fq' ++ B) fin (hbq B fin hb)
      simpa only [List.append_assoc] using this
    · have FQ : FrontS (Map := Map) Qq (gsE x L) g0.re g1.re Lq.sure (Fq'.map (renPole (unproxy cf))) e.2.sure := by
        rcases Sq cf (cf1 cf hcf2) with ⟨L', hL', F⟩ | ⟨hn, F⟩
        · have := eq_of_label hnd hL' hLq rfl
          simp only [Prod.mk.injEq, true_and] at this
          rw [this] at F
          exact F
        · exact absurd hm hn
      rw [List.map_append]
      rcases Sp cf hcf2 with ⟨L', hL', F⟩ | ⟨hn, F⟩
      · exact Or.inl ⟨L', hL', frontS_seven hdp hdq h01 h12 (hE _ hLq) F FQ⟩
      · exact Or.inr ⟨hn, frontS_seven hdp hdq h01 h12 (hE _ hLq) F FQ⟩
  · refine ⟨Fq', fun B fin hb => ?_, fun cf hcf2 => ?_⟩
    · rw [keep e.1 (hlab e he) hm]; exact hbq B fin hb
    · rcases Sq cf (cf1 cf hcf2) with ⟨L', hL', F⟩ | ⟨hn, F⟩
      · exact absurd (List.mem_map.mpr ⟨_, hL', rfl⟩) hm
      · refine Or.inr ⟨fun h => ?_, frontS_seven_bunt hdp h12 F⟩
        rcases plab e.1 h with h | h
        · exact hm h
        · have := hlab e he; omega

/-- **`RunOKLS` of `[7 p q]`** (`runOKLB_seven` with `frontsS_seven`). -/
theorem runOKLS_seven {lib : Lib} {N : Needs} {P : Noun → Prop} {fb fc : Noun} {L : Lazy S} {th : Jmp} {Qp Qq : Wit}
    {x : Bool} {g0 g1 g2 : Gen Map} {nx nex : NextL S}
    (Rq : RunOKLS (Map := Map) lib N (Img lib P fb) fc L th Qq x g0 g1 nx)
    (Rp : RunOKLS (Map := Map) lib N P fb nx.laz nx.th Qp false g1 g2 nex)
    (hL : ∀ r, NMem L.sure.ned r → r < g0.re)
    (hlab : ∀ e ∈ entries L, e.1 < g0.bo)
    (hE : ∀ e ∈ entries nx.laz, ∀ r, NMem (gsE x L) r → r < g1.re ∧ ¬ NMem e.2.sure.ned r) :
    RunOKLS lib N P (n3 (A 7) fb fc) L th (sevenWit Qp Qq) x g0 g2 nex :=
  { toRunOKLB := runOKLB_seven Rq.toRunOKLB Rp.toRunOKLB hL hlab
    fs := frontsS_seven Rq.fs Rp.fs Rp.dreg Rq.dreg Rq.re Rp.re (fun k hk => Rp.cfr.get_lt hk) hE Rq.nodup
      (fun e he => by have := hlab e he; have := Rq.bo; omega) Rp.keep
      (fun o ho => by
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp ho
        rcases (Rp.labs e he).1 with h | h
        · exact Or.inl h
        · exact Or.inr h.1) }

/-! ## `LOKS` of `[7 p q]` -/

/-- **`[7 p q]` under a flat lazy goal**: `LOKS false` of `q` on the
products of `p` and of `p` give `LOKS false` of `[7 p q]`.  `q`'s result
is flat with clean entries and its jump at no entry (`LOKS` of `q`), so it
meets the premises of `LOKS.run` for `p`; the jump of the whole is `p`'s,
the goal's or new. -/
theorem lokS_seven {lib : Lib} {N : Needs} {env : CallEnv} {P : Noun → Prop} {fb fc : Noun} {p q : Nomm}
    (Lq : LOKS (S := S) (Map := Map) false lib N env (Img lib P fb) fc q)
    (Lp : LOKS (S := S) (Map := Map) false lib N env P fb p) :
    LOKS (S := S) (Map := Map) false lib N env P (n3 (A 7) fb fc) (Nomm.n7 p q) := by
  refine ⟨fun {sup L th region g0 g1 nex} hc hr => ?_, fun {sup L th region g0 g2 nex} hcount b0 d0 hu hcl hcb
    h1 h2 hta ht hsd hsl hlab hnd hed hfl hcl' hce hr => ?_⟩
  · rw [runLC_n7] at hr
    obtain ⟨nx, ga, e1, e2⟩ := bind_some hr
    exact Lp.clean (Lq.clean hc e1) e2
  · rw [runLC_n7] at hr
    obtain ⟨nx, g1, hq, hp⟩ := bind_some hr
    have cq : sixCount q ≤ 255 := by simp only [sixCount] at hcount; omega
    have cp : sixCount p ≤ 255 := by simp only [sixCount] at hcount; omega
    obtain ⟨⟨Qq, Rq⟩, qne, qj, qfl, qec⟩ :=
      Lq.run cq b0 d0 hu hcl hcb h1 h2 hta ht hsd hsl hlab hnd hed hfl hcl' hce hq
    have qc := Lq.clean hcl' hq
    have hargs : nx.th.args = [] := by
      rcases Rq.ent with ⟨_, _, _, ha⟩ | e
      · exact ha
      · simp only [GoalJ] at e; rw [e]; exact hta
    have q1 := Rq.re
    have q2 := Rq.bo
    obtain ⟨⟨Qp, Rp⟩, pne, pj, pfl, pec⟩ := Lp.run (sup := sup) (L := nx.laz) (th := nx.th) (region := region) cp
      (by omega) (Rq.drop.trans d0) (Rq.grow.up hu) (Clear.growU hcl Rq.grow) (Rq.cfr.below hcb)
      Rq.lo Rq.hi hargs qne Rq.dist
      (fun x hx => ⟨by
        rcases Rq.regs x hx with h | h
        · have := (hsl x h).1; omega
        · exact h.2, Rq.ncond x hx⟩)
      (fun e he => ⟨by
        rcases (Rq.labs e he).1 with h | h
        · obtain ⟨e0, he0, e1⟩ := List.mem_map.mp h
          have := (hlab e0 he0).1; rw [e1] at this; omega
        · exact h.2, (Rq.labs e he).2⟩) Rq.nodup
      (fun e he => ⟨(Rq.eregs e he).1, fun x hx => ⟨by
        rcases (Rq.eregs e he).2 x hx with ⟨e0, he0, h⟩ | h | h
        · have := ((hed e0 he0).2 x h).1; omega
        · have := (hsl x h).1; omega
        · exact h.2, Rq.econd e he x hx⟩⟩) qfl qc qec hp
    refine ⟨⟨_, runOKLS_seven Rq Rp (fun r hr => (hsl r hr).1) (fun e he => (hlab e he).1)
      (fun e he r hr => hr.elim)⟩, pne, ?_, pfl, pec⟩
    rcases pj with e | e
    · rw [e]; exact qj
    · exact Or.inr (by have := Rp.bo; omega)

/-- **The jump of a hinted `[7 p q]` is a block it made**: `p`'s jump is
new, or it is `q`'s, new when `q` is hinted; when `q` is not, `p` is. -/
theorem jNewLS_seven {lib : Lib} {N : Needs} {env : CallEnv} {P : Noun → Prop} {fb fc : Noun} {p q : Nomm}
    (Lq : LOKS (S := S) (Map := Map) false lib N env (Img lib P fb) fc q)
    (Lp : LOKS (S := S) (Map := Map) false lib N env P fb p)
    (Jq : hinted env.cod q = some true → JNewLS (S := S) (Map := Map) env q)
    (Jp : hinted env.cod p = some true → JNewLS (S := S) (Map := Map) env p)
    (hh : hinted env.cod (Nomm.n7 p q) = some true) : JNewLS (S := S) (Map := Map) env (Nomm.n7 p q) := by
  intro sup L th region g0 g2 nex hcount b0 d0 hu hcl hcb h1 h2 hta ht hsd hsl hlab hnd hed hfl hcl' hce hr
  rw [runLC_n7] at hr
  obtain ⟨nx, g1, hq, hp⟩ := bind_some hr
  have cq : sixCount q ≤ 255 := by simp only [sixCount] at hcount; omega
  have cp : sixCount p ≤ 255 := by simp only [sixCount] at hcount; omega
  obtain ⟨⟨Qq, Rq⟩, qne, qj, qfl, qec⟩ :=
    Lq.run cq b0 d0 hu hcl hcb h1 h2 hta ht hsd hsl hlab hnd hed hfl hcl' hce hq
  have qc := Lq.clean hcl' hq
  have hargs : nx.th.args = [] := by
    rcases Rq.ent with ⟨_, _, _, ha⟩ | e
    · exact ha
    · simp only [GoalJ] at e; rw [e]; exact hta
  have q1 := Rq.re
  have q2 := Rq.bo
  have A1 : ∀ x, NMem nx.laz.sure.ned x → x < g1.re ∧ HoonMap.get g1.cond x = Option.none := fun x hx => ⟨by
      rcases Rq.regs x hx with h | h
      · have := (hsl x h).1; omega
      · exact h.2, Rq.ncond x hx⟩
  have A2 : ∀ e ∈ entries nx.laz, e.1 < g1.bo ∧ ∃ B th', HoonMap.get g1.blocks e.1 = some ⟨[], B, Termin.hop th'⟩ :=
    fun e he => ⟨by
      rcases (Rq.labs e he).1 with h | h
      · obtain ⟨e0, he0, e1⟩ := List.mem_map.mp h
        have := (hlab e0 he0).1; rw [e1] at this; omega
      · exact h.2, (Rq.labs e he).2⟩
  have A3 : ∀ e ∈ entries nx.laz, Distinct e.2.sure.ned ∧
      ∀ x, NMem e.2.sure.ned x → x < g1.re ∧ HoonMap.get g1.cond x = Option.none := fun e he =>
    ⟨(Rq.eregs e he).1, fun x hx => ⟨by
      rcases (Rq.eregs e he).2 x hx with ⟨e0, he0, h⟩ | h | h
      · have := ((hed e0 he0).2 x h).1; omega
      · have := (hsl x h).1; omega
      · exact h.2, Rq.econd e he x hx⟩⟩
  have pj := (Lp.run (sup := sup) (L := nx.laz) (th := nx.th) (region := region) cp
    (by omega) (Rq.drop.trans d0) (Rq.grow.up hu) (Clear.growU hcl Rq.grow) (Rq.cfr.below hcb)
    Rq.lo Rq.hi hargs qne Rq.dist A1 A2 Rq.nodup A3 qfl qc qec hp).2.2.1
  by_cases hq' : hinted env.cod q = some true
  · have jq := Jq hq' cq b0 d0 hu hcl hcb h1 h2 hta ht hsd hsl hlab hnd hed hfl hcl' hce hq
    rcases pj with e | e
    · rw [e]; exact jq
    · omega
  · have hp' : hinted env.cod p = some true := by
      simp only [hinted] at hh
      cases e : hinted env.cod p with
      | none => rw [e] at hh; cases hh
      | some b => cases b with
        | true => rfl
        | false => rw [e] at hh; exact absurd hh hq'
    have jp := Jp hp' (sup := sup) (L := nx.laz) (th := nx.th) (region := region) cp
      (by omega) (Rq.drop.trans d0) (Rq.grow.up hu) (Clear.growU hcl Rq.grow) (Rq.cfr.below hcb)
      Rq.lo Rq.hi hargs qne Rq.dist A1 A2 Rq.nodup A3 qfl qc qec hp
    omega

/-! ## The class closed under `%7` -/

/-- **`CallTree` closed under `[7 p q]`**: `[0 axe]`, the cons `[[a1 a2]
b]`, the indirect call and `[7 p q]`, with the formulas of `Annot`. -/
inductive CallTree7 : Noun → Nomm → Prop
  | n0 (axe : Nat) : CallTree7 (slot axe) (Nomm.n0 axe)
  | cons {a1 a2 b : Noun} {p q : Nomm} : CallTree7 (C a1 a2) p → CallTree7 b q →
      CallTree7 (C (C a1 a2) b) (Nomm.cons p q)
  | ind {b c : Noun} {p q : Nomm} : CallTree7 b p → CallTree7 c q → CallTree7 (n3 (A 2) b c) (Nomm.n2 p q Option.none)
  | seven {b c : Noun} {p q : Nomm} : CallTree7 b p → CallTree7 c q → CallTree7 (n3 (A 7) b c) (Nomm.n7 p q)

theorem CallTree7.sixCount {f : Noun} {nm : Nomm} (h : CallTree7 f nm) : sixCount nm = 0 := by
  induction h with
  | n0 axe => rfl
  | cons _ _ ihp ihq => simp only [Comp.sixCount, ihp, ihq]
  | ind _ _ ihp ihq => simp only [Comp.sixCount, ihp, ihq]
  | seven _ _ ihp ihq => simp only [Comp.sixCount, ihp, ihq]

/-! ## The class at the top -/

/-! ## Examples -/

end Comp
end SkaModel
end Formalization
