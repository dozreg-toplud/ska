import lemmas.Ska.CompConsNV

/-!
# Cons with proxy runs for `%done` and `%pick`

README Gaps 12.2 (eighth session).

* `clean_n4L`, `cleanA_seven4`: `[4 p]` runs `p` for one fresh register
  under every goal, entries or not, so the sure need of `[7 [4 p] q]` is that
  of `p`'s run for a clean need, for every `q` (`CleanA` of `[7 [4 p] q]`
  from `CleanA` of `p`).
* `unaryGV_ok`: `unaryG_ok` with a `RunOKNV` operand, giving `RunOKV`; the
  blocks before the operand's run are left alone by unproxying by
  hypothesis (`hfix`).
* `runOKV_consD`: cons for `%done` with `OKNV` parts (`runOKP_consD`).
* `RunOKGV.toV` (`SemGV`, `RunOKGV`, `binaryGV_ok` are in CompConsNV.lean).
* `runOKV_consP`: cons for `%pick` with `OKNV` parts (`runOKP_consP`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-! ## Clean needs of `[7 [4 p] q]` -/

/-- **`[4 p]` under any `%next` returns the sure need of `p`'s run for one
fresh register**, so it is clean when `p`'s runs for clean needs are. -/
theorem clean_n4L {p : Nomm} (cp : CleanA S Map p) {laz : Lazy S} {th : Jmp} {region : List Nat}
    {g0 g1 : Gen Map} {nex : NextL S} (h : runL (Nomm.n4 p) (CGoalL.next laz th) region g0 = some (nex, g1)) :
    Clean nex.laz.sure.ned := by
  unfold runL at h
  obtain ⟨_, _, _, h⟩ := bind_some h
  obtain ⟨_, _, _, h⟩ := bind_some h
  obtain ⟨arg, _, _, h⟩ := bind_some h
  obtain ⟨o, _, _, h⟩ := bind_some h
  exact cp (goal := CGoal.next (lazyReg arg) (jmp0 o)) trivial h

/-- **`CleanA` of `[7 [4 p] q]` from `CleanA` of `p`**, for every `q`: the
run of `[4 p]` for the goal `q`'s run returns (with entries or not) runs `p`
for one fresh register. -/
theorem cleanA_seven4 {p : Nomm} (q : Nomm) (cp : CleanA S Map p) : CleanA S Map (Nomm.n7 (Nomm.n4 p) q) := by
  intro goal region g0 g1 nex _ h
  rw [runL_n7] at h
  obtain ⟨nx, g, _, h2⟩ := bind_some h
  exact clean_n4L cp h2

/-! ## One operand -/

/-- **One operand whose run may make proxies, for `%done` or `%pick`**
(`unaryG_ok` with a `RunOKNV` operand, giving `RunOKV`).  The operand's
`sem` is taken at the later `cond`; the blocks before the operand's run are
left alone by unproxying by hypothesis (`hfix`). -/
theorem unaryGV_ok {lib : Lib} {nm p : Nomm} {goal : CGoal S} (hg : NotNext goal) {g0 g' g1 : Gen Map} {a o : Nat}
    {nexp : NextL S} {f : Noun → Option Noun} (hev : ∀ s, pureEval nm s = (pureEval p s).bind f)
    (hpre : Ext g0 g') (hgr : GrowU g0 g') (hcnd : g'.cond = g0.cond) (ha : g0.re ≤ a ∧ a < g'.re)
    (ho : o < g'.bo) (hfr : Fresh g' (jmp0 o)) (hp : RunOKNV (Map := Map) lib p (lazyReg a) (jmp0 o) g' g1 nexp)
    (hsz : sixCount nm = sixCount p)
    (hfix : ∀ (cf : Map (Nat × List Nat)), (∀ k, k < g'.re → HoonMap.get cf k = HoonMap.get g0.cond k) →
      ∀ k, g0.bo ≤ k → k < g'.bo → (HoonMap.get g'.blocks k).map (unproxyBlob cf) = HoonMap.get g'.blocks k)
    (hblk : ∀ (c : Straight Map), Agree c g0 g' → ∀ (σ : Type) (O : Oracle σ) st regs t gul x,
      SkaModel.read a regs = some x → GoalSem lib O c gul st (Keep g0 g' goal) regs t (jmp0 o) goal (f x)) :
    RunOKV (Map := Map) lib nm goal g0 g1 nexp := by
  refine ⟨hpre.trans hp.ext, hgr.trans hp.grow, (condFresh_of_eq hpre.1 hcnd).trans hp.cfr, hp.lo, hp.hi, ?_,
    fun r hr => ?_, hp.dist, fun e he => ?_, fun e he => ?_, hp.nodup, by rw [hsz]; exact hp.size, fun s hs => ?_,
    hp.ncond, hp.econd, ?_⟩
  · rcases hp.ent with f | e
    · exact Or.inl f
    · simp only [GoalJ] at e
      rw [e]; exact Or.inl (hfr.growU ho hp.grow)
  · have := hp.ext.1; have := hpre.1
    rcases hp.regs r hr with h | h
    · simp only [lazyReg, NMem] at h; subst h; exact ⟨ha.1, by omega⟩
    · exact ⟨by omega, h.2⟩
  · exact ⟨(hp.eregs e he).1, fun r hr => by have := (hp.eregs e he).2 r hr; have := hpre.1; omega⟩
  · obtain ⟨x, y, z⟩ := hp.labs e he
    exact ⟨by have := hpre.2.1; omega, y, z⟩
  · rw [hev]
    rcases hp.nec s hs with h | ⟨x, _, h2⟩
    · rw [h]; rfl
    · exact absurd ⟨trivial, looks_empty x⟩ h2
  · intro cf hcf c ned σ O st t gul s0 s ag hned regs hh hn
    have agP : AgreeU lib O c gul st t cf ned g' g1 nexp.laz s0 s :=
      ⟨fun o' h0 h1 hnl => ag.1 o' (Nat.le_trans hpre.2.1 h0) h1 hnl, ag.2⟩
    have Sp := hp.sem cf hcf c ned σ O st t gul s0 s agP hned regs hh hn
    have hcf0 : ∀ k, k < g'.re → HoonMap.get cf k = HoonMap.get g0.cond k := fun k hk =>
      (hcf k (Nat.lt_of_lt_of_le hk hp.ext.1)).trans ((hp.cfr.get_lt hk).trans (by rw [hcnd]))
    have agQ : Agree c g0 g' := fun o' h0 h1 => by
      rw [ag.1 o' h0 (Nat.lt_of_lt_of_le h1 hp.ext.2.1) (fun hm => ?_)]
      · rw [hp.ext.2.2.2 o' h1]; exact hfix cf hcf0 o' h0 h1
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
        have := (hp.labs e he).1; omega
    have l1 := hp.ext.1
    rw [hev]
    cases e : pureEval p s with
    | none => rw [e] at Sp; exact goalSem_none _ Sp
    | some x =>
      rw [e] at Sp
      obtain ⟨R, hR, k, he⟩ := Sp.1 ⟨trivial, looks_empty x⟩
      refine goalSem_pre (fun r hr => k r ⟨?_, ?_⟩) he _ _
        (goalSem_mono (fun r hr => ?_) _ _ (hblk c agQ σ O st R t gul x hR))
      · rcases hr with h | h
        · exact Or.inl (by omega)
        · exact Or.inr h
      · simp only [lazyReg, NMem]
        intro ea; subst ea
        rcases hr with h | h
        · omega
        · have := hned _ h; omega
      · refine ⟨?_, notNext_gmem hg r⟩
        rcases hr with h | h
        · exact Or.inl h
        · have := hned r h; exact Or.inr (by omega)

/-- **Cons for `%done` with parts that may make proxies** (`runOKP_consD`
with `OKNV` parts): the `%don` block of the result register, then cons under
a fork-free `%next` of that register (`okNV_cons`). -/
theorem runOKV_consD (lib : Lib) {p q : Nomm} (hp : OKNV (S := S) (Map := Map) lib p)
    (hq : OKNV (S := S) (Map := Map) lib q) (cp : CleanN S Map p) (cq : CleanN S Map q)
    (hpp : p.pure = true) (hqp : q.pure = true) : OKV (Map := Map) lib (CGoal.done : CGoal S) (Nomm.cons p q) := by
  intro region g0 g1 nex _ _ hcount b0 d0 hu hcl0 hcb h
  simp only [CGoal.toL] at h
  rw [runL_cons_done] at h
  simp only [bind_apply, re_apply, emit_apply, Option.bind_some] at h
  have G : Grow g0 ({ g0 with re := g0.re + 1 }.emitted ⟨[], [], Termin.don g0.re⟩) :=
    (grow_re g0).trans (grow_emit (fun j hj => by simp [finJumps] at hj))
  have GU := G.toU hu
  have nk0 : HoonMap.get g0.cond g0.re = Option.none := condBelow_none hcb (Nat.le_refl _)
  have Hn := okNV_cons lib hp hq cp cq hpp hqp (sur := lazyReg g0.re) (th := jmp0 g0.bo)
    ⟨b0, by simp [jmp0, emitted_bo]⟩ rfl ⟨trivial, fun r hr => by
      simp only [lazyReg, NMem] at hr; simp [hr, emitted_re]⟩ trivial hcount (by simp [emitted_bo])
    (by simpa [emitted_drop] using d0) (GU.up hu) (hcl0.growU GU)
    ((condFresh_of_eq (g0 := g0) (g1 := { g0 with re := g0.re + 1 }.emitted ⟨[], [], Termin.don g0.re⟩)
      (by simp [emitted_re]) rfl).below hcb)
    (fun r hr => by simp only [lazyReg, NMem] at hr; subst hr; exact nk0) h
  refine unaryGV_ok (goal := CGoal.done) trivial (f := some) (fun s => by cases pureEval (Nomm.cons p q) s <;> rfl)
    ((ext_re _).trans (ext_emit _ _)) GU rfl ⟨Nat.le_refl _, by simp [emitted_re]⟩ (by simp [emitted_bo])
    (fresh_emitted (by simpa using d0) rfl rfl) Hn rfl ?_ ?_
  · intro cf hcf k h0 h1
    simp only [emitted_bo] at h1
    obtain rfl : k = g0.bo := by omega
    have e0 : HoonMap.get cf g0.re = Option.none := (hcf g0.re (by simp [emitted_re])).trans nk0
    rw [emitted_get _ _ (by simpa using d0)]
    simp only [Option.map_some, unproxyBlob, renBlob, List.map_nil, renFin, unproxy_none e0]
  · intro c hc σ O st regs t gul x hx
    have hb := emitted_get' (by simpa using d0) (hc _ (by simp) (by simp [emitted_bo]))
    show goJ lib O c gul st regs t (jmp0 _) = some (toneOf t (some x), st)
    rw [goJ_jmp0 _ _ _ _ hb, execBlob_don', hx]; rfl

/-! ## Two operands for any goal -/

theorem RunOKGV.toV {lib : Lib} {nm : Nomm} {goal : CGoal S} (hg : NotNext goal) {g0 g1 : Gen Map} {nex : NextL S}
    (h : RunOKGV (Map := Map) lib nm goal g0 g1 nex) : RunOKV (Map := Map) lib nm goal g0 g1 nex := by
  refine ⟨h.ext, h.grow, h.cfr, h.lo, h.hi, h.ent, fun r hr => ?_, h.dist, h.eregs, h.labs, h.nodup, h.size,
    fun s hs => ?_, h.ncond, h.econd, fun cf hcf c ned σ O st t gul s0 s ag hned regs hh hn => ?_⟩
  · rcases h.regs r hr with a | a
    · exact (notNext_gmem hg r a).elim
    · exact a
  · rcases h.nec s hs with a | ⟨p, _, a⟩
    · exact a
    · exact (notNext_gnot hg p a).elim
  · exact goalSem_mono (fun r hr => ⟨hr, notNext_gmem hg r⟩) _ _
      (h.sem cf hcf c ned σ O st t gul s0 s ag hned regs hh hn)

/-- **Cons for `%pick` with parts that may make proxies**
(`runOKP_consP` with `OKNV` parts): a cell is no loobean, the code crashes
after both operands at the `[%bom ~]` block, which mentions no register. -/
theorem runOKV_consP (lib : Lib) {p q : Nomm} (hp : OKNV (S := S) (Map := Map) lib p)
    (hq : OKNV (S := S) (Map := Map) lib q) (cp : CleanN S Map p) (cq : CleanN S Map q)
    (hpp : p.pure = true) (z o : Jmp) :
    OKV (Map := Map) lib (CGoal.pick z o : CGoal S) (Nomm.cons p q) := by
  intro region g0 g1 nex _ hj hcount b0 d0 hu hcl0 hcb h
  simp only [CGoal.toL] at h
  rw [runL_cons_pick] at h
  obtain ⟨o', g2, h2, h⟩ := bind_some h
  rw [emit_apply] at h2
  simp only [Option.some.injEq, Prod.mk.injEq] at h2
  obtain ⟨rfl, rfl⟩ := h2
  obtain ⟨nex2, g3, h3, h⟩ := bind_some h
  obtain ⟨nex2', g3', hp2, h⟩ := bind_some h
  rw [pastL_pure _ _ hpp, pure_apply] at hp2
  simp only [Option.some.injEq, Prod.mk.injEq] at hp2
  obtain ⟨rfl, rfl⟩ := hp2
  obtain ⟨nex1, g4, h4, h⟩ := bind_some h
  simp only [sixCount] at hcount
  have G : Grow g0 (g0.emitted ⟨[], [], Termin.bom Option.none⟩) := grow_emit (fun j hj => by simp [finJumps] at hj)
  have d2 : (g0.emitted ⟨[], [], Termin.bom Option.none⟩).drop = false := by simpa [emitted_drop] using d0
  have GU := G.toU hu
  have u2 := GU.up hu
  have cl2 : Clear (g0.emitted ⟨[], [], Termin.bom Option.none⟩) := hcl0.growU GU
  have cb2 : CondBelow (g0.emitted ⟨[], [], Termin.bom Option.none⟩) := hcb
  have Rq := hq (sur := Sure.bunt) (th := jmp0 g0.bo) ⟨b0, by simp [jmp0, emitted_bo]⟩ rfl
    ⟨trivial, fun r hr => hr.elim⟩ trivial (by omega) (by simp [emitted_bo]) d2 u2 cl2 cb2 (fun r hr => hr.elim) h3
  have Rp := hp (sur := Sure.bunt) (th := nex2.th) ⟨Rq.lo, Rq.hi⟩ (nextArgs_nil Rq.ent rfl)
    ⟨trivial, fun r hr => hr.elim⟩ trivial (by omega) (by have := Rq.lo; have := Rq.hi; omega)
    (Rq.ext.2.2.1.trans d2) (Rq.grow.up u2) (cl2.growU Rq.grow) (Rq.cfr.below cb2) (fun r hr => hr.elim) h4
  refine RunOKGV.toV (goal := CGoal.pick z o) trivial (binaryGV_ok (goal := CGoal.pick z o) (pureEval_cons p q)
    trivial (ext_emit _ _) GU rfl hcb
    (fun r hr => by exact hr.elim) (fun r hr => by exact hr.elim) (fun r hr => by exact hr.elim) Rq Rp
    (cq (sur := Sure.bunt) trivial h3) (cp (sur := Sure.bunt) trivial h4) h hu d0 (by simp only [sixCount]; omega)
    (fun x y hn => absurd (hn.elim (fun a => a (fitsS_bunt x)) (fun a => a (fitsS_bunt y))) id) ?_ ?_)
  · intro cf _ k h0 h1
    simp only [emitted_bo] at h1
    obtain rfl : k = g0.bo := by omega
    rw [emitted_get _ _ d0]
    simp only [Option.map_some, unproxyBlob, renBlob, List.map_nil, renFin]
  · intro c hc σ O st regs t gul x y _ _ _ _
    have hb := emitted_get' d0 (hc _ (by simp) (by simp [emitted_bo]))
    show goJ lib O c gul st regs t (jmp0 g0.bo) = some (Tone.two t, st)
    rw [goJ_jmp0 _ _ _ _ hb, execBlob_bom']

end Comp
end SkaModel
end Formalization
