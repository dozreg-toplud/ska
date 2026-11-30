import lemmas.Ska.CompNaryTopDirect
import lemmas.Ska.CompDirectMCal

/-!
# The n-ary direct call under `%next`: the `%cal` form

README Gaps 18.15 (c), its `%cal` half.  In the n-ary code (`runLC`, `mono`
`|`, the case `callL`), a direct call `[2 p q b]` under a goal `%next L th`
allocates the callee's registers `sub` from the state `g0`, runs `+kerf` of
`[L th]` from the state after them (`out`, `pro`), emits `[cal b sub pro] hop
out`, and runs `p` under `%next (ofSure sub) (jmp0 that block)`.  The shape
was checked first (`CompNaryTopCalEx.lean`).

* `callOutN_goal`: the call block's step meets `GoalSemCM` of `%next
  (lazy-from-reg pro) (jmp0 out)` (`callOut_goal` without the merge).
* `callN_run`: the block meets `RunOKGB` under that goal, for `[2 [0 1] [1
  b.fol]]` on subjects that fit the bell and split by its need, from the
  state after `+kerf` with its registers lowered to `g0.re`
  (`callStep_fwd`, `callStep_bwd`; `nec` from the split, as `jmpN_run`).
* `runLC_cal`: the run, step by step.
* `callLBN_run`: `RunOKLS` of the whole case under `%next L th` from `g0`
  (`runOKGB_sevenLW`, `kerfLBM`), and the facts `LOKS.run` asks of a result,
  for `p` meeting `LOKS false`; `lokS_directN`: the direct call meets `LOKS
  false`, under `SplitsLess`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

section
variable {lib : Lib} {σ : Type} {Inv : σ → Prop} {ν : σ → Needs} {O : Oracle σ} {c : Straight Map} {gul : Noun}

/-- **The call block's step meets the goal `%next (lazy-from-reg pro) (jmp0
out)`**: the step stores the product in `pro` and goes to `out`, or returns
the callee's `%1` / `%2`. -/
theorem callOutN_goal {K : Nat → Prop} {pro out : Nat} {st st' : σ} {regs : Map (Option Noun)}
    {t tm : Trace} {je : Jmp} {ton r : Tone} (hI' : Inv st') (hle : ν st ≤ ν st')
    (E : goJ lib O c gul st regs t je = (match ton with
         | Tone.zero p => goJ lib O c gul st' (store pro p regs) t (jmp0 out)
         | ton => some (ton, st')))
    (hrel : ToneRel lib (ν st') ton r) (htr : Forall2 (FrameRel lib (ν st)) t tm)
    (hk : ∀ x, K x → x ≠ pro) :
    GoalSemCM lib O c gul Inv ν K st regs t tm je (CGoal.next (lazyReg pro : Sure S) (jmp0 out)) r := by
  cases hrel with
  | zero p =>
    exact goalSemCM_step hle (fun z hz => by rw [read_store_ne (hk z hz)]) E _ _
      (outGoal_self (S := S) st' _ t tm p hI' (frames_mono hle htr) (read_store_eq pro p _))
  | one p => exact goalSemCM_ret _ _ (fun _ h => by cases h) ⟨Tone.one p, st', hI', hle, E, ToneRel.one p⟩
  | two hl => exact goalSemCM_ret _ _ (fun _ h => by cases h) ⟨_, st', hI', hle, E, ToneRel.two hl⟩

end

/-- **The block `[cal b sub pro] hop out` under `%next (lazy-from-reg pro)
(jmp0 out)` meets `RunOKGB`** with the result `[ofSure sub, jmp0 block]`,
for the tail formula `[2 [0 1] [1 b.fol]]` on subjects that fit the bell and
split by its need, from the state `g2` after `+kerf` with its registers
lowered to `g0.re`, the state before `+need-ord-alloc-regs`. -/
theorem callN_run (lib : Lib) {N : Needs} {P : Noun → Prop} {b : Bell} {bNed : NeedOrd}
    (hNf : N b false = some bNed) (hfit : ∀ s, P s → SkaModel.Fits b.less s)
    (hspl : ∀ s, P s → ∃ vs, SkaModel.split bNed s = some vs)
    {g0 gA g2 : Gen Map} {sub : Need} {pro out : Nat}
    (ha : needOrdAllocRegs bNed g0 = some (sub, gA)) (hA2 : gA.re ≤ g2.re)
    (hpro0 : g0.re ≤ pro) (hpro : pro < g2.re) (hout : 1 ≤ out) (hout2 : out < g2.bo) (b2 : 1 ≤ g2.bo)
    (d2 : g2.drop = false) (hu : UpBelow g2)
    (hcs : ∀ x, NMem sub x → HoonMap.get g2.cond x = Option.none) (hcp : HoonMap.get g2.cond pro = Option.none) :
    RunOKGB lib N P (tailFol b.fol) (CGoal.next (lazyReg pro : Sure S) (jmp0 out)) ({ g2 with re := g0.re } : Gen Map)
      (g2.emitted ⟨[], [Pole.cal b (flattenNeed sub) pro], Termin.hop (jmp0 out)⟩)
      ⟨ofSure ⟨sub, HoonSet.empty⟩, jmp0 g2.bo⟩ := by
  have hsub := fits_of_split bNed g0 gA sub ha
  obtain ⟨⟨kA, rfl⟩, la, dA, ma⟩ := needOrdAllocRegs_spec bNed _ _ _ ha
  simp only at la ma hA2
  have qb : ∀ x, HoonMap.get (g2.emitted ⟨[], [Pole.cal b (flattenNeed sub) pro], Termin.hop (jmp0 out)⟩).blocks x =
      if x = g2.bo then some ⟨[], [Pole.cal b (flattenNeed sub) pro], Termin.hop (jmp0 out)⟩
      else HoonMap.get g2.blocks x := by
    intro x; simp [Gen.emitted, d2, HoonMap.get_put]
  have GQ : Grow g2 (g2.emitted ⟨[], [Pole.cal b (flattenNeed sub) pro], Termin.hop (jmp0 out)⟩) :=
    grow_emit (fun j hj => by simp [finJumps] at hj; subst hj; simp only [jmp0]; omega)
  have GU := GQ.toU hu
  have e0 : entries (ofSure ⟨sub, HoonSet.empty⟩ : Lazy S) = [] := entries_ofSure _
  have hl : ∀ x, x < g2.bo → HoonMap.get (g2.emitted
      ⟨[], [Pole.cal b (flattenNeed sub) pro], Termin.hop (jmp0 out)⟩).blocks x = HoonMap.get g2.blocks x := by
    intro x hx; rw [qb, if_neg (by omega)]
  have ofs : (ofSure (⟨sub, HoonSet.empty⟩ : Sure S)).sure = ⟨sub, HoonSet.empty⟩ := by simp [ofSure, sure_mk]
  have qc : (g2.emitted ⟨[], [Pole.cal b (flattenNeed sub) pro], Termin.hop (jmp0 out)⟩).cond = g2.cond := by
    simp only [Gen.emitted, d2]
  -- the block of the code, unproxied
  have blocks : ∀ (cf : Map (Nat × List Nat)), (∀ x, x < g2.re → HoonMap.get cf x = HoonMap.get g2.cond x) →
      ∀ (c : Straight Map), (∀ o, g2.bo ≤ o → o < g2.bo + 1 →
        HoonMap.get c.blocks o = (HoonMap.get (g2.emitted
          ⟨[], [Pole.cal b (flattenNeed sub) pro], Termin.hop (jmp0 out)⟩).blocks o).map (unproxyBlob cf)) →
      HoonMap.get c.blocks g2.bo = some ⟨[], [Pole.cal b (flattenNeed sub) pro], Termin.hop (jmp0 out)⟩ := by
    intro cf hcf c ag
    have hs : ∀ x, NMem sub x → unproxy cf x = x := fun x hx =>
      unproxy_none (by rw [hcf x (by have := (ma x hx).2; omega)]; exact hcs x hx)
    have hp : unproxy cf pro = pro := unproxy_none (by rw [hcf pro hpro]; exact hcp)
    rw [ag _ (Nat.le_refl _) (by omega), qb, if_pos rfl]
    simp only [Option.map_some, unproxyBlob, renBlob, renFin, renJmp, List.map_nil, List.map_cons, renPole, hp, jmp0]
    rw [List.map_congr_left (g := id) (fun x hx => hs x ((mem_flatten sub x).mp hx)), List.map_id]
  refine ⟨⟨by simp only [Gen.emitted]; omega, by simp only [Gen.emitted]; omega, by simp only [Gen.emitted], hl⟩,
    ⟨GU.bo, GU.drop, GU.keep, GU.new⟩, condFresh_of_eq (by simp only [Gen.emitted]; omega) qc,
    (by simp only [jmp0]; omega), (by simp only [jmp0, Gen.emitted]; omega),
    Or.inl ⟨_, (qb _).trans (if_pos rfl), rfl, rfl⟩,
    fun r hr => Or.inr (by rw [ofs] at hr; have := ma r hr; simp only [Gen.emitted]; omega), (by rw [ofs]; exact dA),
    fun e he => (by rw [e0] at he; cases he), fun e he => (by rw [e0] at he; cases he), (by rw [e0]; simp),
    fun s hs hf => absurd (by
      rw [ofs]
      obtain ⟨vs, hv⟩ := hspl s hs
      exact ⟨hsub s vs hv, looks_empty _⟩) hf,
    fun r hr => (by rw [ofs] at hr; rw [qc]; exact hcs r hr),
    fun e he => (by rw [e0] at he; cases he), ?_, ?_⟩
  · -- forward
    intro cf hcf c ned σ Inv ν O n gul hN hS hF st t tm s0 s r hI htr hs hm ag hned regs hh hn
    have Bo := blocks cf (fun x hx => by rw [hcf x (by simp only [Gen.emitted]; omega), qc]) c
      (fun o h1 h2 => (ag st).1 o h1 (by simp only [Gen.emitted]; omega) (by rw [e0]; simp))
    have hold : HoldsN sub regs s := by have := hh.1; rwa [ofs] at this
    obtain ⟨j, hj, hm'⟩ := minkF_tail hm
    obtain ⟨ton, st', hI', hle, hrel, E⟩ := callStep_fwd hS hF hNf ha Bo hI (hN st hI) hold (hfit s hs) htr hj hm'
    exact callOutN_goal hI' hle E hrel htr (fun x hx => by
      have := hx.2; simp only [GMem, lazyReg, NMem] at this; exact this)
  · -- backward
    intro cf hcf c ned σ Inv ν O gul hN hS hB st t tm s0 s hI htr hs ag hned regs hh hn res hres
    have Bo := blocks cf (fun x hx => by rw [hcf x (by simp only [Gen.emitted]; omega), qc]) c
      (fun o h1 h2 => (ag st).1 o h1 (by simp only [Gen.emitted]; omega) (by rw [e0]; simp))
    have hold : HoldsN sub regs s := by have := hh.1; rwa [ofs] at this
    obtain ⟨r, ton, st', hmk, hI', hle, hrel, E⟩ := callStep_bwd hS hB hNf ha Bo hI (hN st hI) hold (hfit s hs) htr hres
    exact ⟨r, mink_tail_bwd hmk, callOutN_goal hI' hle E hrel htr (fun x hx => by
      have := hx.2; simp only [GMem, lazyReg, NMem] at this; exact this)⟩

/-- **The run of the n-ary direct call under `%next L th`, `q` skipped, not
dropped**: the callee's registers, `+kerf`, the block `[cal b sub pro] hop
out`, `p` under `%next (ofSure sub) (jmp0 block)`, `+copy` into the need
that asks nothing. -/
theorem runLC_cal {env : CallEnv} {sup : Option Nomm} {p q : Nomm} {b : Bell} {bNed : NeedOrd} {L : Lazy S}
    {th : Jmp} {region : List Nat} {g0 g1 : Gen Map} {nex : NextL S}
    (hring : env.ring b = Option.none) (hned : env.need b = some bNed)
    (hsof : env.sof (made p sup) p q b bNed = false) (hq : safeFolFol q = true)
    (hpure : (env.pure b && noneEquivalentL L) = false)
    (h : runLC env sup (Nomm.n2 p q (some (b, Option.none))) (CGoalL.next L th) region g0 = some (nex, g1)) :
    ∃ sub gA out pro g2 nexS g5, needOrdAllocRegs bNed g0 = some (sub, gA) ∧
      kerf (⟨L, th⟩ : NextL S) gA = some ((out, pro), g2) ∧
      runLC env sup p (CGoalL.next (ofSure ⟨sub, HoonSet.empty⟩) (jmp0 g2.bo)) region
        (g2.emitted ⟨[], [Pole.cal b (flattenNeed sub) pro], Termin.hop (jmp0 out)⟩) = some (nexS, g5) ∧
      copyL nexS (ofSure Sure.bunt) g5 = some (nex, g1) := by
  simp only [runLC, callL, hring, hned, hsof, hq, hpure, Bool.false_eq_true, if_false, if_true] at h
  obtain ⟨sub, gA, ha, h⟩ := bind_some h
  obtain ⟨o, g3, hc, h⟩ := bind_some h
  simp only [simpleNextL, bind_apply, pure_apply, Option.bind_some] at hc
  obtain ⟨⟨⟨out, pro⟩, g2⟩, hk, hc⟩ := Option.bind_eq_some_iff.mp hc
  rw [emit_apply] at hc
  simp only [Option.some.injEq, Prod.mk.injEq] at hc
  obtain ⟨rfl, rfl⟩ := hc
  simp only [pure_apply, bind_apply, Option.bind_some] at h
  rw [pastL_bunt] at h
  simp only [pure_apply, Option.bind_some] at h
  obtain ⟨⟨nexS, g5⟩, hp, hc⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨sub, gA, out, pro, g2, nexS, g5, ha, hk, hp, hc⟩

end Comp
end SkaModel
end Formalization
