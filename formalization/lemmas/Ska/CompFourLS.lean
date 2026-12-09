import lemmas.Ska.CompSevenLS
import lemmas.Ska.CompNCFour

/-!
# `[4 p]` under a flat lazy goal, `p` any nomm with `LOKS`

README Gaps 12.28.  Under `%next L th` the `%4` case of `run` is
`+collapse-lazy-atom` (`CollPre`: the register `d` the increment writes, the
label `there` it hops to, the ops at the goal's entries), the block
`[inc arg d] hop there` and the run of `p` under `%next (lazy-from-reg arg)`
into it.  The proof follows the indirect call: `incLB` puts the block of the
increment behind `p`'s run (as `nokLB`), `collLS` puts the collapse in front
(as `kerfLB`, with `collLC`'s conversion of the goal).  The fronts read `d`:
the goal's sure register (`x = true`, `holdsN_atom_mem`) or a fresh one held
by the witness (`fourWit`).

* `atomWit`, `incLB`: the block of the increment behind the run of `p`.
* `fourWit`, `collLS`: the collapse in front, `RunOKLS` with `x = true`.
* `lokS_four_run`, `lokS_four`, `jNewLS_four`: `[4 p]` meets `LOKS true`
  when `p` meets `LOKS` (any flag), and its jump is always a block it made.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-! ## The block of the increment behind the operand -/

/-- The witness relation of a run whose product is an atom and that put no
op in front of a goal entry. -/
def atomWit : Wit := fun _ v d _ => (∃ m, v = A m) ∧ d = Need.none

/-- **What `incConv` asks of the keep sets, at the old tower's ones**
(every register of `ned` made after the run): the increment writes `pro`
only, and the operand keeps what the whole keeps. -/
theorem incKeep {g2re g3re lim pro : Nat} {ned : Need} (r3 : g3re = g2re + 1) (rl : g3re ≤ lim)
    (hned : ∀ x, NMem ned x → lim ≤ x) (z : Nat)
    (hz : (z < g2re ∨ NMem ned z) ∧ ¬ NMem (ofSure (lazyReg pro : Sure S)).sure.ned z) :
    z ≠ pro ∧ ((z < g3re ∨ NMem ned z) ∧ ¬ NMem (ofSure (lazyReg g2re : Sure S)).sure.ned z) :=
  ⟨fun e => hz.2 (by subst e; simp [ofSure, lazyReg, NMem]), hz.1.imp (fun h => by omega) id, fun hm => by
    simp only [ofSure, sure_mk, lazyReg, NMem] at hm
    rcases hz.1 with h | h
    · omega
    · have := hned z h; omega⟩

/-- **The block of the increment, semantically** (the `sem` part of `incLB`
and of its `RunOKGen` form `incG`): in a program whose blocks from `g2.bo`
agree with the run's final state `g'` (only that, the first conjunct of
`AgreeLB` and of `AgreeG`), where `g'` holds `[inc g2.re pro] hop th'` at
`g2.bo`, a result of the operand under `%next (lazy-from-reg g2.re) (jmp0
g2.bo)` is the incremented result under `%next (lazy-from-reg pro) (jmp0
th')`.  The kept registers are any sets `K3` (the operand's) and `K2` (the
whole's) with `hK`: the increment writes `pro` only (`incKeep` for the old
tower's sets; the new tower's are `KeepN`). -/
theorem incConv {lib : Lib} {g2 g3 g' : Gen Map} {laz : Lazy S} {th' pro : Nat} {Q : Wit}
    (hpro : pro < g2.re) (hpk : HoonMap.get g2.cond pro = Option.none) (cb2 : CondBelow g2)
    (r3 : g3.re = g2.re + 1) (cn3 : g3.cond = g2.cond) (rl : g3.re ≤ g'.re) (cfr : CondFresh g3 g')
    (hbo : g2.bo < g'.bo) (hn : g2.bo ∉ (entries laz).map Prod.fst)
    (kN : HoonMap.get g'.blocks g2.bo = some ⟨[], [Pole.inc g2.re pro], Termin.hop (jmp0 th')⟩)
    {cf : Map (Nat × List Nat)} (hcf : ∀ k, k < g'.re → HoonMap.get cf k = HoonMap.get g'.cond k)
    {c : Straight Map} (hA : ∀ o, g2.bo ≤ o → o < g'.bo → o ∉ (entries laz).map Prod.fst →
      HoonMap.get c.blocks o = (HoonMap.get g'.blocks o).map (unproxyBlob cf))
    {K2 K3 : Nat → Prop} (hK : ∀ z, K2 z → z ≠ pro ∧ K3 z)
    {σ : Type} {Inv : σ → Prop} {ν : σ → Needs} {O : Oracle σ} {gul : Noun} {st : σ} {t tm : Trace}
    {s : Noun} {regs : Map (Option Noun)} (htr : Forall2 (FrameRel lib (ν st)) t tm) {th0 : Jmp} {rb : Tone}
    (G : GoalSemCMD lib O c gul Inv ν K3
        st regs t tm th0 (ofSure (lazyReg g2.re : Sure S)).sure (jmp0 g2.bo) (Q s) rb) :
    GoalSemCMD lib O c gul Inv ν K2
        st regs t tm th0 (ofSure (lazyReg pro : Sure S)).sure (jmp0 th') (atomWit s) (incTone tm rb) := by
  have hb : HoonMap.get c.blocks g2.bo = some ⟨[], [Pole.inc g2.re pro], Termin.hop (jmp0 th')⟩ := by
    have hc : ∀ x, x < g3.re → HoonMap.get cf x = HoonMap.get g2.cond x := fun x hx => by
      rw [hcf x (by omega), cfr.get_lt hx, cn3]
    rw [hA g2.bo (Nat.le_refl _) hbo hn, kN]
    simp only [Option.map_some, unproxyBlob, renBlob, List.map_nil, List.map_cons, renPole, renFin,
      renJmp_nil _ (show (jmp0 th').args = [] from rfl)]
    rw [unproxy_none (by rw [hc _ (by omega)]; exact condBelow_none cb2 (Nat.le_refl _)),
      unproxy_none (by rw [hc _ (by omega)]; exact hpk)]
  cases rb with
  | one q => exact G
  | two t' => exact G
  | zero x =>
    obtain ⟨st1, R1, d, w, hI1, hν1, _, hh1, _, k1, e3⟩ := G.1 (fitsS_lazyReg _ x)
    have hx : SkaModel.read g2.re R1 = some x := hh1
    have hj := goJ_jmp0 (lib := lib) (O := O) (gul := gul) (st := st1) R1 t _ _ hb
    cases x with
    | atom n =>
      rw [show [Pole.inc g2.re pro] = [Pole.inc g2.re pro] ++ [] from rfl, runs_inc hx, execBlob_hop] at hj
      simp only [incTone]
      refine ⟨fun _ => ⟨st1, store pro (A (n + 1)) R1, Need.none, A 0, hI1, hν1, ⟨⟨n + 1, rfl⟩, rfl⟩,
        read_store_eq _ _ _, trivial, fun z hz => ?_, e3.trans hj⟩, fun nf => absurd (fitsS_lazyReg _ _) nf⟩
      rw [read_store_ne (hK z hz).1]
      exact k1 z (hK z hz).2
    | cell u v =>
      rw [show [Pole.inc g2.re pro] = [Pole.inc g2.re pro] ++ [] from rfl, crashes_inc hx] at hj
      exact ⟨Tone.two t, st1, hI1, hν1, e3.trans hj, ToneRel.two (frames_mono hν1 htr)⟩

/-- **A failure of the operand under a goal `K` is a crash at any goal of a
formula whose `+mink` maps the operand's tone by `T`, a map that keeps
crashes and sends a product that does not fit `K` to a crash** (`hK`; the
`nec` part of `incLB`, `incG` with `T = incTone`, of `clqLB`, `clqG`,
`RunOKLS.wutNone`, `RunOKGen.wutNone` with `wutTone`, and of
`NecC.anyGoal` with the identity, at goals that every noun fits; of
`fiveNec` with `eqqTone` at `[this a this a+1]`): the fields of `MinkC4`,
`MinkC3` at `T`. -/
theorem toneNec {lib : Lib} {P : Noun → Prop} {f fb : Noun} {T : Trace → Tone → Tone}
    (hT : ∀ tm, T tm (Tone.two tm) = Tone.two tm)
    (fwd : ∀ {s gul : Noun} {n : Nat} {tm : Trace} {r : Tone}, P s → minkF lib gul n tm s f = some r →
      ∃ n', n' ≤ n ∧ ∃ rb, minkF lib gul n' tm s fb = some rb ∧ r = T tm rb)
    (bwd : ∀ {s gul : Noun} {tm : Trace} {rb : Tone}, P s → Mink lib gul tm s fb rb → Mink lib gul tm s f (T tm rb))
    {s : Noun} (hs : P s) {K : Sure S} (hK : ∀ tm q, ¬ FitsS K q → T tm (Tone.zero q) = Tone.two tm) {o : Jmp}
    {goal : CGoal S} (N : NecC lib fb (CGoal.next K o) s) : NecC lib f goal s := by
  have bad : ∀ {tm : Trace} {r : Tone}, BadC (CGoal.next K o) tm r → T tm r = Tone.two tm :=
    fun hb => by
      rcases hb with rfl | ⟨q, rfl, hq⟩
      · exact hT _
      · exact hK _ q hq
  refine ⟨fun gul n tm r hm => ?_, fun gul tm => ?_⟩
  · obtain ⟨n', hn', rb, hb, rfl⟩ := fwd hs hm
    rw [bad (N.1 gul n' tm rb hb)]
    exact Or.inl rfl
  · obtain ⟨rb, hmb, hbad⟩ := N.2 gul tm
    refine ⟨_, bwd hs hmb, ?_⟩
    rw [bad hbad]
    exact Or.inl rfl

/-- **The block of the increment behind the operand's run** (`nokLB` for
`%4`): `RunOKLB` of the operand for `fb` under `%next (lazy-from-reg arg)
(jmp0 o)`, from the state with the block `[inc arg pro] hop there` made at
`o`, is `RunOKLB` of `[4 fb]` under `%next (lazy-from-reg pro) (jmp0
there)` from the state before, with products atoms (`atomWit`); its `sem`
is `incConv`. -/
theorem incLB {lib : Lib} {N : Needs} {P : Noun → Prop} {f fb : Noun} (M : MinkC4 lib P f fb)
    {g2 g3 g' : Gen Map} {nex : NextL S} {th' pro : Nat} {Q : Wit} {x : Bool}
    (hpro : pro < g2.re) (hpk : HoonMap.get g2.cond pro = Option.none) (cb2 : CondBelow g2)
    (r3 : g3.re = g2.re + 1) (b3 : g3.bo = g2.bo + 1) (cn3 : g3.cond = g2.cond) (E3 : Ext g2 g3)
    (G3 : GrowU g2 g3)
    (k3o : HoonMap.get g3.blocks g2.bo = some ⟨[], [Pole.inc g2.re pro], Termin.hop (jmp0 th')⟩)
    (R : RunOKLB (Map := Map) lib N P fb (ofSure (lazyReg g2.re)) (jmp0 g2.bo) Q x g3 g' nex) :
    RunOKLB (Map := Map) lib N P f (ofSure (lazyReg pro)) (jmp0 th') atomWit false g2 g' nex := by
  have e0 : entries (ofSure (lazyReg g2.re : Sure S)) = [] := entries_ofSure _
  have e1 : entries (ofSure (lazyReg pro : Sure S)) = [] := entries_ofSure _
  have rl := R.re
  have bl := R.bo
  have kN : HoonMap.get g'.blocks g2.bo = some ⟨[], [Pole.inc g2.re pro], Termin.hop (jmp0 th')⟩ := by
    rw [R.keep _ (by omega) (by rw [e0]; simp)]; exact k3o
  have lab' : ∀ e ∈ entries nex.laz, g3.bo ≤ e.1 := fun e he => by
    rcases (R.labs e he).1 with h | h
    · rw [e0] at h; cases h
    · exact h.1
  have hn2 : g2.bo ∉ (entries nex.laz).map Prod.fst := fun hm => by
    obtain ⟨e, he, ee⟩ := List.mem_map.mp hm; have := lab' e he; omega
  refine ⟨by omega, by omega, R.drop.trans E3.2.2.1, fun o ho hn => ?_, G3.trans R.grow,
    (condFresh_of_eq (by omega) cn3).trans R.cfr, R.lo, R.hi, ?_, fun r hr => ?_, R.dist,
    fun e he => ⟨(R.eregs e he).1, fun r hr => ?_⟩,
    fun e he => ⟨Or.inr ⟨(by have := lab' e he; omega), (R.labs e he).1.elim (fun h => (by rw [e0] at h; cases h))
      (fun h => h.2)⟩, (R.labs e he).2⟩, R.nodup,
    fun s v d w r hq hr => (by obtain ⟨_, rfl⟩ := hq; exact hr.elim),
    fun s hs hf => ?_, R.ncond, R.econd, fun e he => (by rw [e1] at he; cases he), ?_, ?_⟩
  · rw [R.keep o (by omega) (by rw [e0]; simp), E3.2.2.2 o ho]
  · rcases R.ent with fr | e
    · exact Or.inl fr
    · simp only [GoalJ] at e
      rw [e]
      exact Or.inl ⟨_, kN, rfl, rfl⟩
  · rcases R.regs r hr with h | h
    · simp only [ofSure, sure_mk, lazyReg, NMem] at h
      exact Or.inr ⟨by omega, by omega⟩
    · exact Or.inr ⟨by omega, h.2⟩
  · rcases (R.eregs e he).2 r hr with ⟨e0', h0, _⟩ | h | h
    · rw [e0] at h0; cases h0
    · simp only [ofSure, sure_mk, lazyReg, NMem] at h
      exact Or.inr (Or.inr ⟨by omega, by omega⟩)
    · exact Or.inr (Or.inr ⟨by omega, h.2⟩)
  · exact toneNec (T := incTone) (fun _ => rfl) M.fwd M.bwd hs
      (fun _ q h => absurd (fitsS_lazyReg _ q) h) (R.nec s hs hf)
  · intro cf hcf c ned σ Inv ν O n gul hN hS hF st t tm s0 s r hI htr hs hm ag hned regs hh hn
    have ag3 : ∀ st' : σ, AgreeLB lib O c gul st' t cf ned g3 g' nex.laz s0 s :=
      fun st' => agreeLB_mono (ag st') (by omega)
    obtain ⟨n', hn', rb, hb, rfl⟩ := M.fwd hs hm
    exact incConv hpro hpk cb2 r3 cn3 rl R.cfr (by omega) hn2 kN hcf (ag st).1 (incKeep r3 rl hned) htr
      (R.sem cf hcf c ned σ Inv ν O n' gul hN hS (oracleFwd_le hF hn') st t tm s0 s rb hI htr hs hb ag3 hned
        regs hh hn)
  · intro cf hcf c ned σ Inv ν O gul hN hS hB st t tm s0 s hI htr hs ag hned regs hh hn res hres
    have ag3 : ∀ st' : σ, AgreeLB lib O c gul st' t cf ned g3 g' nex.laz s0 s :=
      fun st' => agreeLB_mono (ag st') (by omega)
    obtain ⟨rb, hmb, G⟩ := R.semB cf hcf c ned σ Inv ν O gul hN hS hB st t tm s0 s hI htr hs ag3 hned regs hh hn
      res hres
    exact ⟨_, M.bwd hs hmb, incConv hpro hpk cb2 r3 cn3 rl R.cfr (by omega) hn2 kN hcf (ag st).1 (incKeep r3 rl hned) htr G⟩

/-! ## `+collapse-lazy-atom` in front -/

/-- **The witness relation of `[4 p]` under a lazy goal**: the product is
an atom; the register `d` the increment writes is the goal's (the witness
asks nothing, the fronts read `d` as a goal register) or a fresh one that
holds the product. -/
def fourWit (L : Lazy S) (d : Nat) : Wit := fun _ v dd w => (∃ m, v = A m) ∧
  ((NMem L.sure.ned d ∧ dd = Need.none) ∨ (¬ NMem L.sure.ned d ∧ dd = Need.this d ∧ w = v))

/-- **A failure under a lazy register goal is a failure at any goal**: every
atom fits the register, so the failure is a crash (the `nec` part of `collLS`
and `collG`). -/
theorem NecC.anyGoal {lib : Lib} {f : Noun} {a : Nat} {o : Jmp} {goal : CGoal S} {s : Noun}
    (N : NecC lib f (CGoal.next (lazyReg a : Sure S) o) s) : NecC lib f goal s :=
  toneNec (P := fun _ => True) (T := fun _ r => r) (fun _ => rfl) (fun _ h => ⟨_, Nat.le_refl _, _, h, rfl⟩)
    (fun _ h => h) trivial
    (fun _ q h => absurd (fitsS_lazyReg _ q) h) N

/-- **What `collConv` asks of the keep sets, at the old tower's ones**
(every register of `ned` made after the run, the rest's registers from `kr`
on): the rest keeps what the whole keeps, since `r` is a register of the
goal or one the collapse made. -/
theorem collKeep {L : Lazy S} {th : Jmp} {g0 g2 : Gen Map} {r there kr lim : Nat} {ned : Need}
    (CP : CollPre L th g0 g2 r there) (hkr : g0.re ≤ kr) (rl : g2.re ≤ lim)
    (hned : ∀ x, NMem ned x → lim ≤ x) (x : Nat) (hx : (x < g0.re ∨ NMem ned x) ∧ ¬ NMem L.sure.ned x) :
    (x < kr ∨ NMem ned x) ∧ ¬ NMem (ofSure (lazyReg r : Sure S)).sure.ned x :=
  ⟨hx.1.elim (fun h => Or.inl (by omega)) Or.inr, fun e => by
    have e' : x = r := e
    subst e'
    have := CP.rlt
    rcases CP.rreg with h | h
    · exact hx.2 h
    · rcases hx.1 with h' | h'
      · omega
      · have := hned x h'; omega⟩

/-- **`+collapse-lazy-atom` in front, semantically** (the `sem` part of
`collLS` and of its `RunOKGen` form `collG`): in a program whose blocks from
`g0.bo` agree with the final state `g1` (the first conjunct of `AgreeLB` and
of `AgreeG`), a result of the rest under `%next (lazy-from-reg r) (jmp0
there)` with an atom product is a result under `%next L th` with the witness
`fourWit L r`.  The collapse writes no register on this path, so the kept
registers are any sets with `hK` (`collKeep` for the old tower's). -/
theorem collConv {lib : Lib} {L : Lazy S} {th : Jmp} {g0 g2 g1 : Gen Map} {r there : Nat} {laz : Lazy S}
    (CP : CollPre L th g0 g2 r there) (Re : Ext g2 g1) (cfr : CondFresh g2 g1)
    (lab' : ∀ e ∈ entries laz, g2.bo ≤ e.1)
    {cf : Map (Nat × List Nat)} (hcf : ∀ k, k < g1.re → HoonMap.get cf k = HoonMap.get g1.cond k)
    {c : Straight Map} (hA : ∀ o, g0.bo ≤ o → o < g1.bo → o ∉ (entries laz).map Prod.fst →
      HoonMap.get c.blocks o = (HoonMap.get g1.blocks o).map (unproxyBlob cf))
    {K0 Kr : Nat → Prop} (hK : ∀ x, K0 x → Kr x)
    {σ : Type} {Inv : σ → Prop} {ν : σ → Needs} {O : Oracle σ} {gul : Noun} {st : σ} {t tm : Trace}
    {s : Noun} {regs : Map (Option Noun)} (htr : Forall2 (FrameRel lib (ν st)) t tm) {th0 : Jmp} {rt : Tone}
    (G : GoalSemCMD lib O c gul Inv ν Kr
        st regs t tm th0 (ofSure (lazyReg r : Sure S)).sure (jmp0 there) (atomWit s) rt) :
    GoalSemCMD lib O c gul Inv ν K0 st regs t tm th0
      L.sure th (fourWit L r s) rt := by
  have c1 := CP.le
  have c2 := CP.bo1
  have rlt := CP.rlt
  have rl := Re.1
  have bl := Re.2.1
  have hth : th.args = [] := CP.args
  have hcf2 : ∀ x, x < g2.re → HoonMap.get cf x = HoonMap.get g2.cond x := fun x hx =>
    (hcf x (by omega)).trans (cfr.get_lt hx)
  have ur : unproxy cf r = r := unproxy_none (by rw [hcf2 r rlt]; exact CP.rkey)
  cases rt with
  | one q => exact G
  | two t' => exact G
  | zero p =>
    obtain ⟨st1, R1, dd, w, hI1, hν1, ⟨⟨m, rfl⟩, _⟩, hp1, _, k1, e1⟩ := G.1 (fitsS_lazyReg _ _)
    have hr1 : SkaModel.read r R1 = some (A m) := hp1
    have kk : ∀ x, K0 x → SkaModel.read x R1 = SkaModel.read x regs := fun x hx => k1 x (hK x hx)
    rcases CP.shape with ⟨eth, -, hfa, hfit⟩ | ⟨eth, ebo, hnf, F, hF, hPF⟩
    · -- every atom fits: the collapse hops to `th`
      subst eth
      refine ⟨fun _ => ?_, fun nf => absurd (hfa m) nf⟩
      by_cases hin : NMem L.sure.ned r
      · exact ⟨st1, R1, Need.none, A 0, hI1, hν1, ⟨⟨m, rfl⟩, Or.inl ⟨hin, rfl⟩⟩, (hfit R1 m hr1).1, trivial, kk,
          by rw [e1, jmp0_of_args hth]⟩
      · exact ⟨st1, R1, Need.this r, A m, hI1, hν1, ⟨⟨m, rfl⟩, Or.inr ⟨hin, rfl, rfl⟩⟩, (hfit R1 m hr1).1, hr1,
          kk, by rw [e1, jmp0_of_args hth]⟩
    · -- no atom fits: the collapse hops to its block `[%bom ~]`
      refine ⟨fun hf => absurd hf (hnf m), fun _ => ?_⟩
      subst eth
      have hcb0 : HoonMap.get c.blocks g0.bo =
          some ⟨[], F.map (renPole (unproxy cf)), Termin.bom Option.none⟩ := by
        rw [hA g0.bo (Nat.le_refl _) (by omega) (fun hm => by
          obtain ⟨e, he', e1⟩ := List.mem_map.mp hm; have := lab' e he'; omega), Re.2.2.2 _ (by omega), hF]
        simp [unproxyBlob, renBlob, renFin]
      have hj := goJ_jmp0 (lib := lib) (O := O) (gul := gul) (st := st1) R1 t _ _ hcb0
      obtain ⟨S1, S2⟩ := hPF (unproxy cf) (ur)
        (fun x hx => by simp only [NMem] at hx; rw [hx]; exact ur)
        (fun x hx => by simp only [unproxy, hcf2 x hx]) lib σ O c gul st1 t R1 m hr1
      refine ⟨Tone.two t, st1, hI1, hν1, ?_, ToneRel.two (frames_mono hν1 htr)⟩
      rw [e1, hj, ← List.append_nil (F.map (renPole (unproxy cf)))]
      by_cases fT : FitsS (⟨Need.this r, L.sure.lok⟩ : Sure S) (A m)
      · obtain ⟨R', hr', -, -⟩ := S1 fT
        rw [hr', execBlob_bom']
      · exact S2 fT [] _

/-- **`+collapse-lazy-atom` in front of the rest of `[4 p]`, under a lazy
goal** (`collLC` for `RunOKLB`, every shape of the sure need): `CollPre`
from `g0` to `g2` with the register `r` and the label `there`, and
`RunOKLB` of the rest under `%next (lazy-from-reg r) (jmp0 there)` whose
result entries are fresh, give `RunOKLS` under `%next L th` with `x = true`
and the witness `fourWit L r`; no result entry is at a goal label. -/
theorem collLS {lib : Lib} {N : Needs} {P : Noun → Prop} {f : Noun} {L : Lazy S} {th : Jmp} {g0 g2 g1 : Gen Map}
    {r there : Nat} {nex : NextL S} (CP : CollPre L th g0 g2 r there)
    (hu : UpBelow g0) (hlab : ∀ e ∈ entries L, e.1 < g0.bo)
    (hsl : ∀ x, NMem L.sure.ned x → x < g0.re)
    (hec : ∀ e ∈ entries L, ∀ x, NMem e.2.sure.ned x → x < g0.re ∧ HoonMap.get g0.cond x = Option.none)
    (hfr : ∀ e ∈ entries nex.laz, ∀ x, NMem e.2.sure.ned x → g2.re ≤ x)
    (R : RunOKLB (Map := Map) lib N P f (ofSure (lazyReg r)) (jmp0 there) atomWit false g2 g1 nex) :
    RunOKLS (Map := Map) lib N P f L th (fourWit L r) true g0 g1 nex := by
  have e2 : entries (ofSure (lazyReg r : Sure S)) = [] := entries_ofSure _
  have Re : Ext g2 g1 := ⟨R.re, R.bo, R.drop, fun o ho => R.keep o ho (by rw [e2]; simp)⟩
  have rl := R.re
  have bl := R.bo
  have c1 := CP.le
  have c2 := CP.bo1
  have rlt := CP.rlt
  have hth : th.args = [] := CP.args
  have lab' : ∀ e ∈ entries nex.laz, g2.bo ≤ e.1 := fun e he =>
    (R.labs e he).1.elim (fun h => by rw [e2] at h; cases h) (fun h => h.1)
  have hcf2 : ∀ (cf : Map (Nat × List Nat)), (∀ k, k < g1.re → HoonMap.get cf k = HoonMap.get g1.cond k) →
      ∀ x, x < g2.re → HoonMap.get cf x = HoonMap.get g2.cond x := fun cf hcf x hx =>
    (hcf x (by omega)).trans (R.cfr.get_lt hx)
  have ur : ∀ (cf : Map (Nat × List Nat)), (∀ k, k < g1.re → HoonMap.get cf k = HoonMap.get g1.cond k) →
      unproxy cf r = r := fun cf hcf => unproxy_none (by rw [hcf2 cf hcf r rlt]; exact CP.rkey)
  have agR : ∀ (cf : Map (Nat × List Nat)) (c : Straight Map) (ned : Need) (σ : Type) (O : Oracle σ) (gul : Noun)
      (t : Trace) (s0 s : Noun), (∀ st' : σ, AgreeLB lib O c gul st' t cf ned g0 g1 nex.laz s0 s) →
      ∀ st' : σ, AgreeLB lib O c gul st' t cf ned g2 g1 nex.laz s0 s :=
    fun cf c ned σ O gul t s0 s ag st' => agreeLB_mono (ag st') (by omega)
  -- the fronts at the state level: the collapse's ops read `r`
  have FS : FrontsS (Map := Map) (fourWit L r) true g0 g1 L nex := by
    intro e he
    obtain ⟨A0, hA, hP⟩ := CP.at_ e he
    have hlt := hlab e he
    refine ⟨A0, fun B fin hb => by rw [Re.2.2.2 _ (by omega)]; exact hA B fin hb,
      fun cf hcf => Or.inr ⟨fun hm => by
        obtain ⟨e', he', e1⟩ := List.mem_map.mp hm; have := lab' e' he'; omega, ?_⟩⟩
    refine ⟨fun x hx => by simp [Sure.bunt, NMem] at hx, fun s v d w _ x _ hx => by simp [Sure.bunt, NMem] at hx,
      fun s v d w _ _ => fitsS_bunt s, fun lib σ O c gul st t R0 s v d w hq _ hd hE => ?_⟩
    rw [gsE_true] at hE
    obtain ⟨⟨m, rfl⟩, hw⟩ := hq
    have hr0 : SkaModel.read r R0 = some (A m) := by
      rcases hw with ⟨hin, rfl⟩ | ⟨_, rfl, rfl⟩
      · exact holdsN_atom_mem hE hin
      · exact hd
    obtain ⟨S1, S2⟩ := hP (unproxy cf) (ur cf hcf) (fun x hx => unproxy_none (by
        have hx1 := hec e he x hx
        rw [hcf2 cf hcf x (by omega), CP.pfor.1.get_lt hx1.1]; exact hx1.2))
      (fun x hx => by simp only [unproxy, hcf2 cf hcf x hx]) lib σ O c gul st t R0 m hr0
    refine ⟨fun fv => ?_, S2⟩
    obtain ⟨R2, r2, hh2, k2⟩ := S1 fv
    exact ⟨R2, r2, hh2, fun x _ hn' => k2 x hn'⟩
  have dreg : ∀ s v d w x, fourWit L r s v d w → NMem d x → g0.re ≤ x ∧ x < g1.re := fun s v d w x hq hx => by
    obtain ⟨_, ⟨_, rfl⟩ | ⟨hin, rfl, _⟩⟩ := hq
    · exact hx.elim
    · simp only [NMem] at hx; subst hx; exact ⟨CP.rreg.resolve_left hin, by omega⟩
  have eup : ∀ e ∈ entries nex.laz, ∀ x, NMem e.2.sure.ned x → x < g1.re := fun e he x hx => by
    rcases (R.eregs e he).2 x hx with ⟨e0, h0, _⟩ | h | h
    · rw [e2] at h0; cases h0
    · simp only [ofSure, sure_mk, lazyReg, NMem] at h; omega
    · exact h.2
  refine ⟨⟨by omega, by omega, Re.2.2.1.trans CP.drop, fun o ho hn' => by rw [Re.2.2.2 o (by omega), CP.other o ho hn'],
    (CP.grow.toU hu).trans R.grow, CP.pfor.1.trans R.cfr, R.lo, R.hi, ?_, fun x hx => ?_, R.dist,
    fun e he => ⟨(R.eregs e he).1, fun x hx => Or.inr (Or.inr ⟨by have := hfr e he x hx; omega, eup e he x hx⟩)⟩,
    fun e he => ⟨Or.inr ⟨by have := lab' e he; omega, (R.labs e he).1.elim (fun h => by rw [e2] at h; cases h)
      (fun h => h.2)⟩, (R.labs e he).2⟩, R.nodup,
    dreg, fun s hs hf => ?_, R.ncond, R.econd,
    FS.toFront (by omega) hsl (fun e he y hy hm => by
      rw [gsE_true] at hy; have := hfr e he y hm; have := hsl y hy; omega) dreg, ?_, ?_⟩, FS⟩
  · rcases R.ent with fr | e
    · exact Or.inl fr
    · simp only [GoalJ] at e
      rcases CP.shape with ⟨eth, -⟩ | ⟨eth, ebo, -, F, hF, -⟩
      · exact Or.inr (by rw [e, eth]; exact jmp0_of_args hth)
      · rw [e, eth]; exact Or.inl ⟨_, (Re.2.2.2 g0.bo (by omega)).trans hF, rfl, rfl⟩
  · rcases R.regs x hx with h | h
    · simp only [ofSure, sure_mk, lazyReg, NMem] at h; subst h
      rcases CP.rreg with h' | h'
      · exact Or.inl h'
      · exact Or.inr ⟨h', by omega⟩
    · exact Or.inr ⟨by omega, h.2⟩
  · exact (R.nec s hs hf).anyGoal
  · intro cf hcf c ned σ Inv ν O n gul hN hS hF st t tm s0 s rt hI htr hs hm ag hned regs hh hn
    exact collConv CP Re R.cfr lab' hcf (ag st).1 (collKeep CP CP.le Re.1 hned) htr
      (R.sem cf hcf c ned σ Inv ν O n gul hN hS hF st t tm s0 s rt hI htr hs hm (agR cf c ned σ O gul t s0 s ag) hned
        regs hh hn)
  · intro cf hcf c ned σ Inv ν O gul hN hS hB st t tm s0 s hI htr hs ag hned regs hh hn res hres
    obtain ⟨rt, hm, G⟩ := R.semB cf hcf c ned σ Inv ν O gul hN hS hB st t tm s0 s hI htr hs (agR cf c ned σ O gul t s0 s ag)
      hned regs hh hn res hres
    exact ⟨rt, hm, collConv CP Re R.cfr lab' hcf (ag st).1 (collKeep CP CP.le Re.1 hned) htr G⟩

/-! ## Goals where the flag does not matter -/

/-- **A goal at which the flag `x` of `RunOKLS` does not matter**: its sure
part asks nothing (the fronts read no goal register either way) or it has no
entry (there is no front). -/
def FlagFree (L : Lazy S) : Prop := L.sure.ned = Need.none ∨ entries L = []

/-- **At a flag-free goal `RunOKLS` holds with `x = false`.** -/
theorem RunOKLS.unflag {lib : Lib} {N : Needs} {P : Noun → Prop} {f : Noun} {L : Lazy S} {th : Jmp} {Q : Wit} {x : Bool}
    {g0 g1 : Gen Map} {nex : NextL S} (hF : FlagFree L) (R : RunOKLS (Map := Map) lib N P f L th Q x g0 g1 nex) :
    RunOKLS (Map := Map) lib N P f L th Q false g0 g1 nex := by
  rcases hF with h | h
  · have e : gsE x L = gsE false L := by cases x <;> simp [gsE, h]
    have F1 := R.front
    have F2 := R.fs
    unfold FrontsS at F2
    rw [e] at F1 F2
    exact { toRunOKLB := { R.toRunOKLB with front := F1 }, fs := F2 }
  · refine { toRunOKLB := { R.toRunOKLB with front := ?_ }, fs := ?_ }
    all_goals (intro e he; rw [h] at he; cases he)

/-- **`LOKS false` at flag-free goals only**: the hypothesis of a part that
is run only at such goals (the operand of `[4 p]`, the parts of an indirect
call, and the parts of a cons at a flag-free goal). -/
structure LOKSFR (lib : Lib) (N : Needs) (R : Option Nomm → Nomm → CGoalL S → List Nat → CM Map (NextL S)) (P : Noun → Prop) (f : Noun) (nm : Nomm) : Prop where
  clean : ∀ {sup : Option Nomm} {L : Lazy S} {th : Jmp} {region : List Nat} {g0 g1 : Gen Map} {nex : NextL S},
    Clean L.sure.ned → R sup nm (CGoalL.next L th) region g0 = some (nex, g1) → Clean nex.laz.sure.ned
  run : ∀ {sup : Option Nomm} {L : Lazy S} {th : Jmp} {region : List Nat} {g0 g1 : Gen Map} {nex : NextL S},
    FlagFree L → sixCount nm ≤ 255 → 1 ≤ g0.bo → g0.drop = false → UpBelow g0 → Clear g0 → CondBelow g0 →
    1 ≤ th.there → th.there < g0.bo → th.args = [] → th.there ∉ (entries L).map Prod.fst → Distinct L.sure.ned →
    (∀ x, NMem L.sure.ned x → x < g0.re ∧ HoonMap.get g0.cond x = Option.none) →
    (∀ e ∈ entries L, e.1 < g0.bo ∧ ∃ B th', HoonMap.get g0.blocks e.1 = some ⟨[], B, Termin.hop th'⟩) →
    ((entries L).map Prod.fst).Nodup →
    (∀ e ∈ entries L, Distinct e.2.sure.ned ∧
      ∀ x, NMem e.2.sure.ned x → x < g0.re ∧ HoonMap.get g0.cond x = Option.none) →
    Flat L → Clean L.sure.ned → (∀ e ∈ entries L, Clean e.2.sure.ned) →
    R sup nm (CGoalL.next L th) region g0 = some (nex, g1) →
    (∃ Q, RunOKLS (Map := Map) lib N P f L th Q false g0 g1 nex) ∧ nex.th.there ∉ (entries nex.laz).map Prod.fst ∧
      (nex.th = th ∨ g0.bo ≤ nex.th.there) ∧ Flat nex.laz ∧ (∀ e ∈ entries nex.laz, Clean e.2.sure.ned)

/-- `LOKSFR` at `runLC env`. -/
abbrev LOKSF (lib : Lib) (N : Needs) (env : CallEnv) (P : Noun → Prop) (f : Noun) (nm : Nomm) : Prop :=
  LOKSFR (S := S) (Map := Map) lib N (runLC env) P f nm

/-- **`LOKS` (any flag) gives `LOKSF`** (`RunOKLS.unflag`). -/
theorem LOKSR.toF {x : Bool} {lib : Lib} {N : Needs} {Md : LCMod S Map} {P : Noun → Prop} {f : Noun} {nm : Nomm}
    (H : LOKSR (S := S) (Map := Map) x lib N Md.run P f nm) : LOKSFR (S := S) (Map := Map) lib N Md.run P f nm :=
  ⟨H.clean, fun hF hc b0 d0 hu hcl hcb h1 h2 hta ht hsd hsl hlab hnd hed hfl hcs hce hr =>
    (fun ⟨⟨Q, R⟩, a, b, c, d⟩ => ⟨⟨Q, R.unflag hF⟩, a, b, c, d⟩)
      (H.run hc b0 d0 hu hcl hcb h1 h2 hta ht hsd hsl hlab hnd hed hfl hcs hce hr)⟩

/-- `LOKSR.toF` at `runLC env`. -/
theorem LOKS.toF {x : Bool} {lib : Lib} {N : Needs} {env : CallEnv} {P : Noun → Prop} {f : Noun} {nm : Nomm}
    (H : LOKS (S := S) (Map := Map) x lib N env P f nm) : LOKSF (S := S) (Map := Map) lib N env P f nm :=
  LOKSR.toF (Md := lcModC env) H

/-- **`JNewLS` at flag-free goals only.** -/
def JNewLSFR (R : Option Nomm → Nomm → CGoalL S → List Nat → CM Map (NextL S)) (nm : Nomm) : Prop :=
  ∀ {sup : Option Nomm} {L : Lazy S} {th : Jmp} {region : List Nat} {g0 g1 : Gen Map} {nex : NextL S},
    FlagFree L → sixCount nm ≤ 255 → 1 ≤ g0.bo → g0.drop = false → UpBelow g0 → Clear g0 → CondBelow g0 →
    1 ≤ th.there → th.there < g0.bo → th.args = [] → th.there ∉ (entries L).map Prod.fst → Distinct L.sure.ned →
    (∀ x, NMem L.sure.ned x → x < g0.re ∧ HoonMap.get g0.cond x = Option.none) →
    (∀ e ∈ entries L, e.1 < g0.bo ∧ ∃ B th', HoonMap.get g0.blocks e.1 = some ⟨[], B, Termin.hop th'⟩) →
    ((entries L).map Prod.fst).Nodup →
    (∀ e ∈ entries L, Distinct e.2.sure.ned ∧
      ∀ x, NMem e.2.sure.ned x → x < g0.re ∧ HoonMap.get g0.cond x = Option.none) →
    Flat L → Clean L.sure.ned → (∀ e ∈ entries L, Clean e.2.sure.ned) →
    R sup nm (CGoalL.next L th) region g0 = some (nex, g1) → g0.bo ≤ nex.th.there

/-- `JNewLSFR` at `runLC env`. -/
def JNewLSF (env : CallEnv) (nm : Nomm) : Prop :=
  JNewLSFR (S := S) (Map := Map) (runLC env) nm

theorem JNewLSR.toF {Md : LCMod S Map} {nm : Nomm} (h : JNewLSR (S := S) (Map := Map) Md.run nm) :
    JNewLSFR (S := S) (Map := Map) Md.run nm :=
  fun _ hc b0 d0 hu hcl hcb h1 h2 hta ht hsd hsl hlab hnd hed hfl hcs hce hr =>
    h hc b0 d0 hu hcl hcb h1 h2 hta ht hsd hsl hlab hnd hed hfl hcs hce hr

/-- `JNewLSR.toF` at `runLC env`. -/
theorem JNewLS.toF {env : CallEnv} {nm : Nomm} (h : JNewLS (S := S) (Map := Map) env nm) :
    JNewLSF (S := S) (Map := Map) env nm :=
  JNewLSR.toF (Md := lcModC env) h

/-! ## `[4 p]` under a flat lazy goal -/

/-- **The `%4` case of `run` under `%next L th`**, with `collPick`. -/
theorem runMd_n4_next (Md : LCMod S Map) (sup : Option Nomm) (p : Nomm) (L : Lazy S) (th : Jmp)
    (region : List Nat) :
    (Md.run sup (Nomm.n4 p) (CGoalL.next L th) region : CM Map (NextL S)) = (do
      let a ← collapseLazyAtomL ⟨L, th⟩
      let (pro, th') ← collPick th a
      let arg ← re
      let o ← emit ⟨[], [Pole.inc arg pro], Termin.hop (jmp0 th')⟩
      Md.run sup p (CGoalL.next (ofSure (lazyReg arg)) (jmp0 o)) region) := by
  exact (Md.n4 _ _ _ _).trans rfl

/-- `runMd_n4_next` at `runLC env`. -/
theorem runLC_n4_next (env : CallEnv) (sup : Option Nomm) (p : Nomm) (L : Lazy S) (th : Jmp)
    (region : List Nat) :
    (runLC env sup (Nomm.n4 p) (CGoalL.next L th) region : CM Map (NextL S)) = (do
      let a ← collapseLazyAtomL ⟨L, th⟩
      let (pro, th') ← collPick th a
      let arg ← re
      let o ← emit ⟨[], [Pole.inc arg pro], Termin.hop (jmp0 th')⟩
      runLC env sup p (CGoalL.next (ofSure (lazyReg arg)) (jmp0 o)) region) :=
  runMd_n4_next (lcModC env) sup p L th region

/-- **The steps of `[4 p]` under `%next L th` before the operand's run**
(`collapsePre_spec`, the registers and the block of the increment; shared
by `lokS_four_run` and `closed0_n4`): the collapse `CollPre` from `g0` to
`g2` with the register `d` and the label `th'`, then the state `gE` with the
block `[inc g2.re d] hop th'` at `g2.bo`, from which the operand runs under
`%next (lazy-from-reg g2.re) (jmp0 g2.bo)`. -/
theorem four_preMd {Md : LCMod S Map} {sup : Option Nomm} {p : Nomm} {L : Lazy S} {th : Jmp} {region : List Nat}
    {g0 g1 : Gen Map} {nex : NextL S} (d0 : g0.drop = false) (hcb : CondBelow g0)
    (hnr : ∀ x, NMem L.sure.ned x → x < g0.re) (hnc : ∀ x, NMem L.sure.ned x → HoonMap.get g0.cond x = Option.none)
    (hn : ((entries L).map Prod.fst).Nodup)
    (hlab : ∀ e ∈ entries L, e.1 < g0.bo ∧ ∃ B fin, HoonMap.get g0.blocks e.1 = some ⟨[], B, fin⟩)
    (hen : ∀ e ∈ entries L, NB g0.re e.2.sure.ned) (b0 : 1 ≤ g0.bo) (h1 : 1 ≤ th.there) (h2 : th.there < g0.bo)
    (hr : Md.run sup (Nomm.n4 p) (CGoalL.next L th) region g0 = some (nex, g1)) :
    ∃ (a : Option (Nat × Nat)) (gA : Gen Map) (d th' : Nat) (g2 gE : Gen Map),
      collapseLazyAtomL ⟨L, th⟩ g0 = some (a, gA) ∧ collPick th a gA = some ((d, th'), g2) ∧
      gE = ({ g2 with re := g2.re + 1 } : Gen Map).emitted ⟨[], [Pole.inc g2.re d], Termin.hop (jmp0 th')⟩ ∧
      CollPre L th g0 g2 d th' ∧ 1 ≤ th' ∧ th' < g2.bo ∧
      gE.re = g2.re + 1 ∧ gE.bo = g2.bo + 1 ∧ gE.cond = g2.cond ∧ gE.drop = false ∧ Ext g2 gE ∧ Grow g2 gE ∧
      HoonMap.get gE.blocks g2.bo = some ⟨[], [Pole.inc g2.re d], Termin.hop (jmp0 th')⟩ ∧
      Md.run sup p (CGoalL.next (ofSure (lazyReg g2.re)) (jmp0 g2.bo)) region gE = some (nex, g1) := by
  rw [runMd_n4_next] at hr
  obtain ⟨a, gA, hc2, h⟩ := bind_some hr
  obtain ⟨⟨d, th'⟩, g2, hm, h⟩ := bind_some h
  have CP := collapsePre_spec hc2 hm d0 hcb hnr hnc hn hlab hen
  simp only [bind_apply, pure_apply, Option.bind_some, re_apply, emit_apply] at h
  obtain ⟨g3, hg3⟩ : ∃ g3 : Gen Map, g3 = { g2 with re := g2.re + 1 } := ⟨_, rfl⟩
  obtain ⟨blk, hblk⟩ : ∃ blk : Blob, blk = ⟨[], [Pole.inc g2.re d], Termin.hop (jmp0 th')⟩ := ⟨_, rfl⟩
  obtain ⟨gE, hgE⟩ : ∃ gE : Gen Map, gE = g3.emitted blk := ⟨_, rfl⟩
  have hbo3 : g3.bo = g2.bo := by rw [hg3]
  have hre3 : g3.re = g2.re + 1 := by rw [hg3]
  have hcn3 : g3.cond = g2.cond := by rw [hg3]
  have hdr3 : g3.drop = false := by rw [hg3]; exact CP.drop.trans d0
  rw [← hg3, ← hblk, ← hgE] at h
  have c1 := CP.le
  have c2 := CP.bo1
  have hth' : 1 ≤ th' ∧ th' < g2.bo := by
    rcases CP.shape with ⟨e, eb, -⟩ | ⟨e, eb, -⟩ <;> (rw [e]; omega)
  have G2E : Grow g2 gE := by
    have g23 : Grow g2 g3 := by rw [hg3]; exact grow_re g2
    have g3E : Grow g3 gE := by
      rw [hgE]; refine grow_emit ?_
      rw [hblk]; exact jumpsBelow_hop (j := jmp0 th') hth'.1 (by simp only [jmp0]; omega)
    exact g23.trans g3E
  refine ⟨a, gA, d, th', g2, gE, hc2, hm, by rw [hgE, hg3, hblk], CP, hth'.1, hth'.2, by rw [hgE, emitted_re, hre3], by rw [hgE, emitted_bo, hbo3],
    by rw [hgE, ← hcn3]; rfl, by rw [hgE, emitted_drop]; exact hdr3,
    by rw [hgE, hg3]; exact (ext_re _).trans (ext_emit _ _), G2E,
    by rw [hgE, ← hbo3, emitted_get g3 blk hdr3, hblk], h⟩

/-- `four_preMd` at `runLC env`. -/
theorem four_pre {env : CallEnv} {sup : Option Nomm} {p : Nomm} {L : Lazy S} {th : Jmp} {region : List Nat}
    {g0 g1 : Gen Map} {nex : NextL S} (d0 : g0.drop = false) (hcb : CondBelow g0)
    (hnr : ∀ x, NMem L.sure.ned x → x < g0.re) (hnc : ∀ x, NMem L.sure.ned x → HoonMap.get g0.cond x = Option.none)
    (hn : ((entries L).map Prod.fst).Nodup)
    (hlab : ∀ e ∈ entries L, e.1 < g0.bo ∧ ∃ B fin, HoonMap.get g0.blocks e.1 = some ⟨[], B, fin⟩)
    (hen : ∀ e ∈ entries L, NB g0.re e.2.sure.ned) (b0 : 1 ≤ g0.bo) (h1 : 1 ≤ th.there) (h2 : th.there < g0.bo)
    (hr : runLC env sup (Nomm.n4 p) (CGoalL.next L th) region g0 = some (nex, g1)) :
    ∃ (a : Option (Nat × Nat)) (gA : Gen Map) (d th' : Nat) (g2 gE : Gen Map),
      collapseLazyAtomL ⟨L, th⟩ g0 = some (a, gA) ∧ collPick th a gA = some ((d, th'), g2) ∧
      gE = ({ g2 with re := g2.re + 1 } : Gen Map).emitted ⟨[], [Pole.inc g2.re d], Termin.hop (jmp0 th')⟩ ∧
      CollPre L th g0 g2 d th' ∧ 1 ≤ th' ∧ th' < g2.bo ∧
      gE.re = g2.re + 1 ∧ gE.bo = g2.bo + 1 ∧ gE.cond = g2.cond ∧ gE.drop = false ∧ Ext g2 gE ∧ Grow g2 gE ∧
      HoonMap.get gE.blocks g2.bo = some ⟨[], [Pole.inc g2.re d], Termin.hop (jmp0 th')⟩ ∧
      runLC env sup p (CGoalL.next (ofSure (lazyReg g2.re)) (jmp0 g2.bo)) region gE = some (nex, g1) :=
  four_preMd (Md := lcModC env) d0 hcb hnr hnc hn hlab hen b0 h1 h2 hr

/-- **`[4 p]` whose operand meets `LOKSF`, under a flat lazy goal**, from a state as `LOKS.run` asks: `RunOKLS` with `x = true` and the
witness `fourWit L d`, the jump a new block at none of the result's
entries, the result flat with clean entries.  `collapsePre_spec`, the block
of the increment, the operand's `LOKS` under `%next (lazy-from-reg arg)
(jmp0 o)` (a flat goal with no entry), `incLB`, `collLS`. -/
theorem lokS_four_runMd (lib : Lib) {N : Needs} (Md : LCMod S Map) {p : Nomm} {P : Noun → Prop} {f fb : Noun}
    (M : MinkC4 lib P f fb) (Sp : LOKSFR (S := S) (Map := Map) lib N Md.run P fb p)
    {sup : Option Nomm} {L : Lazy S} {th : Jmp} {region : List Nat} {g0 g1 : Gen Map} {nex : NextL S}
    (hcount : sixCount (Nomm.n4 p) ≤ 255) (b0 : 1 ≤ g0.bo) (d0 : g0.drop = false) (hu : UpBelow g0)
    (hcl0 : Clear g0) (hcb : CondBelow g0) (h1 : 1 ≤ th.there) (h2 : th.there < g0.bo) (hta : th.args = [])
    (ht : th.there ∉ (entries L).map Prod.fst) (hsd : Distinct L.sure.ned)
    (hsl : ∀ x, NMem L.sure.ned x → x < g0.re ∧ HoonMap.get g0.cond x = Option.none)
    (hlab : ∀ e ∈ entries L, e.1 < g0.bo ∧ ∃ B th', HoonMap.get g0.blocks e.1 = some ⟨[], B, Termin.hop th'⟩)
    (hnd : ((entries L).map Prod.fst).Nodup)
    (hed : ∀ e ∈ entries L, Distinct e.2.sure.ned ∧
      ∀ x, NMem e.2.sure.ned x → x < g0.re ∧ HoonMap.get g0.cond x = Option.none)
    (hr : Md.run sup (Nomm.n4 p) (CGoalL.next L th) region g0 = some (nex, g1)) :
    (∃ Q, RunOKLS (Map := Map) lib N P f L th Q true g0 g1 nex) ∧
      nex.th.there ∉ (entries nex.laz).map Prod.fst ∧ g0.bo ≤ nex.th.there ∧ Flat nex.laz ∧
      (∀ e ∈ entries nex.laz, Clean e.2.sure.ned) := by
  obtain ⟨-, -, d, th', g2, gE, -, -, -, CP, -, -, hreE, hboE, hcnE, hdE, E2E, G2E, hbE, h⟩ := four_preMd d0 hcb
    (fun x hx => (hsl x hx).1) (fun x hx => (hsl x hx).2) hnd
    (fun e he => ⟨(hlab e he).1, by obtain ⟨B, th'', hb⟩ := (hlab e he).2; exact ⟨B, _, hb⟩⟩)
    (fun e he x hx => ((hed e he).2 x hx).1) b0 h1 h2 hr
  have c1 := CP.le
  have c2 := CP.bo1
  have GU2 : GrowU g0 g2 := CP.grow.toU hu
  have hu2 : UpBelow g2 := GU2.up hu
  have GU : GrowU g2 gE := G2E.toU hu2
  have cb2 : CondBelow g2 := CP.pfor.1.below hcb
  have cbE : CondBelow gE := fun x hx => by rw [hcnE] at hx; have := cb2 x hx; omega
  have eR : entries (ofSure (lazyReg g2.re : Sure S)) = [] := entries_ofSure _
  obtain ⟨⟨Qp, Rp⟩, pne, pj, pfl, pec⟩ := Sp.run (sup := sup) (L := ofSure (lazyReg g2.re)) (th := jmp0 g2.bo)
    (region := region) (Or.inr eR) (by simpa only [sixCount] using hcount) (by omega) hdE (GU.up hu2)
    ((hcl0.growU GU2).growU GU) cbE
    (by simp only [jmp0]; omega) (by simp only [jmp0]; omega) rfl (by rw [eR]; simp) trivial
    (fun x hx => by
      simp only [lazyReg, ofSure, NMem] at hx; subst hx
      exact ⟨by omega, by rw [hcnE]; exact condBelow_none cb2 (Nat.le_refl _)⟩)
    (fun e he => by rw [eR] at he; cases he) (by rw [eR]; simp) (fun e he => by rw [eR] at he; cases he)
    (flat_ofSure _) trivial (fun e he => by rw [eR] at he; cases he) h
  have RA := incLB (Map := Map) M (g2 := g2) (g3 := gE) (pro := d) (th' := th') CP.rlt CP.rkey cb2 hreE hboE hcnE
    E2E GU hbE Rp.toRunOKLB
  have hfr : ∀ e ∈ entries nex.laz, ∀ x, NMem e.2.sure.ned x → g2.re ≤ x := fun e he x hx => by
    rcases (Rp.eregs e he).2 x hx with ⟨e0, h0, _⟩ | h | h
    · rw [eR] at h0; cases h0
    · simp only [ofSure, sure_mk, lazyReg, NMem] at h; omega
    · omega
  have RS := collLS (Map := Map) CP hu (fun e he => (hlab e he).1) (fun x hx => (hsl x hx).1)
    (fun e he x hx => (hed e he).2 x hx) hfr RA
  refine ⟨⟨_, RS⟩, pne, ?_, pfl, pec⟩
  rcases pj with e | e
  · rw [e]; simp only [jmp0]; omega
  · omega

/-- **`[4 p]` meets `LOKS true`** when its operand meets `LOKSF`, for a
formula `f` whose `+mink` is the increment of the operand's. -/
theorem lokS_fourMd (lib : Lib) {N : Needs} (Md : LCMod S Map) {p : Nomm} {P : Noun → Prop} {f fb : Noun}
    (M : MinkC4 lib P f fb) (Sp : LOKSFR (S := S) (Map := Map) lib N Md.run P fb p) :
    LOKSR (S := S) (Map := Map) true lib N Md.run P f (Nomm.n4 p) := by
  refine ⟨fun {sup L th region g0 g1 nex} hc hr => ?_, fun {sup L th region g0 g1 nex} hcount b0 d0 hu hcl hcb
    h1 h2 hta ht hsd hsl hlab hnd hed hfl hcl' hce hr => ?_⟩
  · obtain ⟨arg, o, gX, h⟩ := runMd_n4_last (fun z o h => by cases h) hr
    exact Sp.clean (L := ofSure (lazyReg arg)) trivial h
  · obtain ⟨H, ne, j, fl, ec⟩ := lokS_four_runMd lib Md M Sp hcount b0 d0 hu hcl hcb h1 h2 hta ht hsd hsl hlab hnd
      hed hr
    exact ⟨H, ne, Or.inr j, fl, ec⟩

/-- `lokS_fourMd` at `runLC env`. -/
theorem lokS_four (lib : Lib) {N : Needs} (env : CallEnv) {p : Nomm} {P : Noun → Prop} {f fb : Noun}
    (M : MinkC4 lib P f fb) (Sp : LOKSF (S := S) (Map := Map) lib N env P fb p) :
    LOKS (S := S) (Map := Map) true lib N env P f (Nomm.n4 p) :=
  lokS_fourMd lib (lcModC env) M Sp

/-- **The jump of `[4 p]` is always a block it made.** -/
theorem jNewLS_fourMd (lib : Lib) {N : Needs} (Md : LCMod S Map) {p : Nomm} {P : Noun → Prop} {f fb : Noun}
    (M : MinkC4 lib P f fb) (Sp : LOKSFR (S := S) (Map := Map) lib N Md.run P fb p) :
    JNewLSR (S := S) (Map := Map) Md.run (Nomm.n4 p) := by
  intro sup L th region g0 g1 nex hcount b0 d0 hu hcl hcb h1 h2 hta ht hsd hsl hlab hnd hed hfl hcl' hce hr
  exact (lokS_four_runMd lib Md M Sp hcount b0 d0 hu hcl hcb h1 h2 hta ht hsd hsl hlab hnd hed hr).2.2.1

/-- `jNewLS_fourMd` at `runLC env`. -/
theorem jNewLS_four (lib : Lib) {N : Needs} (env : CallEnv) {p : Nomm} {P : Noun → Prop} {f fb : Noun}
    (M : MinkC4 lib P f fb) (Sp : LOKSF (S := S) (Map := Map) lib N env P fb p) :
    JNewLS (S := S) (Map := Map) env (Nomm.n4 p) :=
  jNewLS_fourMd lib (lcModC env) M Sp

end Comp
end SkaModel
end Formalization
