import lemmas.Ska.RunTotalSix
import lemmas.Ska.CompEnvCongr

/-!
# The soft run returns: `runLCS2` (tracks W10, W11, README Gaps 34)

T's totality (`Ret`, `RunT`, `Post`, `Ska/RunTotal*.lean`) is over any state with a `Gen` part
(`HasGen`); the case texts of `Ska/RawStCases.lean` are proved ONCE over a lift that returns
(`LiftRet`, `consG_ret` ... `n12G_ret`, `Ska/RunTotalCases.lean`).  Here they are put together for
the soft run:

* `HasGen (GenSf Map)` (`.g`), **`liftRet_liftS`**: `liftS` is a lift that returns.
* The steps the texts leave as parameters, proved: `kerfRet_S`, `finRet_S` (W10), `colRet_S`,
  `wsRet_S`, `shutRet_S` (W11); `+mede` under `%next` (`medeLS_ret`), `%6` under `%next`
  (`sixT_of` at `liftS`, `sixNextLCS_eqT`), `%2` (`callLS_ret`), `%mean` (`meanS_ret`, given the
  trap's need).
* **`SoftCases env nm`**: what is left, a fact of the environment at the nomm (track W12: per
  nomm; it was a field of the environment at every `%mean`): the need of the trap of every
  `%mean` of the nomm is there and accepted by `+need-ord-alloc-regs` (`OrdAlloc`).  The run reads
  it at a `%mean` with no constant (`+callee-need b.nomm`).
* **`runLCS2_ret`**: every run of `runLCS2 env snd sup nm` on a nomm with `RunPre env snd true`
  (the class of the `&` run: a soft call and a `%mean` with no constant are allowed) and
  `SoftCases env nm`, from a state in `%run` mode and a good goal, returns a `Post` (`RunT`);
  `runLCS2_done_some`: the `%done` run from the empty state answers.  The cases
  `%cons`, `%3`, `%4`, `%5`, `%6` under `%done` / `%pick`, `%7`, `%10`, `%11`, `%12` are the shared
  lemmas at `liftRet_liftS`; `%0` and `%1` off `%next` are `runLCHR_ret`'s, lifted.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- The soft run's state has its `Gen` part in `.g`. -/
instance instHasGenGenSf : HasGen (GenSf Map) Map := ⟨GenSf.g⟩

/-- **`liftS` is a lift that returns**: the `CM` step on the `Gen` part, `soft.gen` kept. -/
theorem liftRet_liftS : LiftRet (Map := Map) (σ := GenSf Map) (fun m => liftS m) := by
  intro α m s Q h
  obtain ⟨x, g', e, q⟩ := h
  exact ⟨x, ⟨g', s.soft⟩, by show (m s.g).map _ = _; rw [show m s.g = some (x, g') from e]; rfl, q⟩

/-! ## The soft steps that return (track W10)

`walkLazyS` is the walk of `CMS` (`Ska/SccLoopSoft.lean`), a definition of its own beside
`walkLazy` of `CM`: `walkLazyS_ret` is `walkLazy_ret` for it.  The gate of `kernS` is
`kernGate_ret` at `liftS` (its last step `+soft-ask` at a soft block, `softAsk_ret`, else
`kernTail_ret`). -/

/-- A step that reads the soft test returns where its branch at the current test does. -/
theorem ret_withSoft {α : Type} {k : (Nat → Bool) → CMS Map α} {s : GenSf Map} {Q : α → GenSf Map → Prop}
    (h : Ret (k s.isSoft) s Q) : Ret (withSoft k) s Q := h

/-- **`+soft-ask` returns at a soft block**, keeping the `Gen` part. -/
theorem softAsk_ret {o src : Nat} {ned : Need} {s : GenSf Map} (hs : s.isSoft o = true) :
    Ret (softAsk o src ned) s fun _ s' => s'.g = s.g := by
  by_cases hd : s.g.drop = true
  · exact ⟨(), s, by simp [softAsk, hd], rfl⟩
  · unfold GenSf.isSoft at hs
    cases e : HoonMap.get s.soft o with
    | none => rw [e] at hs; cases hs
    | some c =>
      exact ⟨(), ⟨s.g, HoonMap.put s.soft o { c with req := (src, ned) :: c.req }⟩, by simp [softAsk, hd, e], rfl⟩

section WalkS
variable {f : Nat → Sure S → CMS Map Unit} {I : GenSf Map → Prop} {P : Nat → Sure S → Prop}
  (hf : ∀ o s g, P o s → I g → Ret (f o s) g fun _ g' => I g')
include hf

mutual
/-- **`walkLazyS` returns**, keeping an invariant `I`, when its gate does at every node with `P`. -/
theorem walkLazyS_ret : ∀ (o : Nat) (l : Lazy S) (g : GenSf Map), Nodes P o l → I g →
    Ret (walkLazyS f o l) g fun _ g' => I g'
  | o, mk s fk bd, g, hn, hi => by
    unfold walkLazyS
    refine Ret.bind (hf o s g hn.1 hi) fun _ g1 h1 => ?_
    split
    · exact Ret.pure h1
    · refine Ret.bind (walkForksS_ret fk g1 (fun e he => hn.2 e (by
        simp only [entries, List.mem_append]; exact Or.inr he)) h1) fun _ g2 h2 => ?_
      exact walkBondsS_ret bd g2 (fun e he => hn.2 e (by
        simp only [entries, List.mem_append]; exact Or.inl he)) h2

theorem walkForksS_ret : ∀ (fk : List ((Nat × Lazy S) × (Nat × Lazy S))) (g : GenSf Map),
    (∀ e ∈ forkEntries fk, P e.1 e.2.sure) → I g → Ret (walkForksS f fk) g fun _ g' => I g'
  | [], g, _, hi => by unfold walkForksS; exact Ret.pure hi
  | ((oy, y), (on, n)) :: rest, g, hn, hi => by
    unfold walkForksS
    have hy : Nodes P oy y := ⟨hn (oy, y) (by simp [forkEntries]), fun e he => hn e (by simp [forkEntries, he])⟩
    have hnn : Nodes P on n := ⟨hn (on, n) (by simp [forkEntries]), fun e he => hn e (by simp [forkEntries, he])⟩
    refine Ret.bind (walkLazyS_ret oy y g hy hi) fun _ g1 h1 => ?_
    refine Ret.bind (walkLazyS_ret on n g1 hnn h1) fun _ g2 h2 => ?_
    exact walkForksS_ret rest g2 (fun e he => hn e (by simp [forkEntries, he])) h2

theorem walkBondsS_ret : ∀ (bd : List (Nat × Lazy S)) (g : GenSf Map),
    (∀ e ∈ bondEntries bd, P e.1 e.2.sure) → I g → Ret (walkBondsS f bd) g fun _ g' => I g'
  | [], g, _, hi => by unfold walkBondsS; exact Ret.pure hi
  | (o, l) :: rest, g, hn, hi => by
    unfold walkBondsS
    have hl : Nodes P o l := ⟨hn (o, l) (by simp [bondEntries]), fun e he => hn e (by simp [bondEntries, he])⟩
    refine Ret.bind (walkLazyS_ret o l g hl hi) fun _ g1 h1 => ?_
    exact walkBondsS_ret rest g1 (fun e he => hn e (by simp [bondEntries, he])) h1
end

end WalkS

/-- **`kernS` returns** (as `kern_ret`): at a soft block the gate asks (`+soft-ask`), elsewhere it
is `+kern`'s. -/
theorem kernS_ret {o : Nat} {laz : Lazy S} {g : GenSf Map} (hd : g.g.drop = false)
    (hn : Nodes (fun oL s => LokOK s ∧ (∀ x, NMem s.ned x → x < g.g.re) ∧ HasB g.g oL ∧ (oL ≠ o → HasT g.g oL)) o laz) :
    Ret (kernS o laz) g fun r g' => r = g.g.re ∧ g'.g.drop = false ∧ g.g.re < g'.g.re ∧ Up g.g g'.g ∧ Bod g.g g'.g := by
  unfold kernS
  refine Ret.bind (liftRet_liftS (ret_re g.g)) fun r g1 e => ?_
  obtain ⟨rfl, hg1⟩ := e
  have hg1' : g1.g = { g.g with re := g.g.re + 1 } := hg1
  have u0 : Up g.g g1.g := by rw [hg1']; exact (OnlyRe.succ g.g).up
  have d1 : g1.g.drop = false := u0.drop.trans hd
  have r1 : g1.g.re = g.g.re + 1 := by rw [hg1']
  have bd0 : Bod g.g g1.g := by rw [hg1']; exact Bod.of_eq rfl
  clear hg1 hg1'
  refine Ret.bind (m := (get : CMS Map (GenSf Map))) (Q := fun x g1' => x = g1 ∧ g1' = g1) ⟨g1, g1, rfl, rfl, rfl⟩
    fun x g1' e => ?_
  rw [e.1, e.2]
  simp only [d1, Bool.false_eq_true, if_false]
  refine Ret.bind (walkLazyS_ret (I := fun g' => g'.g.drop = false ∧ g.g.re < g'.g.re ∧ Up g1.g g'.g ∧ Bod g1.g g'.g)
    (P := fun oL s => LokOK s ∧ (∀ x, NMem s.ned x → x < g.g.re) ∧ HasB g1.g oL ∧ (oL ≠ o → HasT g1.g oL))
    (fun oL s g' hp hi => kernGate_ret liftRet_liftS
      (K := fun ned src => withSoft fun sf => if sf oL then softAsk oL src ned else do
        let ops ← liftS (kernNeed src ned)
        liftS (addOps oL ops))
      hp.1 hp.2.1 hp.2.2.1 hp.2.2.2 (fun ned src g2 hs s2 b2 d2 r2 u2 bd2 => ?hK) hi) o laz g1
    (nodes_mono (fun oL s h => ⟨h.1, h.2.1, u0.blocks _ h.2.2.1, fun ho => u0.tags _ (h.2.2.2 ho)⟩) hn)
    ⟨d1, by omega, Up.refl _, Bod.of_eq rfl⟩) fun _ g2 h2 => ?fin
  case hK =>
    refine ret_withSoft ?_
    split
    · rename_i hso
      exact (softAsk_ret hso).mono fun _ g' e => by
        show g'.g.drop = false ∧ _ < g'.g.re ∧ Up _ g'.g ∧ Bod _ g'.g
        rw [e]; exact ⟨d2, r2, u2, bd2⟩
    · exact kernTail_ret liftRet_liftS hp.2.2.1 hs s2 b2 d2 r2 u2 bd2
  case fin => exact Ret.pure ⟨rfl, h2.1, h2.2.1, u0.trans h2.2.2.1, bd0.trans h2.2.2.2⟩

/-- **`kerfS` at the invariant.** -/
theorem kerfRet_S : KerfRet (σ := GenSf Map) (kerfS (S := S) (Map := Map)) := by
  intro π nex g hd hn
  obtain ⟨n1, n2⟩ := lok_nodes hn.laz
  unfold kerfS
  refine Ret.bind (liftRet_liftS (emit_ret _ hd (blkN_hop hn.args hn.th))) fun o g1 h1 => ?_
  obtain ⟨rfl, u1, b1, r1, -⟩ := h1
  refine Ret.bind (kernS_ret (o := g.g.bo) (laz := nex.laz) (u1.drop.trans hd)
    ⟨⟨n1.1.1, by rw [show g1.g.re = g.g.re from r1]; exact n1.1.2, b1, fun h => absurd rfl h⟩,
      fun e he => ⟨(n1.2 e he).1, by rw [show g1.g.re = g.g.re from r1]; exact (n1.2 e he).2, u1.blocks _ (n2 e he).1,
        fun _ => u1.tags _ (n2 e he).2⟩⟩) fun r g2 h2 => ?_
  obtain ⟨rfl, d2, lt2, u2, -⟩ := h2
  exact Ret.pure ⟨u1.trans u2, d2, u2.blocks _ b1, lt2⟩

/-- **`lazyShutS` at the invariant** (as `lazyShut_ret`). -/
theorem lazyShutS_ret {π : Nat → Nat} {o : Nat} {laz : Lazy S} {g : GenSf Map} (hd : g.g.drop = false)
    (hb : HasB g.g o) (hn : LOK π g.g laz) :
    Ret (lazyShutS o laz) g fun l g' => Up g.g g'.g ∧ g'.g.drop = false ∧ LOK π g'.g l := by
  unfold lazyShutS
  refine ret_withSoft ?_
  split
  · exact Ret.pure ⟨Up.refl _, hd, hn⟩
  · obtain ⟨n1, n2⟩ := lok_nodes hn
    refine Ret.bind (kernS_ret (o := o) hd ⟨⟨n1.1.1, n1.1.2, hb, fun h => absurd rfl h⟩,
      fun e he => ⟨(n1.2 e he).1, (n1.2 e he).2, (n2 e he).1, fun _ => (n2 e he).2⟩⟩) fun r g' h => ?_
    obtain ⟨rfl, d, lt, u, -⟩ := h
    exact Ret.pure ⟨u, d, lok_ofSure ⟨fun y hy => absurd hy (HoonSet.mem_empty y), nb_this lt⟩⟩

/-- **The tail of `%6` of the soft run at the invariant.** -/
theorem finRet_S : FinRet (σ := GenSf Map) (Raw.finS (S := S) (Map := Map)) := by
  intro π nexC lz g d7 nC Lz7
  unfold Raw.finS
  refine ret_withSoft ?_
  split
  · exact liftRet_liftS (copyN_ret d7 nC Lz7)
  · refine Ret.bind (liftRet_liftS (emit_ret _ d7 (blkN_hop nC.args nC.th))) fun o g8 h8 => ?_
    obtain ⟨rfl, u8, b8, r8, -⟩ := h8
    have d8 := u8.drop.trans d7
    refine Ret.bind (lazyShutS_ret d8 b8 (Lz7.up u8)) fun lz' g9 h9 => ?_
    obtain ⟨u9, d9, l9⟩ := h9
    exact (liftRet_liftS (copyN_ret (a := ⟨nexC.laz, jmp0 g.g.bo⟩) d9 ⟨rfl, u9.blocks _ b8, (nC.laz.up u8).up u9⟩
      l9)).mono fun nex g' h => ⟨(u8.trans u9).trans h.1, h.2.1, h.2.2⟩

/-! ## `+mede` and `+collapse-lazy-atom` of the soft run (track W11)

`medeLS` and `collapseLazyAtomLS` are the texts `medeLT` / `collapseLT` (`Ska/RunTotal.lean`) at
`liftS`, `walkLazyS` and `crashNeedS`: their lemmas are the shared ones at `liftRet_liftS`,
`walkRet_lazyS`, `crashNeedS_ret`. -/

theorem walkRet_lazyS : WalkRet (S := S) (walkLazyS (Map := Map)) := fun hf => walkLazyS_ret hf

/-- A lifted step returns as the step does, and keeps `soft.gen`. -/
theorem liftS_soft {α : Type} {m : CM Map α} {s : GenSf Map} {Q : α → Gen Map → Prop} (h : Ret m s.g Q) :
    Ret (liftS m) s fun x s' => Q x s'.g ∧ s'.soft = s.soft := by
  obtain ⟨x, g', e, q⟩ := h
  exact ⟨x, ⟨g', s.soft⟩, by show (m s.g).map _ = _; rw [e]; rfl, q, rfl⟩

/-- **`+crash-need` of the soft run returns** where the block is there: at a soft block it asks
(`+soft-ask`), elsewhere it is `crashNeed`. -/
theorem crashNeedS_ret : CrashRet (σ := GenSf Map) (crashNeedS (Map := Map)) := by
  intro o atom ned s hb
  cases atom with
  | inr p =>
    unfold crashNeedS
    refine ret_withSoft ?_
    split
    · rename_i hso
      exact (softAsk_ret hso).mono fun _ s' e => by show Up s.g s'.g; rw [e]; exact Up.refl _
    · exact liftRet_liftS (crashNeed_ret o (Sum.inr p) ned s.g hb)
  | inl n =>
    unfold crashNeedS
    refine Ret.bind (liftS_soft (ret_re s.g)) fun r s1 e => ?_
    obtain ⟨⟨rfl, e1⟩, so1⟩ := e
    have u1 : Up s.g s1.g := by rw [e1]; exact (OnlyRe.succ _).up
    refine ret_withSoft ?_
    split
    · rename_i hso
      refine Ret.bind (liftS_soft (addOps_ret (u1.blocks _ hb) _)) fun _ s2 h2 => ?_
      have hso2 : s2.isSoft o = true := by unfold GenSf.isSoft at hso ⊢; rw [h2.2]; exact hso
      exact (softAsk_ret hso2).mono fun _ s' e => by show Up s.g s'.g; rw [e]; exact u1.trans h2.1.1
    · exact (liftRet_liftS (addOps_ret (u1.blocks _ hb) _)).mono fun _ s2 h2 => u1.trans h2.1

/-- `medeLoopS` is the text at `CMS`. -/
theorem medeLoopS_eqT (o : Nat) : ∀ (ned : Need) (som : Noun),
    (medeLoopS o som ned : CMS Map Unit) = medeLoopT (fun m => liftS m) crashNeedS o som ned := by
  intro ned
  induction ned with
  | none => intro som; simp only [medeLoopS, medeLoopT]
  | this r => intro som; simp only [medeLoopS, medeLoopT]
  | pair p q ihp ihq => intro som; cases som <;> simp only [medeLoopS, medeLoopT, ihp, ihq]
  | both r h t ihh iht => intro som; cases som <;> simp only [medeLoopS, medeLoopT, ihh, iht]

theorem medeLS_eqT (th : Jmp) (som : Noun) (laz : Lazy S) :
    (medeLS th som laz : CMS Map Nat) = medeLT (fun m => liftS m) walkLazyS crashNeedS th som laz := by
  unfold medeLS medeLT
  simp only [medeLoopS_eqT]
  rfl

theorem collapseLazyAtomLS_eqT : (collapseLazyAtomLS : NextL S → CMS Map (Option (Nat × Nat))) =
    collapseLT (fun m => liftS m) walkLazyS crashNeedS := rfl

/-- **`+collapse-lazy-atom` of the soft run at the invariant** (was the field `col` of
`SoftCases`). -/
theorem colRet_S : ColRet (σ := GenSf Map) (collapseLazyAtomLS (S := S) (Map := Map)) := by
  rw [collapseLazyAtomLS_eqT]
  exact fun π nex g hd hn => collapseN_ret liftRet_liftS walkRet_lazyS crashNeedS_ret hd hn

/-- **`+mede` of the soft run at the invariant** (was the field `mede` of `SoftCases`). -/
theorem medeLS_ret (π : Nat → Nat) (laz : Lazy S) (th : Jmp) (k : Noun) (s : GenSf Map) (hd : s.g.drop = false)
    (hn : NOK π s.g ⟨laz, th⟩) :
    Ret (medeLS th k laz) s fun o s' => Up s.g s'.g ∧ s'.g.drop = false ∧ HasB s'.g o := by
  rw [medeLS_eqT]
  exact medeN_ret liftRet_liftS walkRet_lazyS crashNeedS_ret (nex := ⟨laz, th⟩) k hd hn

/-! ## The case `%2` of the soft run (track W11)

`callLS`: the indirect call is `callNoneT` at `liftS` / `kerfS`; the direct call with no key puts
its entry (`+soft-new`, the `Gen` part kept) and, at a soft block, `+soft-bond` moves it to a new
tagged hop (`softBond_ret`); the memo-keyed call is `keyBlockS`. -/

/-- `+soft-new` keeps the `Gen` part. -/
theorem softNew_ret {o kin : Nat} {b : Bell} {rin : Option Noun} {ned : Need} {sur : NeedOrd} {pro out : Nat}
    {aux : Option (Nat × Noun)} (s : GenSf Map) :
    Ret (softNew o kin b rin ned sur pro out aux) s fun _ s' => s'.g = s.g := ⟨(), _, rfl, rfl⟩

/-- **`+soft-bond` at the invariant**, at a block with a soft entry: three hops, the middle one
tagged and holding the need in a bond. -/
theorem softBond_ret {π : Nat → Nat} {nex : NextL S} {region : List Nat} {s : GenSf Map} (hd : s.g.drop = false)
    (hn : NOK π s.g nex) (hs : s.isSoft nex.th.there = true) :
    Ret (softBond nex region) s fun nex' s' => Up s.g s'.g ∧ s'.g.drop = false ∧ NOK π s'.g nex' := by
  unfold softBond
  refine Ret.bind (liftS_soft (emit_ret _ hd (blkN_hop hn.args hn.th))) fun l s1 h1 => ?_
  obtain ⟨⟨rfl, u1, b1, r1, bo1, t1, e1, ne1⟩, so1⟩ := h1
  have d1 := u1.drop.trans hd
  refine Ret.bind (liftS_soft (emit_ret _ d1 (blkN_hop rfl b1))) fun o s2 h2 => ?_
  obtain ⟨⟨rfl, u2, b2, r2, bo2, t2, e2, ne2⟩, so2⟩ := h2
  have d2 := u2.drop.trans d1
  refine Ret.bind (liftS_soft (emit_ret _ d2 (blkN_hop rfl b2))) fun h s3 h3 => ?_
  obtain ⟨⟨rfl, u3, b3, r3, bo3, t3, e3, ne3⟩, so3⟩ := h3
  have d3 := u3.drop.trans d2
  refine Ret.bind (liftS_soft (setTag_ret s1.g.bo region s3.g)) fun _ s4 h4 => ?_
  obtain ⟨⟨u4, r4, bo4, t4, e4, -⟩, so4⟩ := h4
  have hs4 : (HoonMap.get s4.soft nex.th.there).isSome = true := by
    unfold GenSf.isSoft at hs; rw [so4, so3, so2, so1]; exact hs
  obtain ⟨c, ec⟩ := Option.isSome_iff_exists.mp hs4
  have u : Up s.g s4.g := u4 s.g ((u1.trans u2).trans u3) (by omega) (by omega)
  have eo : HoonMap.get s4.g.blocks s1.g.bo = some ⟨[], [], Termin.hop (jmp0 s.g.bo)⟩ := by
    rw [e4, ne3 _ (by omega), e2]
  have lab : Lab s4.g s1.g.bo :=
    ⟨by unfold HasB; rw [eo]; rfl, t4 d3, by omega, ⟨_, eo, rfl, _, rfl⟩⟩
  have hl := (lwf_iff _).mp (hn.laz.up u)
  refine ⟨_, ⟨s4.g, _⟩, by show (HoonMap.get s4.soft nex.th.there).map _ = _; rw [ec]; rfl, ?_⟩
  refine ⟨u, u.drop.trans hd, rfl, by unfold HasB; rw [e4]; exact b3, ?_⟩
  show LWf _ _ _ _
  rw [lwf_mk, BWf, BWf]
  exact ⟨sok_bunt _, by rw [FWf]; trivial, lab, lok_ofSure hl.1, trivial⟩

/-- **The case `%2` of the soft run returns**, from the totality of the runs of its parts, where
every direct callee has its need by the memo key, accepted by `+need-ord-alloc-regs` (`CallPre` at
`mono` `&`). -/
theorem callLS_ret {env : CallEnv} {rp rq : CGoalL S → List Nat → CMS Map (NextL S)} {p q : Nomm}
    (hp : RunT rp) (hq : RunT rq) (hh : (hinted env.cod p).isSome = true)
    {info : Option (Bell × Option Noun)} {sup : Option Nomm}
    (hnb : ∀ b key, info = some (b, key) → ∃ nb, memoNeed key (env.need b) = some nb ∧ OrdAlloc nb) :
    RunT (callLS env rp rq p q info sup) := by
  intro π goal region g hd hf hg
  unfold callLS
  cases info with
  | none => exact callNoneT liftRet_liftS kerfRet_S hp hq hh hd hf hg
  | some bk =>
    obtain ⟨b, key⟩ := bk
    obtain ⟨nb, enb, anb⟩ := hnb b key rfl
    -- the tail after the argument's `next`
    have tail : ∀ (nexArg : NextL S) (g3 : GenSf Map), Up g.g g3.g → g3.g.drop = false → NOK π g3.g nexArg →
        Ret (tailM (fun m => liftS m) env.cod rp p region (if safeFolFol q then pure ⟨ofSure Sure.bunt, nexArg.th⟩
          else rq (CGoalL.next (ofSure Sure.bunt) nexArg.th) region : CMS Map (NextL S)) nexArg.laz) g3 (Post π g) :=
      fun nexArg g3 u3 d3 n3 =>
        (tailT liftRet_liftS hp hh d3 (u3.below hf) (optRunT hq d3 (u3.below hf) ⟨n3.args, n3.th, lok_ofSure (sok_bunt _)⟩)
          n3.laz).mono fun nex g' h => Post.trans (UpW.of_up u3 π) h
    -- the argument's `next`, through `+soft-bond` at a soft block
    have arg : ∀ (callBlock : Nat) (subNed : Need) (g2 : GenSf Map), Up g.g g2.g → g2.g.drop = false →
        HasB g2.g callBlock → NB g2.g.re subNed →
        Ret (withSoft fun sf => if sf callBlock then softBond (⟨ofSure ⟨subNed, HoonSet.empty⟩, jmp0 callBlock⟩ : NextL S) region
          else pure ⟨ofSure ⟨subNed, HoonSet.empty⟩, jmp0 callBlock⟩) g2
          fun nexArg g3 => Up g.g g3.g ∧ g3.g.drop = false ∧ NOK π g3.g nexArg := by
      intro callBlock subNed g2 u2 d2 b2 n2
      have n0 : NOK π g2.g (⟨ofSure ⟨subNed, HoonSet.empty⟩, jmp0 callBlock⟩ : NextL S) :=
        ⟨rfl, b2, lok_ofSure ⟨fun y hy => absurd hy (HoonSet.mem_empty y), n2⟩⟩
      refine ret_withSoft ?_
      split
      · rename_i hso
        exact (softBond_ret d2 n0 hso).mono fun nex g' h => ⟨u2.trans h.1, h.2.1, h.2.2⟩
      · exact Ret.pure ⟨u2, d2, n0⟩
    -- the block of the call from the goal's `next` (`+kerf`), then a last step
    have blk : ∀ (g1 : GenSf Map) (op : Nat → Pole), Up g.g g1.g → g1.g.drop = false →
        Ret (liftS (simpleNextL goal) >>= fun nex => kerfS nex >>= fun x =>
          liftS (emit ⟨[], [op x.2], Termin.hop (jmp0 x.1)⟩)) g1
          fun o g2 => Up g1.g g2.g ∧ g2.g.drop = false ∧ HasB g2.g o := by
      intro g1 op u1 d1
      refine Ret.bind (liftRet_liftS (simpleNextL_ret d1 (hg.upw (UpW.of_up u1 π)))) fun nex g2 h2 => ?_
      obtain ⟨u2, d2, n2⟩ := h2
      refine Ret.bind (kerfRet_S π nex g2 d2 n2) fun x g3 h3 => ?_
      obtain ⟨u3, d3, b3, -⟩ := h3
      exact (liftRet_liftS (emit_ret _ d3 (blkN_hop rfl b3))).mono fun o g4 h =>
        ⟨(u2.trans u3).trans h.2.1, h.2.1.drop.trans d3, h.2.2.1⟩
    dsimp only
    split
    · rename_i th heq
      have hth : th.args = [] ∧ HasB g.g th.there := by
        cases goal with
        | next laz th' =>
          simp only at heq
          split at heq
          · cases heq; exact ⟨hg.args, hg.th⟩
          · cases heq
        | pick z o => cases heq
        | done => cases heq
      exact tailT liftRet_liftS (rp := rp) (Lp := ofSure Sure.bunt) hp hh hd hf
        (optRunT hq hd hf ⟨hth.1, hth.2, lok_ofSure (sok_bunt _)⟩) (lok_ofSure (sok_bunt _))
    · cases key with
      | none =>
        have hneed : env.need b = some nb := by simpa only [memoNeed_none] using enb
        simp only [hneed]
        refine Ret.bind (liftRet_liftS (needOrdAllocRegs_ret nb g.g anb)) fun subNed g1 h1 => ?_
        obtain ⟨o1, n1, -⟩ := h1
        have d1 := o1.up.drop.trans hd
        refine Ret.bind (Q := fun cb g2 => Up g1.g g2.g ∧ g2.g.drop = false ∧ HasB g2.g cb) ?cb
          fun callBlock g2 h2 => ?cont
        case cb =>
          -- `+soft-new` after the block keeps the `Gen` part
          have sn : ∀ (o : Nat) (g2 : GenSf Map) (sof : Bool) (m : CMS Map Unit), Up g1.g g2.g → g2.g.drop = false →
              HasB g2.g o → (∀ s : GenSf Map, Ret m s fun _ s' => s'.g = s.g) →
              Ret (if sof then m >>= (fun _ => (pure o : CMS Map Nat)) else pure o) g2
                fun cb g3 => Up g1.g g3.g ∧ g3.g.drop = false ∧ HasB g3.g cb := by
            intro o g2 sof m u2 d2 b2 hm
            split
            · exact Ret.bind (hm g2) fun _ g3 e3 => Ret.pure (by rw [e3]; exact ⟨u2, d2, b2⟩)
            · exact Ret.pure ⟨u2, d2, b2⟩
          split
          · refine Ret.bind (liftRet_liftS (emit_ret _ d1 (blkN_jumpOpR _ _ _ _))) fun o g2 h => ?_
            obtain ⟨rfl, u, b', -⟩ := h
            exact sn _ g2 _ _ u (u.drop.trans d1) b' fun s => softNew_ret s
          · refine Ret.bind (liftRet_liftS (simpleNextL_ret d1 (hg.upw (UpW.of_up o1.up π)))) fun nex g2 h2 => ?_
            obtain ⟨u2, d2, n2⟩ := h2
            refine Ret.bind (kerfRet_S π nex g2 d2 n2) fun x g3 h3 => ?_
            obtain ⟨out, pro⟩ := x
            obtain ⟨u3, d3, b3, -⟩ := h3
            refine Ret.bind (liftRet_liftS (emit_ret _ d3 (blkN_hop rfl b3))) fun o g4 h => ?_
            obtain ⟨rfl, u, b', -⟩ := h
            exact sn _ g4 _ _ ((u2.trans u3).trans u) (u.drop.trans d3) b' fun s => softNew_ret s
        obtain ⟨u2, d2, b2⟩ := h2
        exact Ret.bind (arg callBlock subNed g2 (o1.up.trans u2) d2 b2 (n1.mono u2.re))
          fun nexArg g3 h3 => tail nexArg g3 h3.1 h3.2.1 h3.2.2
      | some k =>
        dsimp only
        rw [enb]
        refine Ret.bind (liftRet_liftS (needOrdAllocRegs_ret nb g.g anb)) fun subNed g1 h1 => ?_
        obtain ⟨o1, n1, -⟩ := h1
        have d1 := o1.up.drop.trans hd
        refine Ret.bind (blk g1 _ o1.up d1) fun callBlock g2 h2 => ?_
        obtain ⟨u2, d2, b2⟩ := h2
        exact Ret.bind (arg callBlock subNed g2 (o1.up.trans u2) d2 b2 (n1.mono u2.re))
          fun nexArg g3 h3 => tail nexArg g3 h3.1 h3.2.1 h3.2.2

/-! ## The case `%6` under `%next` of the soft run (track W11)

`sixNextLCS` is the text `sixNextLT` (`RunTotalCases.lean`) at `liftS`, `withSoft`, the unsound
test `unsoundQR snd q r`, `kerfS`, `lazyShutS`, `Raw.finS`: it returns by `sixT_of`. -/

/-- `sixNextLCS` is the text at `CMS`. -/
theorem sixNextLCS_eqT (cod : Bell → Option Bool) (snd : Nomm → NeedOrd → Bool)
    (rp rq rr : CGoalL S → List Nat → CMS Map (NextL S)) (p q r : Nomm) :
    ∀ (n : Nat) (laz : Lazy S) (th : Jmp) (region : List Nat),
    sixNextLCS cod snd rp rq rr p q r n laz th region =
      sixNextLT (fun m => liftS m) withSoft (unsoundQR snd q r) kerfS lazyShutS Raw.finS cod rp rq rr p q r n laz th
        region := by
  intro n
  induction n with
  | zero => intro laz th region; rfl
  | succ n ih =>
    intro laz th region
    simp only [sixNextLCS, sixNextLT, ih]
    rfl

theorem wsRet_S : WsRet (σ := GenSf Map) (S := S) withSoft := fun k s Q h => ret_withSoft (h s.isSoft)

/-- **`lazyShutS` at the invariant.** -/
theorem shutRet_S : ShutRet (σ := GenSf Map) (lazyShutS (S := S) (Map := Map)) :=
  fun π o laz g hd hb hn => lazyShutS_ret hd hb hn

/-! ## The case `%mean` of the soft run (track W11)

`Raw.meanS` returns where the trap's need is there and accepted by `+need-ord-alloc-regs`
(`meanBNed`: none with a constant, else `env.need b`): `+past-if`, the epilogue block, the run of
the hint's formula, `+lazy-bound`, the prologue block, then (unless `snd p` holds of the need) the
entry `+soft-new` puts at the prologue, which `+soft-bond` moves; the trap's run, `+copy`. -/

theorem meanS_ret {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {rp rq : CGoalL S → List Nat → CMS Map (NextL S)}
    {p q : Nomm} {b : Bell} {body : Noun} {k : Option Noun} (hp : RunT rp) (hq : RunT rq)
    (hnb : ∃ nb, Raw.meanBNed env b k = some nb ∧ OrdAlloc nb) :
    RunT (fun goal region => Raw.meanS env snd region rp rq p b q body k goal) := by
  intro π goal region g hd hf hg
  obtain ⟨nb, enb, anb⟩ := hnb
  show Ret (Raw.meanS env snd region rp rq p b q body k goal) g _
  unfold Raw.meanS
  simp only [enb]
  refine Ret.bind (liftRet_liftS (needOrdAllocRegs_ret nb g.g anb)) fun subNed g1 h1 => ?_
  obtain ⟨o1, n1, -⟩ := h1
  have d1 := o1.up.drop.trans hd
  refine Ret.bind (liftRet_liftS (simpleNextL_ret d1 (hg.upw (UpW.of_up o1.up π)))) fun nex g2 h2 => ?_
  obtain ⟨u2, d2, n2⟩ := h2
  refine Ret.bind (liftRet_liftS (pastIfL_ret (snd := snd) (nom := q) (region := region) d2 n2)) fun nex' g3 h3 => ?_
  obtain ⟨u3, d3, n3⟩ := h3
  refine Ret.bind (liftRet_liftS (emit_ret _ d3 (blkN_hop n3.args n3.th))) fun epil g4 h4 => ?_
  obtain ⟨rfl, u4, b4, r4, -⟩ := h4
  have d4 := u4.drop.trans d3
  have W4 : Up g.g g4.g := ((o1.up.trans u2).trans u3).trans u4
  refine Ret.bind (hq π (CGoalL.next nex'.laz (jmp0 g3.g.bo)) region g4 d4 (W4.below hf)
    (show NOK π g4.g ⟨_, _⟩ from ⟨rfl, b4, n3.laz.up u4⟩)) fun nexFol1 g5 h5 => ?_
  obtain ⟨π5, w5, d5, n5⟩ := h5
  refine Ret.bind (liftRet_liftS (lazyBound_ret (region := region) d5 n5)) fun nexFol2 g6 h6 => ?_
  obtain ⟨u6, d6, n6⟩ := h6
  refine Ret.bind (liftS_soft (emit_ret _ d6 (blkN_hop n6.args n6.th))) fun prol g7 h7 => ?_
  obtain ⟨⟨rfl, u7, b7, r7, -⟩, so7⟩ := h7
  have d7 := u7.drop.trans d6
  have n0 : NOK π5 g7.g (⟨ofSure ⟨subNed, HoonSet.empty⟩, jmp0 g6.g.bo⟩ : NextL S) :=
    ⟨rfl, b7, lok_ofSure ⟨fun y hy => absurd hy (HoonSet.mem_empty y),
      n1.mono (((((u2.trans u3).trans u4).trans w5.1).trans u6).trans u7).re⟩⟩
  refine Ret.bind (Q := fun nexArg g8 => Up g7.g g8.g ∧ g8.g.drop = false ∧ NOK π5 g8.g nexArg) ?arg
    fun nexArg g8 h8 => ?rest
  case arg =>
    split
    · exact Ret.pure ⟨Up.refl _, d7, n0⟩
    · refine Ret.bind (Q := fun _ s => s.g = g7.g ∧ s.isSoft g6.g.bo = true)
        ⟨(), _, rfl, rfl, by simp [GenSf.isSoft, HoonMap.get_put]⟩ fun _ g8 e8 => ?_
      have n0' : NOK π5 g8.g (⟨ofSure ⟨subNed, HoonSet.empty⟩, jmp0 g6.g.bo⟩ : NextL S) := by rw [e8.1]; exact n0
      exact (softBond_ret (by rw [e8.1]; exact d7) n0' e8.2).mono fun nex g' h =>
        ⟨by rw [← e8.1]; exact h.1, h.2.1, h.2.2⟩
  obtain ⟨u8, d8, n8⟩ := h8
  have W8 : UpW g.g π g8.g π5 := (UpW.of_up W4 π).trans (w5.trans (UpW.of_up ((u6.trans u7).trans u8) π5))
  exact (runCopyT liftRet_liftS (Lp := nexArg.laz) (th := nexArg.th) (Lb := nexFol2.laz) hp d8 (W8.1.below hf) n8
    ((n6.laz.up u7).up u8)).mono fun nex g' h => Post.trans W8 h

/-- The need of a `%mean` with a constant is none: accepted. -/
theorem meanBNed_konst {env : CallEnv} {b : Bell} {k : Option Noun}
    (hk : Comp.meanKonst env b k = Option.none → ∃ nb, env.need b = some nb ∧ OrdAlloc nb) :
    ∃ nb, Raw.meanBNed env b k = some nb ∧ OrdAlloc nb := by
  unfold Raw.meanBNed
  split
  · exact ⟨_, rfl, ordAlloc_none⟩
  · rename_i h; exact hk h

/-- **What the soft run still asks of the environment at a nomm**: the need of the trap of every
`%mean` of the nomm (`trapBells`) is there and accepted by `+need-ord-alloc-regs`.  The run reads it
at a `%mean` with no constant (`+callee-need b.nomm`, `meanBNed_konst`).  Track W12: per nomm (it
was a structure over the environment, asked at every `%mean` with `RunPre`, which no environment of
the loop gives at a bell no member calls); at the `%done` environment of the loop it is a theorem
(`Glue.doneRun_some`). -/
def SoftCases (env : CallEnv) (nm : Nomm) : Prop :=
  ∀ c ∈ trapBells nm, ∃ nb, env.need c = some nb ∧ OrdAlloc nb

/-- `SoftCases` of a part from `SoftCases` of the whole. -/
local macro "sc_sub " hr:ident : term => `(fun c hc => $hr c (by simp [trapBells, hc]))

/-- **The soft run returns and keeps the invariant**, at every `env`, `snd`, `sup`, on a nomm with
`RunPre env snd true` and the needs of its traps (`SoftCases env nm`): from a state in `%run` mode
and a good goal, a `Post`. -/
theorem runLCS2_ret (env : CallEnv) (snd : Nomm → NeedOrd → Bool) :
    ∀ (nm : Nomm) (sup : Option Nomm), RunPre env snd true sup nm → SoftCases env nm →
      RunT (runLCS2 (S := S) (Map := Map) env snd sup nm) := by
  intro nm
  induction nm with
  | cons p q ihp ihq =>
    intro sup hpre hT π goal region g hd hf hg
    rw [RunPre] at hpre
    rw [Raw.runLCS2_eq_consG]
    exact consG_ret liftRet_liftS (ihp sup hpre.1 (sc_sub hT)) (ihq sup hpre.2 (sc_sub hT)) (hinted_some p sup hpre.1)
      (hinted_some q sup hpre.2) π goal region g hd hf hg
  | n0 ax =>
    intro sup hpre hT π goal region g hd hf hg
    exact (liftRet_liftS (runLCHR_ret env snd true (sixT env snd true) (Nomm.n0 ax) sup trivial π goal region g.g
      hd hf hg)).mono fun _ _ h => h
  | n1 k =>
    intro sup hpre hT π goal region g hd hf hg
    cases goal with
    | next laz th =>
      show Ret (medeLS th k laz >>= fun o => pure (⟨ofSure Sure.bunt, jmp0 o⟩ : NextL S)) g (Post π g)
      refine Ret.bind (medeLS_ret π laz th k g hd hg) fun o g1 h1 => ?_
      exact Ret.pure (Post.of_up ⟨h1.1, h1.2.1, rfl, h1.2.2, lok_ofSure (sok_bunt _)⟩)
    | pick z o =>
      exact (liftRet_liftS (runLCHR_ret env snd true (sixT env snd true) (Nomm.n1 k) sup trivial π _ region g.g
        hd hf hg)).mono fun _ _ h => h
    | done =>
      exact (liftRet_liftS (runLCHR_ret env snd true (sixT env snd true) (Nomm.n1 k) sup trivial π _ region g.g
        hd hf hg)).mono fun _ _ h => h
  | n2 p q info ihp ihq =>
    intro sup hpre hT π goal region g hd hf hg
    rw [RunPre] at hpre
    exact callLS_ret (ihp sup hpre.2.1 (sc_sub hT)) (ihq sup hpre.2.2 (sc_sub hT)) (hinted_some p sup hpre.2.1)
      (fun b key e => by obtain ⟨-, nb, enb, anb, -⟩ := hpre.1 b key e; exact ⟨nb, enb, anb⟩) π goal region g hd hf hg
  | n3 p ihp =>
    intro sup hpre hT π goal region g hd hf hg
    rw [RunPre] at hpre
    rw [Raw.runLCS2_eq_n3G]
    exact n3G_ret liftRet_liftS colRet_S (ihp sup hpre (sc_sub hT)) π goal region g hd hf hg
  | n4 p ihp =>
    intro sup hpre hT π goal region g hd hf hg
    rw [RunPre] at hpre
    rw [Raw.runLCS2_eq_n4G]
    exact n4G_ret liftRet_liftS colRet_S (ihp sup hpre (sc_sub hT)) π goal region g hd hf hg
  | n5 p q ihp ihq =>
    intro sup hpre hT π goal region g hd hf hg
    rw [RunPre] at hpre
    rw [Raw.runLCS2_eq_n5G]
    exact n5G_ret liftRet_liftS colRet_S (ihp sup hpre.1 (sc_sub hT)) (ihq sup hpre.2 (sc_sub hT)) (hinted_some p sup hpre.1)
      π goal region g hd hf hg
  | n6 p q r ihp ihq ihr =>
    intro sup hpre hT π goal region g hd hf hg
    have hpre' := hpre
    rw [RunPre] at hpre
    have hp := ihp sup hpre.1 (sc_sub hT)
    have hq := ihq sup hpre.2.1 (sc_sub hT)
    have hr := ihr sup hpre.2.2 (sc_sub hT)
    have hhp := hinted_some p sup hpre.1
    cases goal with
    | next laz th =>
      have h6 := sixT_of liftRet_liftS wsRet_S kerfRet_S shutRet_S finRet_S hp hq hr hhp (uns := unsoundQR snd q r)
        (leapOK_runPre sup p q r hpre') π laz th region g hd hf hg
      rw [← sixNextLCS_eqT] at h6
      exact h6
    | pick z o =>
      rw [Raw.runLCS2_eq_n6G _ _ _ _ _ _ _ _ (fun _ _ h => by cases h)]
      exact n6G_ret liftRet_liftS finRet_S hp hq hr hhp π _ region g hd hf hg
    | done =>
      rw [Raw.runLCS2_eq_n6G _ _ _ _ _ _ _ _ (fun _ _ h => by cases h)]
      exact n6G_ret liftRet_liftS finRet_S hp hq hr hhp π _ region g hd hf hg
  | n7 p q ihp ihq =>
    intro sup hpre hT π goal region g hd hf hg
    rw [RunPre] at hpre
    exact n7T (ihp sup hpre.1 (sc_sub hT)) (ihq (some p) hpre.2 (sc_sub hT)) π goal region g hd hf hg
  | n10 a v q ihv ihq =>
    intro sup hpre hT π goal region g hd hf hg
    rw [RunPre] at hpre
    rw [Raw.runLCS2_eq_n10G]
    exact n10G_ret liftRet_liftS hpre.1 (ihv sup hpre.2.1 (sc_sub hT)) (ihq sup hpre.2.2 (sc_sub hT)) (hinted_some v sup hpre.2.1)
      (hinted_some q sup hpre.2.2) π goal region g hd hf hg
  | n11s tag q body ihq =>
    intro sup hpre hT π goal region g hd hf hg
    rw [RunPre] at hpre
    rw [Raw.runLCS2_eq_n11sG]
    exact n11sG_ret liftRet_liftS (ihq sup hpre (sc_sub hT)) π goal region g hd hf hg
  | n11d tag h q body ihh ihq =>
    intro sup hpre hT π goal region g hd hf hg
    rw [RunPre] at hpre
    rw [Raw.runLCS2_eq_n11dG]
    exact n11dG_ret liftRet_liftS (ihh sup hpre.1 (sc_sub hT)) (ihq sup hpre.2 (sc_sub hT)) (hinted_some h sup hpre.1) π goal region g hd hf hg
  | n12 p q ihp ihq =>
    intro sup hpre hT π goal region g hd hf hg
    rw [RunPre] at hpre
    rw [Raw.runLCS2_eq_n12G]
    exact n12G_ret liftRet_liftS kerfRet_S (ihp sup hpre.1 (sc_sub hT)) (ihq sup hpre.2 (sc_sub hT)) (hinted_some p sup hpre.1)
      π goal region g hd hf hg
  | mean p b q body k ihp ihq =>
    intro sup hpre hT π goal region g hd hf hg
    have hpre' := hpre
    rw [RunPre] at hpre
    rw [Raw.runLCS2_eq_meanS]
    exact meanS_ret (ihp sup hpre.2.1 (sc_sub hT)) (ihq sup hpre.2.2 (sc_sub hT)) (meanBNed_konst (fun _ => hT b (by simp [trapBells])))
      π goal region g hd hf hg

/-- **The `%done` run from the empty state answers** on a nomm with `RunPre env snd true` and the
needs of its traps (`runLCS2_ret` at `GenSf.ofGen gen0`). -/
theorem runLCS2_done_some {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {nm : Nomm}
    (hpre : RunPre env snd true Option.none nm) (hT : SoftCases env nm) :
    ∃ (nex : NextL S) (g1 : GenSf Map),
      runLCS2 (S := S) (Map := Map) env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, g1) := by
  obtain ⟨nex, g1, e, -⟩ := runLCS2_ret (S := S) (Map := Map) env snd nm Option.none hpre hT (fun o => o)
    CGoalL.done [] (GenSf.ofGen gen0) gen0_drop gen0_below trivial
  exact ⟨nex, g1, e⟩

#check @liftRet_liftS
#check @SoftCases
#check @runLCS2_ret
#check @runLCS2_done_some
#check @kernS_ret
#check @kerfRet_S
#check @finRet_S
#check @walkLazyS_ret
#check @softAsk_ret

end Comp
end SkaModel
end Formalization
