import lemmas.Ska.RunTotalSix

/-!
# The soft run returns: `runLCS2` (track W10, README Gaps 34)

T's totality (`Ret`, `RunT`, `Post`, `Ska/RunTotal*.lean`) is over any state with a `Gen` part
(`HasGen`); the case texts of `Ska/RawStCases.lean` are proved ONCE over a lift that returns
(`LiftRet`, `consG_ret` ... `n12G_ret`, `Ska/RunTotalCases.lean`).  Here they are put together for
the soft run:

* `HasGen (GenSf Map)` (`.g`), **`liftRet_liftS`**: `liftS` is a lift that returns.
* **`SoftCases env snd`**: the soft run's own steps at the invariant, the cases the texts leave as
  parameters (`+collapse-lazy-atom`, `+kerf`, the tail of `%6`: `ColRet`, `KerfRet`, `FinRet` of
  `collapseLazyAtomLS`, `kerfS`, `Raw.finS`), `+mede` under `%next` (`medeLS`), and the three
  cases that are the soft run's own text: `%6` under `%next` (`sixNextLCS`), `%2` (`callLS`),
  `%mean` (`Raw.meanS`).
* **`runLCS2_ret`**: from `SoftCases`, every run of `runLCS2 env snd sup nm` on a nomm with
  `RunPre env snd true` (the class of the `&` run: a soft call and a `%mean` with no constant are
  allowed), from a state in `%run` mode and a good goal, returns a `Post` (`RunT`).  The cases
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

/-- **The soft run's own steps at the invariant** (what the shared case lemmas take as parameters,
and the three cases that are the soft run's own text). -/
structure SoftCases (S : Type) [HoonSet S] (Map : Type → Type) [HoonMap Map] [HoonMapKeys Map] (env : CallEnv)
    (snd : Nomm → NeedOrd → Bool) : Prop where
  six : ∀ (sup : Option Nomm) (p q r : Nomm), RunPre env snd true sup (Nomm.n6 p q r) →
    RunT (runLCS2 (S := S) (Map := Map) env snd sup p) → RunT (runLCS2 (S := S) (Map := Map) env snd sup q) →
    RunT (runLCS2 (S := S) (Map := Map) env snd sup r) →
    ∀ (π : Nat → Nat) (laz : Lazy S) (th : Jmp) (region : List Nat) (s : GenSf Map), s.g.drop = false →
      Below s.g → NOK π s.g ⟨laz, th⟩ →
      Ret (sixNextLCS env.cod snd (runLCS2 env snd sup p) (runLCS2 env snd sup q) (runLCS2 env snd sup r)
        p q r 3 laz th region) s (Post π s)
  call : ∀ (sup : Option Nomm) (p q : Nomm) (info : Option (Bell × Option Noun)),
    RunPre env snd true sup (Nomm.n2 p q info) →
    RunT (runLCS2 (S := S) (Map := Map) env snd sup p) → RunT (runLCS2 (S := S) (Map := Map) env snd sup q) →
    RunT (callLS env (runLCS2 (S := S) (Map := Map) env snd sup p) (runLCS2 env snd sup q) p q info sup)
  mean : ∀ (sup : Option Nomm) (p : Nomm) (b : Bell) (q : Nomm) (body : Noun) (k : Option Noun),
    RunPre env snd true sup (Nomm.mean p b q body k) →
    RunT (runLCS2 (S := S) (Map := Map) env snd sup p) → RunT (runLCS2 (S := S) (Map := Map) env snd sup q) →
    RunT (runLCS2 (S := S) (Map := Map) env snd sup (Nomm.mean p b q body k))

/-- **The soft run returns and keeps the invariant**, at every `env`, `snd`, `sup`, on a nomm with
`RunPre env snd true`, given its own steps (`SoftCases`): from a state in `%run` mode and a good
goal, a `Post`. -/
theorem runLCS2_ret (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (hS : SoftCases S Map env snd) :
    ∀ (nm : Nomm) (sup : Option Nomm), RunPre env snd true sup nm →
      RunT (runLCS2 (S := S) (Map := Map) env snd sup nm) := by
  intro nm
  induction nm with
  | cons p q ihp ihq =>
    intro sup hpre π goal region g hd hf hg
    rw [RunPre] at hpre
    rw [Raw.runLCS2_eq_consG]
    exact consG_ret liftRet_liftS (ihp sup hpre.1) (ihq sup hpre.2) (hinted_some p sup hpre.1)
      (hinted_some q sup hpre.2) π goal region g hd hf hg
  | n0 ax =>
    intro sup hpre π goal region g hd hf hg
    exact (liftRet_liftS (runLCHR_ret env snd true (sixT env snd true) (Nomm.n0 ax) sup trivial π goal region g.g
      hd hf hg)).mono fun _ _ h => h
  | n1 k =>
    intro sup hpre π goal region g hd hf hg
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
    intro sup hpre π goal region g hd hf hg
    have hpre' := hpre
    rw [RunPre] at hpre
    exact hS.call sup p q info hpre' (ihp sup hpre.2.1) (ihq sup hpre.2.2) π goal region g hd hf hg
  | n3 p ihp =>
    intro sup hpre π goal region g hd hf hg
    rw [RunPre] at hpre
    rw [Raw.runLCS2_eq_n3G]
    exact n3G_ret liftRet_liftS colRet_S (ihp sup hpre) π goal region g hd hf hg
  | n4 p ihp =>
    intro sup hpre π goal region g hd hf hg
    rw [RunPre] at hpre
    rw [Raw.runLCS2_eq_n4G]
    exact n4G_ret liftRet_liftS colRet_S (ihp sup hpre) π goal region g hd hf hg
  | n5 p q ihp ihq =>
    intro sup hpre π goal region g hd hf hg
    rw [RunPre] at hpre
    rw [Raw.runLCS2_eq_n5G]
    exact n5G_ret liftRet_liftS colRet_S (ihp sup hpre.1) (ihq sup hpre.2) (hinted_some p sup hpre.1)
      π goal region g hd hf hg
  | n6 p q r ihp ihq ihr =>
    intro sup hpre π goal region g hd hf hg
    have hpre' := hpre
    rw [RunPre] at hpre
    have hp := ihp sup hpre.1
    have hq := ihq sup hpre.2.1
    have hr := ihr sup hpre.2.2
    have hhp := hinted_some p sup hpre.1
    cases goal with
    | next laz th => exact hS.six sup p q r hpre' hp hq hr π laz th region g hd hf hg
    | pick z o =>
      rw [Raw.runLCS2_eq_n6G _ _ _ _ _ _ _ _ (fun _ _ h => by cases h)]
      exact n6G_ret liftRet_liftS finRet_S hp hq hr hhp π _ region g hd hf hg
    | done =>
      rw [Raw.runLCS2_eq_n6G _ _ _ _ _ _ _ _ (fun _ _ h => by cases h)]
      exact n6G_ret liftRet_liftS finRet_S hp hq hr hhp π _ region g hd hf hg
  | n7 p q ihp ihq =>
    intro sup hpre π goal region g hd hf hg
    rw [RunPre] at hpre
    exact n7T (ihp sup hpre.1) (ihq (some p) hpre.2) π goal region g hd hf hg
  | n10 a v q ihv ihq =>
    intro sup hpre π goal region g hd hf hg
    rw [RunPre] at hpre
    rw [Raw.runLCS2_eq_n10G]
    exact n10G_ret liftRet_liftS hpre.1 (ihv sup hpre.2.1) (ihq sup hpre.2.2) (hinted_some v sup hpre.2.1)
      (hinted_some q sup hpre.2.2) π goal region g hd hf hg
  | n11s tag q body ihq =>
    intro sup hpre π goal region g hd hf hg
    rw [RunPre] at hpre
    rw [Raw.runLCS2_eq_n11sG]
    exact n11sG_ret liftRet_liftS (ihq sup hpre) π goal region g hd hf hg
  | n11d tag h q body ihh ihq =>
    intro sup hpre π goal region g hd hf hg
    rw [RunPre] at hpre
    rw [Raw.runLCS2_eq_n11dG]
    exact n11dG_ret liftRet_liftS (ihh sup hpre.1) (ihq sup hpre.2) (hinted_some h sup hpre.1) π goal region g hd hf hg
  | n12 p q ihp ihq =>
    intro sup hpre π goal region g hd hf hg
    rw [RunPre] at hpre
    rw [Raw.runLCS2_eq_n12G]
    exact n12G_ret liftRet_liftS kerfRet_S (ihp sup hpre.1) (ihq sup hpre.2) (hinted_some p sup hpre.1)
      π goal region g hd hf hg
  | mean p b q body k ihp ihq =>
    intro sup hpre
    have hpre' := hpre
    rw [RunPre] at hpre
    exact hS.mean sup p b q body k hpre' (ihp sup hpre.2.1) (ihq sup hpre.2.2)

#check @liftRet_liftS
#check @SoftCases
#check @runLCS2_ret
#check @kernS_ret
#check @kerfRet_S
#check @finRet_S
#check @walkLazyS_ret
#check @softAsk_ret

end Comp
end SkaModel
end Formalization
