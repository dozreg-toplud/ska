import lemmas.Fin.FinClsSide
import lemmas.Fin.FinEnvSure
import lemmas.Ska.KnowSound

/-! # (TRAP-CELL) from the clause of `Annot` at `%mean` (track FIN, run eighteen, 2026-12-22)

`Annot.mean` says since this run that every product of the trap formula on the subjects of the node fits the sock
of the bell of the node and is a cell whose head is the formula of the bell.  Here:

* `annot_mean_trap`: the two premises read back off an `Annot` of a `%mean` nomm;
* `trap_of_fits`: on a subject that fits the `%mean` NODE (`Fits code (Nomm.mean p b q body k) x`), a product of the
  trap nomm `p` fits the sock of the bell and is a cell with the formula of the bell as its head;
* `TrapCellAt`, `trapCellAt`: (TRAP-CELL) at the subjects that fit the node, a THEOREM from `CodeOK` and a normal
  bell sock (`sureAt_none_cell`, `FinEnvSure.lean`);
* `trapCell_false`: `TrapCell code p b` as `lemmas/RunS/RunMeanDefer.lean` states it is FALSE at a table that
  satisfies `CodeOK`: it asks every subject that fits the trap nomm `p` ALONE (`Fits code p x`), and the trap
  nomm `[[%1 0] %0 1]` fits every subject, an atom among them, while the sock of the bell may know a cell at axis
  3 of the trap.  The bell is tied to the trap only through the `%mean` node.  So `MeanTrap` (`FinClsSide.lean`)
  and the `TrapCell` conjunct of `ClsSide` cannot be discharged as they stand; the form that holds is `TrapCellAt`,
  and the one use of (TRAP-CELL) (`defer_soft`, `lemmas/RunS/RunMeanSoft.lean`) has `Fits` of the node in hand. -/

namespace Formalization.SkaModel.RunSpec
namespace Drv

open Nock Formalization.SkaModel Formalization.SkaModel.Comp

/-- **The two premises of `Annot.mean`, read back**: an `Annot` of a `%mean` nomm gives the formula `h` of the
trap with its annotation, and on the subjects of `P` every product of `h` fits the sock of the bell and is a cell
whose head is the formula of the bell. -/
theorem annot_mean_trap {lib : Lib} {code : Bell → Option Nomm} :
    ∀ {P : Noun → Prop} {f : Noun} {n : Nomm}, Annot lib code P f n →
      ∀ {p q : Nomm} {b : Bell} {body : Noun} {k : Option Noun}, n = Nomm.mean p b q body k →
      ∃ h, Annot lib code P h p ∧
        (∀ x gul y, P x → Mink lib gul [] x h (Tone.zero y) → SkaModel.Fits b.less y) ∧
        (∀ x gul y, P x → Mink lib gul [] x h (Tone.zero y) → ∃ t, y = C b.fol t) := by
  intro P f n hA
  induction hA with
  | mean h1 _ _ hl hc _ _ => intro p q b body k e; cases e; exact ⟨_, h1, hl, hc⟩
  | memo _ _ ih => intro p q b body k e; exact ih e
  | six0 _ _ ih => intro p q b body k e; exact ih e
  | six1 _ _ ih => intro p q b body k e; exact ih e
  | _ => intro p q b body k e; cases e

/-- **The trap of a `%mean` node fits its bell**: on a subject that fits the node, a product of the trap nomm
fits the sock of the bell of the node and is a cell whose head is the formula of the bell.  At every gate and
every trace. -/
theorem trap_of_fits {code : Bell → Option Nomm} (hc : CodeOK libT code) {p q : Nomm} {b : Bell} {body : Noun}
    {k : Option Noun} {x : Noun} (hf : Fits code (Nomm.mean p b q body k) x) {gul : Noun} {m : Nat} {t : Trace}
    {trap : Noun} (hm : nommF libT gul code m t x p = some (Tone.zero trap)) :
    SkaModel.Fits b.less trap ∧ ∃ tl, trap = C b.fol tl := by
  obtain ⟨⟨P, f, hA, hP⟩, -⟩ := hf
  obtain ⟨h, hp, hl, hcl⟩ := annot_mean_trap hA rfl
  have hk := Bake.nomm_mink hc hp hP hm
  exact ⟨hl x gul trap hP hk, hcl x gul trap hP hk⟩

/-- **(TRAP-CELL) at the subjects of the node**: `TrapCell` of `lemmas/RunS/RunMeanDefer.lean` with `Fits` of the
`%mean` node in the place of `Fits` of the trap nomm alone. -/
def TrapCellAt (code : Bell → Option Nomm) (p : Nomm) (b : Bell) (q : Nomm) (body : Noun) (k : Option Noun) :
    Prop :=
  ∀ x m t trap, Fits code (Nomm.mean p b q body k) x → nommF libT (A 0) code m t x p = some (Tone.zero trap) →
    ∀ z a, sureAt z NeedOrd.none b.less = some true → slot? z trap = some (Noun.atom a) → False

/-- **(TRAP-CELL) at the subjects of the node is a theorem**, from `CodeOK` and a normal sock of the bell. -/
theorem trapCellAt {code : Bell → Option Nomm} (hc : CodeOK libT code) {p q : Nomm} {b : Bell} {body : Noun}
    {k : Option Noun} (hn : sockNorm b.less = true) : TrapCellAt code p b q body k := by
  intro x m t trap hf hm z a hz hs
  exact sureAt_none_cell z b.less trap a hn (trap_of_fits hc hf hm).1 hz hs

/-- `TrapCell` gives `TrapCellAt`: the subjects of the node fit the trap nomm. -/
theorem TrapCellAt.of_trapCell {code : Bell → Option Nomm} {p q : Nomm} {b : Bell} {body : Noun}
    {k : Option Noun} (h : TrapCell code p b) : TrapCellAt code p b q body k := by
  intro x m t trap hf hm z a hz hs
  exact h x m t trap (Fits.hintD (Fits.meanDyn hf)).1 hm z a hz hs

/-! ## `TrapCell` as stated is false -/

/-- The trap nomm `[[%1 0] %0 1]` (the trap `[0 subject]`). -/
def wTrap : Nomm := Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)

/-- A bell whose sock knows the cell at axis 3 (the head of it is `7`). -/
def wBell : Bell := ⟨Sock.mk (Cape.cell Cape.no (Cape.cell Cape.yes Cape.no)) (C (A 0) (C (A 7) (A 0))), A 0⟩

/-- **`TrapCell` is false at the empty table**, which satisfies `CodeOK`: the trap nomm `wTrap` fits the atom
`5`, its product `[0 5]` has an atom at axis 3, and the sock of `wBell` knows a cell there. -/
theorem trapCell_false : CodeOK libT (fun _ => none) ∧ ¬ TrapCell (fun _ => none) wTrap wBell := by
  refine ⟨fun bl nb h => (by cases h), fun h => ?_⟩
  have hfit : Fits (fun _ => none) wTrap (A 5) :=
    ⟨⟨fun _ => True, C (quote (A 0)) (slot 1), Annot.cons Annot.n1 Annot.n0, trivial⟩, trivial, trivial⟩
  have hrun : nommF libT (A 0) (fun _ => none) 2 [] (A 5) wTrap = some (Tone.zero (C (A 0) (A 5))) := by
    simp [wTrap, nommF, nommStep, tbind, slot?, axisPath, axisPathFuel, slotAtPath]
  have hsure : sureAt 3 NeedOrd.none wBell.less = some true := by
    rw [sureAt_step (by omega), show cap 3 = 3 by simp [cap], show mas 3 = 1 by simp [mas]]
    simp [wBell, So.tel, cellSure, ordTel, sureAt_one]
  have hslot : slot? 3 (C (A 0) (A 5)) = some (Noun.atom 5) := by
    rw [slot?_cap (by omega : 2 ≤ 3), show cap 3 = 3 by simp [cap], show mas 3 = 1 by simp [mas]]
    simp [slot?, axisPath, axisPathFuel, slotAtPath]
  exact h (A 5) 2 [] _ hfit hrun 3 5 hsure hslot


/-! ## `ClsSide` with (TRAP-CELL) at the subjects of the node, at the compiles of the driver: no premise left

`ClsSideAt` is `ClsSide` (`lemmas/RunS/RunClose.lean`) with `TrapCellAt` in the place of `TrapCell`.  At a `done`
event of a run of the driver it is a theorem with no premise about traps (`clsSideAt_of_run`): the bell of every
`%mean` node of the inlined nomm has code (the totality track's `Members`), so its sock is normal, and
`trapCellAt` applies.  `Cls` itself (`Cls.meanSoft`) still carries `TrapCell`, which is false in general
(`trapCell_false`): the step from `ClsSideAt` to `Cls` waits for that premise to be restated in `lemmas/RunS`. -/

/-- **(TRAP-CELL) at every `%mean` node of the nomm**, at the subjects of the node. -/
def MeanTrapAt (code : Bell → Option Nomm) : Nomm → Prop
  | Nomm.cons p q => MeanTrapAt code p ∧ MeanTrapAt code q
  | Nomm.n0 _ => True
  | Nomm.n1 _ => True
  | Nomm.n2 p q _ => MeanTrapAt code p ∧ MeanTrapAt code q
  | Nomm.n3 p => MeanTrapAt code p
  | Nomm.n4 p => MeanTrapAt code p
  | Nomm.n5 p q => MeanTrapAt code p ∧ MeanTrapAt code q
  | Nomm.n6 p q r => MeanTrapAt code p ∧ MeanTrapAt code q ∧ MeanTrapAt code r
  | Nomm.n7 p q => MeanTrapAt code p ∧ MeanTrapAt code q
  | Nomm.n10 _ v q => MeanTrapAt code v ∧ MeanTrapAt code q
  | Nomm.n11s _ q _ => MeanTrapAt code q
  | Nomm.n11d _ h q _ => MeanTrapAt code h ∧ MeanTrapAt code q
  | Nomm.n12 p q => MeanTrapAt code p ∧ MeanTrapAt code q
  | Nomm.mean p b q body k => MeanTrapAt code p ∧ MeanTrapAt code q ∧ TrapCellAt code p b q body k

/-- **`MeanTrapAt` is a theorem** at a table that satisfies `CodeOK` and whose bells have normal socks, for a
nomm whose callees (direct calls and `%mean`s, `Total.callB`) are bells of the table. -/
theorem meanTrapAt_of {code : Bell → Option Nomm} (hc : CodeOK libT code)
    (hn : ∀ b nb, code b = some nb → sockNorm b.less = true) :
    ∀ nm : Nomm, (∀ k, k ∈ Total.callB nm → ∃ m', code k = some m') → MeanTrapAt code nm := by
  intro nm
  induction nm with
  | cons p q ihp ihq =>
    intro h
    exact ⟨ihp fun k hk => h k (by simp [Total.callB, hk]), ihq fun k hk => h k (by simp [Total.callB, hk])⟩
  | n0 a => intro _; trivial
  | n1 x => intro _; trivial
  | n2 p q info ihp ihq =>
    intro h
    cases info with
    | none =>
      exact ⟨ihp fun k hk => h k (by simp [Total.callB, hk]), ihq fun k hk => h k (by simp [Total.callB, hk])⟩
    | some bk =>
      obtain ⟨b, key⟩ := bk
      exact ⟨ihp fun k hk => h k (by simp [Total.callB, hk]), ihq fun k hk => h k (by simp [Total.callB, hk])⟩
  | n3 p ih => intro h; exact ih fun k hk => h k (by simpa [Total.callB] using hk)
  | n4 p ih => intro h; exact ih fun k hk => h k (by simpa [Total.callB] using hk)
  | n5 p q ihp ihq =>
    intro h
    exact ⟨ihp fun k hk => h k (by simp [Total.callB, hk]), ihq fun k hk => h k (by simp [Total.callB, hk])⟩
  | n6 p q r ihp ihq ihr =>
    intro h
    exact ⟨ihp fun k hk => h k (by simp [Total.callB, hk]), ihq fun k hk => h k (by simp [Total.callB, hk]),
      ihr fun k hk => h k (by simp [Total.callB, hk])⟩
  | n7 p q ihp ihq =>
    intro h
    exact ⟨ihp fun k hk => h k (by simp [Total.callB, hk]), ihq fun k hk => h k (by simp [Total.callB, hk])⟩
  | n10 a v q ihv ihq =>
    intro h
    exact ⟨ihv fun k hk => h k (by simp [Total.callB, hk]), ihq fun k hk => h k (by simp [Total.callB, hk])⟩
  | n11s tag q body ih => intro h; exact ih fun k hk => h k (by simpa [Total.callB] using hk)
  | n11d tag hh q body ihh ihq =>
    intro h
    exact ⟨ihh fun k hk => h k (by simp [Total.callB, hk]), ihq fun k hk => h k (by simp [Total.callB, hk])⟩
  | n12 p q ihp ihq =>
    intro h
    exact ⟨ihp fun k hk => h k (by simp [Total.callB, hk]), ihq fun k hk => h k (by simp [Total.callB, hk])⟩
  | mean p b q body k ihp ihq =>
    intro h
    obtain ⟨nb, hnb⟩ := h b (by simp [Total.callB])
    exact ⟨ihp fun k hk => h k (by simp [Total.callB, hk]), ihq fun k hk => h k (by simp [Total.callB, hk]),
      trapCellAt hc (hn b nb hnb)⟩

/-- `ClsSide` (`lemmas/RunS/RunClose.lean`) with (TRAP-CELL) at the subjects of the node. -/
def ClsSideAt (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) : Nomm → Prop
  | Nomm.cons p q => ClsSideAt env snd code p ∧ ClsSideAt env snd code q
  | Nomm.n0 _ => True
  | Nomm.n1 _ => True
  | Nomm.n2 p q info => ClsSideAt env snd code p ∧ ClsSideAt env snd code q ∧
      ∀ b key, info = some (b, key) → (∃ kh kt, key = some (Noun.cell kh kt)) ∨ ∃ n, env.need b = some n
  | Nomm.n3 p => ClsSideAt env snd code p
  | Nomm.n4 p => ClsSideAt env snd code p
  | Nomm.n5 p q => ClsSideAt env snd code p ∧ ClsSideAt env snd code q
  | Nomm.n6 p q r => ClsSideAt env snd code p ∧ ClsSideAt env snd code q ∧ ClsSideAt env snd code r
  | Nomm.n7 p q => ClsSideAt env snd code p ∧ ClsSideAt env snd code q
  | Nomm.n10 _ v q => ClsSideAt env snd code v ∧ ClsSideAt env snd code q
  | Nomm.n11s _ q _ => ClsSideAt env snd code q
  | Nomm.n11d _ h q _ => ClsSideAt env snd code h ∧ ClsSideAt env snd code q
  | Nomm.n12 p q => ClsSideAt env snd code p ∧ ClsSideAt env snd code q
  | Nomm.mean p b q body k => ClsSideAt env snd code p ∧ ClsSideAt env snd code q ∧
      (Comp.meanKonst env b k = none → ∃ n, env.need b = some n ∧
        (snd p n = false → TrapCellAt code p b q body k ∧ b.less ≠ Sock.void))

/-- **`ClsSideAt` from (CALLED)** (the text of `clsSide_of_called`, with `MeanTrapAt`). -/
theorem clsSideAt_of_called {env env' : CallEnv} {snd : Nomm → NeedOrd → Bool} {code : Bell → Option Nomm}
    (hneed : ∀ a n, env.need a = some n → ∃ n', env'.need a = some n')
    (hmk : ∀ b k, Comp.meanKonst env' b k = Comp.meanKonst env b k)
    (hv : ∀ a n, env'.need a = some n → a.less ≠ Sock.void) :
    ∀ nm : Nomm, Total.Called env nm → MeanTrapAt code nm → ClsSideAt env' snd code nm := by
  intro nm
  induction nm with
  | cons p q ihp ihq =>
    intro hc ht
    exact ⟨ihp hc.1 ht.1, ihq hc.2 ht.2⟩
  | n0 a => intro _ _; trivial
  | n1 x => intro _ _; trivial
  | n2 p q info ihp ihq =>
    intro hc ht
    obtain ⟨hi, hp, hq⟩ := hc
    refine ⟨ihp hp ht.1, ihq hq ht.2, ?_⟩
    intro b key e
    obtain ⟨n, hn, -⟩ := hi b key e
    cases key with
    | none => exact Or.inr (hneed b n hn)
    | some kk =>
      cases kk with
      | atom a => exact Or.inr (hneed b n hn)
      | cell kh kt => exact Or.inl ⟨kh, kt, rfl⟩
  | n3 p ih => intro hc ht; exact ih hc ht
  | n4 p ih => intro hc ht; exact ih hc ht
  | n5 p q ihp ihq =>
    intro hc ht
    exact ⟨ihp hc.1 ht.1, ihq hc.2 ht.2⟩
  | n6 p q r ihp ihq ihr =>
    intro hc ht
    exact ⟨ihp hc.1 ht.1, ihq hc.2.1 ht.2.1, ihr hc.2.2 ht.2.2⟩
  | n7 p q ihp ihq =>
    intro hc ht
    exact ⟨ihp hc.1 ht.1, ihq hc.2 ht.2⟩
  | n10 a v q ihv ihq =>
    intro hc ht
    exact ⟨ihv hc.1 ht.1, ihq hc.2 ht.2⟩
  | n11s tag q body ih => intro hc ht; exact ih hc ht
  | n11d tag hh q body ihh ihq =>
    intro hc ht
    exact ⟨ihh hc.1 ht.1, ihq hc.2 ht.2⟩
  | n12 p q ihp ihq =>
    intro hc ht
    exact ⟨ihp hc.1 ht.1, ihq hc.2 ht.2⟩
  | mean p b q body k ihp ihq =>
    intro hc ht
    obtain ⟨hm, hp, hq⟩ := hc
    obtain ⟨tp, tq, tt⟩ := ht
    refine ⟨ihp hp tp, ihq hq tq, ?_⟩
    intro hk
    have hk' : Comp.meanKonst env b k = none := by rw [← hmk]; exact hk
    obtain ⟨n, hn, -⟩ := hm hk'
    obtain ⟨n', hn'⟩ := hneed b n hn
    exact ⟨n', hn', fun _ => ⟨tt, hv b n' hn'⟩⟩

/-- **`ClsSideAt` of the inlined nomm of the member at a `done` event of a run of the driver**, in the
environment of the event with the need of the member overridden by the need of the table behind the run.  NO
premise about traps: `CodeOK` of the table and normal socks of its bells. -/
theorem clsSideAt_of_run {T : Tab} (hT : HotOK T) (htb : Total.TabOK T) (hc : CodeOK libT T.code)
    (hn : ∀ b nb, T.code b = some nb → sockNorm b.less = true) {fuel : Nat}
    {l : List (List Bell × List Bell)} {c0 c : Cache} {log : List Ev}
    (hmem : ∀ so ∈ l, ∀ b ∈ so.1, b ∈ so.2) (hls : ListStat T l c0) (hc0 : CacheOK c0)
    (h : compileAll T fuel l c0 [] = some (c, log)) {e : Ev} (he : e ∈ log) (hk : e.kind = Kind.done)
    {nm : Nomm} (hinl : T.inl e.b = some nm) {nd : NeedOrd} (hnd : tabNeed c e.b = some nd) :
    ClsSideAt (ovr (e.env T) e.b (tabNeed c e.b)) (sndOf T.code) T.code nm := by
  obtain ⟨-, hlok⟩ := compileAll_ok l _ _ c log hc0 (fun _ h => by cases h) h
  obtain ⟨htop, order, c1, hmb, hoo, hbo, hmln, hc1⟩ :=
    compileAll_drv htb l _ _ c log hmem hls (fun _ h => by cases h) h e he hk
  have hst : StOK e.scc e.ml e.top e.c := hlok e he
  obtain ⟨nm', cape, dat, hinl', hless, -, hcal, -⟩ := Total.finalStatics htb hmb hoo hbo e.ml e.c hmln hc1
  rw [hinl] at hinl'
  cases hinl'
  have htrap : MeanTrapAt T.code nm := by
    obtain ⟨-, nm2, hinl2, -, hcb⟩ := hmb e.b hbo
    rw [hinl] at hinl2
    cases hinl2
    exact meanTrapAt_of hc hn nm hcb
  refine clsSideAt_of_called (env := envOf T e.scc e.ml [] e.c) ?_ ?_ ?_ nm hcal htrap
  · intro a n hn
    by_cases hab : a = e.b
    · exact ⟨nd, by rw [ovr_need, if_pos hab, hnd]⟩
    · refine ⟨n, ?_⟩
      rw [ovr_need, if_neg hab]
      show needOf T e.scc e.ml e.top e.c a = some n
      rw [htop]
      exact hn
  · intro b k
    unfold Ev.env
    rw [htop]
    rfl
  · intro a n hn
    by_cases hab : a = e.b
    · rw [hab, hless]
      exact Sock.noConfusion
    · rw [ovr_need, if_neg hab] at hn
      exact (stOK_need hT hst a n hn).2

end Drv
end Formalization.SkaModel.RunSpec

section Axioms
open Formalization.SkaModel.RunSpec.Drv
#print axioms annot_mean_trap
#print axioms trap_of_fits
#print axioms trapCellAt
#print axioms trapCell_false
#print axioms meanTrapAt_of
#print axioms clsSideAt_of_called
#print axioms clsSideAt_of_run
end Axioms
