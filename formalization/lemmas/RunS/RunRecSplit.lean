import lemmas.RunS.RunBondEnt
import lemmas.RunS.RunRecW

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # (REC-W) across the walks of `+split` and `+into`

Track RN1, fortieth run (2026-12-22, Fable 5.2), step c of the brief: two of the four sites of (REC-W) that run
39 left (`SplW`, `IntW`; the other two are the walks with records, `WkS` and `WkM`).

Neither walk records a request (`softSplit_st`, `softInto_st` keep `soft`).  A step at a block that is no soft
label puts its ops in front of that block, which is no block of a bond.  A step at a soft label (`+soft-split`,
`+soft-into`) puts ops in front of the block of the bond of the call of the label; each writes a register of the
need of the entry, or (`+soft-into`) a new register.  Nothing of the state before wrote such a register: a
register of the goal's need by (ONCE), a new one by `NoDef.of_ge`; so none is a register of a record
(`NoDef.req`).  (ONCE) of the registers of the rest of the walk is carried across a step by the (DEFS) lemmas of
the gates (`split_step_nodef`, `softSplit_nodef`, `into_step_nodef`, `softInto_nodef`), as `SplW.nodef` and
`IntW.nodef` carry it.

* `RecW.prepU`: (REC-W) behind ops put in front of blocks, the calls the same.
* `split_step_recW`, `softSplit_recW`, `SplW.recW`, `split_recW`: `+split`.
* `into_step_recW`, `softInto_recW`, `IntW.recW`, `into_recW`: `+into`.
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

/-- **(REC-W) behind ops put in front of blocks, the calls the same**: an op put in front of the block of a
bond writes a register that nothing of the state before wrote. -/
theorem RecW.prepU {s s' : GenSf TM} (h : RecW s) (hso : s'.soft = s.soft) (K : Nat → List Pole)
    (hb : ∀ o, HoonMap.get (unpM s'.g) o =
      (HoonMap.get (unpM s.g) o).map fun b => ⟨b.par, K o ++ b.body, b.fin⟩)
    (hK : ∀ o c, HoonMap.get s.soft o = some c → ∀ p ∈ K o, ∀ d, Opt.aliasDst p = some d → NoDef s d) :
    RecW s' := by
  intro o c hc
  rw [hso] at hc
  obtain ⟨h1, h2⟩ := h o c hc
  refine ⟨h1, fun b' hb' r hr hm => ?_⟩
  rw [hb o] at hb'
  cases hg : HoonMap.get (unpM s.g) o with
  | none => rw [hg] at hb'; cases hb'
  | some b =>
    rw [hg] at hb'
    simp only [Option.map_some, Option.some.injEq] at hb'
    rw [← hb'] at hm
    simp only [List.filterMap_append, List.mem_append] at hm
    rcases hm with hm | hm
    · obtain ⟨p, hp, hd⟩ := List.mem_filterMap.1 hm
      unfold recRegs at hr
      obtain ⟨q, hq, hrq⟩ := List.mem_flatMap.1 hr
      exact (hK o c hc p hp r hd).req o c hc q (List.mem_reverse.1 hq) hrq
    · exact h2 b hg r hr hm

/-- **(REC-W) across one step of `+split` at a block** that is no block of a bond. -/
theorem split_step_recW {s : GenSf TM} {gb : Gen TM} {o : Nat} {sur sh st : Sure LS} (hok : StOK s)
    (hs : splitSure sur o s.g = some ((sh, st), gb))
    (hnd : (flattenNeed sur.ned).Nodup) (hlt : ∀ x ∈ flattenNeed sur.ned, x < s.g.re)
    (hnc : ∀ x ∈ flattenNeed sur.ned, HoonMap.get s.g.cond x = none)
    (hts : HoonMap.get s.soft o = none) (hW : RecW s) : RecW ⟨gb, s.soft, s.sofp⟩ := by
  obtain ⟨hl, hn⟩ := splitSure_some hs
  obtain ⟨K, S, P0, hndn, hregn, hKr⟩ := splitNeed_specL hn hok.nodrop hnd hlt
  have P : Prep (at1 o K) s.g gb := P0
  have hcK : ∀ x, ∀ p ∈ at1 o K x, p ∈ K := fun x p hp => by
    unfold at1 at hp
    by_cases hx : x = o
    · rw [if_pos hx] at hp; exact hp
    · rw [if_neg hx] at hp; cases hp
  have hunp := unpM_prep P (fun x p hp y hy => by
    rcases S.kregs p (hcK x p hp) y hy with h | h
    · exact hnc y h
    · exact cond_none_of_ge hok h)
  refine hW.prepU (s' := ⟨gb, s.soft, s.sofp⟩) rfl (at1 o K) hunp (fun o' c hc p hp => ?_)
  unfold at1 at hp
  rw [if_neg (fun e => by rw [e, hts] at hc; cases hc)] at hp
  cases hp

set_option maxHeartbeats 800000 in
/-- **(REC-W) across `+soft-split`**: the `con` ops that it puts in front of the block of the bond write
registers of the need of the entry, which nothing wrote. -/
theorem softSplit_recW {e : LazyEnt LS} {s s' : GenSf TM} {bh bt : List (LazyEnt LS)}
    (h : softSplit e s = some ((bh, bt), s')) (hok : StOK s) (hnl : noLax e.sure.ned = true)
    (hnd : (flattenNeed e.sure.ned).Nodup) (hreg : ∀ r ∈ flattenNeed e.sure.ned, r < s.g.re)
    (hnc : ∀ r ∈ flattenNeed e.sure.ned, HoonMap.get s.g.cond r = none)
    (hN : ∀ r ∈ flattenNeed e.sure.ned, NoDef s r) (hW : RecW s) : RecW s' := by
  haveI : Formalization.SkaModel.Comp.LibAt Formalization.SkaModel.Comp.libRow := ⟨⟩
  obtain ⟨p, sh, st, g1, K, hg, hl, hs, ⟨s3, e3, e4⟩, S, hprep, hnd', hregs, hK, nl1, nl2, hcut⟩ :=
    softSplit_gate h hok.nodrop hnl hnd hreg
  obtain ⟨hok', hsoft, hgg, hle, hgone, hkeep, hnew, hents, hndl⟩ := softSplit_ok hok hg hprep hK S.pure e3 e4
    (descend_sub (p.node, p.pre) 0) (descend_sub (p.node, p.pre) 1)
    (descend_apart (p.node, p.pre) (Sub.refl _) (Sub.refl _))
  have hunp1 : unpM s'.g = unpM g1 := by rw [hgg]; rfl
  have hu := unpM_prep hprep (fun z q hq y hy => by
      by_cases hz : z = p.o
      · rw [if_pos hz] at hq
        rcases S.opRegs q hq y hy with h1 | h1
        · exact hnc y h1
        · rcases (hregs y h1).2 with h2 | h2
          · exact hnc y h2
          · exact cond_none_of_ge hok h2
      · rw [if_neg hz] at hq; cases hq)
  refine hW.prepU hsoft (fun z => if z = p.o then K else []) (fun o' => by rw [hunp1]; exact hu o')
    (fun o' c hc q hq d hd => ?_)
  have hqK : q ∈ K := by
    by_cases hz : o' = p.o
    · rw [if_pos hz] at hq; exact hq
    · rw [if_neg hz] at hq; cases hq
  exact hN d (S.dfs hnd hreg q hqK d hd).1

set_option maxHeartbeats 1600000 in
/-- **(REC-W) across a walk of `+split`**, when nothing wrote the registers of the needs of the walk ((ONCE)):
a step at a block changes no block of a bond; a step at a soft label puts `con` ops in front of the block of
the bond, each writing a register of the need of its entry. -/
theorem SplW.recW : ∀ (T : List Wst) {s s' : GenSf TM}, SplW s s' T → StOK s →
    (T.flatMap Wst.regs).Nodup → (∀ x ∈ T.flatMap Wst.regs, x < s.g.re) →
    (∀ x ∈ T.flatMap Wst.regs, HoonMap.get s.g.cond x = none) →
    (∀ t ∈ T, t.o < s.g.bo) → (T.map (·.o)).Nodup →
    (∀ t ∈ T, (HoonMap.get s.sofp t.o).isSome = true → noLax t.sur.ned = true) →
    (∀ t ∈ T, ∀ o' c, HoonMap.get s.soft o' = some c → c.plain ≠ t.o ∧ c.last ≠ t.o) →
    (∀ t ∈ T, HoonMap.get s.soft t.o = none) →
    (∀ x ∈ T.flatMap Wst.regs, NoDef s x) → RecW s → RecW s'
  | [], s, s', M, _, _, _, _, _, _, _, _, _, _, hW => by
    cases M
    exact hW
  | t :: T, s, s', M, hok, hnd, hlt, hnc, hT, hlabs, hpc, hPl, hNb, hN, hW => by
    have hnd' : (t.regs ++ T.flatMap Wst.regs).Nodup := hnd
    obtain ⟨nd1, nd2, nd3⟩ := List.nodup_append.1 hnd'
    have hlt1 : ∀ x ∈ t.regs, x < s.g.re := fun x hx =>
      hlt x (by rw [List.flatMap_cons]; exact List.mem_append_left _ hx)
    have hlt2 : ∀ x ∈ T.flatMap Wst.regs, x < s.g.re := fun x hx =>
      hlt x (by rw [List.flatMap_cons]; exact List.mem_append_right _ hx)
    have hnc1 : ∀ x ∈ t.regs, HoonMap.get s.g.cond x = none := fun x hx =>
      hnc x (by rw [List.flatMap_cons]; exact List.mem_append_left _ hx)
    have hnc2 : ∀ x ∈ T.flatMap Wst.regs, HoonMap.get s.g.cond x = none := fun x hx =>
      hnc x (by rw [List.flatMap_cons]; exact List.mem_append_right _ hx)
    have hN1 : ∀ x ∈ t.regs, NoDef s x := fun x hx =>
      hN x (by rw [List.flatMap_cons]; exact List.mem_append_left _ hx)
    have hN2 : ∀ x ∈ T.flatMap Wst.regs, NoDef s x := fun x hx =>
      hN x (by rw [List.flatMap_cons]; exact List.mem_append_right _ hx)
    have hlabs' : (t.o :: T.map (·.o)).Nodup := hlabs
    obtain ⟨hl1, hl2⟩ := List.nodup_cons.1 hlabs'
    have key : ∀ (s1 : GenSf TM), SplW s1 s' T → StOK s1 → s1.g.cond = s.g.cond → s.g.bo ≤ s1.g.bo →
        s.g.re ≤ s1.g.re → s1.soft = s.soft →
        (∀ l, l < s.g.bo → l ≠ t.o → HoonMap.get s1.sofp l = HoonMap.get s.sofp l) →
        (∀ x ∈ T.flatMap Wst.regs, NoDef s1 x) → RecW s1 → RecW s' := by
      intro s1 rest hok1 hc1 hb1 hr1 hso1 hsp hNs hW1
      exact SplW.recW T rest hok1 nd2 (fun x hx => Nat.lt_of_lt_of_le (hlt2 x hx) hr1)
        (fun x hx => by rw [hc1]; exact hnc2 x hx)
        (fun t' ht' => Nat.lt_of_lt_of_le (hT t' (List.mem_cons_of_mem _ ht')) hb1) hl2
        (fun t' ht' hs => hpc t' (List.mem_cons_of_mem _ ht') (by
          rw [← hsp t'.o (hT t' (List.mem_cons_of_mem _ ht'))
            (fun e => hl1 (by rw [← e]; exact List.mem_map.2 ⟨t', ht', rfl⟩))]
          exact hs))
        (fun t' ht' o' c hc => hPl t' (List.mem_cons_of_mem _ ht') o' c (by rw [← hso1]; exact hc))
        (fun t' ht' => by rw [hso1]; exact hNb t' (List.mem_cons_of_mem _ ht'))
        hNs hW1
    cases M with
    | @blk _ _ gb o sur sh st hs ts _ hn step hh ht rest =>
      have hts := hNb (⟨o, sur, hs, ts⟩ : Wst) (by simp)
      obtain ⟨hok1, hcd, hbo, hre, hrg, hstp⟩ := split_step_nodef hok step nd1 hlt1 hnc1
        hts (hPl (⟨o, sur, hs, ts⟩ : Wst) (by simp))
      exact key ⟨gb, s.soft, s.sofp⟩ rest hok1 hcd (Nat.le_of_eq hbo.symm) hre rfl (fun _ _ _ => rfl)
        (fun x hx => hstp x (hN2 x hx) (fun hxt => (nd3 x hxt x hx rfl).elim))
        (split_step_recW hok step nd1 hlt1 hnc1 hts hW)
    | @lab _ s1 _ e bh bt _ hl step rest =>
      have hnl : noLax e.sure.ned = true :=
        hpc (⟨e.o, e.sure, entKeys bh, entKeys bt⟩ : Wst) (by simp) hl
      obtain ⟨p, hp, hok1, hso, hcd, hbo, hre, _, hsp, _, _, _, hrg, _, _, _⟩ :=
        softSplit_st step hok hnl nd1 hlt1 hnc1
      exact key s1 rest hok1 hcd hbo hre hso hsp
        (fun x hx => softSplit_nodef step hok hnl nd1 hlt1 hnc1 (hN2 x hx)
          (fun hxt => (nd3 x hxt x hx rfl).elim))
        (softSplit_recW step hok hnl nd1 hlt1 hnc1 hN1 hW)

/-- What the walks of `+split` and `+into` ask beside `walk_hyps`, for (REC-W): no label of the walk is the
block of a bond, and the registers of the walk are those of the goal's need. -/
theorem walk_hyps_rec {s : GenSf TM} {nex : NextL LS} {T : List Wst} (T0 : List Wst)
    {hs ts : List (Nat × Sure LS)} (hT0 : T0 = (⟨s.g.bo, nex.laz.sure, hs, ts⟩ : Wst) :: T)
    (hok : StOK s) (G : GoalN s nex.laz nex.th)
    (k1 : T.map (fun t => (t.o, t.sur)) = entKeys nex.laz.ents) :
    (∀ t ∈ T0, HoonMap.get (hopS s nex.th).soft t.o = none) ∧
    (∀ x ∈ T0.flatMap Wst.regs, NoDef (hopS s nex.th) x) := by
  subst hT0
  have hTk : ∀ t ∈ T, ∃ e ∈ nex.laz.ents, e.o = t.o ∧ e.sure = t.sur := fun t ht => by
    have hm : (t.o, t.sur) ∈ entKeys nex.laz.ents := by rw [← k1]; exact List.mem_map.2 ⟨t, ht, rfl⟩
    obtain ⟨e, he, hee⟩ := List.mem_map.1 hm
    exact ⟨e, he, congrArg Prod.fst hee, congrArg Prod.snd hee⟩
  have hTq : ∀ t ∈ T, (⟨t.o, t.sur, A 0, whole⟩ : Req) ∈ entries (A 0) nex.laz whole := fun t ht => by
    obtain ⟨e, he, h1, h2⟩ := hTk t ht
    rw [← h1, ← h2]; exact List.mem_map.2 ⟨e, he, rfl⟩
  have hTr : ((⟨s.g.bo, nex.laz.sure, hs, ts⟩ : Wst) :: T).flatMap Wst.regs = lazyRegs nex.laz := by
    rw [lazyRegs_eq, entries_keys, ← k1, List.flatMap_cons]
    congr 1
    unfold regsOf
    rw [List.map_map, List.flatMap_map]
    rfl
  refine ⟨fun t ht => ?_, fun x hx => ?_⟩
  · rcases List.mem_cons.1 ht with rfl | ht
    · exact hok.soft_none (Nat.le_refl _)
    · exact EntAt.soft_none hok (G.ent _ (hTq t ht))
  · exact (G.once x (by rw [← hTr]; exact hx)).emit ⟨[], [], Termin.hop nex.th⟩ (by simp [Opt.blockDefs])

/-- **(REC-W) across `+split`** toward a goal whose entries are in the class `ShQ`. -/
theorem split_recW {s s' : GenSf TM} {nex : NextL LS} {hed tel : Lazy LS} {o : Nat}
    (h : splitLS nex s = some ((hed, tel, o), s')) (hok : StOK s) (G : GoalN s nex.laz nex.th)
    (hlax : laxOK nex.laz = true) (hkeys : KeysOK nex.laz)
    (hSh : ∀ q ∈ entries (A 0) nex.laz whole, ShQ s q) (hW : RecW s) : RecW s' := by
  obtain ⟨rfl, T, M, k1, _, _⟩ := splitLS_splW h hok
  obtain ⟨hok1, a1, a2, a3, a4, a5, a6, a7, a8⟩ := walk_hyps _ rfl hok G hlax hkeys hSh k1
  obtain ⟨b1, b3⟩ := walk_hyps_rec _ rfl hok G k1
  refine SplW.recW _ M hok1 a2 a3 a4 (fun t ht => (a5 t ht).1) a6 (fun t ht hs => ?_) a8 b1 b3
    (hW.frame rfl (BFr.emit hok _))
  obtain ⟨p, hp⟩ := isSome_get hs
  obtain ⟨c0, hc0⟩ := isSome_get (hok1.sofp t.o p hp)
  exact (a7 t ht p c0 hp hc0).2

/-- **(REC-W) across one step of `+into` at a block** that is no block of a bond. -/
theorem into_step_recW {s : GenSf TM} {gb : Gen TM} {axe o : Nat} {sur sd sr : Sure LS} (hok : StOK s)
    (hs : intoSure axe sur o s.g = some ((sd, sr), gb))
    (hnd : (flattenNeed sur.ned).Nodup) (hlt : ∀ x ∈ flattenNeed sur.ned, x < s.g.re)
    (hnc : ∀ x ∈ flattenNeed sur.ned, HoonMap.get s.g.cond x = none)
    (hts : HoonMap.get s.soft o = none) (hW : RecW s) : RecW ⟨gb, s.soft, s.sofp⟩ := by
  obtain ⟨lr, hl, hlr, hn⟩ := intoSure_some hs
  obtain ⟨_, sibs, C, Mu, I, enr, P0⟩ := intoNeed_specL hn hok.nodrop hnd hlt
  obtain ⟨_, _, hregn0, hKf, _⟩ := I.facts hnd hlt
  have P : Prep (at1 o (C ++ Mu)) s.g gb := P0
  have hcK : ∀ x, ∀ p ∈ at1 o (C ++ Mu) x, p ∈ C ++ Mu := fun x p hp => by
    unfold at1 at hp
    by_cases hx : x = o
    · rw [if_pos hx] at hp; exact hp
    · rw [if_neg hx] at hp; cases hp
  have hunp := unpM_prep P (fun x p hp y hy => by
    rcases ((hKf p (hcK x p hp)).2 y hy).2 with h | h
    · exact hnc y h
    · exact cond_none_of_ge hok h)
  refine hW.prepU (s' := ⟨gb, s.soft, s.sofp⟩) rfl (at1 o (C ++ Mu)) hunp (fun o' c hc p hp => ?_)
  unfold at1 at hp
  rw [if_neg (fun e => by rw [e, hts] at hc; cases hc)] at hp
  cases hp

set_option maxHeartbeats 800000 in
/-- **(REC-W) across `+soft-into`**: the ops that it puts in front of the block of the bond write registers of
the need of the entry, which nothing wrote, and new registers. -/
theorem softInto_recW {e : LazyEnt LS} {axe : Nat} {s s' : GenSf TM} {bh bt : List (LazyEnt LS)}
    (h : softInto e axe s = some ((bh, bt), s')) (hok : StOK s) (hnl : noLax e.sure.ned = true)
    (hnd : (flattenNeed e.sure.ned).Nodup) (hreg : ∀ r ∈ flattenNeed e.sure.ned, r < s.g.re)
    (hnc : ∀ r ∈ flattenNeed e.sure.ned, HoonMap.get s.g.cond r = none)
    (hN : ∀ r ∈ flattenNeed e.sure.ned, NoDef s r) (hW : RecW s) : RecW s' := by
  haveI : Formalization.SkaModel.Comp.LibAt Formalization.SkaModel.Comp.libRow := ⟨⟩
  obtain ⟨p, g1, K, Lf, hg, ha, hprep, hmk, hPl, hperm, hK, hLf, hcut, hcrash, hNP, nd, sibs, I, hLn⟩ :=
    softInto_gate h hok hnl hnd hreg
  obtain ⟨hok', hsoft, hgg, hle, hgone, hkeep, hnew, hents, hndl, hsure⟩ :=
    mk_ok hok hg hprep (fun q hq x hx => (hK q hq x hx).1) I.pure hmk hPl hperm
  have hunp1 : unpM s'.g = unpM g1 := by rw [hgg]; rfl
  have hu := unpM_prep hprep (fun z q hq y hy => by
      by_cases hz : z = p.o
      · rw [if_pos hz] at hq
        rcases (hK q hq y hy).2 with h2 | h2
        · exact hnc y h2
        · exact cond_none_of_ge hok h2
      · rw [if_neg hz] at hq; cases hq)
  refine hW.prepU hsoft (fun z => if z = p.o then K else []) (fun o' => by rw [hunp1]; exact hu o')
    (fun o' c hc q hq d hd => ?_)
  have hqK : q ∈ K := by
    by_cases hz : o' = p.o
    · rw [if_pos hz] at hq; exact hq
    · rw [if_neg hz] at hq; cases hq
  rcases (I.dfs hnd hreg hnl q hqK d hd).1 with h1 | h1
  · exact hN d h1
  · exact NoDef.of_ge hok h1

set_option maxHeartbeats 1600000 in
/-- **(REC-W) across a walk of `+into`**, when nothing wrote the registers of the needs of the walk ((ONCE)). -/
theorem IntW.recW {axe : Nat} : ∀ (T : List Wst) {s s' : GenSf TM}, IntW axe s s' T → StOK s →
    (T.flatMap Wst.regs).Nodup → (∀ x ∈ T.flatMap Wst.regs, x < s.g.re) →
    (∀ x ∈ T.flatMap Wst.regs, HoonMap.get s.g.cond x = none) →
    (∀ t ∈ T, t.o < s.g.bo) → (T.map (·.o)).Nodup →
    (∀ t ∈ T, (HoonMap.get s.sofp t.o).isSome = true → noLax t.sur.ned = true) →
    (∀ t ∈ T, ∀ o' c, HoonMap.get s.soft o' = some c → c.plain ≠ t.o ∧ c.last ≠ t.o) →
    (∀ t ∈ T, HoonMap.get s.soft t.o = none) →
    (∀ x ∈ T.flatMap Wst.regs, NoDef s x) → RecW s → RecW s'
  | [], s, s', M, _, _, _, _, _, _, _, _, _, _, hW => by
    cases M
    exact hW
  | t :: T, s, s', M, hok, hnd, hlt, hnc, hT, hlabs, hpc, hPl, hNb, hN, hW => by
    have hnd' : (t.regs ++ T.flatMap Wst.regs).Nodup := hnd
    obtain ⟨nd1, nd2, nd3⟩ := List.nodup_append.1 hnd'
    have hlt1 : ∀ x ∈ t.regs, x < s.g.re := fun x hx =>
      hlt x (by rw [List.flatMap_cons]; exact List.mem_append_left _ hx)
    have hlt2 : ∀ x ∈ T.flatMap Wst.regs, x < s.g.re := fun x hx =>
      hlt x (by rw [List.flatMap_cons]; exact List.mem_append_right _ hx)
    have hnc1 : ∀ x ∈ t.regs, HoonMap.get s.g.cond x = none := fun x hx =>
      hnc x (by rw [List.flatMap_cons]; exact List.mem_append_left _ hx)
    have hnc2 : ∀ x ∈ T.flatMap Wst.regs, HoonMap.get s.g.cond x = none := fun x hx =>
      hnc x (by rw [List.flatMap_cons]; exact List.mem_append_right _ hx)
    have hN1 : ∀ x ∈ t.regs, NoDef s x := fun x hx =>
      hN x (by rw [List.flatMap_cons]; exact List.mem_append_left _ hx)
    have hN2 : ∀ x ∈ T.flatMap Wst.regs, NoDef s x := fun x hx =>
      hN x (by rw [List.flatMap_cons]; exact List.mem_append_right _ hx)
    have hlabs' : (t.o :: T.map (·.o)).Nodup := hlabs
    obtain ⟨hl1, hl2⟩ := List.nodup_cons.1 hlabs'
    have key : ∀ (s1 : GenSf TM), IntW axe s1 s' T → StOK s1 → s1.g.cond = s.g.cond → s.g.bo ≤ s1.g.bo →
        s.g.re ≤ s1.g.re → s1.soft = s.soft →
        (∀ l, l < s.g.bo → l ≠ t.o → HoonMap.get s1.sofp l = HoonMap.get s.sofp l) →
        (∀ x ∈ T.flatMap Wst.regs, NoDef s1 x) → RecW s1 → RecW s' := by
      intro s1 rest hok1 hc1 hb1 hr1 hso1 hsp hNs hW1
      exact IntW.recW T rest hok1 nd2 (fun x hx => Nat.lt_of_lt_of_le (hlt2 x hx) hr1)
        (fun x hx => by rw [hc1]; exact hnc2 x hx)
        (fun t' ht' => Nat.lt_of_lt_of_le (hT t' (List.mem_cons_of_mem _ ht')) hb1) hl2
        (fun t' ht' hs => hpc t' (List.mem_cons_of_mem _ ht') (by
          rw [← hsp t'.o (hT t' (List.mem_cons_of_mem _ ht'))
            (fun e => hl1 (by rw [← e]; exact List.mem_map.2 ⟨t', ht', rfl⟩))]
          exact hs))
        (fun t' ht' o' c hc => hPl t' (List.mem_cons_of_mem _ ht') o' c (by rw [← hso1]; exact hc))
        (fun t' ht' => by rw [hso1]; exact hNb t' (List.mem_cons_of_mem _ ht'))
        hNs hW1
    cases M with
    | @blk _ _ gb o sur sh st hs ts _ hn step hh ht rest =>
      have hts := hNb (⟨o, sur, hs, ts⟩ : Wst) (by simp)
      obtain ⟨hok1, hcd, hbo, hre, hrg, hstp⟩ := into_step_nodef hok step nd1 hlt1 hnc1
        hts (hPl (⟨o, sur, hs, ts⟩ : Wst) (by simp))
      exact key ⟨gb, s.soft, s.sofp⟩ rest hok1 hcd (Nat.le_of_eq hbo.symm) hre rfl (fun _ _ _ => rfl)
        (fun x hx => hstp x (hN2 x hx) (Or.inr (Or.inl ⟨hlt2 x hx, fun hxt => nd3 x hxt x hx rfl⟩)))
        (into_step_recW hok step nd1 hlt1 hnc1 hts hW)
    | @lab _ s1 _ e bh bt _ hl step rest =>
      have hnl : noLax e.sure.ned = true :=
        hpc (⟨e.o, e.sure, entKeys bh, entKeys bt⟩ : Wst) (by simp) hl
      obtain ⟨p, hp, hok1, hso, hcd, hbo, hre, _, hsp, _, _, _, hrg, _, _, _⟩ :=
        softInto_st step hok hnl nd1 hlt1 hnc1
      exact key s1 rest hok1 hcd hbo hre hso hsp
        (fun x hx => softInto_nodef step hok hnl nd1 hlt1 hnc1 (hN2 x hx)
          (Or.inr (Or.inl ⟨hlt2 x hx, fun hxt => nd3 x hxt x hx rfl⟩)))
        (softInto_recW step hok hnl nd1 hlt1 hnc1 hN1 hW)

/-- **(REC-W) across `+into`** toward a goal whose entries are in the class `ShQ`. -/
theorem into_recW {axe : Nat} {s s' : GenSf TM} {nex : NextL LS} {hed tel : Lazy LS} {o : Nat}
    (h : intoLS nex axe s = some ((hed, tel, o), s')) (hok : StOK s) (G : GoalN s nex.laz nex.th)
    (hlax : laxOK nex.laz = true) (hkeys : KeysOK nex.laz)
    (hSh : ∀ q ∈ entries (A 0) nex.laz whole, ShQ s q) (hW : RecW s) : RecW s' := by
  obtain ⟨rfl, T, M, k1, _, _⟩ := intoLS_intW h hok
  obtain ⟨hok1, a1, a2, a3, a4, a5, a6, a7, a8⟩ := walk_hyps _ rfl hok G hlax hkeys hSh k1
  obtain ⟨b1, b3⟩ := walk_hyps_rec _ rfl hok G k1
  refine IntW.recW _ M hok1 a2 a3 a4 (fun t ht => (a5 t ht).1) a6 (fun t ht hs => ?_) a8 b1 b3
    (hW.frame rfl (BFr.emit hok _))
  obtain ⟨p, hp⟩ := isSome_get hs
  obtain ⟨c0, hc0⟩ := isSome_get (hok1.sofp t.o p hp)
  exact (a7 t ht p c0 hp hc0).2

/-- **The frame of (BOND-POS) and (REC-W) of `+split`** toward a goal whose entries are in the class `ShQ`
(the carrier of the fortieth run: `split_bkp` of `RunBondEnt.lean` with `split_recW`). -/
theorem split_bk {s s' : GenSf TM} {nex : NextL LS} {hed tel : Lazy LS} {o : Nat}
    (h : splitLS nex s = some ((hed, tel, o), s')) (hok : StOK s) (G : GoalN s nex.laz nex.th)
    (hlax : laxOK nex.laz = true) (hkeys : KeysOK nex.laz)
    (hSh : ∀ q ∈ entries (A 0) nex.laz whole, ShQ s q) : BK s s' :=
  BK.mk (split_bkp h hok G hlax hkeys hSh) (split_recW h hok G hlax hkeys hSh)

/-- **The frame of (BOND-POS) and (REC-W) of `+into`** toward a goal whose entries are in the class `ShQ`. -/
theorem into_bk {axe : Nat} {s s' : GenSf TM} {nex : NextL LS} {hed tel : Lazy LS} {o : Nat}
    (h : intoLS nex axe s = some ((hed, tel, o), s')) (hok : StOK s) (G : GoalN s nex.laz nex.th)
    (hlax : laxOK nex.laz = true) (hkeys : KeysOK nex.laz)
    (hSh : ∀ q ∈ entries (A 0) nex.laz whole, ShQ s q) : BK s s' :=
  BK.mk (into_bkp h hok G hlax hkeys hSh) (into_recW h hok G hlax hkeys hSh)

end Formalization.SkaModel.RunSpec

open Formalization.SkaModel.RunSpec in
#print axioms RecW.prepU
open Formalization.SkaModel.RunSpec in
#print axioms SplW.recW
open Formalization.SkaModel.RunSpec in
#print axioms split_recW
open Formalization.SkaModel.RunSpec in
#print axioms IntW.recW
open Formalization.SkaModel.RunSpec in
#print axioms into_recW
open Formalization.SkaModel.RunSpec in
#print axioms split_bk
open Formalization.SkaModel.RunSpec in
#print axioms into_bk
