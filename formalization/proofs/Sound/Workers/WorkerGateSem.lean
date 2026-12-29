import proofs.Sound.Workers.WorkerLoopSem
import proofs.Sound.Compile.FinCoWalk

namespace Formalization.SkaModel.RunSpec
open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy Worker

variable {libS : Lib} [LibAt libS]
set_option maxHeartbeats 2200000
set_option maxRecDepth 8000

theorem workerGate_sem (N : Nat) (nedF : Need) (less : Cape) (d subj : Noun) (hcn : capeNorm less = true)
    (hfit : FitsCape less d subj) (H : Complete (needToOrd nedF)) (o : Nat) (sur : Sure LS)
    (g g' : Comp.Gen TM) (hlf : laxFlat sur.ned = true)
    (h : workerGate nedF less o sur g = some ((),g')) (hJ : CoJ N nedF g)
    (hw : WalkPre N g [⟨o,sur,subj,whole⟩]) :
    ∃ F K, Prep (at1 o K) g g' ∧ ∀ x, OpsSem N (fun m => Holds nedF subj m)
      (((at1 o K) x).map (renPole (unproxy g.cond))) ([(⟨o,sur,subj,F⟩ : Req)].filter (·.o == x)) := by
  unfold workerGate at h
  obtain ⟨lok, g0, h0, h⟩ := bindC_some h
  have h0' : coerceLok sur.lok less nedF = some lok ∧ g0 = g := by
    have h0'' : (coerceLok sur.lok less nedF).map (fun l => (l, g)) = some (lok, g0) := h0
    cases e : coerceLok sur.lok less nedF with
    | none => rw [e] at h0''; cases h0''
    | some l => rw [e] at h0''; cases h0''; exact ⟨rfl, rfl⟩
  obtain ⟨hlok, e0⟩ := h0'
  rw [e0] at h
  have hnd : (flattenNeed sur.ned).Nodup := by simpa [regsOf] using hw.nodup
  have hin : ∀ x ∈ flattenNeed sur.ned, x ∈ regsOf [(⟨o, sur, subj, whole⟩ : Req)] := fun x hx => by
    simp [regsOf, hx]
  have hsl : ∀ x ∈ flattenNeed sur.ned, x < N := fun x hx => hw.lt x (hin x hx)
  -- `+lax-open`: the opened need and the ops of `+lax-parts`
  have hopen := laxOpen_sem nedF sur.ned (looks lok) hlf hnd
  have hsubO := laxOpen_sub nedF sur.ned (looks lok)
  cases hop : laxOpen nedF sur.ned (looks lok) with
  | mk opn pre =>
  rw [hop] at h hopen hsubO
  dsimp only at h hopen hsubO
  obtain ⟨hlfO, hpreR, hfitO, hpreS⟩ := hopen
  obtain ⟨⟨ned', lop0⟩, g1, h1, h⟩ := bindC_some h
  dsimp only at h
  obtain ⟨ua, g2, h2, h3⟩ := bindC_some h
  obtain ⟨hg1, hre1, hnd', hreg'0, hlreg0, hfitL, X, _, hsem⟩ :=
    sureRequireLook_sem (⟨opn, lok⟩ : Sure LS) g g1 ned' lop0 h1 (List.Nodup.sublist hsubO hnd)
      (fun x hx => Nat.lt_of_lt_of_le (hsl x (hsubO.subset hx)) hw.re)
  have hreg' : ∀ x ∈ flattenNeed ned', x ∈ flattenNeed sur.ned ∨ (g.re ≤ x ∧ x < g1.re) := fun x hx =>
    (hreg'0 x hx).imp (fun h' => hsubO.subset h') id
  have hlf' : laxFlat ned' = true := sureRequireLook_laxFlat (sur := ⟨opn, lok⟩) h1 hlfO
  -- the ops in front of the block: those of `+lax-parts`, then those of the looks
  have hlop : ∃ lop, lop = pre ++ lop0 := ⟨_, rfl⟩
  obtain ⟨lop, elop⟩ := hlop
  rw [← elop] at h2
  have hlreg : ∀ p ∈ lop, ∀ x ∈ Opt.poleRegs p, x ∈ flattenNeed sur.ned ∨ (g.re ≤ x ∧ x < g1.re) := by
    intro p hp x hx
    rw [elop] at hp
    rcases List.mem_append.1 hp with hp | hp
    · obtain ⟨n, d, rfl, hd, _⟩ := hpreR p hp
      simp only [Opt.poleRegs, List.mem_singleton] at hx
      subst hx
      exact Or.inl hd
    · exact (hlreg0 p hp x hx).imp (fun h' => hsubO.subset h') id
  have hd1 : g1.drop = false := by rw [hg1]; exact hw.drop
  have hc1 : g1.cond = g.cond := by rw [hg1]
  have hP1 := prep_addOps g1 g2 o lop hd1 h2
  have hd2 : g2.drop = false := by rw [hP1.rest]; exact hd1
  have hre2 : g1.re ≤ g2.re := hP1.re_le
  have hnone : ∀ x, g.re ≤ x → HoonMap.get g.cond x = none := by
    intro x hx
    cases e : HoonMap.get g.cond x with
    | none => rfl
    | some v => have := hw.ck x v e; omega
  have ufix : ∀ x, HoonMap.get g.cond x = none → unproxy g.cond x = x := fun x hn => by simp [unproxy, hn]
  -- the registers of the need returned
  have hned : ∀ x ∈ flattenNeed ned', x < g1.re ∧ HoonMap.get g.cond x = none ∧ x ∉ flattenNeed nedF := by
    intro x hx
    rcases hreg' x hx with h' | h'
    · have := hsl x h'
      exact ⟨by have := hw.re; omega, hw.nc x (hin x h'), fun e => by have := (hJ x e).1; omega⟩
    · exact ⟨h'.2, hnone x h'.1, fun e => by have := (hJ x e).2.1; omega⟩
  have hI : SureIn (unproxy g.cond) g2 none nedF ned' :=
    ⟨hd2, hnd', fun y hy => Nat.lt_of_lt_of_le (hned y hy).1 hre2,
      fun y hy => ⟨by have := (hJ y hy).2.1; omega, fun e => (hned y e).2.2 hy, ufix y (hJ y hy).2.2⟩,
      (fun u' hu' => by cases hu'), fun y hy => ufix y (hned y hy).2.1,
      fun y hy => ufix y (hnone y (by omega)), hlf'⟩
  obtain ⟨K, k, sK⟩ := workerLoopG_sem o (formParts (partFlags (formSource nedF ned') ned')) (unproxy g.cond) nedF 1 ned' g2 g' h3
    hI H (formFor_exists (formSource nedF ned') ned' hnd')
  obtain ⟨hPK, hKr, hKd⟩ := k
  have hre3 : g2.re ≤ g'.re := hPK.re_le
  have hPre : Prep (fun _ => []) g g1 := by rw [hg1]; exact Prep.re g _ hre1
  have hP2 : Prep (at1 o (K ++ lop)) g g' := ((hPre.trans hP1).trans hPK).of_eq (fun x => by
    simp only [at1]; split <;> simp)
  have hlopr : ∀ p ∈ lop, ∀ x ∈ Opt.poleRegs p, x < g1.re ∧ HoonMap.get g.cond x = none ∧ x ∉ flattenNeed nedF := by
    intro p hp x hx
    rcases hlreg p hp x hx with h' | h'
    · have := hsl x h'
      exact ⟨by have := hw.re; omega, hw.nc x (hin x h'), fun e => by have := (hJ x e).1; omega⟩
    · exact ⟨h'.2, hnone x h'.1, fun e => by have := (hJ x e).2.1; omega⟩
  have hlfix : lop.map (renPole (unproxy g.cond)) = lop := map_ren_id (fun p hp x hx => ufix x (hlopr p hp x hx).2.1)
  -- the form of the entry: the parts that `+lax-open` opened come in parts
  have hFE : ∃ F : Form, F = ⟨fun y => (turnF (formParts (partFlags (formSource nedF ned') ned')) X).isWhole y &&
      decide (y ∈ flattenNeed opn), fun _ => A 0⟩ := ⟨_, rfl⟩
  obtain ⟨F, eF⟩ := hFE
  have hFo : ∀ (v : Noun) (m : Regs), fillNeed F opn v m = fillNeed (turnF (formParts (partFlags (formSource nedF ned') ned')) X) opn v m :=
    fun v m => fillNeed_congr _ _ opn v m (fun y hy => by
      rw [eF]
      refine ⟨by simp [hy], ?_⟩
      simp only [turnF, formParts]
      split <;> rfl)
  have hFt : ∀ y ∈ flattenNeed sur.ned, y ∉ flattenNeed opn → F.isWhole y = false ∧ F.rest y = A 0 :=
    fun y _ hy => by rw [eF]; exact ⟨by simp [hy], rfl⟩
  have hopenReq : ∀ (x : Nat) (m : Regs), fits nedF subj = true →
      fillReq m ⟨x, ⟨sur.ned, lok⟩, subj, F⟩ =
        (fillReq m ⟨x, ⟨opn, lok⟩, subj, turnF (formParts (partFlags (formSource nedF ned') ned')) X⟩).bind (lopS pre) := by
    intro x m hft
    simp only [fillReq]
    split
    · rw [hpreS F hFt subj m hft, hFo]
    · rfl
  refine ⟨F, K ++ lop, hP2, ?_⟩
  · intro x
    by_cases hxo : x = o
    case neg =>
      have e : at1 o (K ++ lop) x = [] := by simp [at1, hxo]
      rw [e]
      exact opsSem_other (q := ⟨o, sur, subj, _⟩) hxo
    subst hxo
    have e : at1 x (K ++ lop) x = K ++ lop := by simp [at1]
    rw [e, filter_cons_eq (⟨x, sur, subj, _⟩ : Req) [], List.map_append, hlfix]
    have hlk : ∀ (m : Regs) (f : Form), fits nedF subj = true →
        fillReq m ⟨x, sur, subj, f⟩ = fillReq m ⟨x, ⟨sur.ned, lok⟩, subj, f⟩ := fun m f hft =>
      fillReq_lok (coerceLok_looks hlok d subj hcn hfit hft)
    refine opsSem_of_sdo (q := ⟨x, sur, subj, _⟩) (nd := nedF) (ned' := ned')
      (f := formParts (partFlags (formSource nedF ned') ned'))
      ((sK subj).weaken (Nat.le_refl _) (fun m hm => ⟨hm, fun u' hu' => by cases hu'⟩))
      (by have := hw.re; omega)
      (fun y hy => ⟨by have := (hJ y hy).2.1; omega, fun e => (hned y e).2.2 hy⟩)
      (fun p hp y hy => ⟨by have := (hlopr p hp y hy).1; omega, (hlopr p hp y hy).2.2⟩)
      (fun m m' hp => ?_) (fun m m' hA hp => ?_)
    · show (fillNeed _ ned' subj m').isSome = (fillReq m ⟨x, sur, subj, _⟩).isSome
      rw [hlk m _ (Holds.fits nedF subj m' hp), hfitL x _ whole subj m m']
      simp only [fillReq]
      split
      · rw [fillNeed_isSome, fillNeed_isSome, hfitO subj (Holds.fits nedF subj m' hp)]
      · rfl
    · show FRel N (fillReq m ⟨x, sur, subj, _⟩) _
      rw [hlk m _ (Holds.fits nedF subj m' hp), hopenReq x m (Holds.fits nedF subj m' hp), elop, bind_lopS_append]
      have hcm : ((fillNeed (formParts (partFlags (formSource nedF ned') ned')) ned' subj m').bind (lopS pre)).bind (lopS lop0) =
          ((fillNeed (formParts (partFlags (formSource nedF ned') ned')) ned' subj m').bind (lopS lop0)).bind (lopS pre) := by
        cases fillNeed (formParts (partFlags (formSource nedF ned') ned')) ned' subj m' with
        | none => rfl
        | some m1 =>
          simp only [Option.bind_some]
          refine lopS_imm_comm lop0 pre m1 (fun p hp' => ?_)
          obtain ⟨n, d, e, hd, hdo⟩ := hpreR p hp'
          refine ⟨n, d, e, fun q hq hx => ?_⟩
          rcases hlreg0 q hq d hx with h' | h'
          · exact hdo h'
          · have := hsl d hd
            have := hw.re
            omega
      rw [hcm]
      refine FRel.lopS pre (fun p hp' y hy => ?_) (hsem N hw.re x _ subj m m' hA)
      obtain ⟨n, d, rfl, hd, _⟩ := hpreR p hp'
      simp only [Opt.poleRegs, List.mem_singleton] at hy
      subst hy
      exact hsl y hd

theorem worker_regular {N : Nat} {nedF : Need} {less : Cape} {d subj : Noun} {o : Nat} {su : Sure LS}
    {s s' : GenSf TM} (hcn : capeNorm less = true) (hfc : FitsCape less d subj)
    (H : Complete (needToOrd nedF)) (h : workerSureS nedF o su less s = some ((), s'))
    (hJ : CoJ N nedF s.g) (hw : WalkPre N s.g [⟨o, su, subj, whole⟩])
    (hp : HoonMap.get s.sofp o = none) (hs : HoonMap.get s.soft o = none)
    (hlf : laxFlat su.ned = true) :
    ∃ fe K KB R, WkC N (fun a => Holds nedF subj a) (fun x => x ∈ flattenNeed nedF) s s'
      [⟨o, su, subj, fe⟩] K KB R := by
  obtain ⟨g', hg, rfl⟩ := workerSureS_block hp h
  obtain ⟨fe, K, hwk, hsem⟩ := workerGate_sem N nedF less d subj hcn hfc H o su s.g g' hlf hg hJ hw
  have hc : g'.cond = s.g.cond := by rw [hwk.rest]
  refine ⟨fe, at1 o K, fun _ => [], fun _ => [], ?_, fun _ => by simp [hc], rfl, fun x => ?_,
    fun x _ _ => hsem x, fun x e he m _ => ?_, fun _ _ h => h,
    fun _ z hz => (by cases hz), fun _ z hz => (by cases hz), fun x e he => ?_⟩
  · change Prep (at1 o K) s.g { g' with cond := s.g.cond }
    rw [← hc]; exact hwk
  · show HoonMap.get s.soft x = _
    cases HoonMap.get s.soft x <;> rfl
  · have hxo : x ≠ o := by rintro rfl; rw [hs] at he; cases he
    have eK : at1 o K x = [] := by simp [at1, hxo]
    rw [eK]; exact Writes.nil _
  · have hb : atBond s x ⟨o, su, subj, fe⟩ = false := by simp [atBond, hp]
    refine ⟨[], by rw [pend_one, hb]; simp, fun q' hq' => (by cases hq'), fun u m _ _ =>
      ⟨[], rfl, fun x hx => (by obtain ⟨t, ht, _⟩ := hx; cases ht), CutRel.same _ _⟩⟩
