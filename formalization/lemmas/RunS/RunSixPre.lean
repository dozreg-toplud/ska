import lemmas.RunS.RunCopy

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # What the case `[%6 p q r]` under a goal without a need uses, besides `+copy` and `+past-fork`
(track RN1, 2026-12-10)

* `Run_hop_need`: `Run_hop` of `RunLawA.lean` where the requests at the hop block are the sure part of a need and
  the sure parts of the riders: the run is `RunNex` of that need with the riders, as (RUN) has it.
* The steps of the model that the case threads: `bind_some` (one step of `CMS`), `setTag_eq`, `liftO_eq`.
* Small facts: `hinted_six`, `tbind_isSome`, `unpM_lt`.
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}
variable {ans : CallAns}
variable {gul : Noun}

/-- **A hop block in front of a need.**  The state `s'` has at `o` an empty hop to the block `t` of `s`; the
requests at `o` are requests that do nothing, the sure part of the need `laz`, and the sure parts of the riders;
the requests at `t` are the entries of `laz` there, requests `M`, the entries of the riders there, and those of
the other frames `F`.  Then the run from `o` is the run of `s` from `t` under the requests of `laz` at `t` and of
the riders at `t`, as (RUN) writes them (with requests `MID` between that do at `t` what `M` does), the other
frames holding `F`.  The riders are apart from each other, and their sure parts from the entries of `laz` and
from `M`. -/
theorem RunS_hop_need {s s' : GenSf TM}
    (hok : StOK s)
    (hfr : ∀ o, o < s.g.bo → HoonMap.get (unpM s'.g) o = HoonMap.get (unpM s.g) o)
    (o t : Nat) (b : Blob) (ho : HoonMap.get (unpM s'.g) o = some ⟨[], [], Termin.hop ⟨[], t⟩⟩)
    (hso : HoonMap.get s'.soft o = none)
    (hb : HoonMap.get (unpM s.g) t = some b) (hpar : b.par = [])
    (w : World σ) (F : List Req) (subj : Noun) (f : Form) (laz : Lazy LS) (rs : List Rider)
    (rq' MID pre M : List Req) (q : Req)
    (hi : (rq' ++ w.frames).filter (·.o == o) = pre ++ (q :: ridersS o rs))
    (hpre : ∀ x ∈ pre, ∀ m, fillReq m x = some m)
    (hq : ∀ m, fillReq m q = fillReq m ⟨t, laz.sure, subj, f⟩)
    (hii : (rq' ++ w.frames).filter (·.o == t) = (entries subj laz f).filter (·.o == t) ++
      (M ++ ((ridersE rs).filter (·.o == t) ++ F.filter (·.o == t))))
    (hM : ∀ m, fills m (MID.filter (·.o == t)) = fills m M)
    (hpw : RidersApart rs)
    (hap : ∀ r ∈ rs, ∀ e ∈ (entries subj laz f).filter (·.o == t) ++ M, ∀ x ∈ flattenNeed r.1.sure.ned,
      x ∉ flattenNeed e.sur.ned)
    (hiii : ∀ x, x < s.g.bo → x ≠ t → ∀ m, fills m ((rq' ++ w.frames).filter (·.o == x)) =
      fills m (((about subj t laz f ++ (MID ++ riders t rs)) ++ F).filter (·.o == x)))
    (hX : ∀ x, x < s.g.bo → HSame s' s (rq' ++ w.frames) ((about subj t laz f ++ (MID ++ riders t rs)) ++ F) x) :
    RunS (gul := gul) w s' ⟨[], o⟩ rq' = RunS (gul := gul) { w with frames := F } s ⟨[], t⟩ (about subj t laz f ++ (MID ++ riders t rs)) := by
  refine RunS_hop hok hfr o t b ho hso hb hpar { w with frames := F } w rfl rfl rfl _ rq' hX ?_ hiii
  have e : ((about subj t laz f ++ (MID ++ riders t rs)) ++ F).filter (·.o == t) =
      ⟨t, laz.sure, subj, f⟩ :: ((entries subj laz f).filter (·.o == t) ++ (MID.filter (·.o == t) ++
        ((riders t rs).filter (·.o == t) ++ F.filter (·.o == t)))) := by
    simp [List.filter_append, List.filter_cons, about_eq]
  show fills w.store ((rq' ++ w.frames).filter (·.o == o) ++ (rq' ++ w.frames).filter (·.o == t)) =
    fills w.store (((about subj t laz f ++ (MID ++ riders t rs)) ++ F).filter (·.o == t))
  rw [hi, hii, e, List.append_assoc, List.cons_append]
  exact fills_shift2 w.store pre (MID.filter (·.o == t)) M ((entries subj laz f).filter (·.o == t))
    (F.filter (·.o == t)) q ⟨t, laz.sure, subj, f⟩ o t rs hpre hM hq hpw hap

/-! ## Steps of the model -/

/-- One step of a `CMS` computation that answers. -/
theorem bind_some {α β : Type} {x : CMS TM α} {f : α → CMS TM β} {s : GenSf TM} {r : β × GenSf TM}
    (h : (x >>= f) s = some r) : ∃ a s', x s = some (a, s') ∧ f a s' = some r := by
  simp only [bind, StateT.bind] at h
  cases hx : x s with
  | none => rw [hx] at h; cases h
  | some p =>
    obtain ⟨a, s'⟩ := p
    rw [hx] at h
    exact ⟨a, s', rfl, h⟩

theorem liftS_soft {α : Type} {m : CM TM α} {s s' : GenSf TM} {a : α} (h : liftS m s = some (a, s')) :
    s'.soft = s.soft ∧ m s.g = some (a, s'.g) := by
  unfold liftS at h
  cases hm : m s.g with
  | none => rw [hm] at h; cases h
  | some p =>
    rw [hm] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl⟩

theorem liftS_sofp {α : Type} {m : CM TM α} {s s' : GenSf TM} {a : α} (h : liftS m s = some (a, s')) :
    s'.sofp = s.sofp := by
  unfold liftS at h
  cases hm : m s.g with
  | none => rw [hm] at h; cases h
  | some p =>
    rw [hm] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl

theorem softFree_congr {s s' : GenSf TM} (h : s'.soft = s.soft) : softFree s' = softFree s := by
  unfold softFree; rw [h]

/-- The state after `+set-tag` (in a state that emits code). -/
def tagS (s : GenSf TM) (o : Nat) (region : List Nat) : GenSf TM :=
  ⟨{ s.g with tags := HoonMap.put s.g.tags o region }, s.soft, s.sofp⟩

theorem setTag_eq (s : GenSf TM) (o : Nat) (region : List Nat) (h : s.g.drop = false) :
    liftS (setTag o region) s = some ((), tagS s o region) := by
  simp [liftS, setTag, tagS, h]

theorem liftO_eq {α : Type} (x : Option α) (s : GenSf TM) (a : α) (s' : GenSf TM)
    (h : liftS (liftO x) s = some (a, s')) : x = some a ∧ s' = s := by
  cases x with
  | none => simp [liftS, liftO] at h
  | some y =>
    simp only [liftS, liftO, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨by rw [h.1], h.2.symm⟩

/-! ## Small facts -/

theorem unpM_lt {s : GenSf TM} (h : StOK s) {o : Nat} (ho : (HoonMap.get (unpM s.g) o).isSome = true) :
    o < s.g.bo := by
  rw [isSome_unpM] at ho
  cases hg : HoonMap.get s.g.blocks o with
  | none => rw [hg] at ho; cases ho
  | some b => exact (h.lab o b hg).1

/-- A target of a goal `%pick` is no block of a bond. -/
theorem GoalOK.pickT_soft {s : GenSf TM} {goal : CGoalL LS} (hG : GoalOK s goal) {t : Nat}
    (h : PickT goal t) : HoonMap.get s.soft t = none := by
  cases goal with
  | pick z o =>
    obtain ⟨_, _, _, _, hz, ho, _, _⟩ := hG
    rcases h with h | h
    · rw [h]; exact hz
    · rw [h]; exact ho
  | next _ _ => exact h.elim
  | done => exact h.elim

/-- A target of a goal `%pick` is a block guarded in its own body ((G) of a goal `%pick`, run 46). -/
theorem GoalOK.pickT_cel {s : GenSf TM} {goal : CGoalL LS} (hG : GoalOK s goal) {t : Nat}
    (h : PickT goal t) : CelLab s t := by
  cases goal with
  | pick z o =>
    obtain ⟨_, _, _, _, _, _, hz, ho⟩ := hG
    rcases h with h | h
    · rw [h]; exact hz
    · rw [h]; exact ho
  | next _ _ => exact h.elim
  | done => exact h.elim

/-- A target of a `%pick` goal is an old block. -/
theorem GoalOK.pickT_lt {s : GenSf TM} {goal : CGoalL LS} (hok : StOK s) (hG : GoalOK s goal) {t : Nat}
    (h : PickT goal t) : t < s.g.bo := by
  cases goal with
  | pick z o =>
    obtain ⟨_, _, ⟨bz, hbz, _⟩, ⟨bo, hbo, _⟩, _⟩ := hG
    rcases h with h | h
    · rw [h]; exact unpM_lt hok (by rw [hbz]; rfl)
    · rw [h]; exact unpM_lt hok (by rw [hbo]; rfl)
  | done => cases h
  | next laz th => cases h

/-- `then.nex` of a call toward a goal without a need is no block of a bond: a new block, or a target of the
goal `%pick`. -/
theorem Post.th_softU {sa sb : GenSf TM} {goal : CGoalL LS} {region : List Nat} {nex : NextL LS}
    (P : Post sa sb goal region nex) (hok : StOK sa) (hG : GoalOK sa goal) :
    HoonMap.get sb.soft nex.th.there = none := by
  rcases P.th_new with h | h
  · exact P.th_soft h
  · rw [P.soft_old _ (GoalOK.pickT_lt hok hG h)]
    exact GoalOK.pickT_soft hG h

/-- A goal that is in a state is in a later state with the same old open code. -/
theorem GoalOK.frame {sa sb : GenSf TM} {goal : CGoalL LS} (hok : StOK sa) (hG : GoalOK sa goal)
    (hfr : ∀ o, o < sa.g.bo → HoonMap.get (unpM sb.g) o = HoonMap.get (unpM sa.g) o)
    (hso : ∀ o, o < sa.g.bo → HoonMap.get sb.soft o = HoonMap.get sa.soft o) (hK : CelKeep sa sb) :
    GoalOK sb goal := by
  cases goal with
  | pick z o =>
    obtain ⟨hza, hoa, ⟨bz, hbz, hpz⟩, ⟨bo, hbo, hpo⟩, hsz, hso', hcz, hco⟩ := hG
    have hz := unpM_lt hok (show (HoonMap.get (unpM sa.g) z.there).isSome = true by rw [hbz]; rfl)
    have ho := unpM_lt hok (show (HoonMap.get (unpM sa.g) o.there).isSome = true by rw [hbo]; rfl)
    exact ⟨hza, hoa, ⟨bz, by rw [hfr _ hz]; exact hbz, hpz⟩,
      ⟨bo, by rw [hfr _ ho]; exact hbo, hpo⟩, by rw [hso _ hz]; exact hsz, by rw [hso _ ho]; exact hso',
      hK _ hz hcz, hK _ ho hco⟩
  | done => trivial
  | next laz th => trivial

theorem jmp_eta (j : Jmp) (h : j.args = []) : j = ⟨[], j.there⟩ := by
  cases j; simp only at h; subst h; rfl

/-- `+hinted` of a `%6` is false only when it is false of the test and of both branches. -/
theorem hinted_six (cod : Bell → Option Bool) (p q r : Nomm) (h : hinted cod (Nomm.n6 p q r) = some false) :
    hinted cod p = some false ∧ hinted cod q = some false ∧ hinted cod r = some false := by
  simp only [hinted] at h
  cases hp : hinted cod p with
  | none => rw [hp] at h; simp [orB] at h
  | some bp =>
    cases bp with
    | true => rw [hp] at h; simp [orB] at h
    | false =>
      rw [hp] at h
      simp only [orB] at h
      cases hq : hinted cod q with
      | none => rw [hq] at h; simp [orB] at h
      | some bq =>
        cases bq with
        | true => rw [hq] at h; simp [orB] at h
        | false => rw [hq] at h; simp only [orB] at h; exact ⟨rfl, rfl, h⟩

theorem ridesOn_sub (cod : Bell → Option Bool) (nm nm' : Nomm) (l : Lazy LS) (v : Noun)
    (hh : hinted cod nm = some false → hinted cod nm' = some false) (h : ridesOn cod nm l v = true) :
    ridesOn cod nm' l v = true := by
  simp only [ridesOn, Bool.or_eq_true, beq_iff_eq] at h ⊢
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (hh h)

theorem tbind_isSome (x : Option Tone) (k : Noun → Option Tone) (h : (tbind x k).isSome = true) :
    x.isSome = true := by
  cases x with
  | none => simp [tbind] at h
  | some t => rfl

end Formalization.SkaModel.RunSpec
