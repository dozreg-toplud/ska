import lemmas.Total.OptSwitchT
import lemmas.Ska.OptSwitch

/-!
# The two models of `+switch-chains` are one function (track OPT, run one, task 1)

Track TOT carried the model of `+switch-chains` into `lemmas/Total/OptSwitchT.lean` when the old file
`lemmas/Ska/OptSwitch.lean` did not build on the head (namespace `TotOpt.Opt`, the text of the definitions the old
one).  The copy has its own structures `STest`, `SPlain`, `SCase`, so the two functions are not equal by unfolding.
The poke model of `lemmas/Total` (`optArm passesH`, `OptPasses.lean`) runs the copy; the preservation theorems
(`switchKeepsM`, `optimize_keeps_plain`) speak of the old one.

**`switchChains_same`**: `TotOpt.Opt.switchChains fuel bl = Opt.switchChains fuel bl`, on every map with
`MapKeys` and at every fuel.  The proof maps the three structures field by field (`cT`, `cP`, `cC`) and goes down
the definitions in the order of the file: each `X_same` says that the copy, mapped, is the old function.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Opt

open Nock

variable {Map : Type → Type} [HoonMap Map]

/-- Both sides are the same tree of `match` and `if`: split one, rewrite the other. -/
macro "mt" : tactic =>
  `(tactic| repeat' first | rfl | (exfalso; solve | (simp_all)) | (split <;> try simp only [*]))

def cT (t : TotOpt.Opt.STest) : STest := ⟨t.s, t.c, t.hit, t.miss, t.y, t.d, t.r⟩
def cP (t : TotOpt.Opt.SPlain) : SPlain := ⟨t.d, t.c, t.hit, t.miss, t.r⟩
def cC (t : TotOpt.Opt.SCase) : SCase := ⟨t.c, t.hit, t.r⟩

theorem usesOf_same [MapKeys Map] (bl : Map Blob) (r : Nat) : TotOpt.Opt.usesOf bl r = usesOf bl r := rfl
theorem smallAtom_same (n : Noun) : TotOpt.Opt.smallAtom n = smallAtom n := rfl
theorem hedOf2_same (a b : Pole) : TotOpt.Opt.hedOf2 a b = hedOf2 a b := rfl
theorem immOf2_same (a b : Pole) : TotOpt.Opt.immOf2 a b = immOf2 a b := rfl
theorem immInto_same (l r : Nat) : ∀ b : List Pole, TotOpt.Opt.immInto l r b = immInto l r b
  | [] => rfl
  | p :: t => by
    cases p <;> simp only [TotOpt.Opt.immInto, immInto, immInto_same l r t]
theorem nexOf_same [MapKeys Map] (bl : Map Blob) : TotOpt.Opt.nexOf bl = nexOf bl := rfl
theorem freshIds_same (f : Nat) (ids : List Nat) (ned nex : Nat) :
    TotOpt.Opt.freshIds f ids ned nex = freshIds f ids ned nex := by
  induction f generalizing ids nex with
  | zero => rfl
  | succ f ih => simp only [TotOpt.Opt.freshIds, freshIds, ih]

theorem testOf_same [MapKeys Map] (bl : Map Blob) (rev : Map (List Nat)) (p : Nat) :
    (TotOpt.Opt.testOf bl rev p).map (Option.map cT) = testOf bl rev p := by
  unfold TotOpt.Opt.testOf testOf
  simp only [usesOf_same, smallAtom_same, hedOf2_same, immOf2_same]
  cases HoonMap.get bl p with
  | none => rfl
  | some b =>
    simp only [Option.bind_some]
    mt
    cases hy : HoonMap.get bl _ with
    | none => rfl
    | some yb =>
      simp only [Option.bind_some]
      mt

@[simp] theorem cT_miss (t : TotOpt.Opt.STest) : (cT t).miss = t.miss := rfl
@[simp] theorem cT_y (t : TotOpt.Opt.STest) : (cT t).y = t.y := rfl
@[simp] theorem cT_s (t : TotOpt.Opt.STest) : (cT t).s = t.s := rfl
@[simp] theorem cT_d (t : TotOpt.Opt.STest) : (cT t).d = t.d := rfl
@[simp] theorem cP_miss (t : TotOpt.Opt.SPlain) : (cP t).miss = t.miss := rfl
@[simp] theorem cP_d (t : TotOpt.Opt.SPlain) : (cP t).d = t.d := rfl
@[simp] theorem cP_r (t : TotOpt.Opt.SPlain) : (cP t).r = t.r := rfl
@[simp] theorem cC_c (t : TotOpt.Opt.SCase) : (cC t).c = t.c := rfl
@[simp] theorem cC_r (t : TotOpt.Opt.SCase) : (cC t).r = t.r := rfl
@[simp] theorem cC_hit (t : TotOpt.Opt.SCase) : (cC t).hit = t.hit := rfl

theorem chainOf_same [MapKeys Map] (bl : Map Blob) (rev : Map (List Nat)) : ∀ (n p : Nat),
    (TotOpt.Opt.chainOf bl rev n p).map (List.map cT) = chainOf bl rev n p
  | 0, _ => rfl
  | n + 1, p => by
    simp only [TotOpt.Opt.chainOf, chainOf, ← testOf_same, ← chainOf_same bl rev n]
    cases TotOpt.Opt.testOf bl rev p with
    | none => first | rfl | simp [*]
    | some t =>
      cases t with
      | none => first | rfl | simp [*]
      | some t =>
        simp only [Option.map_some, Option.bind_some, cT_miss, cT_y, cT_s]
        cases HoonMap.get bl t.miss with
        | none => first | rfl | simp [*]
        | some nb =>
          simp only [Option.bind_some]
          split
          · first | rfl | simp [*]
          · split
            · first | rfl | simp [*]
            · cases TotOpt.Opt.testOf bl rev t.miss with
              | none => first | rfl | simp [*]
              | some t2 =>
                cases t2 with
                | none => first | rfl | simp [*]
                | some t2 =>
                  simp only [Option.map_some, Option.bind_some, cT_s]
                  split
                  · first | rfl | simp [*]
                  · cases TotOpt.Opt.chainOf bl rev n t.miss <;> first | rfl | simp [*]

theorem plainOf_same [MapKeys Map] (bl : Map Blob) (p : Nat) :
    (TotOpt.Opt.plainOf bl p).map (Option.map cP) = plainOf bl p := by
  unfold TotOpt.Opt.plainOf plainOf
  simp only [usesOf_same, smallAtom_same, immInto_same]
  cases HoonMap.get bl p with
  | none => rfl
  | some b =>
    simp only [Option.bind_some]
    mt
    all_goals simp [*]

theorem plainsOf_same [MapKeys Map] (bl : Map Blob) (rev : Map (List Nat)) : ∀ (n p : Nat),
    (TotOpt.Opt.plainsOf bl rev n p).map (List.map fun x => (x.1, cP x.2)) = plainsOf bl rev n p
  | 0, _ => rfl
  | n + 1, p => by
    simp only [TotOpt.Opt.plainsOf, plainsOf, ← plainOf_same, ← plainsOf_same bl rev n]
    cases TotOpt.Opt.plainOf bl p with
    | none => first | rfl | simp [*]
    | some t =>
      cases t with
      | none => first | rfl | simp [*]
      | some t =>
        simp only [Option.map_some, Option.bind_some, cP_miss, cP_d]
        cases HoonMap.get bl t.miss with
        | none => first | rfl | simp [*]
        | some nb =>
          simp only [Option.bind_some]
          split
          · first | rfl | simp [*]
          · split
            · split
              · first | rfl | simp [*]
              · cases TotOpt.Opt.plainOf bl t.miss with
                | none => first | rfl | simp [*]
                | some t2 =>
                  cases t2 with
                  | none => first | rfl | simp [*]
                  | some t2 =>
                    simp only [Option.map_some, Option.bind_some, cP_d]
                    split
                    · first | rfl | simp [*]
                    · cases TotOpt.Opt.plainsOf bl rev n t.miss <;> first | rfl | simp [*]
            · first | rfl | simp [*]

theorem hsort_same {α : Type} (lt : α → α → Bool) : ∀ (n : Nat) (l : List α), TotOpt.Opt.hsort lt n l = hsort lt n l
  | _, [] => by cases ‹Nat› <;> rfl
  | 0, _ :: _ => rfl
  | n + 1, a :: t => by
    simp only [TotOpt.Opt.hsort, hsort, hsort_same lt n]

theorem hsort_map {α β : Type} (f : α → β) (lt : α → α → Bool) (lt' : β → β → Bool)
    (h : ∀ a b, lt' (f a) (f b) = lt a b) : ∀ (n : Nat) (l : List α),
    (hsort lt n l).map (List.map f) = hsort lt' n (l.map f)
  | 0, [] => rfl
  | _ + 1, [] => rfl
  | 0, _ :: _ => rfl
  | n + 1, a :: t => by
    have e1 : ((t.map f).partition fun c => lt' c (f a)).1 = (t.partition fun c => lt c a).1.map f := by
      simp only [List.partition_eq_filter_filter, List.filter_map]
      congr 1
      apply List.filter_congr; intro x _; exact h x a
    have e2 : ((t.map f).partition fun c => lt' c (f a)).2 = (t.partition fun c => lt c a).2.map f := by
      simp only [List.partition_eq_filter_filter, List.filter_map]
      congr 1
      apply List.filter_congr; intro x _; simp [h x a]
    simp only [hsort, List.map_cons, e1, e2, ← hsort_map f lt lt' h n]
    cases hsort lt n (t.partition fun c => lt c a).1 with
    | none => rfl
    | some p =>
      cases hsort lt n (t.partition fun c => lt c a).2 with
      | none => rfl
      | some q => simp

theorem casesAcc_same : ∀ (l : List TotOpt.Opt.SCase) (saw : List Nat) (acc : List TotOpt.Opt.SCase),
    (TotOpt.Opt.casesAcc l saw acc).map cC = casesAcc (l.map cC) saw (acc.map cC)
  | [], _, _ => rfl
  | x :: t, saw, acc => by
    simp only [TotOpt.Opt.casesAcc, casesAcc, List.map_cons]
    by_cases h : x.c ∈ saw
    · rw [if_pos h, if_pos (show (cC x).c ∈ saw from h)]; exact casesAcc_same t saw acc
    · rw [if_neg h, if_neg (show ¬ (cC x).c ∈ saw from h)]; exact casesAcc_same t (x.c :: saw) (x :: acc)

theorem casesOf_same (l : List TotOpt.Opt.SCase) :
    (TotOpt.Opt.casesOf l).map (List.map cC) = casesOf (l.map cC) := by
  simp only [TotOpt.Opt.casesOf, casesOf, hsort_same]
  have := casesAcc_same l [] []
  simp only [List.map_nil] at this
  rw [← this, List.length_map]
  exact hsort_map cC (fun a b => decide (a.c < b.c)) (fun a b => decide (a.c < b.c)) (fun a b => rfl) _ _

theorem stree_same (d mis : Nat) : ∀ (n : Nat) (cas : List TotOpt.Opt.SCase) (ids : List Nat) (out : Map Blob),
    TotOpt.Opt.stree d mis n cas ids out = stree d mis n (cas.map cC) ids out
  | 0, _, _, _ => rfl
  | _ + 1, [], _, _ => rfl
  | _ + 1, [x], _, _ => rfl
  | n + 1, a :: b :: t, ids, out => by
    have e : cC a :: cC b :: t.map cC = List.map cC (a :: b :: t) := rfl
    simp only [TotOpt.Opt.stree, stree, List.map_cons]
    rw [e]
    simp only [List.length_map, ← List.map_drop, ← List.map_take, ← stree_same d mis n]
    cases List.drop ((a :: b :: t).length / 2) (a :: b :: t) with
    | nil => rfl
    | cons h hi =>
      rcases ids with _ | ⟨lid, _ | ⟨rid, rest⟩⟩
      · rfl
      · rfl
      · simp only [List.map_cons, cC_c]

theorem switchTag_same (bl out : Map Blob) (fuel o : Nat) (cs : List TotOpt.Opt.STest) (done : List Nat) :
    TotOpt.Opt.switchTag bl out fuel o cs done = switchTag bl out fuel o (cs.map cT) done := by
  cases cs with
  | nil => rfl
  | cons t0 tl =>
    simp only [TotOpt.Opt.switchTag, switchTag, List.map_cons]
    have e1 : (List.map (fun t : STest => (⟨t.c, t.hit, t.r⟩ : SCase)) (List.map cT tl))
        = List.map cC (List.map (fun t : TotOpt.Opt.STest => (⟨t.c, t.hit, t.r⟩ : TotOpt.Opt.SCase)) tl) := by
      simp only [List.map_map]; rfl
    have e2 : List.map STest.y (List.map cT tl) = List.map TotOpt.Opt.STest.y tl := by
      simp only [List.map_map]; rfl
    have e3 : List.map STest.miss ((cT t0 :: List.map cT tl).dropLast)
        = List.map TotOpt.Opt.STest.miss ((t0 :: tl).dropLast) := by
      rw [show cT t0 :: List.map cT tl = List.map cT (t0 :: tl) from rfl, ← List.map_dropLast, List.map_map]; rfl
    have e4 : ((cT t0 :: List.map cT tl).getLast (List.cons_ne_nil _ _)).miss
        = ((t0 :: tl).getLast (List.cons_ne_nil _ _)).miss := by
      have : (cT t0 :: List.map cT tl).getLast (List.cons_ne_nil _ _)
          = cT ((t0 :: tl).getLast (List.cons_ne_nil _ _)) := by
        rw [← List.getLast_map (f := cT)]; rfl
      rw [this]; rfl
    rw [e1, e2, e3, e4]
    have e5 := (casesOf_same ((⟨t0.c, t0.hit, t0.r⟩ : TotOpt.Opt.SCase) ::
      List.map (fun t : TotOpt.Opt.STest => (⟨t.c, t.hit, t.r⟩ : TotOpt.Opt.SCase)) tl)).symm
    rw [List.map_cons] at e5
    rw [show (⟨(cT t0).c, (cT t0).hit, (cT t0).r⟩ : SCase) = cC ⟨t0.c, t0.hit, t0.r⟩ from rfl, e5]
    cases TotOpt.Opt.casesOf ((⟨t0.c, t0.hit, t0.r⟩ : TotOpt.Opt.SCase) ::
      List.map (fun t : TotOpt.Opt.STest => (⟨t.c, t.hit, t.r⟩ : TotOpt.Opt.SCase)) tl) with
    | none => rfl
    | some cas =>
      simp only [Option.map_some, Option.bind_some, cT_s, cT_d, cT_y, stree_same]

theorem switchPlain_same (bl out : Map Blob) (fuel o : Nat) (ps : List (Nat × TotOpt.Opt.SPlain)) (done : List Nat)
    (nex : Nat) :
    TotOpt.Opt.switchPlain bl out fuel o ps done nex
      = switchPlain bl out fuel o (ps.map fun x => (x.1, cP x.2)) done nex := by
  cases ps with
  | nil => rfl
  | cons p0 pl =>
    simp only [TotOpt.Opt.switchPlain, switchPlain, List.map_cons, freshIds_same]
    have e1 : (List.map (fun t : Nat × SPlain => (⟨t.2.c, t.2.hit, t.2.r⟩ : SCase))
          (List.map (fun x : Nat × TotOpt.Opt.SPlain => (x.1, cP x.2)) pl))
        = List.map cC (List.map (fun t : Nat × TotOpt.Opt.SPlain => (⟨t.2.c, t.2.hit, t.2.r⟩ : TotOpt.Opt.SCase)) pl) := by
      simp only [List.map_map]; rfl
    have e2 : List.map Prod.fst (List.map (fun x : Nat × TotOpt.Opt.SPlain => (x.1, cP x.2)) pl) = List.map Prod.fst pl := by
      simp only [List.map_map]; rfl
    have e4 : (((p0.1, cP p0.2) :: List.map (fun x : Nat × TotOpt.Opt.SPlain => (x.1, cP x.2)) pl).getLast
          (List.cons_ne_nil _ _)).2.miss = ((p0 :: pl).getLast (List.cons_ne_nil _ _)).2.miss := by
      have : ((p0.1, cP p0.2) :: List.map (fun x : Nat × TotOpt.Opt.SPlain => (x.1, cP x.2)) pl).getLast
          (List.cons_ne_nil _ _) = (fun x : Nat × TotOpt.Opt.SPlain => (x.1, cP x.2))
            ((p0 :: pl).getLast (List.cons_ne_nil _ _)) := by
        exact List.getLast_map (f := fun x : Nat × TotOpt.Opt.SPlain => (x.1, cP x.2)) (l := p0 :: pl) _
      rw [this]; rfl
    rw [e1, e2, e4]
    have e5 := (casesOf_same ((⟨p0.2.c, p0.2.hit, p0.2.r⟩ : TotOpt.Opt.SCase) ::
      List.map (fun t : Nat × TotOpt.Opt.SPlain => (⟨t.2.c, t.2.hit, t.2.r⟩ : TotOpt.Opt.SCase)) pl)).symm
    rw [List.map_cons] at e5
    rw [show (⟨(cP p0.2).c, (cP p0.2).hit, (cP p0.2).r⟩ : SCase) = cC ⟨p0.2.c, p0.2.hit, p0.2.r⟩ from rfl, e5]
    cases TotOpt.Opt.casesOf ((⟨p0.2.c, p0.2.hit, p0.2.r⟩ : TotOpt.Opt.SCase) ::
      List.map (fun t : Nat × TotOpt.Opt.SPlain => (⟨t.2.c, t.2.hit, t.2.r⟩ : TotOpt.Opt.SCase)) pl) with
    | none => rfl
    | some cas =>
      simp only [Option.map_some, Option.bind_some, cP_d, cP_r, stree_same, List.length_map]
      rfl

theorem switchWalk_same [MapKeys Map] (bl : Map Blob) (rev : Map (List Nat)) (fuel : Nat) :
    ∀ (topo : List Nat) (out : Map Blob) (done : List Nat) (nex : Nat),
    TotOpt.Opt.switchWalk bl rev fuel topo out done nex = switchWalk bl rev fuel topo out done nex
  | [], _, _, _ => rfl
  | o :: rest, out, done, nex => by
    simp only [TotOpt.Opt.switchWalk, switchWalk, ← chainOf_same, ← plainsOf_same, switchTag_same,
      switchPlain_same, switchWalk_same bl rev fuel rest]
    split
    · rfl
    · cases TotOpt.Opt.chainOf bl rev fuel o with
      | none => rfl
      | some cs =>
        simp only [Option.map_some, Option.bind_some, List.length_map]
        split
        · rfl
        · cases TotOpt.Opt.plainsOf bl rev fuel o with
          | none => rfl
          | some ps => simp only [Option.map_some, Option.bind_some, List.length_map]

/-- **The two models of `+switch-chains` are one function**: the copy that track TOT carried
(`lemmas/Total/OptSwitchT.lean`, with its own `STest`, `SPlain`, `SCase`) and the old one
(`lemmas/Ska/OptSwitch.lean`), on every map and at every fuel. -/
theorem switchChains_same [MapKeys Map] (fuel : Nat) (bl : Map Blob) :
    TotOpt.Opt.switchChains fuel bl = switchChains fuel bl := by
  simp only [TotOpt.Opt.switchChains, switchChains, switchWalk_same, nexOf_same]

end Opt
end SkaModel
end Formalization

#print axioms Formalization.SkaModel.Opt.switchChains_same
