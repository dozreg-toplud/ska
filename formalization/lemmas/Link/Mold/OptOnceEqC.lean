import lemmas.Link.Mold.OptOnceEq
import lemmas.Link.Mold.OptDead

/-!
# The glue of the optimizer at the passes AS THE NOCK COMPUTES THEM (track OPB)

Helper k23's `optimizeG_eqH` (`lemmas/Link/Mold/OptOnceEq.lean`) reads the glue `optOnceG` / `optimizeG` at the
model's own passes (`removeEmptyMiddle fuel`, `P.alias`, `P.trim`, `removeDeadCode`, `P.switch`).  The links of the
five arms are not all stated on those functions: where the Nock inlines or calls `+get-regs` or `+get-jmps`, it
answers `~` at an end `%lti`, which the molds of the Hoon's `blocks` do not have and the model's types do; so the
link of such an arm is stated on a function in the Nock's shape (`removeDeadCodeC` of `lemmas/Link/Mold/OptDead.lean`)
that IS the model's pass only on blocks with no `%lti`.

Here the glue is read at ANY five functions `mid ali tri dea swi` that agree with the model's passes on blocks with
`Opt.NoLti`: **`optimizeG_eqC`** (any passes `P` that keep `Opt.NoLti`) and **`optimizeG_eqHC`** (the Hoon's passes:
`Total.optimizeH`).  The hypothesis is the one of k23's theorem, `Opt.NoLti s.blocks`, and nothing else: every pass
keeps it (`kHops`, `kRub`, `kMid`, `kDea`, `KeepN` of k23's file), so each function is asked only where it agrees.
The five agreements are theorems of the arms' owners, not premises of the top: `removeDeadCodeC_eq` is the one for
`dea`.  k23's file is not changed.
-/

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp SkaModel.Opt Compiler

/-- A bind of two continuations that agree where the first part returns. -/
theorem optG_bind_on {α β : Type} {x : Option α} {f g : α → Option β} (h : ∀ a, x = some a → f a = g a) :
    x.bind f = x.bind g := by
  cases x with
  | none => rfl
  | some a => exact h a rfl

section
variable {fuel : Nat} {P : Passes (TreapMap Hoon.mugF)}
  {mid : BlM → Option (Bool × BlM)} {ali : Nat → BlM → RevM → List Nat → Option (Bool × BlM)}
  {tri : BlM → List Nat → RevM → Option BlM} {dea : BlM → List Nat → Option BlM} {swi : BlM → Option BlM}

/-- The structural trap at a `mid` that agrees with `+remove-empty-middle` off `%lti`. -/
theorem structG_congr (hmid : ∀ (b : BlM), Opt.NoLti b → mid b = removeEmptyMiddle fuel b) :
    ∀ (n : Nat) (bl : BlM) (tt : List Nat) (rev : RevM), Opt.NoLti bl →
      structG mid fuel n bl tt rev = structG (removeEmptyMiddle fuel) fuel n bl tt rev
  | 0, _, _, _, _ => rfl
  | n + 1, bl, tt, rev, hb => by
    rw [structG, structG]
    cases h1 : removeHopsT LS fuel bl rev (0 :: tt) with
    | none => rfl
    | some r1 =>
      obtain ⟨c1, b1⟩ := r1
      have i1 : Opt.NoLti b1 := kHops (r := (c1, b1)) hb (by rw [← removeHopsT_eq (S := LS)]; exact h1)
      simp only
      cases h2 : removeUselessBranching b1 with
      | none => rfl
      | some r2 =>
        obtain ⟨c2, b2⟩ := r2
        have i2 : Opt.NoLti b2 := kRub (r := (c2, b2)) i1 h2
        simp only [hmid b2 i2]
        cases h3 : removeEmptyMiddle fuel b2 with
        | none => rfl
        | some r3 =>
          obtain ⟨c3, b3⟩ := r3
          have i3 : Opt.NoLti b3 := kMid (r := (c3, b3)) i2 h3
          simp only
          split
          · split
            · exact structG_congr hmid n b3 _ _ i3
            · rfl
          · rfl

/-- **`+optimize-once`: the glue at functions that agree with the passes off `%lti` is the glue at the passes.** -/
theorem optOnceG_congr (K : KeepN P)
    (hmid : ∀ (b : BlM), Opt.NoLti b → mid b = removeEmptyMiddle fuel b)
    (hali : ∀ (k : Nat) (b : BlM) (rev : RevM) (topo : List Nat), Opt.NoLti b → ali k b rev topo = P.alias k b rev topo)
    (htri : ∀ (b : BlM) (topo : List Nat) (rev : RevM), Opt.NoLti b → tri b topo rev = P.trim b topo rev)
    (hdea : ∀ (b : BlM) (l : List Nat), Opt.NoLti b → dea b l = removeDeadCode b l)
    (s : Straight (TreapMap Hoon.mugF)) (hb : Opt.NoLti s.blocks) :
    optOnceG mid ali tri dea fuel s = optOnceG (removeEmptyMiddle fuel) P.alias P.trim removeDeadCode fuel s := by
  unfold optOnceG
  cases h4 : bbTopoC LS fuel s.blocks with
  | none => rfl
  | some t =>
    obtain ⟨tt, rfl⟩ := bbTopoC_head h4
    simp only [structG_congr hmid _ _ _ _ hb]
    refine optG_bind_on fun r hr => ?_
    have ir : Opt.NoLti r.2 := by
      rw [structG_eq K _ _ _ _ hb] at hr
      obtain ⟨r0, h0, rfl⟩ := Option.map_eq_some_iff.mp hr
      exact structLoop_keepI K _ _ _ _ _ hb h0
    rw [hali _ _ _ _ ir]
    refine optG_bind_on fun ra hra => ?_
    have ia : Opt.NoLti ra.2 := K.ali _ _ _ _ _ ir hra
    rw [htri _ _ _ ia]
    refine optG_bind_on fun bt hbt => ?_
    have it : Opt.NoLti bt := K.tri _ _ _ _ ia hbt
    rw [hdea _ _ it]
    refine optG_bind_on fun bd hbd => ?_
    have id : Opt.NoLti bd := kDea it hbd
    refine optG_bind_on fun r1 hr1 => ?_
    have i1 : Opt.NoLti r1.2 := kHops id (by rw [← removeHopsT_eq (S := LS)]; exact hr1)
    refine optG_bind_on fun r2 hr2 => ?_
    have i2 : Opt.NoLti r2.2 := kRub i1 hr2
    rw [hmid _ i2]

/-- The loop of the driver keeps `Opt.NoLti`. -/
theorem optLoop_keepI (K : KeepN P) : ∀ (n : Nat) (s r : Straight (TreapMap Hoon.mugF)), Opt.NoLti s.blocks →
    optLoop fuel P n s = some r → Opt.NoLti r.blocks
  | 0, _, _, _, h => by cases h
  | n + 1, s, r, hb, h => by
    rw [optLoop] at h
    obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h
    have iq := optOnce_keepI K hb hq
    split at h
    · exact optLoop_keepI K n _ _ iq h
    · cases h; exact iq

/-- **`+optimize`: the glue at functions that agree with the passes off `%lti` is the model.** -/
theorem optimizeG_eqC (K : KeepN P)
    (hmid : ∀ (b : BlM), Opt.NoLti b → mid b = removeEmptyMiddle fuel b)
    (hali : ∀ (k : Nat) (b : BlM) (rev : RevM) (topo : List Nat), Opt.NoLti b → ali k b rev topo = P.alias k b rev topo)
    (htri : ∀ (b : BlM) (topo : List Nat) (rev : RevM), Opt.NoLti b → tri b topo rev = P.trim b topo rev)
    (hdea : ∀ (b : BlM) (l : List Nat), Opt.NoLti b → dea b l = removeDeadCode b l)
    (hswi : ∀ (b : BlM), Opt.NoLti b → swi b = P.switch b)
    (s : Straight (TreapMap Hoon.mugF)) (hb : Opt.NoLti s.blocks) :
    optimizeG (optOnceG mid ali tri dea fuel) swi fuel s = optimizeF fuel P s := by
  unfold optimizeG optimizeF
  rw [optLoopG_eq K _ (fun s h => (optOnceG_congr K hmid hali htri hdea s h).trans
    (optOnceG_eq K s h (structLoop_keepI K))) fuel s hb]
  refine optG_bind_on fun s2 h2 => ?_
  rw [hswi _ (optLoop_keepI K _ _ _ hb h2)]
  rfl

end

/-- **`+optimize` with the Hoon's passes, at the functions of the links: the glue is `optimizeH`**, on blocks with
no `%lti`.  The five hypotheses are the equations of the arms' owners. -/
theorem optimizeG_eqHC (fuel sfuel : Nat) {mid : BlM → Option (Bool × BlM)}
    {ali : Nat → BlM → RevM → List Nat → Option (Bool × BlM)} {tri : BlM → List Nat → RevM → Option BlM}
    {dea : BlM → List Nat → Option BlM} {swi : BlM → Option BlM}
    (hmid : ∀ (b : BlM), Opt.NoLti b → mid b = removeEmptyMiddle fuel b)
    (hali : ∀ (k : Nat) (b : BlM) (rev : RevM) (topo : List Nat), Opt.NoLti b →
      ali k b rev topo = (Total.passesH sfuel).alias k b rev topo)
    (htri : ∀ (b : BlM) (topo : List Nat) (rev : RevM), Opt.NoLti b → tri b topo rev = Opt.trimGuard b topo rev)
    (hdea : ∀ (b : BlM) (l : List Nat), Opt.NoLti b → dea b l = removeDeadCode b l)
    (hswi : ∀ (b : BlM), Opt.NoLti b → swi b = (Total.passesH sfuel).switch b)
    (s : Straight (TreapMap Hoon.mugF)) (hb : Opt.NoLti s.blocks) :
    optimizeG (optOnceG mid ali tri dea fuel) swi fuel s = Total.optimizeH fuel sfuel s :=
  optimizeG_eqC (keepN_passesH sfuel) hmid hali htri hdea hswi s hb

/-- The agreement of `dea`: `+remove-dead-code` of the Nock. -/
theorem hdea_C : ∀ (b : BlM) (l : List Nat), Opt.NoLti b → removeDeadCodeC b l = removeDeadCode b l :=
  fun _ l h => removeDeadCodeC_eq h l

end Link
end Formalization

#print axioms Formalization.Link.optimizeG_eqC
#print axioms Formalization.Link.optimizeG_eqHC
#print axioms Formalization.Link.hdea_C
