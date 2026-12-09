import lemmas.Ska.PastForkSpec
import lemmas.Ska.RawStSoft
import lemmas.Ska.CompFromRun

/-!
# The entries of the lazy operations (track O11)

The labels of a result's lazy entries come from the input's (and the step's new hop): the
"entries" lemmas the run induction needs where a lazy feeds a sub-run's goal or a `+copy`, in the
form of `splitLoop_lab` / `copyLazyL_lab` (any `Q` on the labels):

* `pastL_lab`, `lazyBound_lab` (the input's and the new hop, the start's `bo`, when the step emits);
* `intoLoopL_lab` (mutual with `intoForks_lab`, `intoBonds_lab`), `intoL_lab`, `splitL_lab`;
* `fromL_lab` (by `fromL_ent`), `pastFork_lab`;
* `lazyShut_lab`, `lazyShutS_lab` (the input or no entry);
* `lazyLeap_lab` (mutual with `leapForks_lab`, `leapBonds_lab`), `leapLoop_lab`, `leap_lab` (the
  rest and every `by` of `+leap`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map] {S : Type} [HoonSet S]

/-- `bind` of `StateT σ Option` run to `some`. -/
theorem sbind_some {σ α β : Type} {x : StateT σ Option α} {f : α → StateT σ Option β} {s : σ} {r : β × σ}
    (h : (x >>= f) s = some r) : ∃ a s', x s = some (a, s') ∧ f a s' = some r := by
  simp only [bind, StateT.bind] at h
  cases hx : x s with
  | none => rw [hx] at h; cases h
  | some p =>
    obtain ⟨a, s'⟩ := p
    rw [hx] at h
    exact ⟨a, s', rfl, h⟩

/-- **`+past`**: the result's entries are the input's and the new hop (the start's `bo`). -/
theorem pastL_lab {Q : Nat → Prop} {cod : Bell → Option Bool} {nex nex' : NextL S} {nom : Nomm} {region : List Nat}
    {g g' : Comp.Gen Map} (e : (pastL cod nex nom region : CM Map (NextL S)) g = some (nex', g'))
    (hq : ∀ e ∈ entries nex.laz, Q e.1) (ho : g.bo < g'.bo → Q g.bo) : ∀ e ∈ entries nex'.laz, Q e.1 := by
  unfold pastL at e
  split at e
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e); exact hq
  · rcases hh : hinted cod nom with _ | _ | _
    · rw [hh] at e; cases e
    · rw [hh] at e; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e); exact hq
    · rw [hh] at e
      obtain ⟨o, g1, e1, e⟩ := bind_some e
      rw [emit_apply] at e1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e1)
      obtain ⟨_, g2, e2, e⟩ := bind_some e
      have hb2 := ((QM.setTag' _ _).q _ _ _ e2).2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
      have ho' := ho (by rw [hb2]; exact Nat.lt_succ_self _)
      rcases nex with ⟨⟨s, f, b⟩, th⟩
      intro x hx
      simp only [sure_mk, fork_mk, bond_mk, entries, bondEntries, forkEntries, List.mem_append, List.mem_cons,
        List.nil_append, List.append_nil] at hx
      rcases hx with (rfl | hx) | hx
      · exact ho'
      · exact hq x (by simp only [entries, List.mem_append]; exact Or.inr hx)
      · exact hq x (by simp only [entries, List.mem_append]; exact Or.inl hx)

/-- **`+lazy-bound`**: the result's entries are the input's and the new hop. -/
theorem lazyBound_lab {Q : Nat → Prop} {nex nex' : NextL S} {region : List Nat} {g g' : Comp.Gen Map}
    (e : (lazyBound nex region : CM Map (NextL S)) g = some (nex', g'))
    (hq : ∀ e ∈ entries nex.laz, Q e.1) (ho : g.bo < g'.bo → Q g.bo) : ∀ e ∈ entries nex'.laz, Q e.1 := by
  unfold lazyBound at e
  obtain ⟨o, g1, e1, e⟩ := bind_some e
  rw [emit_apply] at e1
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e1)
  obtain ⟨_, g2, e2, e⟩ := bind_some e
  have hb2 := ((QM.setTag' _ _).q _ _ _ e2).2
  split at e
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
    intro x hx
    simp only [entries, bondEntries, forkEntries, List.mem_append, List.mem_cons, List.append_nil] at hx
    rcases hx with rfl | hx
    · exact ho (by rw [hb2]; exact Nat.lt_succ_self _)
    · exact hq x hx
  · cases e

mutual
/-- **`+into` leaves entries at labels of the input's entries** (`lq_intoLoopL` without `LabUniq`). -/
theorem intoLoopL_lab {Q : Nat → Prop} (axe : Nat) : ∀ (l : Lazy S) (o : Nat) (g g' : Comp.Gen Map) (x : Lazy S × Lazy S),
    intoLoopL axe l o g = some (x, g') → (∀ e ∈ entries l, Q e.1) →
    (∀ e ∈ entries x.1, Q e.1) ∧ ∀ e ∈ entries x.2, Q e.1
  | mk s f b, o, g, g', x, h, hq => by
    rw [intoLoopL] at h
    obtain ⟨⟨sh, st⟩, g1, h1, h⟩ := bind_some h
    cases hfb : (f.isEmpty && b.isEmpty)
    · simp only [fork_mk, bond_mk, hfb, Bool.false_eq_true, if_false] at h
      obtain ⟨⟨fh, ft⟩, g2, h2, h⟩ := bind_some h
      obtain ⟨⟨bh, bt⟩, g3, h3, h⟩ := bind_some h
      simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨F5, F6⟩ := intoForks_lab axe f g1 g2 _ h2
        (fun e he => hq e (by simp only [entries, List.mem_append]; exact Or.inr he))
      obtain ⟨B5, B6⟩ := intoBonds_lab axe b g2 g3 _ h3
        (fun e he => hq e (by simp only [entries, List.mem_append]; exact Or.inl he))
      refine ⟨fun e he => ?_, fun e he => ?_⟩
      · have he' := entries_prune_sub _ e he
        simp only [entries, List.mem_append] at he'
        rcases he' with a | a
        · exact B5 e a
        · exact F5 e a
      · have he' := entries_prune_sub _ e he
        simp only [entries, List.mem_append] at he'
        rcases he' with a | a
        · exact B6 e a
        · exact F6 e a
    · simp only [fork_mk, bond_mk, hfb, if_true, pure_apply, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨fun e he => by simp [entries_ofSure] at he, fun e he => by simp [entries_ofSure] at he⟩

theorem intoForks_lab {Q : Nat → Prop} (axe : Nat) : ∀ (f : List (ForkE S)) (g g' : Comp.Gen Map)
    (x : List (ForkE S) × List (ForkE S)),
    intoForks axe f g = some (x, g') → (∀ e ∈ forkEntries f, Q e.1) →
      (∀ e ∈ forkEntries x.1, Q e.1) ∧ ∀ e ∈ forkEntries x.2, Q e.1
  | [], g, g', x, h, _ => by
    rw [intoForks] at h
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨fun e he => by simp [forkEntries] at he, fun e he => by simp [forkEntries] at he⟩
  | ((oy, y), (on, n)) :: rest, g, g', x, h, hq => by
    rw [intoForks] at h
    obtain ⟨⟨yh, yt⟩, g1, h1, h⟩ := bind_some h
    obtain ⟨⟨nh, nt⟩, g2, h2, h⟩ := bind_some h
    obtain ⟨⟨rh, rt⟩, g3, h3, h⟩ := bind_some h
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have Y := intoLoopL_lab axe y oy g g1 _ h1 (fun e he => hq e (by simp [forkEntries, he]))
    have N := intoLoopL_lab axe n on g1 g2 _ h2 (fun e he => hq e (by simp [forkEntries, he]))
    obtain ⟨R5, R6⟩ := intoForks_lab axe rest g2 g3 _ h3 (fun e he => hq e (by simp [forkEntries, he]))
    have qy : Q oy := hq (oy, y) (by simp [forkEntries])
    have qn : Q on := hq (on, n) (by simp [forkEntries])
    refine ⟨fun e he => ?_, fun e he => ?_⟩
    · simp only [forkEntries, List.mem_append, List.mem_cons] at he
      rcases he with ((rfl | he) | (rfl | he)) | he
      · exact qy
      · exact Y.1 e he
      · exact qn
      · exact N.1 e he
      · exact R5 e he
    · simp only [forkEntries, List.mem_append, List.mem_cons] at he
      rcases he with ((rfl | he) | (rfl | he)) | he
      · exact qy
      · exact Y.2 e he
      · exact qn
      · exact N.2 e he
      · exact R6 e he

theorem intoBonds_lab {Q : Nat → Prop} (axe : Nat) : ∀ (b : List (Nat × Lazy S)) (g g' : Comp.Gen Map)
    (x : List (Nat × Lazy S) × List (Nat × Lazy S)),
    intoBonds axe b g = some (x, g') → (∀ e ∈ bondEntries b, Q e.1) →
      (∀ e ∈ bondEntries x.1, Q e.1) ∧ ∀ e ∈ bondEntries x.2, Q e.1
  | [], g, g', x, h, _ => by
    rw [intoBonds] at h
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨fun e he => by simp [bondEntries] at he, fun e he => by simp [bondEntries] at he⟩
  | (o, l) :: rest, g, g', x, h, hq => by
    rw [intoBonds] at h
    obtain ⟨⟨lh, lt⟩, g1, h1, h⟩ := bind_some h
    obtain ⟨⟨rh, rt⟩, g2, h2, h⟩ := bind_some h
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have L := intoLoopL_lab axe l o g g1 _ h1 (fun e he => hq e (by simp [bondEntries, he]))
    obtain ⟨R5, R6⟩ := intoBonds_lab axe rest g1 g2 _ h2 (fun e he => hq e (by simp [bondEntries, he]))
    have qo : Q o := hq (o, l) (by simp [bondEntries])
    refine ⟨fun e he => ?_, fun e he => ?_⟩
    · simp only [bondEntries, List.mem_append, List.mem_cons] at he
      rcases he with (rfl | he) | he
      · exact qo
      · exact L.1 e he
      · exact R5 e he
    · simp only [bondEntries, List.mem_append, List.mem_cons] at he
      rcases he with (rfl | he) | he
      · exact qo
      · exact L.2 e he
      · exact R6 e he
end

/-- **`+into`**: both halves have their entries at labels of the input's. -/
theorem intoL_lab {Q : Nat → Prop} {nex : NextL S} {axe : Nat} {g g' : Comp.Gen Map} {x : Lazy S × Lazy S × Nat}
    (e : (intoL nex axe : CM Map (Lazy S × Lazy S × Nat)) g = some (x, g')) (hq : ∀ e ∈ entries nex.laz, Q e.1) :
    (∀ e ∈ entries x.1, Q e.1) ∧ ∀ e ∈ entries x.2.1, Q e.1 := by
  unfold intoL at e
  obtain ⟨o, g1, e1, e⟩ := bind_some e
  obtain ⟨⟨d, r⟩, g2, e2, e⟩ := bind_some e
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
  exact intoLoopL_lab axe _ _ _ _ _ e2 hq

/-- **`+split`**: both halves have their entries at labels of the input's. -/
theorem splitL_lab {Q : Nat → Prop} {nex : NextL S} {g g' : Comp.Gen Map} {x : Lazy S × Lazy S × Nat}
    (e : (splitL nex : CM Map (Lazy S × Lazy S × Nat)) g = some (x, g')) (hq : ∀ e ∈ entries nex.laz, Q e.1) :
    (∀ e ∈ entries x.1, Q e.1) ∧ ∀ e ∈ entries x.2.1, Q e.1 := by
  unfold splitL at e
  obtain ⟨o, g1, e1, e⟩ := bind_some e
  obtain ⟨⟨d, r⟩, g2, e2, e⟩ := bind_some e
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
  exact (splitLoop_lab _ _ _ _ _ e2 hq).2

/-- **`+from`**: the result's entries have the input's labels. -/
theorem fromL_lab {Q : Nat → Prop} {axe : Nat} {l l' : Lazy S} (h : fromL axe l = some l') (hq : ∀ e ∈ entries l, Q e.1) :
    ∀ e ∈ entries l', Q e.1 := by
  have key : ∀ {a b : List (Nat × Lazy S)}, FromEnt axe a b → (∀ e ∈ a, Q e.1) → ∀ e ∈ b, Q e.1 := by
    intro a b hab
    induction hab with
    | nil => exact fun _ e he => absurd he List.not_mem_nil
    | @cons o l l' a b _ _ ih =>
      intro ha e he
      rcases List.mem_cons.mp he with rfl | he
      · exact ha (o, l) List.mem_cons_self
      · exact ih (fun e' he' => ha e' (List.mem_cons_of_mem _ he')) e he
  exact key (fromL_ent axe l l' h) hq

/-- The forks of `+past-fork` (each branch's need bound at its own block). -/
theorem pastForks_lab {Q : Nat → Prop} : ∀ (fk : List (ForkE S)), (∀ e ∈ forkEntries fk, Q e.1) →
    ∀ e ∈ forkEntries (fk.map fun e => ((e.1.1, mk Sure.bunt [] [(e.1.1, e.1.2)]), (e.2.1, mk Sure.bunt [] [(e.2.1, e.2.2)]))),
      Q e.1
  | [], _, e, he => by simp [forkEntries] at he
  | ((oy, a), (on, b)) :: rest, hq, e, he => by
    have qy : Q oy := hq (oy, a) (by simp [forkEntries])
    have qn : Q on := hq (on, b) (by simp [forkEntries])
    have ha : ∀ e ∈ entries a, Q e.1 := fun e he => hq e (by simp [forkEntries, he])
    have hb : ∀ e ∈ entries b, Q e.1 := fun e he => hq e (by simp [forkEntries, he])
    have hr := pastForks_lab rest (fun e he => hq e (by simp [forkEntries, he]))
    simp only [List.map_cons, forkEntries, entries, bondEntries, List.mem_append, List.mem_cons, List.append_nil] at he
    rcases he with ((rfl | (rfl | he)) | (rfl | (rfl | he))) | he
    · exact qy
    · exact qy
    · exact ha e he
    · exact qn
    · exact qn
    · exact hb e he
    · exact hr e he

/-- **`+past-fork`**: the result's entries have labels of the input's. -/
theorem pastFork_lab {Q : Nat → Prop} {cod : Bell → Option Bool} {laz laz' : Lazy S} {nom : Nomm}
    (h : pastFork cod laz nom = some laz') (hq : ∀ e ∈ entries laz, Q e.1) : ∀ e ∈ entries laz', Q e.1 := by
  rcases pastFork_inv h with rfl | rfl
  · exact hq
  · rcases laz with ⟨s, f, b⟩
    intro e he
    simp only [pastWrapL, sure_mk, fork_mk, bond_mk, entries, List.mem_append] at he
    rcases he with he | he
    · exact hq e (by simp only [entries, List.mem_append]; exact Or.inl he)
    · exact pastForks_lab f (fun e he => hq e (by simp only [entries, List.mem_append]; exact Or.inr he)) e he

/-- **`+lazy-shut`**: the input or a sure need (no entry). -/
theorem lazyShut_lab {o : Nat} {laz l : Lazy S} {g g' : Comp.Gen Map}
    (e : (lazyShut o laz : CM Map (Lazy S)) g = some (l, g')) : l = laz ∨ entries l = [] := by
  unfold lazyShut at e
  split at e
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e); exact Or.inl rfl
  · obtain ⟨r, g1, -, e⟩ := bind_some e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
    exact Or.inr (entries_ofSure _)

/-- **`+lazy-shut` reading `soft.gen`**: the input or a sure need. -/
theorem lazyShutS_lab {o : Nat} {laz l : Lazy S} {s s' : GenSf Map}
    (e : (lazyShutS o laz : CMS Map (Lazy S)) s = some (l, s')) : l = laz ∨ entries l = [] := by
  unfold lazyShutS withSoft at e
  dsimp only at e
  split at e
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e); exact Or.inl rfl
  · obtain ⟨r, s1, -, e⟩ := sbind_some e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
    exact Or.inr (entries_ofSure _)

mutual
/-- **`+lazy-leap`**: both needs have their entries at labels of the input's. -/
theorem lazyLeap_lab {Q : Nat → Prop} (p s : Nat) : ∀ (l : Lazy S) (x : Lazy S × Lazy S), lazyLeap p s l = some x →
    (∀ e ∈ entries l, Q e.1) → (∀ e ∈ entries x.1, Q e.1) ∧ ∀ e ∈ entries x.2, Q e.1
  | mk sur fk bd, x, h, hq => by
    rw [lazyLeap] at h
    obtain ⟨cut, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨sb, sr⟩, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨fs, hf, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨bs, hb, h⟩ := Option.map_eq_some_iff.mp h
    cases h
    have F := leapForks_lab p s fk fs hf (fun e he => hq e (by simp only [entries, List.mem_append]; exact Or.inr he))
    have B := leapBonds_lab p s bd bs hb (fun e he => hq e (by simp only [entries, List.mem_append]; exact Or.inl he))
    refine ⟨fun e he => ?_, fun e he => ?_⟩
    · have he' := entries_prune_sub _ e he
      simp only [entries, List.mem_append] at he'
      rcases he' with a | a
      · exact B.1 e a
      · exact F.1 e a
    · have he' := entries_prune_sub _ e he
      simp only [entries, List.mem_append] at he'
      rcases he' with a | a
      · exact B.2 e a
      · exact F.2 e a

theorem leapForks_lab {Q : Nat → Prop} (p s : Nat) : ∀ (fk : List (ForkE S))
    (fs : List ((ForkE S) × (ForkE S))), leapForks p s fk = some fs → (∀ e ∈ forkEntries fk, Q e.1) →
      (∀ e ∈ forkEntries (fs.map Prod.fst), Q e.1) ∧ ∀ e ∈ forkEntries (fs.map Prod.snd), Q e.1
  | [], fs, h, _ => by
    rw [leapForks] at h; cases h
    exact ⟨fun e he => by simp [forkEntries] at he, fun e he => by simp [forkEntries] at he⟩
  | ((oy, y), (on, n)) :: rest, fs, h, hq => by
    rw [leapForks] at h
    obtain ⟨⟨yb, yr⟩, hy, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨nb, nr⟩, hn, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨r, hr, h⟩ := Option.map_eq_some_iff.mp h
    cases h
    have Y := lazyLeap_lab p s y _ hy (fun e he => hq e (by simp [forkEntries, he]))
    have N := lazyLeap_lab p s n _ hn (fun e he => hq e (by simp [forkEntries, he]))
    have R := leapForks_lab p s rest r hr (fun e he => hq e (by simp [forkEntries, he]))
    have qy : Q oy := hq (oy, y) (by simp [forkEntries])
    have qn : Q on := hq (on, n) (by simp [forkEntries])
    refine ⟨fun e he => ?_, fun e he => ?_⟩
    · simp only [List.map_cons, forkEntries, List.mem_append, List.mem_cons] at he
      rcases he with ((rfl | he) | (rfl | he)) | he
      · exact qy
      · exact Y.1 e he
      · exact qn
      · exact N.1 e he
      · exact R.1 e he
    · simp only [List.map_cons, forkEntries, List.mem_append, List.mem_cons] at he
      rcases he with ((rfl | he) | (rfl | he)) | he
      · exact qy
      · exact Y.2 e he
      · exact qn
      · exact N.2 e he
      · exact R.2 e he

theorem leapBonds_lab {Q : Nat → Prop} (p s : Nat) : ∀ (bd : List (Nat × Lazy S))
    (bs : List ((Nat × Lazy S) × (Nat × Lazy S))), leapBonds p s bd = some bs → (∀ e ∈ bondEntries bd, Q e.1) →
      (∀ e ∈ bondEntries (bs.map Prod.fst), Q e.1) ∧ ∀ e ∈ bondEntries (bs.map Prod.snd), Q e.1
  | [], bs, h, _ => by
    rw [leapBonds] at h; cases h
    exact ⟨fun e he => by simp [bondEntries] at he, fun e he => by simp [bondEntries] at he⟩
  | (o, l) :: rest, bs, h, hq => by
    rw [leapBonds] at h
    obtain ⟨⟨b, r⟩, hl, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rs, hr, h⟩ := Option.map_eq_some_iff.mp h
    cases h
    have L := lazyLeap_lab p s l _ hl (fun e he => hq e (by simp [bondEntries, he]))
    have R := leapBonds_lab p s rest rs hr (fun e he => hq e (by simp [bondEntries, he]))
    have qo : Q o := hq (o, l) (by simp [bondEntries])
    refine ⟨fun e he => ?_, fun e he => ?_⟩
    · simp only [List.map_cons, bondEntries, List.mem_append, List.mem_cons] at he
      rcases he with (rfl | he) | he
      · exact qo
      · exact L.1 e he
      · exact R.1 e he
    · simp only [List.map_cons, bondEntries, List.mem_append, List.mem_cons] at he
      rcases he with (rfl | he) | he
      · exact qo
      · exact L.2 e he
      · exact R.2 e he
end

/-- The loop of `+leap`: the rest and every `by` have their entries at labels of the input's. -/
theorem leapLoop_lab {Q : Nat → Prop} (sur : Sure S) : ∀ (ps : List (Nat × Nat)) (lab : Lazy S) (bys : List (Lazy S))
    (rest : Lazy S) (out : List (Lazy S)), leapLoop sur ps lab bys = some (some (rest, out)) →
    (∀ e ∈ entries lab, Q e.1) → (∀ b ∈ bys, ∀ e ∈ entries b, Q e.1) →
    (∀ e ∈ entries rest, Q e.1) ∧ ∀ b ∈ out, ∀ e ∈ entries b, Q e.1
  | [], lab, bys, rest, out, h, hl, hb => by
    rw [leapLoop] at h
    split at h
    · cases h
    · cases h
      rcases lab with ⟨s', f, b⟩
      exact ⟨fun e he => hl e (by simpa [entries] using he), hb⟩
  | (p, s) :: ps, lab, bys, rest, out, h, hl, hb => by
    rw [leapLoop] at h
    obtain ⟨⟨b, r⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
    have L := lazyLeap_lab p s lab _ h1 hl
    dsimp only at h
    split at h
    · exact leapLoop_lab sur ps lab bys rest out h hl hb
    · exact leapLoop_lab sur ps r (b :: bys) rest out h L.2 fun b' hb' => by
        rcases List.mem_cons.mp hb' with rfl | hb'
        · exact L.1
        · exact hb b' hb'

/-- **`+leap`**: the rest and every `by` have their entries at labels of the input's. -/
theorem leap_lab {Q : Nat → Prop} {laz rest : Lazy S} {q r : Nomm} {bys : List (Lazy S)}
    (h : leap laz q r = some (some (rest, bys))) (hq : ∀ e ∈ entries laz, Q e.1) :
    (∀ e ∈ entries rest, Q e.1) ∧ ∀ b ∈ bys, ∀ e ∈ entries b, Q e.1 := by
  unfold leap at h
  split at h
  · cases h
  · obtain ⟨pas, -, h⟩ := Option.bind_eq_some_iff.mp h
    rcases laz with ⟨s, f, b⟩
    exact leapLoop_lab s pas _ [] rest bys h (fun e he => hq e (by simpa [entries] using he))
      (fun b hb => absurd hb List.not_mem_nil)

#check @sbind_some
#check @pastL_lab
#check @lazyBound_lab
#check @intoLoopL_lab
#check @intoL_lab
#check @splitL_lab
#check @fromL_lab
#check @pastFork_lab
#check @lazyShut_lab
#check @lazyShutS_lab
#check @leap_lab

end Raw
end SkaModel
end Formalization
