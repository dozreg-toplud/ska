import proofs.Link.Analysis.Axes
import proofs.Link.Analysis.EvGo
import proofs.Link.Hoon.Mink
import proofs.Sound.Analysis.EvReads
import proofs.Sound.Analysis.PassTidy
import proofs.Total.EvalM

/-!
# `+eval:ev` returns

**`evalM_returns`**: the model `evalM` of the door `+ev` has a result at every call that `+ska-callgraph` makes: at
`sta = |`, at the fuel `+ev-fuel`, and on a loosely tidy sock.  Nothing is asked of the registrations, as their
templates are tidy by the type `Regs`.  A run that is out of fuel, or that stops, is a result (`EvEnd.fail`); what is
shown is that nothing in the door crashes:

* `+pull:so`, `+pat:ca` and `+lot:ca` crash at the axis `0`, and no value of a run is at the axis `0` (`EvOk`);
* `+huge:so` in `+chain-cape` crashes on a sock whose cape is a cell over an atom, and neither a template nor a part of
  a loosely tidy sock is one;
* `+code:ev` starts again only where its axis is in `cal`, and then at a larger axis, so the number of restarts that the
  model allows, the largest member of `cal`, is enough (`codeF_ret`).
-/

set_option autoImplicit false

namespace Formalization
namespace Link

open Nock Formalization.SkaModel Formalization.SkaModel.Ana Formalization.SkaModel.Jug Formalization.Compiler

/-- The computation has a result. -/
def HasRes {α : Type} (x : Option α) : Prop := ∃ r, x = some r

theorem HasRes.some {α : Type} (a : α) : HasRes (some a) := ⟨a, rfl⟩

theorem HasRes.bind {α β : Type} {x : Option α} {f : α → Option β} (h : HasRes x) (hf : ∀ a, x = Option.some a → HasRes (f a)) :
    HasRes (x.bind f) := by
  obtain ⟨a, rfl⟩ := h
  exact hf a rfl

theorem HasRes.map {α β : Type} {x : Option α} {f : α → β} (h : HasRes x) : HasRes (x.map f) := by
  obtain ⟨a, rfl⟩ := h
  exact ⟨_, rfl⟩

theorem HasRes.andThen {α β : Type} {x : EvR FinMap α} {f : α → EvSt FinMap → EvR FinMap β} (h : HasRes x)
    (hf : ∀ v st, x = Option.some (EvRan.ran v st) → HasRes (f v st)) : HasRes (x.andThen f) := by
  obtain ⟨r, rfl⟩ := h
  cases r with
  | stop n => exact ⟨_, rfl⟩
  | ran v st => exact hf v st rfl

theorem HasRes.ite {α : Type} {c : Prop} [Decidable c] {x y : Option α} (h1 : c → HasRes x) (h2 : ¬ c → HasRes y) :
    HasRes (if c then x else y) := by
  split
  · exact h1 (by assumption)
  · exact h2 (by assumption)

theorem pull_rets {a : Nat} (ha : a ≠ 0) (s : Sock) : HasRes (So.pull s a) := so_pull_some ha s

theorem lot_rets {a : Nat} (ha : a ≠ 0) (c : Cape) : HasRes (Ca.lot c a) := by
  unfold Ca.lot; rw [ite_eq_right ha]; exact ⟨_, rfl⟩

theorem read_rets {a : Nat} (ha : a ≠ 0) (st : EvSt FinMap) : HasRes (st.read a) :=
  have ⟨_, _, h⟩ := EvSt.read_eq st ha
  ⟨_, h⟩

theorem evSockOf_rets (suk : Sock) : ∀ v : EvVal, v.NoAx0 → HasRes (evSockOf suk v)
  | EvVal.konst _, _ => ⟨_, rfl⟩
  | EvVal.rest _, h => pull_rets h suk
  | EvVal.pair h t, hv => (evSockOf_rets suk h hv.1).bind fun _ _ => (evSockOf_rets suk t hv.2).map

/-! ## The door -/

/-- **What is asked of the door**: a loosely tidy sock, and a `+chain-cape` that has a result on loosely tidy socks. -/
structure DoorOK (D : EvDoor) : Prop where
  suk : TidyLoose D.suk
  chain : ∀ s, TidyLoose s → HasRes (D.chain s)

variable {D : EvDoor}

/-- The walk of `+code:ev` has a result, where the loop has one at the child of the axis that it starts again at. -/
theorem codeWalk_rets (hD : DoorOK D) (cal : FinMap Nat Unit) (up : Nat → Option Bool) (a : Nat)
    (hup : Treap.has cal a = true → HasRes (up (peg a 3))) : ∀ (r n : Nat) (s : List Bool), 1 ≤ r → n ≠ 0 →
      axisPath r = some s → pegPath n s = a → HasRes (D.codeWalk cal up n r) := by
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
  intro n s hr hn hs hp
  rw [EvDoor.codeWalk.eq_def]
  refine (pull_rets hn _).bind fun k hk => (hD.chain k (tidyLoose_pull hD.suk hk)).bind fun t _ => ?_
  refine HasRes.bind (by cases t with | none => exact ⟨_, rfl⟩ | some c => exact (lot_rets (by omega) c).map) fun inTem _ => ?_
  have step : ∀ h2 : 2 ≤ r, HasRes (D.codeWalk cal up (peg n (cap r)) (mas r)) := by
    intro h2
    have hcap := SkaModel.cap_cases r h2
    have h3 := Hoon.axisPath_cap_mas r h2
    rw [capF_eq_cap, masF_eq_mas, hs] at h3
    obtain ⟨s', hs', he⟩ := Option.map_eq_some_iff.1 h3.symm
    refine ih (mas r) (mas_lt r (by omega)) _ s' (mas_pos r h2) ?_ hs' ?_
    · have := two_le_peg (a := n) (b := cap r) hn (by omega)
      omega
    · subst he
      rcases hcap with e | e
      · rw [e] at hp ⊢
        rw [peg_eq_pegPath 2 n [false] (by decide) (by decide)]
        exact hp
      · rw [e] at hp ⊢
        rw [peg_eq_pegPath 3 n [true] (by decide) (by decide)]
        exact hp
  refine HasRes.ite (fun _ => ⟨_, rfl⟩) fun _ => HasRes.ite (fun hc => ?_) fun _ => ?_
  · split
    · have h1 : r = 1 := by omega
      subst h1
      simp only [axisPath_one, Option.some.injEq] at hs
      subst hs
      have e : n = a := hp
      subst e
      exact hup hc
    · refine HasRes.ite (fun _ => ⟨_, rfl⟩) fun hc2 => ?_
      have := step (by omega)
      rwa [(SkaModel.cap_cases r (by omega)).resolve_left hc2] at this
  · split
    · exact ⟨_, rfl⟩
    · exact step (by omega)

theorem has_lt_evAbove {cal : FinMap Nat Unit} {a : Nat} (h : Treap.has cal a = true) : a < evAbove cal := by
  obtain ⟨u, hu⟩ := (Treap.has_iff _ _).1 h
  have hm : (a, u) ∈ Treap.tap cal := (Treap.mem_tap _ _ _).2 hu
  have key : ∀ (l : List (Nat × Unit)) (b x : Nat), (x ≤ b ∨ ∃ p ∈ l, x ≤ p.1 + 1) →
      x ≤ l.foldl (fun n p => max n (p.1 + 1)) b := by
    intro l
    induction l with
    | nil => intro b x h; exact h.elim id fun ⟨_, h, _⟩ => by cases h
    | cons q l ih =>
      intro b x h
      refine ih _ _ ?_
      rcases h with h | ⟨p, hp, h⟩
      · exact Or.inl (Nat.le_trans h (Nat.le_max_left _ _))
      · rcases List.mem_cons.1 hp with rfl | hp
        · exact Or.inl (Nat.le_trans h (Nat.le_max_right _ _))
        · exact Or.inr ⟨p, hp, h⟩
  exact key _ 0 (a + 1) (Or.inr ⟨_, hm, Nat.le_refl _⟩)

/-- **The restarts of `+code:ev` are enough.** -/
theorem codeF_rets (hD : DoorOK D) (cal : FinMap Nat Unit) : ∀ g a, a ≠ 0 → evAbove cal ≤ g + a → HasRes (D.codeF cal g a) := by
  intro g
  induction g with
  | zero =>
    intro a ha hg
    obtain ⟨q, hq⟩ := axisPath_pos a (by omega)
    refine codeWalk_rets hD cal _ a (fun h => ?_) a 1 q (by omega) (by decide) hq ?_
    · have := has_lt_evAbove h; omega
    · rw [← peg_eq_pegPath a 1 q (by omega) hq, peg_top]
  | succ g ih =>
    intro a ha hg
    obtain ⟨q, hq⟩ := axisPath_pos a (by omega)
    refine codeWalk_rets hD cal _ a (fun h => ?_) a 1 q (by omega) (by decide) hq ?_
    · have e : peg a 3 = a * 2 + 1 := peg_eq_pegPath 3 a [true] (by decide) (by decide)
      rw [e]
      exact ih _ (by omega) (by omega)
    · rw [← peg_eq_pegPath a 1 q (by omega) hq, peg_top]

theorem code_rets (hD : DoorOK D) {a : Nat} (ha : a ≠ 0) (cal : FinMap Nat Unit) : HasRes (D.code a cal) :=
  codeF_rets hD cal _ a ha (by omega)

theorem real_rets (hD : DoorOK D) : ∀ (v : EvVal) (st : EvSt FinMap) (cod : Bool), v.NoAx0 → HasRes (D.real v st cod)
  | EvVal.konst n, st, cod, _ => by unfold EvDoor.real; exact ⟨_, rfl⟩
  | EvVal.pair h t, st, cod, hv => by
    unfold EvDoor.real
    exact HasRes.ite (fun _ => ⟨_, rfl⟩) fun _ => (real_rets hD h _ cod hv.1).andThen fun _ _ _ =>
      (real_rets hD t _ cod hv.2).andThen fun _ _ _ => ⟨_, rfl⟩
  | EvVal.rest a, st, cod, hv => by
    unfold EvDoor.real
    refine (HasRes.ite (fun _ => ⟨_, rfl⟩) fun _ => (code_rets hD hv st.cal).map).bind fun may _ =>
      HasRes.ite (fun _ => ⟨_, rfl⟩) fun _ => (pull_rets hv _).bind fun s _ => ?_
    cases s with
    | void => exact ⟨_, rfl⟩
    | mk c d => exact HasRes.ite (fun _ => ⟨_, rfl⟩) fun _ => (read_rets hv st).map

theorem flag_rets (hD : DoorOK D) (v : EvVal) (st : EvSt FinMap) (hv : v.NoAx0) : HasRes (D.flag v st) := by
  unfold EvDoor.flag
  refine (real_rets hD v st false hv).bind fun z _ => ?_
  split
  · refine (HasRes.ite (fun _ => ⟨_, rfl⟩) fun _ => (code_rets hD hv st.cal).map).bind fun may _ =>
      HasRes.ite (fun _ => ⟨_, rfl⟩) fun _ => (lot_rets hv _).bind fun k _ => HasRes.ite (fun _ => ⟨_, rfl⟩) fun _ =>
        (pull_rets hv _).bind fun s _ => ?_
    split
    · exact HasRes.ite (fun _ => (read_rets hv st).map) fun _ => ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem built_rets (D : EvDoor) {a : Nat} (ha : a ≠ 0) : HasRes (D.built a) := by
  unfold EvDoor.built
  split
  · exact ⟨_, rfl⟩
  · exact (pull_rets ha _).map

theorem cell_rets (hD : DoorOK D) (v : EvVal) (st : EvSt FinMap) (hv : v.NoAx0) : HasRes (D.cell v st) := by
  unfold EvDoor.cell
  split
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact (built_rets D hv).bind fun _ _ => HasRes.ite (fun _ => ⟨_, rfl⟩) fun _ => (real_rets hD _ st false hv).map

theorem shape_rets (D : EvDoor) (v : EvVal) (hv : v.NoAx0) : HasRes (D.shape v) := by
  unfold EvDoor.shape
  split
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact (built_rets D hv).map

theorem jetFuel_rets (hD : DoorOK D) (v : EvVal) (st : EvSt FinMap) (hv : v.NoAx0) : HasRes (D.jetFuel v st) := by
  unfold EvDoor.jetFuel
  split
  · exact ⟨_, rfl⟩
  · rename_i b bst h
    exact (real_rets hD b bst true (EvDoor.slot_noAx0 D hv h)).map

theorem evLast_ne : ∀ (c : Cape) (d : Noun) (a r : Nat), a ≠ 0 → evLast c d a = some r → r ≠ 0
  | c, d, a, r, ha, h => by
    obtain ⟨q, hq⟩ := axisPath_pos a (by omega)
    obtain ⟨_, _, h, -⟩ := evLast_path c d a r q (by omega) hq h
    exact h

theorem firmLoop_rets (hD : DoorOK D) (st : EvSt FinMap) : ∀ (l : List Nat) (pin : Cape), (∀ i ∈ l, i ≠ 0) →
    HasRes (D.firmLoop st l pin)
  | [], _, _ => ⟨_, rfl⟩
  | i :: l, pin, h => by
    have hi := h i List.mem_cons_self
    have hl : ∀ j ∈ l, j ≠ 0 := fun j hj => h j (List.mem_cons_of_mem _ hj)
    unfold EvDoor.firmLoop
    refine (lot_rets hi _).bind fun r _ => (HasRes.ite (fun _ => ⟨_, rfl⟩) fun _ => HasRes.ite (fun _ => ⟨_, rfl⟩) fun _ =>
      built_rets D hi).bind fun free _ => HasRes.ite (fun _ => firmLoop_rets hD st l _ hl) fun _ =>
        (pull_rets hi _).bind fun s _ => ?_
    split
    · exact ⟨_, rfl⟩
    · split
      · exact ⟨_, rfl⟩
      · rename_i a ha
        have h0 := evLast_ne _ _ _ _ hi ha
        refine (code_rets hD h0 _).bind fun cd _ => HasRes.ite (fun _ => ⟨_, rfl⟩) fun _ => ?_
        refine HasRes.bind ?_ fun p _ => firmLoop_rets hD st l _ hl
        unfold Ca.pat; rw [ite_eq_right h0]; exact HasRes.ite (fun _ => ⟨_, rfl⟩) fun _ => ⟨_, rfl⟩

/-! ## The run -/

/-- `run` has a result at the states of the fuel `g`. -/
def GoRets (g : Nat) (run : EvVal → Noun → EvSt FinMap → EvR FinMap EvVal) : Prop :=
  ∀ s f st, s.NoAx0 → EvOk g st → HasRes (run s f st)

theorem goStep_rets (hD : DoorOK D) {g : Nat} {run : EvVal → Noun → EvSt FinMap → EvR FinMap EvVal} (hk : GoKeeps g run)
    (hr : GoRets g run) (s : EvVal) (f : Noun) (st : EvSt FinMap) (hs : s.NoAx0) (hst : EvOk g st) :
    HasRes (goStep D run s f st) := by
  have sub : ∀ {β : Type} (x : EvVal) (b : Noun) (t : EvSt FinMap) (K : EvVal → EvSt FinMap → EvR FinMap β),
      x.NoAx0 → EvOk g t → (∀ v u, v.NoAx0 → EvOk g u → HasRes (K v u)) → HasRes ((run x b t).andThen K) :=
    fun x b t K hx ht hK => (hr x b t hx ht).andThen fun v u e => hK v u (hk.val e hx ht) (hk.st e hx ht)
  have rd : ∀ {β : Type} (v : EvVal) (t : EvSt FinMap) (cod : Bool) (K : Noun → EvSt FinMap → EvR FinMap β),
      v.NoAx0 → EvOk g t → (∀ z u, EvOk g u → HasRes (K z u)) → HasRes ((D.real v t cod).andThen K) :=
    fun v t cod K hv ht hK => (real_rets hD v t cod hv).andThen fun z u e => hK z u (ht.real e)
  unfold goStep
  split
  · exact ⟨_, rfl⟩
  · exact sub _ _ _ _ hs hst fun _ _ _ h1 => sub _ _ _ _ hs h1 fun _ _ _ _ => ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact sub _ _ _ _ hs hst fun _ _ hx h1 => sub _ _ _ _ hs h1 fun _ _ hy h2 => rd _ _ _ _ hy h2 fun _ _ h3 =>
      hr _ _ _ hx h3.cal2
  · exact sub _ _ _ _ hs hst fun _ _ hx _ => (cell_rets hD _ _ hx).andThen fun _ _ _ => ⟨_, rfl⟩
  · refine sub _ _ _ _ hs hst fun _ _ hx h1 => rd _ _ _ _ hx h1 fun z _ _ => ?_
    cases z <;> exact ⟨_, rfl⟩
  · exact sub _ _ _ _ hs hst fun _ _ hx h1 => sub _ _ _ _ hs h1 fun _ _ hy h2 => HasRes.ite (fun _ => ⟨_, rfl⟩) fun _ =>
      (shape_rets D _ hx).bind fun _ _ => (shape_rets D _ hy).bind fun _ _ => HasRes.ite (fun _ => ⟨_, rfl⟩) fun _ =>
        rd _ _ _ _ hx h2 fun _ _ h3 => rd _ _ _ _ hy h3 fun _ _ _ => ⟨_, rfl⟩
  · refine sub _ _ _ _ hs hst fun _ _ hx h1 => (flag_rets hD _ _ hx).andThen fun z _ e => ?_
    have h2 := h1.flag e
    unfold goIf
    split
    · exact hr _ _ _ hs h2
    · exact hr _ _ _ hs h2
    · exact ⟨_, rfl⟩
  · exact sub _ _ _ _ hs hst fun _ _ hx h1 => hr _ _ _ hx h1
  · exact sub _ _ _ _ hs hst fun _ _ hx h1 => hr _ _ _ (evCons_noAx0 hx hs) h1
  · refine sub _ _ _ _ hs hst fun _ _ hx h1 => (jetFuel_rets hD _ _ hx).bind fun _ en => (HasRes.some _).andThen fun _ _ e => ?_
    have e := Option.some.inj e
    exact rd _ _ _ _ (EvDoor.slot_noAx0 D hx e) (EvOk.slot hx (h1.jet en) e) fun _ _ h3 => hr _ _ _ hx h3.cal9
  · exact sub _ _ _ _ hs hst fun _ _ _ h1 => sub _ _ _ _ hs h1 fun _ _ _ _ => ⟨_, rfl⟩
  · exact HasRes.ite (fun _ => ⟨_, rfl⟩) fun _ => hr _ _ _ hs hst
  · refine HasRes.ite (fun _ => ⟨_, rfl⟩) fun _ => sub _ _ _ _ hs hst fun _ _ hx h1 => ?_
    unfold EvDoor.hint
    refine HasRes.ite (fun _ => ?_) fun _ => sub _ _ _ _ hs h1 fun _ _ hy h2 => HasRes.ite (fun _ => ⟨_, rfl⟩) fun _ =>
      (evSockOf_rets _ _ hy).bind fun _ _ => HasRes.ite (fun _ => ⟨_, rfl⟩) fun _ => HasRes.ite (fun _ => ⟨_, rfl⟩) fun _ =>
        (evSockOf_rets _ _ hx).map
    split
    · exact ⟨_, rfl⟩
    · exact sub _ _ _ _ hs h1 fun _ _ _ _ => ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem goF_rets (hD : DoorOK D) : ∀ g, GoRets g (D.goF g)
  | 0 => fun s f st _ _ => by rw [EvDoor.goF.eq_def]; exact ⟨_, rfl⟩
  | g + 1 => fun s f st hs hst => by
    rw [goF_succ]
    unfold goTop
    exact HasRes.ite (fun _ => ⟨_, rfl⟩) fun h => goStep_rets hD (goF_keeps D g) (goF_rets hD g) _ _ _ hs (hst.pred h)

/-- **`+eval:ev` has a result.** -/
theorem eval_rets (hD : DoorOK D) (fol : Noun) (fel : Nat) (cor : Bool) : HasRes (D.eval FinMap fol fel cor) := by
  rw [eval_eq_top]
  unfold evalTop
  have h1 : (EvVal.rest 1).NoAx0 := show (1 : Nat) ≠ 0 by decide
  refine (goF_rets hD fel _ _ _ h1 (EvOk.init fel cor)).bind fun r hr => ?_
  cases r with
  | stop n => exact ⟨_, rfl⟩
  | ran v rst =>
    obtain ⟨hv, ho⟩ := goF_keeps D fel _ _ _ _ hr h1 (EvOk.init fel cor)
    refine (real_rets hD v rst false hv).bind fun z hz => ?_
    cases z with
    | stop n => exact HasRes.ite (fun _ => ⟨_, rfl⟩) fun _ => (evSockOf_rets _ _ hv).map
    | ran n zst => exact HasRes.map (firmLoop_rets hD zst _ _ (ho.real hz).pins)

end Link

namespace SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Ana Formalization.SkaModel.Jug Formalization.Link

/-! ## At typed registrations -/

theorem chainTems_rets {bus : Sock} (hb : TidyLoose bus) : ∀ l : List Sock, (∀ t ∈ l, TidyLoose t) → HasRes (chainTems bus l)
  | [], _ => ⟨_, rfl⟩
  | Sock.void :: l, h => by
    unfold chainTems; exact chainTems_rets hb l fun t ht => h t (List.mem_cons_of_mem _ ht)
  | Sock.mk c d :: l, h => by
    unfold chainTems
    exact HasRes.bind (huge_tidyLoose (h _ List.mem_cons_self) hb) fun _ _ => HasRes.ite (fun _ => ⟨_, rfl⟩) fun _ =>
      chainTems_rets hb l fun t ht => h t (List.mem_cons_of_mem _ ht)

theorem chainPaths_rets {P : Type} {tems : P → List Sock} (ht : ∀ p, ∀ t ∈ tems p, TidyLoose t) {bus : Sock}
    (hb : TidyLoose bus) : ∀ l : List P, HasRes (chainPaths tems bus l)
  | [] => ⟨_, rfl⟩
  | p :: l => by
    unfold chainPaths
    refine (chainTems_rets hb _ (ht p)).bind fun r _ => ?_
    cases r with
    | some c => exact ⟨_, rfl⟩
    | none => exact chainPaths_rets ht hb l

/-- **`+chain-cape` has a result on every loosely tidy sock, at every value of the registrations.** -/
theorem chainCape_rets (r : Regs) {bus : Sock} (hb : TidyLoose bus) : HasRes (r.chainCape bus) := by
  unfold Regs.chainCape Ana.chainCape
  split
  · refine HasRes.ite (fun _ => ⟨_, rfl⟩) fun _ => HasRes.ite (fun _ => ⟨_, rfl⟩) fun _ => chainPaths_rets (fun p t ht => ?_) hb _
    obtain ⟨k, _, rfl⟩ := List.mem_map.1 ht
    exact tidy_loose k.1.2.1
  · exact ⟨_, rfl⟩

/-- **Every call of `+eval:ev` that the analysis makes has a result.** -/
theorem evalM_returns {c : EvCall Regs} (hs : c.sta = false) (hf : c.fuel = evFuel) (hk : TidyLoose c.suk) :
    ∃ e, evalM c = some e := by
  unfold evalM
  rw [ite_eq_right (by simp [hs, hf])]
  exact eval_rets ⟨hk, fun _ h => chainCape_rets c.reg h⟩ _ _ _

end SkaModel.Total
end Formalization
