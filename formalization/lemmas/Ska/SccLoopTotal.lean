import lemmas.Ska.SccLoop
import lemmas.Ska.SccLoopCycle

/-! # When the loop of `+compile-scc-in` ends: `Ranked` (README Gaps 21.8.5)

`cyc_never` (`Ska/SccLoopCycle.lean`) shows that `Hyp` does not make the sweep loop end: a
member compile whose `need-new` follows `this ↦ bTT ↦ bBig ↦ this` keeps changing its entry.
`Ranked` is the hypothesis on the member compile that excludes such a fall: a rank on the
entries of each member, at most `H`, that `need-pessimized` can only raise, where the entry
`prev` it is taken with is the member's own view of itself (`+callee-need` reads the entry of
`map-local`).

**Since the pill switch of 2026-12-04 (Hoon 2b315ccb) the end of the loop is a FIELD of `Ranked`
(`ends`), not a theorem.**  Until then `member` kept `sur` after `4 * |scc|` compiles (`keep`),
and the loop was proved to return on the fuel `4 * |scc| + |order| * (H + 1) + 2`: the measure
added the ticks left before `keep` (`4 * |scc| - tick`) to the need ranks left, a change before
`keep` cost a tick, and a change after `keep` raised the rank of the entry, since `sur` was then
frozen (`moved` false).  The cap is gone: a member that is not `free` meets its `sur` with the
entry of `sure.cache` (`+meet-sure`), so `sur` can move at any tick, and it moves down in the
order of `+meet-sure` only between two changes of a need.  What is proved here of the new loop:

* `member_phiB`, `sweepStep_psi`: a compile never raises the need ranks left (`phi`, over
  `order`: `H + 1` for a member without an entry, `H - rk prev` for one with the entry `prev`), a
  compile that changes the need of its entry (`nee`) lowers them, and so does a compile that
  reports a change without a move of `sur`.  So a need changes at most `|order| * (H + 1)` times;
* `loop_total`: the loop returns on the fuel `mu st + 2` for ANY measure `mu` such that a compile
  does not raise `mu + nch` (`nch` the number of compiles that reported a change); a sweep without
  a change is followed by a sweep that compiles nothing (`quiet_clean`).  The measure of the old
  loop was one such; for the new loop it needs, beside `phi`, a rank on `sur` that `+meet-sure`
  lowers and a bound on the `sur` a free compile gives (NOT proved, nobody has it);
* `compileSccIn_total`: the model returns at the fuel `r.fuel st0`, by the field `ends`.

`cyc_not_ranked`: the configuration of `cyc_never` is not `Ranked`. -/

namespace Formalization.SkaModel.SccLoop
open Formalization.SkaModel Formalization.SkaModel.Comp

variable {B N : Type} [DecidableEq B] [DecidableEq N]

/-- **The hypothesis under which the loop ends.**  A rank on the entries of each member,
bounded by `H`, that a `%must` compile raises whenever its `need-pessimized` (the
`+msg-need-ord` of `need-new` with the entry `vn b`, which is the member's view of itself)
differs from the entry.  On the real compiler: README Gaps 21.8.5 (`tools/hoon/sccfall.py`, the
probe tables).  `ends`: the model returns on some fuel, from every `sure.cache`: with the cap on
`sur` it followed from the rank (file comment), with `+meet-sure` it is ASKED. -/
structure Ranked (c : Cfg B N) where
  rk : B → N → Nat
  H : Nat
  le_H : ∀ b p, rk b p ≤ H
  up : ∀ b (vn vs : B → N), c.msg b (c.comp b Mode.must vn vs).nn (vn b) ≠ vn b →
    rk b (vn b) < rk b (c.msg b (c.comp b Mode.must vn vs).nn (vn b))
  ends : ∀ st0 : St B N, ∃ n, (compileSccIn c false n st0).isSome

/-- A fuel on which the model returns from `st0`. -/
noncomputable def Ranked.fuel {c : Cfg B N} (r : Ranked c) (st0 : St B N) : Nat :=
  Classical.choose (r.ends st0)

/-- The part of the measure of one member. -/
def phiB {c : Cfg B N} (r : Ranked c) (st : St B N) (b : B) : Nat :=
  match st.ml b with
  | none => r.H + 1
  | some p => r.H - r.rk b p

/-- The need ranks left. -/
def phi {c : Cfg B N} (r : Ranked c) (st : St B N) : Nat :=
  (c.order.map (phiB r st)).sum

/-- The compiles that reported a change (ghost: from the trace). -/
def nch (st : St B N) : Nat := (st.tr.filter (fun e => e.ch)).length

/-- What the loop keeps: a member with an entry has an entry of `sure.cache`, and the ticks of
the changes are at most `tick`. -/
def Ok (st : St B N) : Prop :=
  (∀ b, (st.ml b).isSome → (st.sure b).isSome) ∧ ∀ k, (st.chg k).getD 0 ≤ st.tick

theorem sum_map_le {l : List B} {f g : B → Nat} (h : ∀ x ∈ l, g x ≤ f x) :
    (l.map g).sum ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := h a (by simp)
    have h2 := ih (fun x hx => h x (by simp [hx]))
    omega

theorem sum_map_lt {l : List B} {f g : B → Nat} (h : ∀ x ∈ l, g x ≤ f x) {b : B} (hb : b ∈ l)
    (hlt : g b < f b) : (l.map g).sum < (l.map f).sum := by
  induction l with
  | nil => cases hb
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := h a (by simp)
    have h2 := sum_map_le (l := l) (f := f) (g := g) (fun x hx => h x (by simp [hx]))
    rcases List.mem_cons.mp hb with e | hb'
    · subst e; omega
    · have := ih (fun x hx => h x (by simp [hx])) hb'; omega

/-! ## One compile -/

theorem filter_ch_snoc (l : List (Ev B N)) (e : Ev B N) :
    ((l ++ [e]).filter (fun e => e.ch)).length =
      (l.filter (fun e => e.ch)).length + (if e.ch then 1 else 0) := by
  cases h : e.ch <;> simp [List.filter_append, h]

theorem member_tr (c : Cfg B N) (top : B → N) (b : B) (m : Mode) (keep : Bool) (st : St B N) :
    nch (member c top b m keep st).2 = nch st + (if (member c top b m keep st).1 then 1 else 0) := by
  unfold nch member
  exact filter_ch_snoc _ _

theorem member_phiB_ne {c : Cfg B N} (r : Ranked c) (top : B → N) (b : B) (m : Mode)
    (keep : Bool) (st : St B N) {x : B} (hx : x ≠ b) :
    phiB r (member c top b m keep st).2 x = phiB r st x := by
  unfold phiB; rw [(member_ml_ne c top b m keep st hx).1]

/-- The compile of `b` does not raise its part of the measure, lowers it when the need of the
entry changes (`nee`), and lowers it when it reports a change though `sur` is the entry of
`sure.cache` (`moved` false). -/
theorem member_phiB {c : Cfg B N} (r : Ranked c) (top : B → N) (b : B) (keep : Bool)
    (st : St B N) :
    phiB r (member c top b Mode.must keep st).2 b ≤ phiB r st b ∧
    (nee st (member c top b Mode.must keep st).2.ml b = true →
      phiB r (member c top b Mode.must keep st).2 b < phiB r st b) ∧
    (keptSur c.meet Mode.must keep (st.sure b) (c.comp b Mode.must (viewN top st) (viewS c st)).sur
        = (st.sure b).getD c.none →
      (member c top b Mode.must keep st).1 = true →
      phiB r (member c top b Mode.must keep st).2 b < phiB r st b) := by
  rcases hml : st.ml b with _ | prev
  · simp only [member, phiB, nee, hml, upd_same]
    have := r.le_H b (c.comp b Mode.must (viewN top st) (viewS c st)).nn
    exact ⟨by omega, fun _ => by omega, fun _ _ => by omega⟩
  · have hv : viewN top st b = prev := by simp [viewN, hml]
    have hup := r.up b (viewN top st) (viewS c st)
    rw [hv] at hup
    simp only [member, phiB, nee, hml, upd_same]
    by_cases he : c.msg b (c.comp b Mode.must (viewN top st) (viewS c st)).nn prev = prev
    · rw [he]
      refine ⟨Nat.le_refl _, fun hn => by simp at hn, fun hs hch => ?_⟩
      simp [hs] at hch
    · have h1 := hup he
      have h2 := r.le_H b (c.msg b (c.comp b Mode.must (viewN top st) (viewS c st)).nn prev)
      exact ⟨by omega, fun _ => by omega, fun _ _ => by omega⟩

/-- **One step of a sweep** keeps `Ok`. -/
theorem sweepStep_ok (c : Cfg B N) (top : B → N) (st : St B N) (b : B) (h : Ok st) :
    Ok (sweepStep c top st b) := by
  unfold sweepStep
  split
  · next hd =>
    obtain ⟨ch, st', hm⟩ : ∃ ch st', member c top b Mode.must (!free st b) st = (ch, st') :=
      ⟨_, _, rfl⟩
    have hms := member_ml_some c top b Mode.must (!free st b) st
    have hne : ∀ x, x ≠ b → st'.ml x = st.ml x ∧ st'.sure x = st.sure x := by
      intro x hx
      have e2 := member_ml_ne c top b Mode.must (!free st b) st hx
      rw [hm] at e2; exact ⟨e2.1, e2.2.1⟩
    have hcg := member_chg c top b Mode.must (!free st b) st
    simp only
    rw [hm] at hms hcg ⊢
    simp only at hms hcg ⊢
    refine ⟨?_, ?_⟩
    · intro x hx
      by_cases hxb : x = b
      · subst hxb; exact hms.2
      · have hx' : (st'.ml x).isSome = true := hx
        show (st'.sure x).isSome = true
        rw [(hne x hxb).1] at hx'; rw [(hne x hxb).2]; exact h.1 x hx'
    · intro k
      show ((if ch = true then upd st'.chg b (some (st.tick + 1)) else st'.chg) k).getD 0 ≤
        st.tick + 1
      have := h.2 k
      cases ch with
      | false => simp only [Bool.false_eq_true, ite_false, hcg]; omega
      | true =>
        simp only [ite_true]
        by_cases hkb : k = b
        · subst hkb; simp
        · rw [upd_ne _ _ hkb, hcg]; omega
  · exact h

/-- **One step of a sweep** does not raise the need ranks left, and lowers them when the need of
the member's entry changes. -/
theorem sweepStep_psi {c : Cfg B N} (r : Ranked c) (top : B → N) (st : St B N) (b : B)
    (hb : b ∈ c.order) :
    phi r (sweepStep c top st b) ≤ phi r st ∧
    (dirty c st b = true → nee st (member c top b Mode.must (!free st b) st).2.ml b = true →
      phi r (sweepStep c top st b) < phi r st) := by
  have hmp := member_phiB r top b (!free st b) st
  have hle : ∀ x ∈ c.order, phiB r (member c top b Mode.must (!free st b) st).2 x ≤ phiB r st x := by
    intro x _
    by_cases hx : x = b
    · subst hx; exact hmp.1
    · exact Nat.le_of_eq (member_phiB_ne r top b Mode.must (!free st b) st hx)
  unfold sweepStep
  split
  · have hphi : ∀ (a : Bool) (t n : Nat) (ran chg : B → Option Nat),
        phi r { (member c top b Mode.must (!free st b) st).2 with
                  any := a, tick := t, ned := n, ran := ran, chg := chg } =
          (c.order.map (phiB r (member c top b Mode.must (!free st b) st).2)).sum :=
      fun _ _ _ _ _ => rfl
    simp only [hphi]
    exact ⟨sum_map_le hle, fun _ hn => sum_map_lt hle hb (hmp.2.1 hn)⟩
  · next hd => exact ⟨Nat.le_refl _, fun h => absurd h hd⟩

/-! ## A sweep -/

theorem foldl_ok (c : Cfg B N) (top : B → N) (l : List B) (st : St B N) (h : Ok st) :
    Ok (l.foldl (sweepStep c top) st) := by
  induction l generalizing st with
  | nil => exact h
  | cons b l ih => exact ih _ (sweepStep_ok c top st b h)

/-- A sweep does not raise a measure that no step raises. -/
theorem foldl_psi {c : Cfg B N} (top : B → N) (mu : St B N → Nat)
    (hmu : ∀ st b, b ∈ c.order → Ok st →
      mu (sweepStep c top st b) + nch (sweepStep c top st b) ≤ mu st + nch st)
    (l : List B) (hl : ∀ b ∈ l, b ∈ c.order) (st : St B N) (h : Ok st) :
    mu (l.foldl (sweepStep c top) st) + nch (l.foldl (sweepStep c top) st) ≤ mu st + nch st := by
  induction l generalizing st with
  | nil => exact Nat.le_refl _
  | cons b l ih =>
    have h2 := hmu st b (hl b (by simp)) h
    have h4 := ih (fun x hx => hl x (by simp [hx])) _ (sweepStep_ok c top st b h)
    simp only [List.foldl_cons]
    omega

theorem sweepStep_nch (c : Cfg B N) (top : B → N) (st : St B N) (b : B) :
    nch st ≤ nch (sweepStep c top st b) ∧
    (nch (sweepStep c top st b) = nch st → (sweepStep c top st b).chg = st.chg) := by
  unfold sweepStep
  split
  · have hmt := member_tr c top b Mode.must (!free st b) st
    have hcg := member_chg c top b Mode.must (!free st b) st
    obtain ⟨ch, st', hm⟩ : ∃ ch st', member c top b Mode.must
        (!free st b) st = (ch, st') := ⟨_, _, rfl⟩
    simp only
    rw [hm] at hmt hcg ⊢
    simp only at hmt hcg ⊢
    show nch st ≤ nch st' ∧ (nch st' = nch st →
      (if ch = true then upd st'.chg b (some (st.tick + 1)) else st'.chg) = st.chg)
    cases ch with
    | false => simp only [Bool.false_eq_true, ite_false] at hmt ⊢; exact ⟨by omega, fun _ => hcg⟩
    | true => simp only [ite_true] at hmt ⊢; exact ⟨by omega, fun e => by omega⟩
  · exact ⟨Nat.le_refl _, fun _ => rfl⟩

theorem foldl_nch (c : Cfg B N) (top : B → N) (l : List B) (st : St B N) :
    nch st ≤ nch (l.foldl (sweepStep c top) st) := by
  induction l generalizing st with
  | nil => exact Nat.le_refl _
  | cons b l ih => exact Nat.le_trans (sweepStep_nch c top st b).1 (ih _)

theorem loopDirty_congr (c : Cfg B N) {s t : St B N} (b : B) (h1 : s.ran b = t.ran b)
    (h2 : s.chg = t.chg) : dirty c s b = dirty c t b := by
  unfold dirty; rw [h1, h2]

/-- A step that reports no change leaves every clean member clean. -/
theorem sweepStep_clean (c : Cfg B N) (top : B → N) (st : St B N) (x b : B)
    (hq : nch (sweepStep c top st x) = nch st) (hb : dirty c st b = false) :
    dirty c (sweepStep c top st x) b = false := by
  have hc := (sweepStep_nch c top st x).2 hq
  by_cases hd : dirty c st x = true
  · have hxb : b ≠ x := by intro e; subst e; rw [hb] at hd; cases hd
    have hr : (sweepStep c top st x).ran b = st.ran b := by
      unfold sweepStep; rw [if_pos hd]
      simp only [upd_ne _ _ hxb, member_ran]
    rw [loopDirty_congr c b hr hc]; exact hb
  · have : sweepStep c top st x = st := by unfold sweepStep; simp [hd]
    rw [this]; exact hb

/-- A step that compiles `x` and reports no change leaves `x` clean. -/
theorem sweepStep_self_clean (c : Cfg B N) (top : B → N) (st : St B N) (x : B) (h : Ok st)
    (hq : nch (sweepStep c top st x) = nch st) : dirty c (sweepStep c top st x) x = false := by
  have hc := (sweepStep_nch c top st x).2 hq
  by_cases hd : dirty c st x = true
  · have hr : (sweepStep c top st x).ran x = some (st.tick + 1) := by
      unfold sweepStep; rw [if_pos hd]; simp
    unfold dirty; rw [hr]
    simp only [List.any_eq_false, decide_eq_true_eq]
    intro k _
    rw [hc]; have := h.2 k; omega
  · have : sweepStep c top st x = st := by unfold sweepStep; simp [hd]
    rw [this]; simpa using hd

theorem foldl_clean (c : Cfg B N) (top : B → N) (l : List B) (st : St B N) (b : B)
    (hq : nch (l.foldl (sweepStep c top) st) = nch st) (hb : dirty c st b = false) :
    dirty c (l.foldl (sweepStep c top) st) b = false := by
  induction l generalizing st with
  | nil => exact hb
  | cons x l ih =>
    simp only [List.foldl_cons] at hq ⊢
    have h1 := (sweepStep_nch c top st x).1
    have h2 := foldl_nch c top l (sweepStep c top st x)
    exact ih _ (by omega) (sweepStep_clean c top st x b (by omega) hb)

/-- **A sweep that reports no change leaves every member clean**, so the next sweep compiles
nothing. -/
theorem quiet_clean (c : Cfg B N) (top : B → N) (l : List B) (st : St B N) (h : Ok st)
    (hq : nch (l.foldl (sweepStep c top) st) = nch st) :
    ∀ b ∈ l, dirty c (l.foldl (sweepStep c top) st) b = false := by
  induction l generalizing st with
  | nil => intro b hb; cases hb
  | cons x l ih =>
    simp only [List.foldl_cons] at hq ⊢
    have h1 := (sweepStep_nch c top st x).1
    have h2 := foldl_nch c top l (sweepStep c top st x)
    have hok := sweepStep_ok c top st x h
    intro b hb
    rcases List.mem_cons.mp hb with e | hb'
    · subst e
      exact foldl_clean c top l _ b (by omega) (sweepStep_self_clean c top st b h (by omega))
    · exact ih _ hok (by omega) b hb'

theorem foldl_clean_id (c : Cfg B N) (top : B → N) (l : List B) (st : St B N)
    (h : ∀ b ∈ l, dirty c st b = false) : l.foldl (sweepStep c top) st = st := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.foldl_cons]
    have : sweepStep c top st x = st := by unfold sweepStep; simp [h x (by simp)]
    rw [this]; exact ih (fun b hb => h b (by simp [hb]))

theorem loop_clean (c : Cfg B N) (top : B → N) (m : Nat) (s : St B N)
    (hs : sweep c top s = s) (ha : s.any = false) : (loop c top (m + 1) s).isSome := by
  simp only [loop, hs, ha]; simp

/-! ## The loop ends -/

/-- **The loop returns on the fuel `mu st + 2`** from a state that is `Ok`, for a measure `mu`
(of the state the Hoon has: not of `any`, not of the ghost `sw`) such that no step of a sweep
raises `mu + nch`. -/
theorem loop_total {c : Cfg B N} (top : B → N) (mu : St B N → Nat)
    (hgh : ∀ (s : St B N) (a : Bool) (w : List Bool), mu { s with any := a, sw := w } = mu s)
    (hmu : ∀ st b, b ∈ c.order → Ok st →
      mu (sweepStep c top st b) + nch (sweepStep c top st b) ≤ mu st + nch st) :
    ∀ n (st : St B N), Ok st → mu st + 2 ≤ n → (loop c top n st).isSome := by
  intro n
  induction n with
  | zero => intro st _ h; omega
  | succ n ih =>
    intro st hok hn
    have hps : mu (sweep c top st) + nch (sweep c top st) ≤ mu st + nch st :=
      foldl_psi top mu hmu c.order (fun b hb => hb) st hok
    have hok' : Ok (sweep c top st) := foldl_ok c top c.order st hok
    have hm : nch st ≤ nch (sweep c top st) := foldl_nch c top c.order st
    simp only [loop]
    split
    · by_cases hq : nch (sweep c top st) = nch st
      · have hcl : ∀ b ∈ c.order, dirty c (sweep c top st) b = false :=
          quiet_clean c top c.order st hok hq
        cases n with
        | zero => omega
        | succ m =>
          exact loop_clean c top m _ (foldl_clean_id c top c.order _ hcl) rfl
      · have e := hgh (sweep c top st) false ((sweep c top st).sw ++ [(sweep c top st).any])
        have h3 : mu (sweep c top st) + 2 ≤ n := by omega
        exact ih _ hok' (Nat.le_trans (Nat.le_of_eq (congrArg (fun x => x + 2) e)) h3)
    · simp

theorem sum_map_const (l : List B) (k : Nat) : (l.map (fun _ => k)).sum = l.length * k := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; rw [Nat.succ_mul]; omega

/-- The need ranks left are at most `|order| * (H + 1)`: with `sweepStep_psi`, a need of an entry
changes at most that many times in the sweeps. -/
theorem phi_le {c : Cfg B N} (r : Ranked c) (st : St B N) :
    phi r st ≤ c.order.length * (r.H + 1) := by
  unfold phi
  rw [← sum_map_const c.order (r.H + 1)]
  generalize c.order = l
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have : phiB r st a ≤ r.H + 1 := by unfold phiB; split <;> omega
    omega

/-- **`+compile-scc-in` returns** under `Ranked`, at the fuel `r.fuel st0` and above: the field
`ends`. -/
theorem compileSccIn_total {c : Cfg B N} (r : Ranked c) (done : Bool) (st0 : St B N) (n : Nat)
    (hn : r.fuel st0 ≤ n) : (compileSccIn c done n st0).isSome := by
  cases done
  · obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (Classical.choose_spec (r.ends st0))
    rw [compileSccIn_mono c false st0 hs hn]; rfl
  · simp [compileSccIn]

/-- The configuration of `cyc_never` is not `Ranked`: its entries would need
`rk this < rk bTT < rk bBig < rk this`. -/
theorem cyc_not_ranked (r : Ranked cyc) : False := by
  have h1 : r.rk 0 NeedOrd.this < r.rk 0 bTT :=
    r.up 0 (fun _ => NeedOrd.this) (fun _ => NeedOrd.none) (by decide)
  have h2 : r.rk 0 bTT < r.rk 0 bBig :=
    r.up 0 (fun _ => bTT) (fun _ => NeedOrd.none) (by decide)
  have h3 : r.rk 0 bBig < r.rk 0 NeedOrd.this :=
    r.up 0 (fun _ => bBig) (fun _ => NeedOrd.none) (by decide)
  omega

end Formalization.SkaModel.SccLoop
