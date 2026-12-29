import proofs.Sound.Workers.Discover

/-!
# Canonical live arguments

Each optimized worker determines the reads of its own arguments from
the live arguments of its split destinations. Define their simultaneous
least solution independently of discovery, compilation order and cache
contents. A finite worklist computes its restriction to the new workers.
-/
namespace Formalization.SkaModel.Worker
open Classical
set_option autoImplicit false

variable {Map : Type → Type} [HoonMap Map]

structure Network (Map : Type → Type) [HoonMap Map] where
  active : Bell → Prop
  raw : Bell → Raw Map
  boundary : Masks
  ok : ∀ b, active b → (raw b).Valid

namespace Network

variable (n : Network Map)

noncomputable def step (l : Masks) : Masks :=
  fun b => if n.active b then (n.raw b).reads l else n.boundary b

theorem mono {x y : Masks} (h : Extends x y) : Extends (n.step x) (n.step y) := by
  intro b i
  unfold step
  split
  · next ha => exact (n.raw b).reads_mono (n.ok b ha) h i
  · exact id

noncomputable def live : Masks :=
  fun b i => decide (∀ x, Extends (n.step x) x → x b i = true)

theorem least {x : Masks} (h : Extends (n.step x) x) : Extends n.live x :=
  fun _ _ hi => of_decide_eq_true hi x h

theorem fixed : n.live = n.step n.live := by
  have h : Extends (n.step n.live) n.live := by
    intro b i hi
    apply decide_eq_true
    exact fun x hx => hx b i (n.mono (n.least hx) b i hi)
  have k := n.least (n.mono h)
  funext b i
  exact Bool.eq_iff_iff.mpr ⟨k b i,h b i⟩

theorem inside (b : Bell) (hb : n.active b) : n.live b = (n.raw b).reads n.live := by
  conv => lhs; rw [n.fixed]
  simp [step,hb]

theorem outside (b : Bell) (hb : ¬n.active b) : n.live b = n.boundary b := by
  rw [n.fixed]
  simp [step,hb]

/-- The active part of a region is closed except for fixed boundaries.
Everywhere outside it we may use the all-live mask as an upper bound. -/
theorem local_bound (p : Bell → Prop) (x : Masks)
    (closed : ∀ b, p b → n.active b → ∀ a, (n.raw b).Calls a → p a)
    (h : ∀ b, p b → n.step x b = x b) :
    ∀ b, p b → ∀ i, n.live b i = true → x b i = true := by
  let y : Masks := fun b => if p b then x b else fun _ => true
  have here : ∀ a, p a → y a = x a := fun a ha => ite_eq_left ha
  have ok : Extends (n.step y) y := by
    intro b i hi
    by_cases hb : p b
    · have e : n.step y b = n.step x b := by
        unfold step
        split
        · next ha => exact (n.raw b).reads_congr (fun a he => here a (closed b hb ha a he))
        · rfl
      rwa [here b hb, ← h b hb, ← e]
    · simp [y,hb]
  intro b hb i hi
  rw [← here b hb]
  exact n.least ok b i hi

/-- Adding callers or unrelated code cannot change the layout or the
trimmed body of an existing worker. The two systems can differ anywhere
outside the closed region. -/
theorem stable (m : Network Map) (p : Bell → Prop)
    (active : ∀ b, p b → (n.active b ↔ m.active b))
    (same : ∀ b, p b → n.active b → n.raw b = m.raw b)
    (closed : ∀ b, p b → n.active b → ∀ a, (n.raw b).Calls a → p a)
    (boundary : ∀ b, p b → ¬n.active b → n.boundary b = m.boundary b) :
    ∀ b, p b → n.live b = m.live b := by
  have he : ∀ x b, p b → n.step x b = m.step x b := by
    intro x b hb
    by_cases ha : n.active b
    · simp [step,ha,(active b hb).mp ha,same b hb ha]
    · simp [step,ha,mt (active b hb).mpr ha,boundary b hb ha]
  have cm : ∀ b, p b → m.active b → ∀ a, (m.raw b).Calls a → p a := by
    intro b hb hm
    have ha := (active b hb).mpr hm
    rw [← same b hb ha]
    exact closed b hb ha
  have hn := n.local_bound p m.live closed (fun b hb =>
    (he _ b hb).trans (congrFun m.fixed.symm b))
  have hm := m.local_bound p n.live cm (fun b hb =>
    (he _ b hb).symm.trans (congrFun n.fixed.symm b))
  intro b hb
  funext i
  exact Bool.eq_iff_iff.mpr ⟨hn b hb i,hm b hb i⟩

noncomputable def fresh (order : List Bell) (raw : Bell → Raw Map) (base : Masks)
    (ok : ∀ b ∈ order, WalkOK (raw b).bl (raw b).revTopo) : Network Map :=
  ⟨fun b => b ∈ order,raw,base,fun b hb => (raw b).valid (ok b hb)⟩

variable {order : List Bell} {raw : Bell → Raw Map} {base z : Masks}
  {ok : ∀ b ∈ order, WalkOK (raw b).bl (raw b).revTopo}

theorem solution (h : (batch order raw ok).Solution base z)
    (min : ∀ m, (batch order raw ok).Solution base m → Extends z m) :
    z = (fresh order raw base ok).live := by
  let f := fresh order raw base ok
  have h1 := min f.live ⟨fun b hb => f.inside b hb,fun b hb => f.outside b hb⟩
  have h2 : f.step z = z := by
    funext b
    by_cases hb : b ∈ order
    · exact (ite_eq_left hb).trans (h.1 b hb).symm
    · exact (ite_eq_right hb).trans (h.2 b hb).symm
  funext b i
  exact Bool.eq_iff_iff.mpr ⟨h1 b i, f.least (by rw [h2]; exact fun _ _ => id) b i⟩

/-- A cached caller must already have implementations of all its
destinations. This rules out cyclic dependencies crossing from the
cache back to the new batch. Drivers are inactive and have no such
obligation. -/
structure Cached (skip : Bell → Prop) (base : Masks) : Prop where
  correct : ∀ b, skip b → base b = n.live b
  closed : ∀ b, skip b → n.active b → ∀ a, (n.raw b).Calls a → skip a

variable {n} {skip : Bell → Prop}

/-- Compare the global solution to the worklist solution on a batch
whose outgoing edges land in that batch, the cache or a driver. -/
theorem Cached.extend (c : n.Cached skip base)
    (old : ∀ b ∈ order, ¬ skip b)
    (matchRaw : ∀ b ∈ order, n.active b ∧ raw b = n.raw b)
    (closed : ∀ b ∈ order, ∀ a, (raw b).Calls a → skip a ∨ a ∈ order)
    (h : (batch order raw ok).Solution base z)
    (min : ∀ m, (batch order raw ok).Solution base m → Extends z m) :
    n.Cached (fun b => skip b ∨ b ∈ order) z := by
  let f := fresh order raw base ok
  have hz : z = f.live := solution h min
  let p := fun b => skip b ∨ b ∈ order
  have hs : ∀ b, skip b → z b = n.live b := fun b hb =>
    (h.2 b (fun e => old b e hb)).trans (c.correct b hb)
  have close : ∀ b, p b → n.active b → ∀ a, (n.raw b).Calls a → p a := by
    rintro b (hb|hb) ha a he
    · exact .inl (c.closed b hb ha a he)
    · rw [← (matchRaw b hb).2] at he
      exact closed b hb a he
  refine ⟨?_,close⟩
  have hn : ∀ b, p b → n.step z b = z b := by
    rintro b (hb|hb)
    · rw [hs b hb]
      by_cases ha : n.active b
      · rw [n.inside b ha, step, ite_eq_left ha]
        exact (n.raw b).reads_congr (fun a he => hs a (c.closed b hb ha a he))
      · rw [n.outside b ha, step, ite_eq_right ha]
    · obtain ⟨ha,he⟩ := matchRaw b hb
      rw [step,ite_eq_left ha,← he]
      exact (h.1 b hb).symm
  have hf : ∀ b, p b → f.step n.live b = n.live b := by
    rintro b (hb|hb)
    · have hm : ¬ f.active b := fun e => old b e hb
      rw [step,ite_eq_right hm]
      exact c.correct b hb
    · obtain ⟨ha,he⟩ := matchRaw b hb
      rw [step,ite_eq_left (show f.active b from hb)]
      change (raw b).reads n.live = _
      rw [he,← n.inside b ha]
  have lt := f.local_bound p n.live (fun b _ hb => closed b hb) hf
  have gt := n.local_bound p z close hn
  intro b hb
  funext i
  exact Bool.eq_iff_iff.mpr ⟨by rw [hz]; exact lt b hb i,gt b hb i⟩

theorem Cached.scans (c : n.Cached skip base) {b : Bell} (hb : skip b) (ha : n.active b) :
    (n.raw b).scans base = (n.raw b).scans n.live :=
  (n.raw b).scans_congr (fun a he => c.correct a (c.closed b hb ha a he))

end Network
end Formalization.SkaModel.Worker
