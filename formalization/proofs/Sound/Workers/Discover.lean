import proofs.Sound.Workers.Cache

/-!
# The first loop of +workers

The state threaded through build contains the local analysis caches.
Membership in order represents the empty live entries installed during
discovery. The loop never visits a cached worker or a driver. Its measure
counts bells in the code table which have no body yet, then pending edges.
-/
namespace Formalization.SkaModel.Worker
variable {Map : Type → Type} [HoonMap Map] {S : Type}

structure Discovery (Map : Type → Type) (S : Type) where
  state : S
  order : List Bell
  raw : Bell → Raw Map

namespace Discovery
abbrev Build (Map : Type → Type) (S : Type) := S → Bell → Option (Raw Map × List Bell × S)

def add (d : Discovery Map S) (b : Bell) (x : Raw Map) (s : S) : Discovery Map S :=
  ⟨s,b :: d.order,fun a => if a = b then x else d.raw a⟩

def covered (skip : Bell → Prop) (d : Discovery Map S) (b : Bell) := skip b ∨ b ∈ d.order

inductive Run (skip : Bell → Prop) (build : Build Map S) :
    List Bell → Discovery Map S → Discovery Map S → Prop where
  | done (d) : Run skip build [] d d
  | seen {b q d e} : covered skip d b → Run skip build q d e → Run skip build (b :: q) d e
  | visit {b q d e x kids s} : ¬ covered skip d b → build d.state b = some (x,kids,s) →
      Run skip build (kids ++ q) (add d b x s) e → Run skip build (b :: q) d e

structure Valid (skip : Bell → Prop) (code : List Bell) (inv : S → Prop)
    (d : Discovery Map S) : Prop where
  state : inv d.state
  distinct : d.order.Nodup
  inside : d.order ⊆ code
  fresh : ∀ b ∈ d.order, ¬ skip b
  walk : ∀ b ∈ d.order, WalkOK (d.raw b).bl (d.raw b).revTopo

variable {skip : Bell → Prop} {code : List Bell} {inv : S → Prop} {build : Build Map S}
    {d e : Discovery Map S} {q : List Bell} {b : Bell}

def Builds (skip : Bell → Prop) (code : List Bell) (inv : S → Prop) (build : Build Map S) : Prop :=
  ∀ s, inv s → ∀ b ∈ code, ¬ skip b → ∃ x kids t, build s b = some (x,kids,t) ∧
    inv t ∧ WalkOK x.bl x.revTopo ∧ kids ⊆ code ∧ ∀ a, a ∈ kids ↔ x.Calls a

theorem Valid.added (h : Valid skip code inv d) (hb : b ∈ code) (hn : ¬ covered skip d b)
    {x : Raw Map} {s : S} (hs : inv s) (hx : WalkOK x.bl x.revTopo) :
    Valid skip code inv (add d b x s) where
  state := hs
  distinct := List.nodup_cons.mpr ⟨fun he => hn (.inr he),h.distinct⟩
  inside := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hb
    · exact h.inside ha
  fresh := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact fun hs => hn (.inl hs)
    · exact h.fresh a ha
  walk := by
    intro a ha
    by_cases he : a = b
    · subst a; simpa [add] using hx
    · have hm : a ∈ d.order := (List.mem_cons.mp ha).resolve_left he
      simpa [add,he] using h.walk a hm

omit [HoonMap Map] in
theorem Run.preserves (h : Run skip build q d e) (a : Bell) (ha : a ∈ d.order) :
    a ∈ e.order ∧ e.raw a = d.raw a := by
  induction h with
  | done => exact ⟨ha,rfl⟩
  | seen _ _ ih => exact ih ha
  | @visit b q d e x kids s hn _ _ ih =>
    have ne : a ≠ b := by rintro rfl; exact hn (.inr ha)
    simpa [add,ne] using ih (.tail b ha)

/-- Every newly compiled caller's split destinations have a body by the
end of discovery, or already have an implementation at entry. -/
def Closed (skip : Bell → Prop) (d e : Discovery Map S) :=
  ∀ a ∈ e.order, a ∉ d.order → ∀ k, (e.raw a).Calls k → covered skip e k

theorem terminates (hb : Builds skip code inv build) (q : List Bell) (d : Discovery Map S)
    (hq : q ⊆ code) (hd : Valid skip code inv d) :
    ∃ e, Run skip build q d e ∧ Valid skip code inv e ∧
      (∀ a ∈ q, covered skip e a) ∧ Closed skip d e := by
  cases q with
  | nil => exact ⟨d,.done _,hd,by simp,fun _ ha hn => False.elim (hn ha)⟩
  | cons b q =>
    have htail : q ⊆ code := fun _ h => hq (.tail _ h)
    by_cases hn : covered skip d b
    · obtain ⟨e,r,v,w,c⟩ := terminates hb q d htail hd
      refine ⟨e,.seen hn r,v,?_,c⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hn.imp_right fun ha => (r.preserves a ha).1
      · exact w _ ha
    · have hi := hq (List.mem_cons_self (a := b) (l := q))
      obtain ⟨x,kids,s,hx,hs,hw,hk,he⟩ := hb d.state hd.state b hi (fun f => hn (.inl f))
      have hsub : kids ++ q ⊆ code := fun _ h => (List.mem_append.mp h).elim (@hk _) (@htail _)
      have hv := hd.added hi hn hs hw
      obtain ⟨e,r,v,w,c⟩ := terminates hb (kids ++ q) (add d b x s) hsub hv
      obtain ⟨hm,hr⟩ := r.preserves b (by simp [add])
      simp [add] at hr
      refine ⟨e,.visit hn hx r,v,?_,?_⟩
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact .inr hm
        · exact w a (List.mem_append.mpr (.inr ha))
      · intro a ha old k edge
        by_cases eq : a = b
        · subst a
          rw [hr] at edge
          exact w k (List.mem_append.mpr (.inl ((he k).mpr edge)))
        · exact c a ha (by simp [add,eq,old]) k edge
termination_by (code.length - d.order.length, q.length)
decreasing_by
  · subst_vars; exact Prod.Lex.right _ (Nat.lt_succ_self _)
  · apply Prod.Lex.left
    have hlen := List.Nodup.length_le_of_subset hv.distinct hv.inside
    simp [add] at hlen ⊢
    omega

def empty (s : S) : Discovery Map S :=
  ⟨s,[],fun _ => ⟨HoonMap.empty,[],0⟩⟩

/-- The combined worklists. The caller enumeration may use any order,
including that of a jug's set difference. The cache claims here concern
the backward scans before renaming. -/
theorem workers (hb : Builds skip code inv build) (s : S) (hs : inv s)
    (roots : List Bell) (hr : roots ⊆ code) (base : Masks) (old : Scans Map) :
    ∃ e, Run skip build roots (empty s) e ∧
      (∀ b ∈ roots, covered skip e b) ∧
      (∀ b ∈ e.order, ∀ a, (e.raw b).Calls a → covered skip e a) ∧
      ∃ v : Valid skip code inv e,
      ∀ more : Bell → List Bell → List Bell,
        (∀ b q a, a ∈ more b q ↔ a ∈ e.order ∧ (e.raw a).Calls b ∧ a ∉ q) →
        let g := batch e.order e.raw v.walk
        ∃ z d, Writes g e.raw more (g.start base) e.order old z d ∧
          (∀ b ∈ e.order, ∃ out saw, d b = some (out,saw) ∧ (e.raw b).scans z = some (out,saw) ∧
            z b = demand (e.raw b).width saw) ∧
          (∀ b, skip b ∨ b ∉ e.order → z b = base b ∧ d b = old b) ∧
          ∀ m, g.Solution base m → Extends z m := by
  have init : Valid skip code inv (empty s : Discovery Map S) :=
    ⟨hs,List.nodup_nil,List.nil_subset _,(by simp [empty]),(by simp [empty])⟩
  obtain ⟨e,he,v,hr',hc⟩ := terminates hb roots (empty s) hr init
  refine ⟨e,he,hr',fun b h => hc b h (by simp [empty]),v,?_⟩
  intro more hm
  obtain ⟨z,d,hw,hc,hf,hmin⟩ := batch_cached e.order e.raw v.walk base old more hm
  refine ⟨z,d,hw,hc,?_,hmin⟩
  intro b h
  exact hf b (h.elim (fun hs he => v.fresh b he hs) id)

end Discovery
end Formalization.SkaModel.Worker
