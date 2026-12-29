import proofs.Sound.Workers.WorkerGate

namespace Formalization.SkaModel.RunSpec
open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy Worker

variable {libS : Lib} [LibAt libS]
variable {o x : Nat} {g G g₁ g' : Comp.Gen TM} {p q tgt : Need} {f : Form} {u : Nat → Nat}

include libS in
theorem rebuilt_out {ops K : List Pole} {r : Nat}
    (h : softConsM [] (.pair p q) 1 Sock.dunno g = some (([],ops,r),G))
    (hI : SureIn u g none (.pair p q) tgt)
    (k : OutK o G g₁ (· ∈ flattenNeed tgt) K) (ha : addOps o ops g₁ = some ((),g')) :
    OutK o g g' (· ∈ flattenNeed tgt) (ops ++ K) := by
  obtain ⟨⟨n,hG⟩,le,_,_,hr,_⟩ := softCons_sem _ _ _ _ _ _ _ _ h (fun i hi => (hI.ndr i hi).1)
  have hd : g₁.drop = false := by rw [k.drop,hG]; exact hI.drop
  have h0 : Prep (at1 o K) g g₁ := by
    refine ⟨fun t => ?_,?_,Nat.le_trans le k.re_le⟩
    · have := k.1.blocks t
      rw [hG] at this
      exact this
    · have := k.1.rest
      rw [hG] at this
      exact this
  have h1 := prep_addOps g₁ g' o ops hd ha
  refine ⟨(h0.trans h1).of_eq (fun t => at1_append o ops K t),?_,?_⟩
  · intro z hz y hy
    rcases List.mem_append.mp hz with hz | hz
    · exact Nat.lt_of_lt_of_le (hr z hz y hy).1 (Nat.le_trans k.re_le h1.re_le)
    · exact Nat.lt_of_lt_of_le (k.2.1 z hz y hy) h1.re_le
  · intro z hz d hd
    rcases List.mem_append.mp hz with hz | hz
    · exact .inr ((softConsM_dst [] _ _ _ _ _ _ _ _ h).2 d (List.mem_filterMap.mpr ⟨z,hz,hd⟩)).1
    · exact (k.2.2 z hz d hd).imp_right (Nat.le_trans le)

theorem rebuilt_sem (hc : Complete (needToOrd (.pair p q)))
    (h : rebuildG o x p q tgt g = some ((),g'))
    (hI : SureIn u g none (.pair p q) tgt)
    (hF : ∀ r, FormFor f (.both r p q) tgt) :
    ∃ K, OutK o g g' (· ∈ flattenNeed tgt) K ∧
      ∀ v, SDo g.re (K.map (renPole u)) (Pre (.pair p q) none v) (fillNeed f tgt v) := by
  unfold rebuildG at h
  obtain ⟨⟨wal,ops,r⟩,G,hg,h⟩ := bindC_some h
  cases wal with
  | cons => cases h
  | nil =>
    obtain ⟨_,g₁,h₁,h₂⟩ := bindC_some (x := sureLoopG o none x (.both r p q) tgt)
      (f := fun _ => addOps o ops) (g := G) (r := ((),g')) h
    obtain ⟨⟨n,hG⟩,le,lt,hr,hregs,sem⟩ := softCons_sem _ _ _ _ _ _ _ _ hg (fun i hi => (hI.ndr i hi).1)
    have hi : SureIn u G none (.both r p q) tgt := by
      refine ⟨by rw [hG]; exact hI.drop,hI.nodup,fun y hy => Nat.lt_of_lt_of_le (hI.tlt y hy) le,
        fun y hy => ?_,fun _ e => (by cases e),hI.ut,fun y hy => hI.un y (Nat.le_trans le hy),hI.flat⟩
      have hx (i) (hi : i ∈ flattenNeed (.pair p q)) : i < G.re ∧ i ∉ flattenNeed tgt ∧ u i = i :=
        ⟨Nat.lt_of_lt_of_le (hI.ndr i hi).1 le,(hI.ndr i hi).2⟩
      rcases List.mem_cons.mp hy with rfl|hy
      · rcases hr with hr|hr
        · exact hx _ hr
        · exact ⟨lt,fun h => Nat.not_lt_of_ge hr (hI.tlt _ h),hI.un _ hr⟩
      · exact hx _ hy
    obtain ⟨K,k,s⟩ := sureLoopG_sem o f u _ _ _ _ _ _ h₁ hi (hF r)
    refine ⟨ops ++ K,rebuilt_out hg hI k h₂,?_⟩
    rw [List.map_append,map_ren_id (K := ops) (u := u) (fun z hz i h =>
      (hregs z hz i h).2.elim (fun a => (hI.ndr i a).2.2) (hI.un i))]
    intro v σ O scry st tr m hv
    obtain ⟨m',w,hops,he,hw,hreb⟩ := sem O scry st tr v m hv.1
    have hh : Holds (.pair p q) v m' :=
      Holds.congr _ _ _ _ (fun y hy => he y (hI.ndr _ hy).1) hv.1
    rw [hc.exact hreb] at hw
    have hpre : Pre (.both r p q) none v m' := by
      cases v
      · cases hh
      · exact ⟨⟨get_of_read hw,hh⟩,fun _ e => by cases e⟩
    have hs := (s _).weaken le (fun _ h => h) σ O scry st tr m' hpre
    have ha := fillNeed_agree f tgt v m m' he
    cases e : fillNeed f tgt v m <;> cases e' : fillNeed f tgt v m' <;>
      rw [e,e'] at ha <;> rw [e'] at hs <;> try cases ha
    · obtain ⟨m₃,h₃⟩ := hs
      exact ⟨m₃,by rw [runOps_append,hops]; exact h₃⟩
    · obtain ⟨m₃,h₃,heq⟩ := hs
      exact ⟨m₃,by rw [runOps_append,hops]; exact h₃,Agree.trans ha heq⟩

end Formalization.SkaModel.RunSpec
