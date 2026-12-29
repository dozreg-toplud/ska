import proofs.Sound.Workers.RebuildOps
import proofs.Sound.Run.RunCoSoft

namespace Formalization.SkaModel.RunSpec
open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy Worker


variable {libS : Lib} [LibAt libS]
set_option maxHeartbeats 1000000

theorem rebuild_writes {nd : Need} (hc : Complete (needToOrd nd)) {g g' : Comp.Gen TM}
    {ops : List Pole} {ax r : Nat} {k : Sock} (he : softConsM [] nd ax k g = some (([],ops,r),g'))
    (hlt : ∀ i ∈ flattenNeed nd, i < g.re) {v : Noun} (hf : fits nd v = true) :
    g.re ≤ g'.re ∧ r < g'.re ∧ ∃ KB : List (Nat × Noun), (∀ z ∈ KB, g.re ≤ z.1 ∧ z.1 < g'.re) ∧
      ∀ m, Holds nd v m → Writes ops m (wr KB m) ∧ read r (wr KB m) = some v := by
  induction nd generalizing ax k g g' ops r v with
  | none | both | lax => cases hc
  | this i =>
    have h : some ((([] : List SoftWalk),[],i),g) = some (([],ops,r),g') := by simp only [softConsM] at he; exact he
    cases h
    exact ⟨Nat.le_refl _,hlt i (by simp [flattenNeed]),[],fun z hz => (by cases hz),
      fun m hm => ⟨Writes.nil m,read_of_get hm⟩⟩
  | pair l t ih jh =>
    cases v with
    | atom => cases hf
    | cell a b =>
    cases hc with
    | pair hl ht =>
      obtain ⟨ls,i,g₁,h₁⟩ := rebuild_total hl (Hoon.pegF ax 2) (So.hed k) g
      obtain ⟨ts,j,g₂,h₂⟩ := rebuild_total ht (Hoon.pegF ax 3) (So.tel k) g₁
      rw [softConsM.eq_def] at he
      simp only [List.lookup_nil,bind,StateT.bind,h₁,h₂,Option.bind_some] at he
      change some (([],ls ++ ts ++ [.con i j g₂.re],g₂.re),{g₂ with re := g₂.re+1}) = _ at he
      cases he
      have hf' : fits l a = true ∧ fits t b = true := by simpa [fits] using hf
      obtain ⟨le₁,lt₁,L,hL,wL⟩ := ih hl h₁ (fun x hx => hlt _ (List.mem_append.mpr (.inl hx))) hf'.1
      have htt : ∀ x ∈ flattenNeed t, x < g.re := fun x hx => hlt _ (List.mem_append.mpr (.inr hx))
      obtain ⟨le₂,_,T,hT,wT⟩ := jh ht h₂ (fun x hx => Nat.lt_of_lt_of_le (htt x hx) le₁) hf'.2
      refine ⟨by dsimp; omega, Nat.lt_succ_self _, L ++ T ++ [(g₂.re,.cell a b)],?_,fun m hm => ?_⟩
      · intro z hz
        change g.re ≤ z.1 ∧ z.1 < g₂.re + 1
        simp only [List.mem_append,List.mem_singleton] at hz
        rcases hz with (h|h)|rfl
        · have := hL z h; omega
        · have := hT z h; omega
        · dsimp; omega
      · obtain ⟨el,ri⟩ := wL m hm.1
        have heq : ∀ x ∈ flattenNeed t, HoonMap.get (wr L m) x = HoonMap.get m x := by
          intro x hx
          apply (wr_loc L).out
          rintro ⟨z,hz,rfl⟩
          exact Nat.not_lt_of_ge (hL z hz).1 (htt _ hx)
        obtain ⟨et,rj⟩ := wT _ (Holds.congr _ _ _ _ heq hm.2)
        have ri' : read i (wr T (wr L m)) = some a := by
          apply read_of_get
          rw [(wr_loc T).out _ i (by rintro ⟨z,hz,e⟩; have := (hT z hz).1; omega)]
          exact get_of_read ri
        rw [wr_append, wr_append]
        refine ⟨(el.append et).append (fun _ O sc st tr => runOps_con O sc st tr _ _ _ _ _ _ ri' rj),?_⟩
        apply read_of_get
        simp [wr,HoonMap.get_put]

end Formalization.SkaModel.RunSpec
