import proofs.Sound.Workers.PullEntry
import proofs.Sound.Workers.Guard
import proofs.Sound.Compile.FwdContract
namespace Formalization.SkaModel.Worker
open Nock Opt Comp
set_option autoImplicit false
variable {Map : Type → Type} [HoonMap Map] {bl : Map Blob} {ks : List Nat}
open RunSpec
variable {l : Masks} {N M K : Needs} {lib : Lib} {τ : Type} {ν : τ → Needs} {st : τ}
  {a b r : Tone} {t tm : Trace} {F : Frame → Frame}

/-- A full argument list exists precisely when the checked layout can
supply the projected argument list. -/
def CutTable (l : Masks) (N M : Needs) : Prop :=
  ∀ b mode s, argsFor M b mode s =
    (argsFor N b mode s).map (projected l b mode)

def Pushes (lib : Lib) (F : Frame → Frame) (N M : Needs) : Prop :=
  ∀ ⦃a b⦄, FrameRel lib N a b → FrameRel lib M (F a) b

theorem CutTable.push (h : CutTable l N M) : Pushes lib (projectFrame l) N M := by
  intro a b e
  cases e with
  | same hs =>
    rw [(project_ok l).stop _ _ hs]
    exact .same hs
  | meac hr => rw [(project_ok l).meac]; exact .meac hr
  | mear hr => rw [(project_ok l).stop _ _ (by decide)]; exact .mear hr
  | @meaf bell vals x y trap nd hb hf he hn hs hm =>
    rw [(project_ok l).meaf]
    have eq := h bell false (C x y)
    simp only [argsFor,hn,Bool.false_eq_true,ite_false,Option.bind_some,hs,Option.map_some] at eq
    obtain ⟨_,hn',hs'⟩ := Option.bind_eq_some_iff.mp eq
    exact .meaf hb hf he hn' hs' hm

theorem CutTable.preimage (h : CutTable l N M) {f g : Frame} (e : FrameRel lib M f g) :
    ∃ f', projectFrame l f' = f ∧ FrameRel lib N f' g := by
  cases e with
  | same hs => exact ⟨_,(project_ok l).stop _ _ hs,.same hs⟩
  | meac hr => exact ⟨_,(project_ok l).meac _,.meac hr⟩
  | mear hr => exact ⟨_,(project_ok l).stop _ _ (by decide),.mear hr⟩
  | @meaf bell vals x y trap nd hb hf he hn hs hm =>
    have eq := h bell false (C x y)
    simp only [argsFor,hn,Bool.false_eq_true,ite_false,Option.bind_some,hs] at eq
    obtain ⟨vs,ha,rfl⟩ := Option.map_eq_some_iff.mp eq.symm
    obtain ⟨_,hn',hs'⟩ := Option.bind_eq_some_iff.mp ha
    exact ⟨_,(project_ok l).meaf bell vs,.meaf hb hf he hn' hs' hm⟩

theorem CutTable.lift (h : CutTable l N M) (e : Forall2 (FrameRel lib M) t tm) :
    ∃ u, u.map (projectFrame l) = t ∧ Forall2 (FrameRel lib N) u tm := by
  induction e with
  | nil => exact ⟨[],rfl,.nil⟩
  | cons hf _ ih =>
    obtain ⟨f,rfl,hf₁⟩ := h.preimage hf
    obtain ⟨u,rfl,hu⟩ := ih
    exact ⟨f::u,rfl,.cons hf₁ hu⟩

theorem Pushes.trace (h : Pushes lib F N M) (e : Forall2 (FrameRel lib N) t tm) :
    Forall2 (FrameRel lib M) (t.map F) tm := by
  induction e with
  | nil => exact .nil
  | cons he _ ih => exact .cons (h he) ih

theorem Pushes.tone (h : Pushes lib F N M) (e : ToneRel lib N a r) :
    ToneRel lib M (onTone F a) r := by
  cases e with
  | zero => exact .zero _
  | one => exact .one _
  | two ht => exact .two (h.trace ht)

theorem CutTable.extend (h : CutTable l N M)
    (dom : ∀ b m, M b m = none → N b m = none)
    (unused : ∀ b, M b false = none → l b = fun _ => true)
    (sub : M ≤ K) : ∃ N', N ≤ N' ∧ CutTable l N' K := by
  let N' : Needs := fun b mode => (N b mode).or (K b mode)
  refine ⟨N',fun b mode nd e => by simp [N',e],?_⟩
  intro b mode s
  have eq := h b mode s
  cases e : M b mode with
  | some nd =>
    rw [show argsFor K b mode s = argsFor M b mode s by unfold argsFor; rw [sub _ _ _ e,e],eq]
    cases hn : N b mode with
    | some d => simp [N',argsFor,hn]
    | none =>
      simp [argsFor,e,hn] at eq
      simp [N',argsFor,hn,sub _ _ _ e,eq]
  | none =>
    cases hn : N b mode with
    | some d => rw [dom _ _ e] at hn; cases hn
    | none =>
      have ident : projected l b mode = id := by
        cases mode with
        | true => rfl
        | false =>
          funext vs
          simp only [projected,unused _ e,Bool.false_eq_true,ite_false,id_eq]
          generalize 0 = i
          induction vs generalizing i <;> simp [select, *]
      simp [N',argsFor,hn,ident]
