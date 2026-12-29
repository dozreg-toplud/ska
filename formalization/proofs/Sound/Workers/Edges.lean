import proofs.Sound.Workers.Queue

/-! Dependencies of the mask calculation on other workers. -/
namespace Formalization.SkaModel.Worker

open Opt
variable {l l' : Masks} {P : Bell → Prop} {k : Bell}

def poleEdge : Pole → Option Bell
  | .cal b _ _ | .cam b _ _ _ | .caf b _ _ _ | .hmp b _ _ | .hme b _ _ => some b
  | _ => none

def termEdge : Termin → Option Bell
  | .jmp b _ | .jmf b _ _ => some b
  | _ => none

def edges (x : Blob) := (termEdge x.fin).toList ++ x.body.filterMap poleEdge

theorem pole_local (h : ∀ b, P b → l b = l' b) (p : Pole)
    (hp : ∀ b, poleEdge p = some b → P b) : trimPole l p = trimPole l' p := by
  cases p <;> try rfl
  all_goals simp only [trimPole,actuals,h _ (hp _ rfl)]

theorem body_local (h : ∀ b, P b → l b = l' b) (ops acc : List Pole) (saw : List Nat)
    (hp : ∀ p ∈ ops, ∀ b, poleEdge p = some b → P b) : body l ops acc saw = body l' ops acc saw := by
  induction ops generalizing acc saw with
  | nil => rfl
  | cons p ops ih =>
    have e := pole_local h p (hp p (by simp))
    have tail := fun a s => ih a s (fun x hx => hp x (.tail _ hx))
    simp only [body,e,tail]

variable {Map : Type → Type} [HoonMap Map]

theorem finish_local (h : ∀ b, P b → l b = l' b) (bl : Map Blob) (saw : List Nat) (f : Termin)
    (hp : ∀ b, termEdge f = some b → P b) : finish l bl saw f = finish l' bl saw f := by
  cases f <;> try rfl
  all_goals simp only [finish,actuals,h _ (hp _ rfl)]

theorem walk_congr (h : ∀ b, P b → l b = l' b) (bl : Map Blob) (ks : List Nat)
    (hp : ∀ i x, HoonMap.get bl i = some x → ∀ b ∈ edges x, P b) (out : Map Blob) (saw : List Nat) :
    walk l bl ks out saw = walk l' bl ks out saw := by
  induction ks generalizing out saw with
  | nil => rfl
  | cons i is ih =>
    rw [walk,walk]
    cases hx : HoonMap.get bl i with
    | none => rfl
    | some x =>
      have hf := finish_local h bl saw x.fin (fun b hb => hp i x hx b
        (List.mem_append_left _ (by simp [hb])))
      have hb := body_local h x.body.reverse [] (P := P)
      have he := fun s => hb s (fun p e b eb => hp i x hx b (List.mem_append_right _
        (List.mem_filterMap.mpr ⟨_,List.mem_reverse.mp e,eb⟩)))
      simp only [bind,Option.bind_some,hf,he,ih]

theorem walk_local (h : ∀ b, b ≠ k → l b = l' b) (bl : Map Blob) (ks : List Nat)
    (hp : ∀ i x, HoonMap.get bl i = some x → k ∉ edges x) (out : Map Blob) (saw : List Nat) :
    walk l bl ks out saw = walk l' bl ks out saw :=
  walk_congr (P := (· ≠ k)) h bl ks (fun i x hx _ hb e => hp i x hx (e ▸ hb)) out saw

structure Raw (Map : Type → Type) where
  bl : Map Blob
  revTopo : List Nat
  width : Nat

namespace Raw

def scans (x : Raw Map) (l : Masks) := walk l x.bl x.revTopo HoonMap.empty []

def reads (x : Raw Map) (l : Masks) : Nat → Bool :=
  match x.scans l with
  | none => fun _ => false
  | some (_,saw) => demand x.width saw

def Calls (x : Raw Map) (b : Bell) : Prop :=
  ∃ i blob, HoonMap.get x.bl i = some blob ∧ b ∈ edges blob

theorem scans_congr (x : Raw Map) (h : ∀ b, x.Calls b → l b = l' b) : x.scans l = x.scans l' :=
  walk_congr (P := x.Calls) h _ _ (fun i a ha _ hb => ⟨i,a,ha,hb⟩) _ _

theorem reads_congr (x : Raw Map) (h : ∀ b, x.Calls b → l b = l' b) : x.reads l = x.reads l' := by
  unfold reads
  rw [x.scans_congr h]

theorem reads_local (x : Raw Map) (hk : ¬x.Calls k) (h : ∀ b, b ≠ k → l b = l' b) :
    x.reads l = x.reads l' :=
  x.reads_congr fun b hb => h b (fun e => hk (e ▸ hb))

def Valid (x : Raw Map) := ∀ l, ∃ out saw, x.scans l = some (out,saw)

theorem reads_mono (x : Raw Map) (ok : x.Valid) (h : Extends l l') (i : Nat) :
    x.reads l i = true → x.reads l' i = true := by
  obtain ⟨_,_,ha⟩ := ok l
  obtain ⟨_,_,hb⟩ := ok l'
  simp only [reads,ha,hb]
  exact demand_mono (walk_mono h .slnil ha hb) _ _

theorem reads_bound (x : Raw Map) (l : Masks) (i : Nat) : x.reads l i = true → i < x.width := by
  unfold reads
  cases x.scans l
  · intro e; cases e
  · simp [demand]; exact fun h _ => h

def graph (order : List Bell) (raw : Bell → Raw Map) (rev : Bell → List Bell)
    (ok : ∀ b ∈ order, (raw b).Valid)
    (hr : ∀ b k, k ∈ rev b ↔ k ∈ order ∧ (raw k).Calls b) : Graph where
  order := order
  width b := (raw b).width
  callers := rev
  step l b := (raw b).reads l
  closed b k h := ((hr b k).mp h).1
  mono h b hb := (raw b).reads_mono (ok b hb) h
  bound l b _ := (raw b).reads_bound l
  localStep _ _ b k hk hn := (raw k).reads_local (k := b) (fun hc => hn ((hr b k).mpr ⟨hk,hc⟩))

end Raw
end Formalization.SkaModel.Worker
