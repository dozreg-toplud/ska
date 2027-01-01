import proofs.Total.FinChase
import proofs.Total.ColMember

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # `+to-straight` returns

`toStraightF_ret`: `+to-straight` of the block `o` with the need `ned` returns on a block graph with `StraightPre` and
a need with no `%lax`.  `StraightPre g o` is `ChaseOK g` (`FinChase.lean`) and five clauses more:

* `arity`: a jump that `+chase-fin` chases into a block that `+bypassable` takes carries no argument
  (`?>  ?=(~ args.j)` of `+chase`);
* `nolti`: no terminator is a `%lti` (the case of `+chase-fin` / `+rewrite-fin` that the model has as a crash);
* `entry`: no chased jump goes to the entry block `o` (`+to-straight` moves it to the label 0, so a jump to `o`
  would find no block);
* `zero`: the label 0 names no block before (so no target is the label 0, where the entry block is put);
* `blk`: `o` is a block.

The crash sites of `+to-straight` and how each is closed: `(~(got by blocks) o)` by `blk`; `%lax-in-a-shape` of
`+rewrite-input` and of `+count-args` by "the need has no `%lax`"; `+chase` (the `got`, the assertion, the loop)
by `chase_ret`, an induction on the rank of `ChaseOK.acyc`; `%lti` by `nolti`.  `+rer` never crashes.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)

variable {mine : Formalization.SkaModel.Rets}

/-- The jumps that `+chase-fin` chases, each with its flag `branch`. -/
def chaseJmps : Termin → List (Bool × Jmp)
  | Termin.lti _ _ z o => [(true, z), (true, o)]
  | Termin.clq _ z o => [(true, z), (true, o)]
  | Termin.eqq _ _ z o => [(true, z), (true, o)]
  | Termin.brn _ z o => [(true, z), (true, o)]
  | Termin.brz _ z o => [(true, z), (true, o)]
  | Termin.hop t => [(false, t)]
  | Termin.bom (some x) => [(true, ⟨[], x⟩)]
  | _ => []

/-- What `+to-straight` of the block `o` needs of the block graph. -/
structure StraightPre (g : Gen TM) (o : Nat) : Prop where
  chase : ChaseOK g
  arity : ∀ k b, HoonMap.get g.blocks k = some b → ∀ bj ∈ chaseJmps b.fin,
    ∀ b', HoonMap.get g.blocks bj.2.there = some b' → bypassable bj.1 b' = true → bj.2.args = []
  nolti : ∀ k b, HoonMap.get g.blocks k = some b → ∀ n r z o', b.fin ≠ Termin.lti n r z o'
  entry : ∀ k b, HoonMap.get g.blocks k = some b → ∀ bj ∈ chaseJmps b.fin, bj.2.there ≠ o
  zero : HoonMap.get g.blocks 0 = none
  blk : (HoonMap.get g.blocks o).isSome = true

/-- **No end is a `%dox` of no registers.**  The registers of a `[%dox v n]` are a `lest` in the Hoon, and
`+rewrite-fin` crashes on `~` (the model: `if v1 = [] then` crash).  It is not a clause of `StraightPre`: it comes from
the clause of products in parts, which the code emission keeps (`doxLest_of`, `DoxLest.lean`). -/
def DoxLest (bl : TM Blob) : Prop := ∀ k b, HoonMap.get bl k = some b → ∀ n, b.fin ≠ Termin.dox [] n

/-! ## `+chase` -/

theorem bypass_args {b : Blob} {t : Jmp} (h : bypassable true b = true) (hf : b.fin = Termin.hop t) :
    t.args = [] := by
  unfold bypassable at h
  rw [hf] at h
  split at h
  · rename_i t' _ _ e
    cases e
    simpa using h
  · cases h

/-- **`+chase` returns** from a jump to a block that is not the entry, with the assertion on its arguments. -/
theorem chase_ret {g : Gen TM} {o : Nat} (h : StraightPre g o) {bs : TM Blob}
    (hbs : ∀ k, k ≠ 0 → k ≠ o → HoonMap.get bs k = HoonMap.get g.blocks k) (branch : Bool) (rank : Nat → Nat)
    (hr : ∀ o b, HoonMap.get g.blocks o = some b → ∀ t ∈ finTargets b.fin, rank t < rank o) :
    ∀ (n : Nat) (j : Jmp) (b : Blob), rank j.there < n → HoonMap.get g.blocks j.there = some b → j.there ≠ o →
      (bypassable branch b = true → j.args = []) → (chase bs branch j).isSome = true
  | 0, _, _, hn, _, _, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, j, b, hn, hb, hjo, harg => by
    have hj0 : j.there ≠ 0 := fun e => by rw [e, h.zero] at hb; cases hb
    have hb' : HoonMap.get bs j.there = some b := by rw [hbs _ hj0 hjo]; exact hb
    rw [chase.eq_1]
    simp only [hb', Option.bind_eq_bind, Option.bind_some]
    cases hf : b.fin with
    | hop t =>
      by_cases hby : bypassable branch b = true
      · simp only [hby, ite_true, harg hby]
        have ht : t.there ∈ finTargets b.fin := by rw [hf]; simp [finTargets]
        obtain ⟨b2, hb2⟩ := Option.isSome_iff_exists.mp (h.chase.tgt _ b hb t.there ht)
        refine chase_ret h hbs branch rank hr n t b2 (Nat.lt_of_lt_of_le (hr _ b hb _ ht) (Nat.le_of_lt_succ hn))
          hb2 (h.entry _ b hb (false, t) (by rw [hf]; simp [chaseJmps])) (fun hby2 => ?_)
        cases branch with
        | false => exact h.arity _ b hb (false, t) (by rw [hf]; simp [chaseJmps]) b2 hb2 hby2
        | true => exact bypass_args hby hf
      · simp [hby]
    | _ => simp

/-- Every jump that `+chase-fin` chases from a block of the graph is chased. -/
theorem chase_jmps {g : Gen TM} {o : Nat} (h : StraightPre g o) {bs : TM Blob}
    (hbs : ∀ k, k ≠ 0 → k ≠ o → HoonMap.get bs k = HoonMap.get g.blocks k) {k : Nat} {b : Blob}
    (hb : HoonMap.get g.blocks k = some b) : ∀ bj ∈ chaseJmps b.fin, (chase bs bj.1 bj.2).isSome = true := by
  intro bj hin
  obtain ⟨rank, hr⟩ := h.chase.acyc
  have hblk : (HoonMap.get g.blocks bj.2.there).isSome = true := by
    cases hf : b.fin with
    | bom x =>
      cases x with
      | none => rw [hf] at hin; simp [chaseJmps] at hin
      | some x =>
        rw [hf] at hin
        simp only [chaseJmps, List.mem_singleton] at hin
        rw [hin]
        exact h.chase.bom k b x hb (by rw [hf]; rfl)
    | hop t =>
      rw [hf] at hin
      simp only [chaseJmps, List.mem_singleton] at hin
      rw [hin]
      exact h.chase.tgt k b hb _ (by rw [hf]; simp [finTargets])
    | lti n r z o' => exact absurd hf (h.nolti k b hb n r z o')
    | clq s z o' =>
      rw [hf] at hin
      simp only [chaseJmps, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hin
      rcases hin with rfl | rfl
      · exact h.chase.tgt k b hb _ (by rw [hf]; simp [finTargets])
      · exact h.chase.tgt k b hb _ (by rw [hf]; simp [finTargets])
    | eqq l r z o' =>
      rw [hf] at hin
      simp only [chaseJmps, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hin
      rcases hin with rfl | rfl
      · exact h.chase.tgt k b hb _ (by rw [hf]; simp [finTargets])
      · exact h.chase.tgt k b hb _ (by rw [hf]; simp [finTargets])
    | brn s z o' =>
      rw [hf] at hin
      simp only [chaseJmps, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hin
      rcases hin with rfl | rfl
      · exact h.chase.tgt k b hb _ (by rw [hf]; simp [finTargets])
      · exact h.chase.tgt k b hb _ (by rw [hf]; simp [finTargets])
    | brz s z o' =>
      rw [hf] at hin
      simp only [chaseJmps, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hin
      rcases hin with rfl | rfl
      · exact h.chase.tgt k b hb _ (by rw [hf]; simp [finTargets])
      · exact h.chase.tgt k b hb _ (by rw [hf]; simp [finTargets])
    | _ => rw [hf] at hin; simp [chaseJmps] at hin
  obtain ⟨b2, hb2⟩ := Option.isSome_iff_exists.mp hblk
  exact chase_ret h hbs bj.1 rank hr (rank bj.2.there + 1) bj.2 b2 (Nat.lt_succ_self _) hb2
    (h.entry k b hb bj hin) (h.arity k b hb bj hin b2 hb2)

/-! ## The renaming path -/

theorem chaseFin_ret {bs : TM Blob} (ren : Nat → Nat) {fin : Termin}
    (hch : ∀ bj ∈ chaseJmps fin, (chase bs bj.1 bj.2).isSome = true)
    (hl : ∀ n r z o', fin ≠ Termin.lti n r z o') (hd : ∀ n, fin ≠ Termin.dox [] n) :
    (chaseFin bs ren fin).isSome = true := by
  cases fin with
  | lti n r z o' => exact absurd rfl (hl n r z o')
  | dox v n =>
    cases v with
    | nil => exact absurd rfl (hd n)
    | cons r v => simp [chaseFin]
  | clq s z o' =>
    obtain ⟨z1, hz⟩ := Option.isSome_iff_exists.mp (hch (true, z) (by simp [chaseJmps]))
    obtain ⟨o1, ho⟩ := Option.isSome_iff_exists.mp (hch (true, o') (by simp [chaseJmps]))
    simp only at hz ho
    simp [chaseFin, hz, ho]
  | eqq l r z o' =>
    obtain ⟨z1, hz⟩ := Option.isSome_iff_exists.mp (hch (true, z) (by simp [chaseJmps]))
    obtain ⟨o1, ho⟩ := Option.isSome_iff_exists.mp (hch (true, o') (by simp [chaseJmps]))
    simp only at hz ho
    simp [chaseFin, hz, ho]
  | brn s z o' =>
    obtain ⟨z1, hz⟩ := Option.isSome_iff_exists.mp (hch (true, z) (by simp [chaseJmps]))
    obtain ⟨o1, ho⟩ := Option.isSome_iff_exists.mp (hch (true, o') (by simp [chaseJmps]))
    simp only at hz ho
    simp [chaseFin, hz, ho]
  | brz s z o' =>
    obtain ⟨z1, hz⟩ := Option.isSome_iff_exists.mp (hch (true, z) (by simp [chaseJmps]))
    obtain ⟨o1, ho⟩ := Option.isSome_iff_exists.mp (hch (true, o') (by simp [chaseJmps]))
    simp only at hz ho
    simp [chaseFin, hz, ho]
  | hop t =>
    obtain ⟨t1, ht⟩ := Option.isSome_iff_exists.mp (hch (false, t) (by simp [chaseJmps]))
    simp only at ht
    simp [chaseFin, ht]
  | bom x =>
    cases x with
    | none => simp [chaseFin]
    | some x =>
      obtain ⟨t1, ht⟩ := Option.isSome_iff_exists.mp (hch (true, ⟨[], x⟩) (by simp [chaseJmps]))
      simp only at ht
      simp [chaseFin, ht]
  | _ => simp [chaseFin]

/-- A fold of steps that each return, returns. -/
theorem foldl_bind_isSome {α β : Type} (f : β → α → Option β) : ∀ (l : List α) (b : β),
    (∀ a ∈ l, ∀ b, (f b a).isSome = true) →
    (l.foldl (fun acc a => acc.bind fun x => f x a) (some b)).isSome = true
  | [], _, _ => rfl
  | a :: r, b, h => by
    obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.mp (h a List.mem_cons_self b)
    rw [List.foldl_cons, Option.bind_some, hb']
    exact foldl_bind_isSome f r b' fun a' ha' => h a' (List.mem_cons_of_mem _ ha')

/-- The blocks of the graph that `+to-straight` walks are blocks of the graph before. -/
def StrBs (g : Gen TM) (o : Nat) (bs : TM Blob) : Prop :=
  (∀ k, k ≠ 0 → k ≠ o → HoonMap.get bs k = HoonMap.get g.blocks k) ∧
    ∀ k b, HoonMap.get bs k = some b → ∃ k', HoonMap.get g.blocks k' = some b

theorem strBs_of {g : Gen TM} {o : Nat} {start : Blob} (hs : HoonMap.get g.blocks o = some start) :
    StrBs g o (HoonMap.put (HoonMap.del g.blocks o) 0 start) := by
  refine ⟨fun k h0 ho => ?_, fun k b hb => ?_⟩
  · rw [HoonMap.get_put, ite_eq_right h0, HoonMap.get_del, ite_eq_right ho]
  · rw [HoonMap.get_put] at hb
    by_cases h0 : k = 0
    · rw [ite_eq_left h0] at hb
      cases hb
      exact ⟨o, hs⟩
    · rw [ite_eq_right h0, HoonMap.get_del] at hb
      by_cases ho : k = o
      · rw [ite_eq_left ho] at hb; cases hb
      · rw [ite_eq_right ho] at hb; exact ⟨k, hb⟩

theorem renameBlocks_ret {g : Gen TM} {o : Nat} (h : StraightPre g o) (hd : DoxLest g.blocks) {bs : TM Blob}
    (hbs : StrBs g o bs) (ren : Nat → Nat) : (renameBlocks bs ren).isSome = true := by
  unfold renameBlocks
  refine foldl_bind_isSome _ _ _ fun k hk new => ?_
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp ((HoonMapKeys.mem_keys bs k).mp hk)
  obtain ⟨k', hk'⟩ := hbs.2 k b hb
  simp only [hb, Option.bind_some]
  unfold keepBlock
  split
  · rfl
  · obtain ⟨f, hf⟩ := Option.isSome_iff_exists.mp
      (chaseFin_ret ren (chase_jmps h hbs.1 hk') (h.nolti k' b hk') (hd k' b hk'))
    simp [hf]

/-! ## The map path -/

/-- A step of `RM` returns, with a fact of its product. -/
def TotP {α : Type} (m : RM TM α) (Q : α → Prop) : Prop :=
  ∀ st, ∃ a st', m st = some (a, st') ∧ Q a

theorem TotP.pure {α : Type} {Q : α → Prop} {a : α} (h : Q a) : TotP (Pure.pure a : RM TM α) Q :=
  fun st => ⟨a, st, rfl, h⟩

theorem TotP.bind {α β : Type} {m : RM TM α} {f : α → RM TM β} {Q : α → Prop} {R : β → Prop}
    (hm : TotP m Q) (hf : ∀ a, Q a → TotP (f a) R) : TotP (m >>= f) R := by
  intro st
  obtain ⟨a, s, hr, qa⟩ := hm st
  obtain ⟨b, s', hr', rb⟩ := hf a qa s
  refine ⟨b, s', ?_, rb⟩
  have e : (m >>= f) st = (m st >>= fun p => match p with | (a, s) => f a s) := rfl
  rw [e, hr]
  exact hr'

/-- A step of `RM` returns. -/
abbrev Tot {α : Type} (m : RM TM α) : Prop := TotP m (fun _ => True)

theorem tot_rer (cond : TM (Nat × List Nat)) (proxies run : Bool) (ren : Nat → Nat) (r : Nat) :
    Tot (rer cond proxies run ren r) := by
  intro st
  unfold rer
  dsimp only
  split
  · exact ⟨_, _, rfl, trivial⟩
  · split
    · exact ⟨_, _, rfl, trivial⟩
    · exact ⟨_, _, rfl, trivial⟩

theorem tot_mapM {α β : Type} {f : α → RM TM β} (hf : ∀ a, Tot (f a)) : ∀ l : List α, Tot (l.mapM f)
  | [] => by rw [List.mapM_nil]; exact TotP.pure trivial
  | a :: r => by
    rw [List.mapM_cons]
    exact TotP.bind (hf a) fun _ _ => TotP.bind (tot_mapM hf r) fun _ _ => TotP.pure trivial

/-- `mapM` of a total step gives the empty list on the empty list only. -/
theorem tot_mapM_ne {α β : Type} {f : α → RM TM β} (hf : ∀ a, Tot (f a)) :
    ∀ l : List α, TotP (l.mapM f) (fun l' => l' = [] → l = [])
  | [] => by rw [List.mapM_nil]; exact TotP.pure fun _ => rfl
  | a :: r => by
    rw [List.mapM_cons]
    exact TotP.bind (hf a) fun _ _ => TotP.bind (tot_mapM hf r) fun _ _ => TotP.pure fun e => by cases e

theorem tot_liftR {α : Type} {x : Option α} (h : x.isSome = true) : Tot (liftR x : RM TM α) := by
  obtain ⟨a, rfl⟩ := Option.isSome_iff_exists.mp h
  exact fun st => ⟨a, st, rfl, trivial⟩

section Rewrite
variable {rr : Nat → RM TM Nat} (hrr : ∀ r, Tot (rr r))
include hrr

theorem tot_par (v : List Nat) : Tot (rewritePar rr v) := tot_mapM hrr v

theorem tot_op (p : Pole) : Tot (rewriteOp rr p) := by
  cases p <;> (rw [rewriteOp]; repeat (first
    | exact TotP.pure trivial
    | exact hrr _
    | exact tot_par hrr _
    | refine TotP.bind (Q := fun _ => True) ?_ (fun _ _ => ?_)))

theorem tot_body (bod : List Pole) : Tot (rewriteBody rr bod) := tot_mapM (tot_op hrr) bod

theorem tot_args (j : Jmp) : Tot (rewriteArgs rr j) := by
  unfold rewriteArgs
  split
  · exact TotP.pure trivial
  · refine TotP.bind (Q := fun _ => True) (tot_mapM (fun a => ?_) _) (fun _ _ => TotP.pure trivial)
    cases a with
    | none => exact TotP.pure trivial
    | some r => exact TotP.bind (hrr r) fun _ _ => TotP.pure trivial

theorem tot_jump {bs : TM Blob} {j : Jmp} (hc : (chase bs true j).isSome = true) : Tot (rewriteJump rr bs j) :=
  TotP.bind (tot_liftR hc) fun _ _ => tot_args hrr _

theorem tot_hop {bs : TM Blob} {j : Jmp} (hc : (chase bs false j).isSome = true) : Tot (rewriteHop rr bs j) :=
  TotP.bind (tot_liftR hc) fun _ _ => tot_args hrr _

theorem tot_fin {bs : TM Blob} {fin : Termin} (hch : ∀ bj ∈ chaseJmps fin, (chase bs bj.1 bj.2).isSome = true)
    (hl : ∀ n r z o', fin ≠ Termin.lti n r z o') (hd : ∀ n, fin ≠ Termin.dox [] n) :
    Tot (rewriteFin rr bs fin) := by
  cases fin with
  | lti n r z o' => exact absurd rfl (hl n r z o')
  | clq s z o' =>
    rw [rewriteFin]
    exact TotP.bind (hrr s) fun _ _ => TotP.bind (tot_jump hrr (hch (true, z) (by simp [chaseJmps]))) fun _ _ =>
      TotP.bind (tot_jump hrr (hch (true, o') (by simp [chaseJmps]))) fun _ _ => TotP.pure trivial
  | eqq l r z o' =>
    rw [rewriteFin]
    exact TotP.bind (hrr l) fun _ _ => TotP.bind (hrr r) fun _ _ =>
      TotP.bind (tot_jump hrr (hch (true, z) (by simp [chaseJmps]))) fun _ _ =>
      TotP.bind (tot_jump hrr (hch (true, o') (by simp [chaseJmps]))) fun _ _ => TotP.pure trivial
  | brn s z o' =>
    rw [rewriteFin]
    exact TotP.bind (hrr s) fun _ _ => TotP.bind (tot_jump hrr (hch (true, z) (by simp [chaseJmps]))) fun _ _ =>
      TotP.bind (tot_jump hrr (hch (true, o') (by simp [chaseJmps]))) fun _ _ => TotP.pure trivial
  | brz s z o' =>
    rw [rewriteFin]
    exact TotP.bind (hrr s) fun _ _ => TotP.bind (tot_jump hrr (hch (true, z) (by simp [chaseJmps]))) fun _ _ =>
      TotP.bind (tot_jump hrr (hch (true, o') (by simp [chaseJmps]))) fun _ _ => TotP.pure trivial
  | hop t =>
    rw [rewriteFin]
    exact TotP.bind (tot_hop hrr (hch (false, t) (by simp [chaseJmps]))) fun _ _ => TotP.pure trivial
  | jmp a v => rw [rewriteFin]; exact TotP.bind (tot_par hrr v) fun _ _ => TotP.pure trivial
  | jmf a v n => rw [rewriteFin]; exact TotP.bind (tot_par hrr v) fun _ _ => TotP.pure trivial
  | jsp a s => rw [rewriteFin]; exact TotP.bind (hrr s) fun _ _ => TotP.pure trivial
  | jsf a s n => rw [rewriteFin]; exact TotP.bind (hrr s) fun _ _ => TotP.pure trivial
  | don s => rw [rewriteFin]; exact TotP.bind (hrr s) fun _ _ => TotP.pure trivial
  | dox v n =>
    rw [rewriteFin]
    refine TotP.bind (tot_mapM_ne hrr v) fun v1 h1 => ?_
    have hv : v1 ≠ [] := fun e => hd n (by rw [h1 e])
    rw [if_neg hv]
    exact TotP.pure trivial
  | bom x =>
    cases x with
    | none => rw [rewriteFin]; exact TotP.pure trivial
    | some x =>
      rw [rewriteFin]
      exact TotP.bind (tot_liftR (hch (true, ⟨[], x⟩) (by simp [chaseJmps]))) fun _ _ => TotP.pure trivial

theorem tot_blob {bs : TM Blob} {b : Blob} (hch : ∀ bj ∈ chaseJmps b.fin, (chase bs bj.1 bj.2).isSome = true)
    (hl : ∀ n r z o', b.fin ≠ Termin.lti n r z o') (hd : ∀ n, b.fin ≠ Termin.dox [] n) :
    Tot (rewriteBlob rr bs b) :=
  TotP.bind (tot_par hrr b.par) fun _ _ => TotP.bind (tot_body hrr b.body) fun _ _ =>
    TotP.bind (tot_fin hrr hch hl hd) fun _ _ => TotP.pure trivial

/-- `+rewrite-input` on a need with no `%lax` returns a shape with no `%lax` (`+count-args` returns on it). -/
theorem tot_input : ∀ ned : Need, noLax ned = true →
    TotP (rewriteInputGo rr ned) (fun inp => (countArgs inp).isSome = true)
  | Need.none, _ => by rw [rewriteInputGo]; exact TotP.pure rfl
  | Need.lax _ _ _ _, h => by simp [noLax] at h
  | Need.this r, _ => by
    rw [rewriteInputGo]
    exact TotP.bind (hrr r) fun _ _ => TotP.pure rfl
  | Need.pair p q, h => by
    simp only [noLax, Bool.and_eq_true] at h
    rw [rewriteInputGo]
    refine TotP.bind (tot_input p h.1) fun l hl => TotP.bind (tot_input q h.2) fun r hr => TotP.pure ?_
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hl
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hr
    simp [countArgs, ha, hb]
  | Need.both x p q, h => by
    simp only [noLax, Bool.and_eq_true] at h
    rw [rewriteInputGo]
    refine TotP.bind (hrr x) fun _ _ => TotP.bind (tot_input p h.1) fun l hl =>
      TotP.bind (tot_input q h.2) fun r hr => TotP.pure ?_
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hl
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hr
    simp [countArgs, ha, hb]

theorem mapBlocks_ret {g : Gen TM} {o : Nat} (h : StraightPre g o) (hd : DoxLest g.blocks) {bs : TM Blob}
    (hbs : StrBs g o bs)
    (st0 : Nat × TM Nat) : (mapBlocks rr bs st0).isSome = true := by
  unfold mapBlocks
  rw [Option.isSome_map]
  refine foldl_bind_isSome _ _ _ fun k hk x => ?_
  obtain ⟨new, st⟩ := x
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp ((HoonMapKeys.mem_keys bs k).mp hk)
  obtain ⟨k', hk'⟩ := hbs.2 k b hb
  simp only [hb, Option.bind_some]
  split
  · rfl
  · obtain ⟨b1, st1, e, -⟩ := tot_blob hrr (chase_jmps h hbs.1 hk') (h.nolti k' b hk') (hd k' b hk') st
    rw [e]
    rfl

end Rewrite

/-! ## `+to-straight` -/

/-- **`+to-straight` returns** on a block graph with `StraightPre`, where no end is a `%dox` of no registers, and a
need with no `%lax`. -/
theorem toStraightF_ret {g : Gen TM} {o : Nat} (h : StraightPre g o) (hd : DoxLest g.blocks) {ned : Need}
    (hn : noLax ned = true) :
    (toStraightF g.cond g.blocks ned o).isSome = true := by
  obtain ⟨start, hs⟩ := Option.isSome_iff_exists.mp h.blk
  have hbs := strBs_of hs
  unfold toStraightF
  simp only [hs, Option.bind_some]
  have hrr := tot_rer g.cond (hasProxies g.cond) (isRun (flattenNeed ned) ((flattenNeed ned).headD 0) 0)
    (renReg ((flattenNeed ned).headD 0) (flattenNeed ned).length)
  obtain ⟨inp, st, hin, hcnt⟩ := tot_input hrr ned hn (0, HoonMap.empty)
  obtain ⟨nargs, hna⟩ := Option.isSome_iff_exists.mp hcnt
  have hin' : rewriteInput (rer g.cond (hasProxies g.cond) (isRun (flattenNeed ned) ((flattenNeed ned).headD 0) 0)
      (renReg ((flattenNeed ned).headD 0) (flattenNeed ned).length)) ned (0, HoonMap.empty) = some (inp, st) := by
    unfold rewriteInput
    exact hin
  simp only [hin', Option.bind_some, hna]
  split
  · obtain ⟨new, e⟩ := Option.isSome_iff_exists.mp (renameBlocks_ret h hd hbs
      (renReg ((flattenNeed ned).headD 0) (flattenNeed ned).length))
    rw [e]; rfl
  · obtain ⟨new, e⟩ := Option.isSome_iff_exists.mp (mapBlocks_ret hrr h hd hbs st)
    rw [e]; rfl

/-- `finish` at a shape that is not pessimized: `+to-straight` of the block of the `next`. -/
theorem finPes_none_ret {g : Gen TM} {o : Nat} (h : StraightPre g o) (hd : DoxLest g.blocks) {ned : Need}
    (hn : noLax ned = true) (ring : Bell → Option Ring) : (finPes ring mine Option.none ned o g).isSome = true := by
  unfold finPes
  exact toStraightF_ret h hd hn

end Formalization.SkaModel.Total
