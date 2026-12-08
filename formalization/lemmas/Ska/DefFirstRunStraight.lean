import lemmas.Ska.DefFirstRunPes
import lemmas.Ska.DefFirstRunRegion
import lemmas.Ska.DefFirstRunK1
import lemmas.Ska.TotInvDefStraight
import lemmas.Ska.StInvStraight
import lemmas.Ska.CompUnproxyEntry
import lemmas.Glue.StraightRen
import lemmas.Ska.TotInvFinish
import lemmas.Ska.RawInvCLKUJump
import lemmas.Ska.SoftDonePreOf
import lemmas.Ska.DFEndSese

/-!
# `DefFirst` through `+to-straight` (track O49b, the stage `straight` of `DFStages`)

`+to-straight` (`toStraightF cond blocks ned o`) moves the block at `o` to `0`, drops the bypassable
blocks (chasing the jumps past them) and renames every register: on a run of inputs by
`renReg ∘ unproxy cond` (`toStraightF_run`), on the map path by the number the map holds at the end
for the unproxied register.  Here both paths are ONE renaming `G ∘ unproxy cond` with `G` injective
(`toStraightF_keep`), and liveness of the straight is liveness of the blocks read modulo `unproxy`
(`unpM`), so `NoDefLive (unpM g) o` gives `DefFirst` of the straight (`defFirst_toStraightF`).

* The map path is a renaming by its final map: `EndV fm m P` (what a step returns, read off any
  map `fm` that extends its end; `endV_pure`, `endV_bind`, `endV_mapM`, `endV_rer`), the arms
  `endV_rewriteOp`, `endV_rewriteArgs`, `endV_rewriteFin`, `endV_rewriteBlob`, and the fold
  **`mapBlocks_ren`**; `finRen fm N` (the final map, `x + N` outside it) is injective
  (`finRen_inj`).
* The kept blocks under a renaming `G ∘ u`: `chase_regs` (a chased jump reads its own registers or
  registers live at its target), `chaseFin_regs`, **`live_keep`** (a register live in the output is
  the `G`-image of one live in the blocks renamed by `u`), `defd_keep`; the move of the start
  (`live_moved`, `defd_moved`, jumps never to `0`).
* **`defFirst_toStraightF`**, **`defFirst_finPes`** (with `+coerce-soft`'s step as a premise at a
  pessimized need, `DFPes`), and `jmpPos_of_rawSt` (no jump to `0` from `RawSt`).
* **`defFirst_finishLFCS2_of`** (moved here from `DefFirstRun.lean`): `DefFirst` of the n-ary soft
  straight from `DFRunEnd`, `DFStages` (now `softTry`, `pes`; the stage `coerce` is
  `dfStages_coerce`, track O49c; `+soft-done` is `softDone_inv` but at its entries with tries,
  track O49f, given a `tapS` that lists exactly the entries) and `RunLFSt`;
  **`defFirst_finishLFCS2_treap`**: on treaps `RunLFSt` is a theorem.
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp

variable {Map : Type → Type} [HoonMap Map]

/-! ## The map path is a renaming by its final map -/

/-- The map of `st` is contained in `fm`. -/
def MapIn (st : Nat × Map Nat) (fm : Map Nat) : Prop :=
  ∀ a v, HoonMap.get st.2 a = some v → HoonMap.get fm a = some v

/-- **What a step of the map path returns, read off any final map `fm` that extends its end**; the
map at its start is in `fm` too. -/
def EndV {α : Type} (fm : Map Nat) (m : RM Map α) (P : α → Prop) : Prop :=
  ∀ st x st', m st = some (x, st') → MapIn st' fm → P x ∧ MapIn st fm

theorem endV_pure {α : Type} {fm : Map Nat} {a : α} {P : α → Prop} (h : P a) : EndV fm (pure a : RM Map α) P :=
  fun st x st' e hs => by rw [pureR_apply] at e; cases e; exact ⟨h, hs⟩

theorem endV_bind {α β : Type} {fm : Map Nat} {m : RM Map α} {f : α → RM Map β} {P : α → Prop} {Q : β → Prop}
    (hm : EndV fm m P) (hf : ∀ a, EndV fm (f a) (fun x => P a → Q x)) : EndV fm (m >>= f) Q :=
  fun st x st' e hs => by
    rw [bindR_apply] at e
    obtain ⟨⟨a, s1⟩, e1, e2⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨hq, h1⟩ := hf a s1 x st' e2 hs
    obtain ⟨hp, h0⟩ := hm st a s1 e1 h1
    exact ⟨hq hp, h0⟩

theorem endV_mono {α : Type} {fm : Map Nat} {m : RM Map α} {P Q : α → Prop} (h : EndV fm m P)
    (hPQ : ∀ x, P x → Q x) : EndV fm m Q :=
  fun st x st' e hs => let ⟨a, b⟩ := h st x st' e hs; ⟨hPQ x a, b⟩

theorem endV_liftR {α : Type} {fm : Map Nat} (x : Option α) : EndV fm (liftR x : RM Map α) (fun a => x = some a) :=
  fun st y st' e hs => by
    unfold liftR at e
    obtain ⟨a, ha, e⟩ := Option.map_eq_some_iff.mp e
    cases e; exact ⟨ha, hs⟩

theorem endV_mapM {α β : Type} {fm : Map Nat} {f : α → RM Map β} {g : α → β} (hf : ∀ a, EndV fm (f a) (· = g a)) :
    ∀ l : List α, EndV fm (l.mapM f) (· = l.map g)
  | [] => by rw [List.mapM_nil]; exact endV_pure rfl
  | a :: l => by
    rw [List.mapM_cons]
    exact endV_bind (hf a) fun b => endV_bind (endV_mapM hf l) fun bs => endV_pure fun e2 e1 => by subst e1 e2; rfl

/-- **The renaming of the final map** `fm`, past `N` outside it. -/
def finRen (fm : Map Nat) (N : Nat) (x : Nat) : Nat :=
  match HoonMap.get fm x with
  | some v => v
  | Option.none => x + N

/-- **The final renaming is injective** when the numbering is (`RenInj`: injective, below the counter). -/
theorem finRen_inj {st : Nat × Map Nat} (h : RenInj st) : Inj (finRen st.2 st.1) := by
  intro a b e
  unfold finRen at e
  cases ha : HoonMap.get st.2 a <;> cases hb : HoonMap.get st.2 b <;> simp only [ha, hb] at e
  · omega
  · have := h.2 b _ hb; omega
  · have := h.2 a _ ha; omega
  · subst e; exact h.1 a b _ ha hb

/-- The register `+rer` numbers: unproxied when there are proxies. -/
def pux (cond : Map (Nat × List Nat)) (proxies : Bool) (r : Nat) : Nat := if proxies then unproxy cond r else r

section MapPath
variable {cond : Map (Nat × List Nat)} {proxies : Bool} {ren : Nat → Nat}

theorem endV_rer (fm : Map Nat) (N : Nat) (r : Nat) :
    EndV fm (rer cond proxies false ren r : RM Map Nat) (· = finRen fm N (pux cond proxies r)) :=
  fun st x st' e hs => by
    obtain ⟨g, hx⟩ := rerF_grow e
    refine ⟨?_, fun a v ha => hs a v (g a v ha)⟩
    simp only [finRen, pux, hs _ _ hx]

theorem endV_rewriteOp (fm : Map Nat) (N : Nat) (p : Pole) :
    EndV fm (rewriteOp (rer cond proxies false ren) p) (· = renPole (finRen fm N ∘ pux cond proxies) p) := by
  cases p <;> simp only [rewriteOp, rewritePar] <;>
    repeat (first
      | exact endV_pure (by intros; subst_vars; rfl)
      | refine endV_bind (endV_rer fm N _) fun _ => ?_
      | refine endV_bind (endV_mapM (fun a => endV_rer fm N a) _) fun _ => ?_)

theorem endV_rewriteArgs (fm : Map Nat) (N : Nat) (j : Jmp) :
    EndV fm (rewriteArgs (rer cond proxies false ren) j) (· = renJmp (finRen fm N ∘ pux cond proxies) j) := by
  unfold rewriteArgs
  split
  · rename_i h
    refine endV_pure ?_
    obtain ⟨args, there⟩ := j
    simp only at h; subst h; rfl
  · refine endV_bind (endV_mapM (g := Option.map (finRen fm N ∘ pux cond proxies)) (fun a => ?_) _)
      fun _ => endV_pure fun e => by subst e; rfl
    cases a
    · exact endV_pure rfl
    · exact endV_bind (endV_rer fm N _) fun _ => endV_pure fun e => by subst e; rfl

theorem endV_rewriteJ (fm : Map Nat) (N : Nat) (bs : Map Blob) (br : Bool) (j : Jmp) :
    EndV fm ((liftR (chase bs br j) : RM Map Jmp) >>= fun j => rewriteArgs (rer cond proxies false ren) j)
      (fun j1 => ∃ j', chase bs br j = some j' ∧ j1 = renJmp (finRen fm N ∘ pux cond proxies) j') :=
  endV_bind (endV_liftR _) fun j' => endV_mono (endV_rewriteArgs fm N j') fun _ hx hc => ⟨j', hc, hx⟩

theorem endV_rewriteFin (fm : Map Nat) (N : Nat) (bs : Map Blob) (t : Termin) :
    EndV fm (rewriteFin (rer cond proxies false ren) bs t)
      (fun t1 => chaseFin bs (finRen fm N ∘ pux cond proxies) t = some t1) := by
  have J := endV_rewriteJ (cond := cond) (proxies := proxies) (ren := ren) fm N bs
  have R := endV_rer (cond := cond) (proxies := proxies) (ren := ren) fm N
  cases t with
  | clq s z o =>
    exact endV_bind (R s) fun _ => endV_bind (J true z) fun _ => endV_bind (J true o) fun _ =>
      endV_pure fun ⟨o', ho, eo⟩ ⟨z', hz, ez⟩ es => by
        subst eo ez es; simp only [chaseFin, hz, ho, Option.bind_some]; rfl
  | eqq l r z o =>
    exact endV_bind (R l) fun _ => endV_bind (R r) fun _ => endV_bind (J true z) fun _ =>
      endV_bind (J true o) fun _ => endV_pure fun ⟨o', ho, eo⟩ ⟨z', hz, ez⟩ er el => by
        subst eo ez er el; simp only [chaseFin, hz, ho, Option.bind_some]; rfl
  | brn s z o =>
    exact endV_bind (R s) fun _ => endV_bind (J true z) fun _ => endV_bind (J true o) fun _ =>
      endV_pure fun ⟨o', ho, eo⟩ ⟨z', hz, ez⟩ es => by
        subst eo ez es; simp only [chaseFin, hz, ho, Option.bind_some]; rfl
  | brz s z o =>
    exact endV_bind (R s) fun _ => endV_bind (J true z) fun _ => endV_bind (J true o) fun _ =>
      endV_pure fun ⟨o', ho, eo⟩ ⟨z', hz, ez⟩ es => by
        subst eo ez es; simp only [chaseFin, hz, ho, Option.bind_some]; rfl
  | hop t =>
    exact endV_bind (J false t) fun _ => endV_pure fun ⟨t', ht, et⟩ => by
      subst et; simp only [chaseFin, ht, Option.bind_some]
  | jmp a v =>
    exact endV_bind (endV_mapM R v) fun _ => endV_pure fun e => by subst e; rfl
  | jmf a v n =>
    exact endV_bind (endV_mapM R v) fun _ => endV_pure fun e => by subst e; rfl
  | jsp a s => exact endV_bind (R s) fun _ => endV_pure fun e => by subst e; rfl
  | jsf a s n => exact endV_bind (R s) fun _ => endV_pure fun e => by subst e; rfl
  | don s => exact endV_bind (R s) fun _ => endV_pure fun e => by subst e; rfl
  | bom y =>
    cases y with
    | none => exact endV_pure rfl
    | some y =>
      exact endV_bind (endV_liftR _) fun j => endV_pure fun hj => by
        simp only [chaseFin, hj, Option.bind_some]
  | lti _ _ _ _ => exact fun st x st' e => by simp [rewriteFin] at e

theorem endV_rewriteBlob (fm : Map Nat) (N : Nat) (bs : Map Blob) (b : Blob) :
    EndV fm (rewriteBlob (rer cond proxies false ren) bs b) (fun b1 => ∃ fin',
      chaseFin bs (finRen fm N ∘ pux cond proxies) b.fin = some fin' ∧
      b1 = ⟨b.par.map (finRen fm N ∘ pux cond proxies), b.body.map (renPole (finRen fm N ∘ pux cond proxies)), fin'⟩) := by
  unfold rewriteBlob rewritePar rewriteBody
  exact endV_bind (endV_mapM (fun a => endV_rer fm N a) _) fun _ =>
    endV_bind (endV_mapM (fun p => endV_rewriteOp fm N p) _) fun _ =>
      endV_bind (endV_rewriteFin fm N bs b.fin) fun fin1 =>
        endV_pure fun hf eb ep => ⟨fin1, hf, by subst eb ep; rfl⟩

/-- **The map path is a renaming**: every block it keeps is the block of `bs` at its label renamed
by `G ∘ pux`, its end chased (`keepBlock`), for one injective `G` (the final map), which names as the
starting map `st0` does (track S8: the inputs `+rewrite-input` numbered). -/
theorem mapBlocks_ren [HoonMapKeys Map] {bs : Map Blob} {st0 : Nat × Map Nat} (h0 : RenInj st0) {new : Map Blob}
    (h : mapBlocks (rer cond proxies false ren) bs st0 = some new) :
    ∃ G : Nat → Nat, Inj G ∧ (∀ a v, HoonMap.get st0.2 a = some v → G a = v) ∧ ∀ k b1, HoonMap.get new k = some b1 → ∃ b, HoonMap.get bs k = some b ∧
      keepBlock bs (G ∘ pux cond proxies) k b = some (some b1) := by
  unfold mapBlocks at h
  obtain ⟨⟨new', st'⟩, h2, e2⟩ := Option.map_eq_some_iff.mp h
  cases e2
  let I : Map Blob × (Nat × Map Nat) → Prop := fun p => RenInj p.2 ∧ MapIn st0 p.2.2 ∧
    ∀ k b1, HoonMap.get p.1 k = some b1 → ∃ b, HoonMap.get bs k = some b ∧ ¬ (k ≠ 0 ∧ bypassable true b = true) ∧
      ∀ fm N, MapIn p.2 fm → ∃ fin', chaseFin bs (finRen fm N ∘ pux cond proxies) b.fin = some fin' ∧
        b1 = ⟨b.par.map (finRen fm N ∘ pux cond proxies), b.body.map (renPole (finRen fm N ∘ pux cond proxies)), fin'⟩
  have hI : I (new', st') := foldlBind_inv (I := I) (fun k p p' hp hs => ?_) (HoonMapKeys.keys bs)
    (some (HoonMap.empty, st0))
    (fun b hb => by
      cases hb
      exact ⟨h0, fun _ _ h => h, fun k b1 hb1 => by rw [HoonMap.get_empty] at hb1; cases hb1⟩)
    (new', st') h2
  · obtain ⟨hR, hM, hB⟩ := hI
    refine ⟨finRen st'.2 st'.1, finRen_inj hR, fun a v ha => by simp only [finRen, hM a v ha], fun k b1 hb1 => ?_⟩
    obtain ⟨b, hb, hk, hf⟩ := hB k b1 hb1
    obtain ⟨fin', hc, rfl⟩ := hf st'.2 st'.1 fun _ _ h => h
    refine ⟨b, hb, ?_⟩
    unfold keepBlock
    rw [if_neg hk, hc]; rfl
  obtain ⟨m, st⟩ := p
  dsimp only at hs
  revert hs
  refine bind_all (Q := I) (fun b hb p' => ?_) p'
  split
  · intro hk; cases hk; exact hp
  · rename_i hk
    intro e
    cases e1 : rewriteBlob (rer cond proxies false ren) bs b st with
    | none => rw [e1] at e; cases e
    | some x =>
      rw [e1] at e; cases e
      obtain ⟨b1, s1⟩ := x
      obtain ⟨-, g, hs⟩ := rewriteBlob_br bs hp.1 e1
      refine ⟨hs, fun a v ha => g a v (hp.2.1 a v ha), fun k' b1' hb1' => ?_⟩
      simp only [HoonMap.get_put] at hb1'
      split at hb1'
      · cases hb1'; rename_i hk'; subst hk'
        exact ⟨b, hb, hk, fun fm N hm => (endV_rewriteBlob fm N bs b st b1 s1 e1 hm).1⟩
      · obtain ⟨b0, hb0, hk0, hf0⟩ := hp.2.2 k' b1' hb1'
        exact ⟨b0, hb0, hk0, fun fm N hm => hf0 fm N fun a v ha => hm a v (g a v ha)⟩

end MapPath

variable [HoonMapKeys Map]

/-- **`+to-straight` is one renaming `G ∘ unproxy cond`, `G` injective, of the blocks with the start
moved to `0`**, on both of its paths. -/
theorem toStraightF_keep {cond : Map (Nat × List Nat)} {blocks : Map Blob} {ned : Need} {o : Nat}
    {c : Straight Map} (h : toStraightF cond blocks ned o = some c) :
    ∃ start, HoonMap.get blocks o = some start ∧ ∃ G : Nat → Nat, Inj G ∧ ∀ k b1, HoonMap.get c.blocks k = some b1 →
      ∃ b, HoonMap.get (HoonMap.put (HoonMap.del blocks o) 0 start) k = some b ∧
        keepBlock (HoonMap.put (HoonMap.del blocks o) 0 start) (G ∘ unproxy cond) k b = some (some b1) := by
  have hpx : pux cond (hasProxies cond) = unproxy cond := by
    funext r
    cases hp : hasProxies cond
    · simp only [pux, Bool.false_eq_true, if_false, unproxy_none (hasProxies_none hp r)]
    · rfl
  cases hrun : isRun (flattenNeed ned) ((flattenNeed ned).headD 0) 0
  · unfold toStraightF at h
    simp only [hrun, Bool.false_and, Bool.false_eq_true, if_false] at h
    cases hst : HoonMap.get blocks o with
    | none => rw [hst] at h; cases h
    | some start =>
    rw [hst, Option.bind_some] at h
    refine ⟨start, rfl, ?_⟩
    obtain ⟨⟨input, st⟩, hx, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨new, h2, rfl⟩ := Option.map_eq_some_iff.mp h
    have hin : RenInj st := by
      unfold rewriteInput at hx
      simp only [if_true] at hx
      exact rk_rewriteInputGo (rk_rer _ _ _ _) _ _ _ _
        ⟨(fun a b v ha => by rw [HoonMap.get_empty] at ha; cases ha),
          (fun a v ha => by rw [HoonMap.get_empty] at ha; cases ha)⟩ hx
    obtain ⟨G, hG, -, hk⟩ := mapBlocks_ren hin h2
    rw [hpx] at hk
    exact ⟨G, hG, hk⟩
  · rw [toStraightF_run cond blocks o hrun, proxRen_eq] at h
    cases hst : HoonMap.get blocks o with
    | none => rw [hst] at h; cases h
    | some start =>
    rw [hst, Option.bind_some] at h
    obtain ⟨new, h2, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨start, rfl, _, renReg_inj _ _, fun k b1 hb1 => renameBlocks_get h2 hb1⟩

/-! ## Liveness of the kept blocks -/

section Keep
variable {bs : Map Blob} {u : Nat → Nat}

/-- A bypassed block passes liveness back from its hop (it defines nothing), in the blocks renamed
by any `u`. -/
theorem live_bypass {br : Bool} {x : Nat} :
    ∀ k b t, HoonMap.get bs k = some b → bypassable br b = true → b.fin = Termin.hop t →
      Live (mapVals (renBlob u) bs) t.there x → Live (mapVals (renBlob u) bs) k x := by
  intro k b t hb hby ht hl
  obtain ⟨par, body, fin⟩ := b
  simp only at ht; subst ht
  have hp : par = [] ∧ body = [] := by cases par <;> cases body <;> simp_all [bypassable]
  obtain ⟨rfl, rfl⟩ := hp
  exact Live.next (b := renBlob u ⟨[], [], Termin.hop t⟩) (j := renJmp u t) (by rw [get_mapVals, hb]; rfl)
    (by simp [renBlob, renFin, getJmps]) hl (by simp [renBlob, blockDefs])

open Lean.Order in
/-- **The registers of a chased jump**: its own, or registers read by a block it passed (live at its
target in the blocks renamed by `u`). -/
theorem chase_regs (br : Bool) :
    ∀ j j', chase bs br j = some j' → ∀ r ∈ jmpRegs j', r ∈ jmpRegs j ∨ Live (mapVals (renBlob u) bs) j.there (u r) := by
  refine chase.fixpoint_induct bs br (fun f => ∀ j j', f j = some j' →
    ∀ r ∈ jmpRegs j', r ∈ jmpRegs j ∨ Live (mapVals (renBlob u) bs) j.there (u r)) ?_ ?_
  · exact admissible_pi_apply _ (fun j => admissible_pi _ (fun j' => Option.admissible_eq_some _ j'))
  · intro f ih j j' hf r hr
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hf
    obtain ⟨b, hb, hf⟩ := hf
    split at hf
    · rename_i t ht
      split at hf
      · rename_i hby
        split at hf
        · refine Or.inr ?_
          rcases ih t j' hf r hr with h | h
          · obtain ⟨par, body, fin⟩ := b
            simp only at ht; subst ht
            have hp : par = [] ∧ body = [] := by cases par <;> cases body <;> simp_all [bypassable]
            obtain ⟨rfl, rfl⟩ := hp
            refine Live.here (by rw [get_mapVals, hb]; rfl) ⟨by simp [renBlob], Or.inr ⟨by simp [renBlob, defsOf], ?_⟩⟩
            simp only [renBlob, renFin, finRegs, jmpRegs_ren]
            exact List.mem_map_of_mem h
          · exact live_bypass _ b t hb hby ht h
        · cases hf
      · cases hf; exact Or.inl hr
    · cases hf; exact Or.inl hr

/-- **The registers of a chased end** renamed by `G ∘ u`: images of the end's own, or of registers
live at one of its targets (renamed by `u`). -/
theorem chaseFin_regs {G : Nat → Nat} {fin fin' : Termin} (h : chaseFin bs (G ∘ u) fin = some fin') :
    ∀ r' ∈ finRegs fin', ∃ r, G (u r) = r' ∧
      (r ∈ finRegs fin ∨ ∃ j ∈ getJmps fin, Live (mapVals (renBlob u) bs) j.there (u r)) := by
  have JR : ∀ (j j' : Jmp) br, chase bs br j = some j' → ∀ r' ∈ jmpRegs (renJmp (G ∘ u) j'),
      ∃ r, G (u r) = r' ∧ (r ∈ jmpRegs j ∨ Live (mapVals (renBlob u) bs) j.there (u r)) := by
    intro j j' br hc r' hr'
    rw [jmpRegs_ren] at hr'
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
    exact ⟨r, rfl, chase_regs br j j' hc r hr⟩
  intro r' hr'
  cases fin with
  | clq s z o | brn s z o | brz s z o =>
    simp only [chaseFin, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨z', hz, o', ho, rfl⟩ := h
    simp only [finRegs, List.mem_cons, List.mem_append] at hr'
    rcases hr' with rfl | hr' | hr'
    · exact ⟨s, rfl, Or.inl (by simp [finRegs])⟩
    · obtain ⟨r, e, h | h⟩ := JR z z' true hz r' hr'
      · exact ⟨r, e, Or.inl (by simp [finRegs, h])⟩
      · exact ⟨r, e, Or.inr ⟨z, by simp [getJmps], h⟩⟩
    · obtain ⟨r, e, h | h⟩ := JR o o' true ho r' hr'
      · exact ⟨r, e, Or.inl (by simp [finRegs, h])⟩
      · exact ⟨r, e, Or.inr ⟨o, by simp [getJmps], h⟩⟩
  | eqq l s z o =>
    simp only [chaseFin, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨z', hz, o', ho, rfl⟩ := h
    simp only [finRegs, List.mem_cons, List.mem_append] at hr'
    rcases hr' with rfl | rfl | hr' | hr'
    · exact ⟨l, rfl, Or.inl (by simp [finRegs])⟩
    · exact ⟨s, rfl, Or.inl (by simp [finRegs])⟩
    · obtain ⟨r, e, h | h⟩ := JR z z' true hz r' hr'
      · exact ⟨r, e, Or.inl (by simp [finRegs, h])⟩
      · exact ⟨r, e, Or.inr ⟨z, by simp [getJmps], h⟩⟩
    · obtain ⟨r, e, h | h⟩ := JR o o' true ho r' hr'
      · exact ⟨r, e, Or.inl (by simp [finRegs, h])⟩
      · exact ⟨r, e, Or.inr ⟨o, by simp [getJmps], h⟩⟩
  | hop t =>
    simp only [chaseFin, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨t', ht, rfl⟩ := h
    simp only [finRegs] at hr'
    obtain ⟨r, e, h | h⟩ := JR t t' false ht r' hr'
    · exact ⟨r, e, Or.inl (by simp [finRegs, h])⟩
    · exact ⟨r, e, Or.inr ⟨t, by simp [getJmps], h⟩⟩
  | jmp a v | jmf a v _ =>
    simp only [chaseFin, Option.some.injEq] at h; subst h
    simp only [finRegs, List.mem_map] at hr'
    obtain ⟨r, hr, rfl⟩ := hr'
    exact ⟨r, rfl, Or.inl (by simp [finRegs, hr])⟩
  | jsp a s | jsf a s _ | don s =>
    simp only [chaseFin, Option.some.injEq] at h; subst h
    simp only [finRegs, List.mem_singleton] at hr'
    subst hr'
    exact ⟨s, rfl, Or.inl (by simp [finRegs])⟩
  | bom y =>
    cases y with
    | none => simp only [chaseFin, Option.some.injEq] at h; subst h; simp [finRegs] at hr'
    | some y =>
      simp only [chaseFin, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨j, -, rfl⟩ := h
      simp [finRegs] at hr'
  | lti _ _ _ _ => simp [chaseFin] at h

/-- A kept block: not bypassable (or the entry), renamed, its end chased. -/
theorem keep_shape {F : Nat → Nat} {k : Nat} {b b1 : Blob} (h : keepBlock bs F k b = some (some b1)) :
    ∃ fin', chaseFin bs F b.fin = some fin' ∧ b1 = ⟨b.par.map F, b.body.map (renPole F), fin'⟩ := by
  unfold keepBlock at h
  split at h
  · cases h
  obtain ⟨fin', hf, e⟩ := Option.map_eq_some_iff.mp h
  cases e
  exact ⟨fin', hf, rfl⟩

/-- A register whose `G`-image is not defined in the renamed block is not defined in the block
renamed by `u`. -/
theorem not_mem_defs_keep {G : Nat → Nat} {b : Blob} {x : Nat}
    (hp : G x ∉ b.par.map (G ∘ u)) : x ∉ (renBlob u b).par := by
  intro hm
  simp only [renBlob, List.mem_map] at hm
  obtain ⟨y, hy, rfl⟩ := hm
  exact hp (List.mem_map.mpr ⟨y, hy, rfl⟩)

theorem not_mem_defsOf_keep {G : Nat → Nat} {b : Blob} {x : Nat}
    (hd : G x ∉ defsOf (b.body.map (renPole (G ∘ u)))) : x ∉ defsOf (renBlob u b).body := by
  intro hm
  simp only [renBlob, defsOf_ren, List.mem_map] at hm
  obtain ⟨y, hy, rfl⟩ := hm
  exact hd (by rw [defsOf_ren]; exact List.mem_map.mpr ⟨y, hy, rfl⟩)

/-- **Liveness of the kept blocks**: a register live in the output is the `G`-image of a register
live in the blocks renamed by `u` (no injectivity needed). -/
theorem live_keep [MapKeys Map] {new : Map Blob} {G : Nat → Nat}
    (hk : ∀ k b1, HoonMap.get new k = some b1 → ∃ b, HoonMap.get bs k = some b ∧
      keepBlock bs (G ∘ u) k b = some (some b1)) :
    ∀ k r', Live new k r' → ∃ x, G x = r' ∧ Live (mapVals (renBlob u) bs) k x := by
  intro k r' hl
  induction hl with
  | @here k b1 r' hb1 hrf =>
    obtain ⟨b, hb, hkb⟩ := hk k b1 hb1
    obtain ⟨fin', hf, rfl⟩ := keep_shape hkb
    have hbU : HoonMap.get (mapVals (renBlob u) bs) k = some (renBlob u b) := by rw [get_mapVals, hb]; rfl
    obtain ⟨hpar, hrf⟩ := hrf
    rcases hrf with hops | ⟨hnd, hfin⟩
    · have e : b.body.map (renPole (G ∘ u)) = (b.body.map (renPole u)).map (renPole G) := by
        simp [List.map_map, Function.comp_def, renPole_comp]
      simp only [e] at hops
      obtain ⟨x, rfl, hx⟩ := opsRF_ren_back _ hops
      exact ⟨x, rfl, Live.here hbU ⟨not_mem_defs_keep hpar, Or.inl hx⟩⟩
    · obtain ⟨r, rfl, hr | ⟨j, hj, hlj⟩⟩ := chaseFin_regs hf r' hfin
      · refine ⟨u r, rfl, Live.here hbU ⟨not_mem_defs_keep hpar, Or.inr ⟨not_mem_defsOf_keep hnd, ?_⟩⟩⟩
        simp only [renBlob, finRegs_renFin]
        exact List.mem_map_of_mem hr
      · refine ⟨u r, rfl, Live.next hbU (j := renJmp u j) ?_ hlj ?_⟩
        · simp only [renBlob, getJmps_renFin]; exact List.mem_map_of_mem hj
        · rw [mem_blockDefs, not_or]; exact ⟨not_mem_defs_keep hpar, not_mem_defsOf_keep hnd⟩
  | @next k b1 j1 r' hb1 hj1 _ hnd ih =>
    obtain ⟨x, rfl, hlx⟩ := ih
    obtain ⟨b, hb, hkb⟩ := hk k b1 hb1
    obtain ⟨fin', hf, rfl⟩ := keep_shape hkb
    have hbU : HoonMap.get (mapVals (renBlob u) bs) k = some (renBlob u b) := by rw [get_mapVals, hb]; rfl
    obtain ⟨-, hJ⟩ := chaseFin_finCh hf
    obtain ⟨j, hj, j', hc, e, -⟩ := hJ j1 hj1
    rw [e] at hlx
    have hl := Glue.chase_back bs _ (fun l => Live (mapVals (renBlob u) bs) l x) (fun k b t => live_bypass k b t) j j' hc hlx
    rw [mem_blockDefs, not_or] at hnd
    refine ⟨x, rfl, Live.next hbU (j := renJmp u j) ?_ hl ?_⟩
    · simp only [renBlob, getJmps_renFin]; exact List.mem_map_of_mem hj
    · rw [mem_blockDefs, not_or]; exact ⟨not_mem_defs_keep hnd.1, not_mem_defsOf_keep hnd.2⟩

/-- **Definitions of the kept blocks** are `G`-images of definitions of the blocks renamed by `u`. -/
theorem defd_keep {new : Map Blob} {G : Nat → Nat}
    (hk : ∀ k b1, HoonMap.get new k = some b1 → ∃ b, HoonMap.get bs k = some b ∧
      keepBlock bs (G ∘ u) k b = some (some b1)) {r' : Nat} (hd : Defd new r') :
    ∃ y, G y = r' ∧ Defd (mapVals (renBlob u) bs) y := by
  obtain ⟨s, hs⟩ := hd
  have I : DefImg (fun y r' => G y = r') (mapVals (renBlob u) bs) new := defImg_of_br fun k b1 hb1 => by
    obtain ⟨b, hb, hkb⟩ := hk k b1 hb1
    obtain ⟨fin', -, rfl⟩ := keep_shape hkb
    refine ⟨renBlob u b, by rw [get_mapVals, hb]; rfl, fun r' hr => ?_, fun i op1 d1 ho hd => ?_⟩
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hr
      exact ⟨u y, List.mem_map_of_mem hy, rfl⟩
    · simp only [List.getElem?_map, Option.map_eq_some_iff] at ho
      obtain ⟨op, ho, rfl⟩ := ho
      rw [dst_ren, Option.map_eq_some_iff] at hd
      obtain ⟨d, hd, rfl⟩ := hd
      exact ⟨renPole u op, u d, by simp [renBlob, ho], by rw [dst_ren, hd]; rfl, rfl⟩
  obtain ⟨y, hy, e⟩ := I r' s hs
  exact ⟨y, e, s, hy⟩

end Keep

/-! ## The move of the start block -/

section Move
variable {blocks : Map Blob} {o : Nat} {start : Blob} {u : Nat → Nat}

theorem get_moved (hst : HoonMap.get blocks o = some start) {k : Nat} {b : Blob}
    (hb : HoonMap.get (HoonMap.put (HoonMap.del blocks o) 0 start) k = some b) :
    HoonMap.get blocks (labOf o k) = some b := by
  simp only [HoonMap.get_put, HoonMap.get_del] at hb
  split at hb
  · cases hb; rename_i h0; simp only [labOf, if_pos h0]; exact hst
  · rename_i h0
    split at hb
    · cases hb
    · simp only [labOf, if_neg h0]; exact hb

/-- **Liveness after the move of the start to `0`** is liveness at the label it came from, when no
jump goes to `0`. -/
theorem live_moved (hst : HoonMap.get blocks o = some start)
    (hJ : ∀ k b, HoonMap.get blocks k = some b → ∀ j ∈ getJmps b.fin, j.there ≠ 0) {k x : Nat}
    (h : Live (mapVals (renBlob u) (HoonMap.put (HoonMap.del blocks o) 0 start)) k x) :
    Live (mapVals (renBlob u) blocks) (labOf o k) x := by
  induction h with
  | @here k b x hb hr =>
    rw [get_mapVals, Option.map_eq_some_iff] at hb
    obtain ⟨b0, hb0, rfl⟩ := hb
    exact Live.here (by rw [get_mapVals, get_moved hst hb0]; rfl) hr
  | @next k b j x hb hj _ hd ih =>
    rw [get_mapVals, Option.map_eq_some_iff] at hb
    obtain ⟨b0, hb0, rfl⟩ := hb
    have hb1 := get_moved hst hb0
    simp only [renBlob, getJmps_renFin, List.mem_map] at hj
    obtain ⟨j0, hj0, rfl⟩ := hj
    have h0 := hJ _ _ hb1 j0 hj0
    rw [renJmp_there, show labOf o j0.there = j0.there by simp [labOf, h0]] at ih
    exact Live.next (by rw [get_mapVals, hb1]; rfl) (j := renJmp u j0)
      (by simp only [renBlob, getJmps_renFin]; exact List.mem_map_of_mem hj0) ih hd

theorem defd_moved (hst : HoonMap.get blocks o = some start) {x : Nat}
    (h : Defd (mapVals (renBlob u) (HoonMap.put (HoonMap.del blocks o) 0 start)) x) :
    Defd (mapVals (renBlob u) blocks) x := by
  obtain ⟨⟨k, _ | i⟩, hs⟩ := h
  · obtain ⟨b, hb, hr⟩ := hs
    rw [get_mapVals, Option.map_eq_some_iff] at hb
    obtain ⟨b0, hb0, rfl⟩ := hb
    exact ⟨(labOf o k, Option.none), renBlob u b0, by rw [get_mapVals, get_moved hst hb0]; rfl, hr⟩
  · obtain ⟨b, op, hb, ho, hd⟩ := hs
    rw [get_mapVals, Option.map_eq_some_iff] at hb
    obtain ⟨b0, hb0, rfl⟩ := hb
    exact ⟨(labOf o k, some i), renBlob u b0, op, by rw [get_mapVals, get_moved hst hb0]; rfl, ho, hd⟩

end Move

/-! ## `DefFirst` of the straight -/

/-- **`+to-straight` gives `DefFirst`** when no register with a definition is live at the entry in
the blocks read modulo `unproxy` and no jump goes to `0`. -/
theorem defFirst_toStraightF [MapKeys Map] {cond : Map (Nat × List Nat)} {blocks : Map Blob}
    {ned : Need} {o : Nat} {c : Straight Map} (h : toStraightF cond blocks ned o = some c)
    (hJ : ∀ k b, HoonMap.get blocks k = some b → ∀ j ∈ getJmps b.fin, j.there ≠ 0)
    (hN : NoDefLive (mapVals (renBlob (unproxy cond)) blocks) o) : DefFirst c.blocks := by
  obtain ⟨start, hst, G, hG, hk⟩ := toStraightF_keep h
  refine defFirst_of_live fun r' hl hd => ?_
  obtain ⟨x, hx, hlx⟩ := live_keep hk 0 r' hl
  obtain ⟨y, hy, hdy⟩ := defd_keep hk hd
  have e : x = y := hG _ _ (hx.trans hy.symm)
  subst e
  exact hN x (live_moved hst hJ hlx) (defd_moved hst hdy)

/-- No jump to `0` from `RawSt` (its rank puts every jump target at `1` or above). -/
theorem jmpPos_of_rawSt {bl : Map Blob} (h : RawSt bl) :
    ∀ k b, HoonMap.get bl k = some b → ∀ j ∈ getJmps b.fin, j.there ≠ 0 := by
  obtain ⟨⟨ρ, hd⟩, -⟩ := h
  intro k b hb j hj
  have := ((hd k b hb).2 j (by rw [← getJmps_eq]; exact hj)).1
  omega

/-- **`DefFirst` of what the end of `finish` makes** (`finPes`), from "no defined register live at
the entry" modulo `unproxy`, `RawSt` of what it hands to `+to-straight` (`FinPesSt`, a theorem on
treaps), and `+coerce-soft`'s step at a pessimized need (`DFPes`). -/
theorem defFirst_finPes [MapKeys Map] {ring : Bell → Option Noun} {pes : Option (Bell × NeedOrd)}
    {ned : Need} {o : Nat} {g : Comp.Gen Map} {c : Straight Map} (h : finPes ring pes ned o g = some c)
    (hN : NoDefLive (unpM g) o) (hS : FinPesSt ring pes ned o g) (hP : DFPes ring pes ned o g) :
    DefFirst c.blocks := by
  unfold finPes at h
  unfold FinPesSt at hS
  unfold DFPes at hP
  split at h
  · exact defFirst_toStraightF h (jmpPos_of_rawSt hS) hN
  · obtain ⟨⟨⟨nd, first⟩, g'⟩, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    exact defFirst_toStraightF h2 (jmpPos_of_rawSt (hS _ _ h1)) (hP nd first g' h1)

/-! ## `DefFirst` at `finishLFCS2` -/

section Finish
variable {S : Type} [HoonSet S]

/-- **The state facts of `+soft-done`'s loop** (track DF1; they were the fields `lab`, `jmp`, `ent`, `heads` of
`SoftK1Facts` and the last clause of its `k0`): at the state `g` the loop reaches before the entry `(o, s)` of
`tapS`'s list, labels and jumps are below `bo` (`RG` through the run, the quiet steps and the entries before:
`rg_softDoneL`), the run's entry is below `bo` (`JFit` of the run's post, framed), and no later entry has its head
at `last` or `plain` of `s` (the map's `SoftApart`, `SoftMapOK.coerce`; the keys of `tapS` are listed once); at kind 0, `last` hops to `plain`
passing nothing, `plain` is the exact call block (`SoftEntP.callX`) and is not the head (they were `SoftK1Facts.k0`; `SoftEntEnd` and `SoftCntSt`
are theorems where the glue uses this, `softEntEnd_of`, `softCntSt_of`).  Its fourth conclusion also carries what
`softEmit_sese` asks between `s` and each later entry (`SoftApart` both ways, the heads two labels after `last`,
`last` and `plain` below `bo`), so `SoftK1Facts.sese` is a theorem at its caller; kind 1's `ned` is too. -/
theorem softPre_facts [MapKeys Map] {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {tapS : Map SoftCall → List (Nat × SoftCall)}
    {nm : Nomm} {ord : NeedOrd} {less : Cape} {nex : NextL S} {g1 : GenSf Map} {nedF : Need} {g2 : Comp.Gen Map}
    {u : Unit} {g3 : GenSf Map} {pre rest : List (Nat × SoftCall)} {o : Nat} {s : SoftCall} {g : Comp.Gen Map}
    (hT : ∀ m x, x ∈ tapS m → HoonMap.get m x.1 = some x.2) (hN : ∀ m, ((tapS m).map Prod.fst).Nodup)
    (hG : SoftEntEnd (S := S) (Map := Map) env snd nm ord less)
    (h1 : runLCS2 env snd Option.none nm (CGoalL.done : CGoalL S) [] (GenSf.ofGen gen0) = some (nex, g1))
    (h2 : (needOrdAllocRegs ord : CM Map Need) g1.g = some (nedF, g2))
    (h3 : coerceLazyLS nedF less nex.th.there nex.laz ⟨g2, g1.soft⟩ = some (u, g3))
    (hl : tapS g3.soft = pre ++ (o, s) :: rest)
    (hp : (softDoneL softEmit pre : CM Map Unit) g3.g = some ((), g)) :
    LabLt g ∧ JmpLt g ∧ nex.th.there < g.bo ∧
      (∀ c ∈ rest, (c.2.head ≠ s.last ∧ c.2.head ≠ s.plain) ∧ c.2.last < g.bo ∧ c.2.plain < g.bo ∧
        s.head ≠ c.2.head ∧ s.head ≠ c.2.last ∧ s.plain ≠ c.2.last ∧ s.plain ≠ c.2.plain) ∧
      (∃ lb, HoonMap.get g.blocks s.last = some lb ∧ lb.fin = Termin.hop (jmp0 s.plain)) ∧ s.head ≠ s.plain ∧
      (s.kin = 0 → HoonMap.get g.blocks s.plain =
        some ⟨[], [callOpR s.b s.rin Option.none Option.none (flattenNeed s.ned) s.pro], Termin.hop (jmp0 s.out)⟩) ∧
      (s.kin = 1 → HoonMap.get g.blocks s.plain =
        some ⟨[], [], jumpOpR s.b s.rin Option.none (flattenNeed s.ned)⟩) := by
  have P := runOK_runLCS2 env snd nm Option.none _ _ _ _ _ h1 rg_gen0
    ⟨trivial, (fun _ _ e => by cases e), (fun x hx => False.elim hx), softI_empty _, fun x hp => absurd hp (pl_empty x)⟩
  obtain ⟨R2, F2, -, -⟩ := rg_qm (T := fun _ => True) (kdl_qm_needOrd ord) P.rg h2
  obtain ⟨R3, F3⟩ := rg_quiet (T := fun _ => True) R2 ((qs_coerceLazyLS nedF less _ _).q _ _ _ h3)
  have H2 : SoftMapOK (⟨g2, g1.soft⟩ : GenSf Map).g (⟨g2, g1.soft⟩ : GenSf Map).soft :=
    P.soft.ok.quiet P.rg ((kdl_qm_needOrd ord).q _ _ _ h2)
  have H3 := SoftMapOK.coerce h3 R2 H2
  obtain ⟨hE, hP⟩ := softList_of_map hT (hN _) H3
  rw [hl] at hE hP
  obtain ⟨Rg, Fg⟩ := rg_softDoneL pre R3 (fun p hp => hE p (List.mem_append_left _ hp)) (List.pairwise_append.mp hP).1 hp
  refine ⟨Rg.lab, fun k b j hb hj => Rg.rk.2.2 k b hb j (mem_finJumps_of_getJmps hj),
    (((P.jf.fr F2).fr F3).fr Fg).2.1, fun c hc => ?_, ?_⟩
  · have hn := hN g3.soft
    rw [hl, List.map_append, List.map_cons] at hn
    have hno : o ∉ rest.map Prod.fst := (List.nodup_cons.mp (List.nodup_append.mp hn).2.1).1
    have hne : c.1 ≠ o := fun e => hno (e ▸ List.mem_map_of_mem hc)
    have hc' : c ∈ tapS g3.soft := by rw [hl]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hc)
    have ho' : (o, s) ∈ tapS g3.soft := by rw [hl]; exact List.mem_append_right _ List.mem_cons_self
    have A := H3.2 c.1 c.2 o s (hT _ c hc') (hT _ _ ho') hne c.2.head (Or.inl rfl)
    -- the labels of the two entries are apart (`SoftApart` both ways; the heads by `SoftEntG.hd`), and those of
    -- `c` are below `bo` (`SoftEntP.lt` where `+soft-done` starts)
    have B := H3.2 o s c.1 c.2 (hT _ _ ho') (hT _ c hc') (Ne.symm hne)
    cases u
    have Gs := hG nex g1 nedF g2 () g3 h1 h2 h3 o s (hT _ _ ho')
    have Gc := hG nex g1 nedF g2 () g3 h1 h2 h3 c.1 c.2 (hT _ c hc')
    have bo3 : g3.g.bo ≤ g.bo := (softDoneL_keep (fun _ => False) pre (fun _ _ _ h => h.elim) hp).1
    refine ⟨⟨A.2, A.1⟩, Nat.lt_of_lt_of_le (Gc.lt _ (Or.inr (Or.inl rfl))) bo3,
      Nat.lt_of_lt_of_le (Gc.lt _ (Or.inr (Or.inr (Or.inl rfl)))) bo3, ?_, (B s.head (Or.inl rfl)).2,
      (B s.plain (Or.inr (Or.inr (Or.inl rfl)))).2, (B s.plain (Or.inr (Or.inr (Or.inl rfl)))).1⟩
    have hll : s.last ≠ c.2.last := (B s.last (Or.inr (Or.inl rfl))).2
    have hs : s.head = s.last + 2 := Gs.hd
    have hc2 : c.2.head = c.2.last + 2 := Gc.hd
    omega
  · -- `last` is `+soft-bond`'s hop passing nothing (`SoftEntG.last`) to `plain` (`SoftEntG.lastTo`); `plain` is the
    -- exact call block (kind 0: `SoftEnt.plain0`, `SoftEntP.callX`) or the tail jump (kind 1: `SoftEntP.jmpX`), and
    -- not the head (`SoftEntG.pne`); no entry before re-points `last` or `plain` (`softDoneL_keep`)
    have hs : HoonMap.get g3.soft o = some s :=
      hT _ (o, s) (by rw [hl]; exact List.mem_append_right _ List.mem_cons_self)
    cases u
    have G := hG nex g1 nedF g2 () g3 h1 h2 h3 o s hs
    have K := (softDoneL_keep (fun y => y = s.last ∨ y = s.plain) pre (fun p hp' y hy hL => by
      have A := (List.pairwise_append.mp hP).2.2 p hp' (o, s) List.mem_cons_self y hL
      rcases hy with rfl | rfl
      · exact A.2 rfl
      · exact A.1 rfl) hp).2
    refine ⟨?_, fun e => G.pne e.symm, fun hk => ?_, fun hk => ?_⟩
    · obtain ⟨-, b, t, hb, -, hf, ha⟩ := G.last
      have ht : t = jmp0 s.plain := by
        have h' := G.lastTo b t hb hf
        cases t; simp only [jmp0] at ha h' ⊢; rw [ha, h']
      exact ⟨b, by rw [K s.last (Or.inl rfl) (R3.lab _ _ hb)]; exact hb, by rw [hf, ht]⟩
    · obtain ⟨bp, hbp, hpar, hfin⟩ := (H3.1 o s hs).plain0 hk
      have hbody := G.callX hk bp hbp
      rw [K s.plain (Or.inr rfl) (R3.lab _ _ hbp), hbp]
      obtain ⟨p, bd, f⟩ := bp
      dsimp only at hpar hbody hfin
      rw [hpar, hbody, hfin]
    · have hbp := (G.jmpX hk).2
      rw [K s.plain (Or.inr rfl) (R3.lab _ _ hbp)]; exact hbp

/-- **`PesOpen` at the state handed to `finPes` is a theorem** (track DF1; it was the field `pes` of `DFStages`):
the potential over `keyDK` there (`gxd_finStages`, from the count of `+soft-done`, `SoftDoneCnt`, and `BakeRegs`)
says that no defined register is a key of `cond` (so a register defined modulo `unproxy` is defined), every
definition is below `re`, and no register of the residual need is defined; `LabLt` and `JmpLt` are `RG`'s there
(`SoftDoneSt` and the quiet steps, as `runLFSt_of_softDone`). -/
theorem pesOpen_finStages [MapKeys Map] {env : CallEnv} {snd : Nomm → NeedOrd → Bool}
    {tapS : Map SoftCall → List (Nat × SoftCall)} {nm : Nomm} {ord : NeedOrd} {less : Cape}
    {bake : Need → Need × List (Nat × Noun)} {nex : NextL S} {g1 : GenSf Map} {nedF : Need}
    {g2 : Comp.Gen Map} {g3 : GenSf Map} {g3' g4 : Comp.Gen Map}
    (hS : SoftDoneSt (S := S) (Map := Map) env snd tapS nm ord less)
    (hC : SoftDoneCnt (S := S) env snd tapS nm ord less) (hB : BakeRegs bake)
    (hs : FinStages env snd tapS nm ord less bake nex g1 nedF g2 g3 g3' g4) : PesOpen (bake nedF).1 g4 := by
  have G := gxd_finStages hC hB hs
  obtain ⟨K, -⟩ := keyDefFree_of_gxd G
  obtain ⟨-, dlt, nd⟩ := du_of_gxd (gxd_defD_keyList G)
  obtain ⟨h1, h2, h3, h4, h5⟩ := hs
  have P := runOK_runLCS2 env snd nm Option.none _ _ _ _ _ h1 rg_gen0
    ⟨trivial, (fun _ _ e => by cases e), (fun x hx => False.elim hx), softI_empty _, fun x hp => absurd hp (pl_empty x)⟩
  obtain ⟨R2, F2, -, -⟩ := rg_qm (T := fun _ => True) (kdl_qm_needOrd ord) P.rg h2
  obtain ⟨R3, F3⟩ := rg_quiet (T := fun _ => True) R2 ((qs_coerceLazyLS nedF less _ _).q _ _ _ h3)
  obtain ⟨R3', F3'⟩ := hS nex g1 nedF g2 () g3 g3' h1 h2 h3 h4 R3
  obtain ⟨R4, F4, -, -⟩ := rg_qm (T := fun _ => True) (QM.addOps' _ _) R3' h5
  have hraw : ∀ y, Defd (unpM g4) y → Defd g4.blocks y := fun y hy => by
    obtain ⟨d, hd, hD⟩ := defd_unpM_back hy
    rw [← hd, unproxy_defd K hD]; exact hD
  exact ⟨fun y hy hd => nd y (List.mem_append_left _ ((mem_flatten _ y).mpr hy)) (hraw y hd), fun y hy => dlt y (hraw y hy),
    R4.lab, fun k b j hb hj => R4.rk.2.2 k b hb j (mem_finJumps_of_getJmps hj)⟩

/-- **`DefFirst` of the n-ary soft straight from the run's end and the stage facts**: the run,
`+coerce-lazy`, `+soft-done`, the baked immediates (`noDefLive_unpM_addOps`), `+coerce-soft` at a
pessimized need, and `+to-straight` (`defFirst_finPes`, with `RawSt` from `RunLFSt`).  Track DF1: `tapS` lists
each key once (`hN`), so `RunLFSt` is `runLFSt_of_softDone` at `softDoneSt_of_end`; `PesOpen` is
`pesOpen_finStages` from the count `SoftCntSt` (`softDoneCnt_of`), and the state facts of `softInv_k1` are
`softPre_facts`. -/
theorem defFirst_finishLFCS2_of [MapKeys Map] {env : CallEnv} {snd : Nomm → NeedOrd → Bool}
    {tapS : Map SoftCall → List (Nat × SoftCall)} {nm : Nomm} {ord : NeedOrd} {less : Cape}
    {bake : Need → Need × List (Nat × Noun)} {pes : Option (Bell × NeedOrd)} {c : Straight Map}
    (hR : DFRunEnd (S := S) (Map := Map) env snd nm) (H : DFStages (S := S) env snd tapS nm ord less bake pes)
    (hC : SoftCntSt (S := S) (Map := Map) env snd nm ord less)
    (hG : SoftEntEnd (S := S) (Map := Map) env snd nm ord less)
    (hT : ∀ m k v, (k, v) ∈ tapS m ↔ HoonMap.get m k = some v) (hN : ∀ m, ((tapS m).map Prod.fst).Nodup)
    (hB : BakeRegs bake)
    (h : finishLFCS2 (S := S) env snd tapS nm ord less bake pes = some c) : DefFirst c.blocks := by
  have hT' : ∀ m x, x ∈ tapS m → HoonMap.get m x.1 = some x.2 := fun m x hx => (hT m x.1 x.2).mp hx
  have hSt : SoftDoneSt (S := S) (Map := Map) env snd tapS nm ord less := softDoneSt_of_end hT' hN
  have hS : RunLFSt (S := S) (Map := Map) env snd tapS nm ord less bake pes := runLFSt_of_softDone hSt
  have hCn : SoftDoneCnt (S := S) env snd tapS nm ord less := softDoneCnt_of hT' hN hC
  unfold finishLFCS2 at h
  obtain ⟨⟨nex, g1⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  by_cases ha : nex.th.args ≠ []
  · rw [if_pos ha] at h; cases h
  rw [if_neg ha] at h
  obtain ⟨⟨nedF, g2⟩, h2, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨-, -, dF, mF⟩ := needOrdAllocRegs_spec ord g1.g g2 nedF h2
  obtain ⟨⟨u, g3⟩, h3, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨g3', h4, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨u', g4⟩, h5, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨C, eC, lC⟩ := dfStages_coerce h1 h2 h3 (hR nex g1 h1)
  have D := softDone_inv hT h4 C (fun pre o s rest g g' x hl hp he ht I => by
    obtain ⟨T1, T2⟩ := H.softTry nex g1 nedF g2 u g3 pre o s rest g g' x h1 h2 h3 hl hp he ht I
    obtain ⟨Fl, Fj, Fe, Fh, Fla, Fhp, Fk0, Fk1⟩ := softPre_facts hT' hN hG h1 h2 h3 hl hp
    by_cases hk : SoftK1 s g
    · exact softInv_k1 I he hk (T2 hk) Fl Fj Fe (fun c hc => (Fh c hc).1) Fla Fhp Fk0 Fk1 (fun c hc => by
        obtain ⟨⟨a1, a2⟩, a3, a4, a5, a6, a7, a8⟩ := Fh c hc
        exact softEmit_sese he hk I.drop (I.sese _ List.mem_cons_self) (I.sese c (List.mem_cons_of_mem _ hc))
          Fl Fj Fe Fla Fhp Fk0 Fk1 a3 a4 a5 (Ne.symm a1) (Ne.symm a2) a6 a7 a8)
    · exact T1 hk)
  have N := noDefLive_unpM_addOps h5 (imms_reads _) D.noDefLive_nil
  refine defFirst_finPes h N (hS nex g1 nedF g2 u g3 g3' u' g4 h1 h2 h3 h4 h5)
    (dfPes_of env.ring pes (pesStart_of D h5 (imms_reads _) (pesOpen_finStages hSt hCn hB ⟨h1, h2, h3, h4, h5⟩)
      (bake_need hB dF).1 (fun y hy => ?_) (fun y hy => ?_)) N)
  · -- the need's registers: fresh at `g2`, below `re` from then on
    have := (mF y ((bake_need hB dF).2 y hy)).2
    have : g3.g.re ≤ g3'.re := softDone_re h4
    obtain ⟨b, -, rfl⟩ := addOps_spec h5 D.drop
    show y < g3'.re
    omega
  · -- `cond` is the run's end's, which fixes the fresh registers
    obtain ⟨b, -, rfl⟩ := addOps_spec h5 D.drop
    show unproxy g3'.cond y = y
    rw [kc_softDone softEmit (fun o s => kc_softEmit o s) tapS g3 g3' h4, eC]
    exact (hR nex g1 h1).unp y (Or.inl (mF y ((bake_need hB dF).2 y hy)).1)

/-- **On treaps** (`+tap:by` as `tapS`: the entries of the map, each key once).  Track DF1: `SoftCntSt` (a theorem
where the glue uses this, `softCntSt_of`) gives `PesOpen`; `SoftEntEnd` (`softEntEnd_of` there) the hop of `last`. -/
theorem defFirst_finishLFCS2_treap {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {nm : Nomm} {ord : NeedOrd}
    {less : Cape} {bake : Need → Need × List (Nat × Noun)} {pes : Option (Bell × NeedOrd)}
    {c : Straight (Compiler.TreapMap Hoon.mugF)}
    (hR : DFRunEnd (S := S) (Map := Compiler.TreapMap Hoon.mugF) env snd nm)
    (H : DFStages (S := S) (Map := Compiler.TreapMap Hoon.mugF) env snd Compiler.TreapMap.tap nm ord less bake pes)
    (hC : SoftCntSt (S := S) (Map := Compiler.TreapMap Hoon.mugF) env snd nm ord less)
    (hG : SoftEntEnd (S := S) (Map := Compiler.TreapMap Hoon.mugF) env snd nm ord less)
    (hB : BakeRegs bake)
    (h : finishLFCS2 (S := S) env snd Compiler.TreapMap.tap nm ord less bake pes = some c) : DefFirst c.blocks :=
  defFirst_finishLFCS2_of hR H hC hG (fun m k v => Compiler.TreapMap.mem_tap m k v) (fun m => tap_keys_nodup m) hB h

end Finish

#check @MapIn
#check @EndV
#check @endV_pure
#check @endV_bind
#check @endV_mono
#check @endV_liftR
#check @endV_mapM
#check @finRen
#check @finRen_inj
#check @pux
#check @endV_rer
#check @endV_rewriteOp
#check @endV_rewriteArgs
#check @endV_rewriteJ
#check @endV_rewriteFin
#check @endV_rewriteBlob
#check @mapBlocks_ren
#check @toStraightF_keep
#check @live_bypass
#check @chase_regs
#check @finRegs_renFin
#check @chaseFin_regs
#check @keep_shape
#check @not_mem_defs_keep
#check @not_mem_defsOf_keep
#check @live_keep
#check @defd_keep
#check @get_moved
#check @live_moved
#check @defd_moved
#check @defFirst_toStraightF
#check @jmpPos_of_rawSt
#check @defFirst_finPes
#check @softPre_facts
#check @pesOpen_finStages
#print axioms pesOpen_finStages
#check @defFirst_finishLFCS2_of
#check @defFirst_finishLFCS2_treap
#print axioms defFirst_finishLFCS2_treap
#print axioms defFirst_toStraightF

end Raw
end SkaModel
end Formalization
