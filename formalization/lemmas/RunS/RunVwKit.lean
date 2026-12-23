import lemmas.RunS.RunVwDef

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The view of the walk: the kit of the sites, first part (track V, run four, 2026-12-23; step A, a pure move)

The theorems of `RunViewOf.lean`, `RunViewOfArg.lean`, `RunViewOfKit.lean` that a site of the walk needs, VERBATIM
(but `renFin_tgt`, whose proof named `getJmps_ren` of `lemmas/Total/PreGraph.lean`: the one rewrite is inline).
Those three files keep the end derivations and the kit of (RAW-ONCE), which need `lemmas/Total`.

`#print axioms` at the end.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Formalization.SkaModel.Opt (getJmps blockDefs aliasDst aliasReads finRegs)
open Formalization.SkaModel.TotOpt.Opt (ReadAt)

/-! ## Two lemmas on `ReadAt` (the text of `readAt_iff`, `readAt_pref` of `lemmas/Total/KerfGraph.lean`,
which is above the site files; here under the names `readAt_iffV`, `readAt_prefV`) -/

theorem readAt_iffV {b : Blob} {i r : Nat} :
    ReadAt b i r ↔ (∃ op, b.body[i]? = some op ∧ r ∈ aliasReads op) ∨ (i = b.body.length ∧ r ∈ finRegs b.fin) := by
  unfold ReadAt
  rw [List.head?_drop]
  cases b.body[i]? <;> simp

/-- A read of a block with a prefix is a read of an op of the prefix, or a read behind it, which is there
behind any other prefix. -/
theorem readAt_prefV {par : List Nat} {p body : List Pole} {fin : Termin} {i r : Nat}
    (h : ReadAt ⟨par, p ++ body, fin⟩ i r) :
    (∃ op, p[i]? = some op ∧ r ∈ aliasReads op) ∨
      (p.length ≤ i ∧ ∀ q : List Pole, ReadAt ⟨par, q ++ body, fin⟩ (i - p.length + q.length) r) := by
  rw [readAt_iffV] at h
  by_cases hi : i < p.length
  · rcases h with ⟨op, hop, hr⟩ | ⟨e, -⟩
    · exact Or.inl ⟨op, by rw [← hop]; exact (List.getElem?_append_left hi).symm, hr⟩
    · have e' : i = p.length + body.length := by simpa using e
      omega
  · have hle : p.length ≤ i := by omega
    refine Or.inr ⟨hle, fun q => ?_⟩
    rw [readAt_iffV]
    rcases h with ⟨op, hop, hr⟩ | ⟨e, hr⟩
    · refine Or.inl ⟨op, ?_, hr⟩
      have h1 : (p ++ body)[i]? = body[i - p.length]? := List.getElem?_append_right hle
      have h2 : (q ++ body)[i - p.length + q.length]? = body[i - p.length + q.length - q.length]? :=
        List.getElem?_append_right (by omega)
      show (q ++ body)[i - p.length + q.length]? = some op
      rw [h2, Nat.add_sub_cancel, ← h1]
      exact hop
    · refine Or.inr ⟨?_, hr⟩
      have e' : i = p.length + body.length := by simpa using e
      show i - p.length + q.length = (q ++ body).length
      rw [List.length_append]; omega

/-- The text of `GFrom.trans` of `lemmas/Total/PreGraph.lean` (above the site files). -/
theorem GFrom.transV {G : BG} {x y z : Nat} (h : GFrom G x y) (h' : GFrom G y z) : GFrom G x z := by
  induction h with
  | refl => exact h'
  | step hb hj _ ih => exact GFrom.step hb hj (ih h')

/-! ## From `RunViewOf.lean` -/

theorem fillOps_dst (l : List Nat) : (fillOps l).filterMap aliasDst = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show (Pole.imm (A 0) a :: fillOps l).filterMap aliasDst = a :: l
    rw [List.filterMap_cons]
    show a :: (fillOps l).filterMap aliasDst = a :: l
    rw [ih]

theorem fillOps_reads {l : List Nat} {op : Pole} (h : op ∈ fillOps l) : aliasReads op = [] := by
  obtain ⟨x, _, rfl⟩ := List.mem_map.1 h
  simp [aliasReads, aliasDst, Opt.poleRegs]

theorem getJmps_tgtV {fin : Termin} {j : Jmp} (hj : j ∈ getJmps fin) : j.there ∈ finTargets fin := by
  cases fin with
  | clq s z o => simp only [getJmps, List.mem_cons, List.not_mem_nil, or_false] at hj; rcases hj with rfl | rfl <;> simp [finTargets]
  | eqq l q z o => simp only [getJmps, List.mem_cons, List.not_mem_nil, or_false] at hj; rcases hj with rfl | rfl <;> simp [finTargets]
  | brn s z o => simp only [getJmps, List.mem_cons, List.not_mem_nil, or_false] at hj; rcases hj with rfl | rfl <;> simp [finTargets]
  | brz s z o => simp only [getJmps, List.mem_cons, List.not_mem_nil, or_false] at hj; rcases hj with rfl | rfl <;> simp [finTargets]
  | lti n s z o => simp only [getJmps, List.mem_cons, List.not_mem_nil, or_false] at hj; rcases hj with rfl | rfl <;> simp [finTargets]
  | hop t => simp only [getJmps, List.mem_cons, List.not_mem_nil, or_false] at hj; subst hj; simp [finTargets]
  | jmp a v => simp [getJmps] at hj
  | jmf a v n => simp [getJmps] at hj
  | jsp a s => simp [getJmps] at hj
  | _ => simp [getJmps] at hj

/-- A view over a block map: a block of the view other than block 0 is at a block of the map and jumps where that
block jumps. -/
def ViewOf (G : BG) (bl : TM Blob) : Prop :=
  ∀ k b, k ≠ 0 → G k = some b → ∃ b0, HoonMap.get bl k = some b0 ∧ ∀ j ∈ getJmps b.fin, j.there ∈ finTargets b0.fin

theorem renFin_tgt {u : Nat → Nat} {f : Termin} {j : Jmp} (hj : j ∈ getJmps (renFin u f)) :
    j.there ∈ finTargets f := by
  rw [show getJmps (renFin u f) = (getJmps f).map (renJmp u) from by cases f <;> rfl] at hj
  obtain ⟨j0, hj0, rfl⟩ := List.mem_map.1 hj
  show j0.there ∈ finTargets f
  exact getJmps_tgtV hj0

theorem preViewN_viewOf (nex : NextL LS) (s : GenSf TM) : ViewOf (preViewN nex s) s.g.blocks := by
  intro k b hk hb
  unfold preViewN at hb
  rw [if_neg hk] at hb
  obtain ⟨b0, hb0, rfl⟩ := Option.map_eq_some_iff.1 hb
  exact ⟨b0, hb0, fun j hj => renFin_tgt hj⟩

theorem Live.scope (G : BG) : Scope G (Live G) := by
  refine ⟨fun o b j hb hj r hr => ?_, fun o b i r hb hr => ?_⟩
  · by_cases hd : r ∈ blockDefs b
    · exact Or.inr hd
    · exact Or.inl (Live.edge hb hj hr hd)
  · by_cases hp : r ∈ b.par
    · exact Or.inr (Or.inl hp)
    · by_cases hd : r ∈ (b.body.take i).filterMap aliasDst
      · exact Or.inr (Or.inr hd)
      · exact Or.inl (Live.read hb hr hp hd)

/-- **`Live` is the least scope**: to bound what is live at a block, show a scope with the bound. -/
theorem Live.le {G : BG} {Av : Nat → Nat → Prop} (hS : Scope G Av) {o r : Nat} (h : Live G o r) : Av o r := by
  induction h with
  | read hb hr hp hd =>
    rcases hS.read _ _ _ _ hb hr with h | h | h
    · exact h
    · exact absurd h hp
    · exact absurd h hd
  | edge hb hj _ hd ih =>
    rcases hS.edge _ _ _ hb hj _ ih with h | h
    · exact h
    · exact absurd h hd

theorem noZero_preViewN (nex : NextL LS) (s : GenSf TM) : noZero (preViewN nex s) = viewE nex.laz.ents s := by
  funext k
  unfold viewE noZero
  by_cases hk : k = 0
  · rw [if_pos hk, if_pos hk]
  · rw [if_neg hk, if_neg hk]
    unfold preViewN
    rw [if_neg hk, if_neg hk]
    rfl

/-- (LIVE-REL) of two calls, the second toward what the first handed back. -/
theorem LiveRel.then {Ga Gb Gc : BG} {H gs H1 s1 H2 s2 : List Nat} (h1 : LiveRel Ga Gb H gs H1 s1)
    (h2 : LiveRel Gb Gc H1 s1 H2 s2) : LiveRel Ga Gc H gs H2 s2 := by
  intro h' hh' r hr
  rcases h2 h' hh' r hr with h | ⟨hn, x, hx, hl⟩
  · exact Or.inl h
  · rcases h1 x hx r hl with h | h
    · exact absurd h hn
    · exact Or.inr h

/-- (LIVE-REL) of a call toward a goal without a head (`%done`) is (LIVE-END). -/
theorem LiveRel.liveEnd {Ga : BG} {gs H' : List Nat} {nex : NextL LS} {s : GenSf TM}
    (h : LiveRel Ga (viewE nex.laz.ents s) [] gs H' (flattenNeed nex.laz.sure.ned)) (hm : nex.th.there ∈ H') :
    LiveEnd nex s := by
  intro r hr
  rcases h _ hm r hr with h | ⟨-, x, hx, -⟩
  · exact h
  · cases hx

/-- A register live at a block is read in it before a definition, or is live at a target and not defined in it. -/
theorem Live.inv {G : BG} {o r : Nat} {b : Blob} (h : Live G o r) (hb : G o = some b) :
    (∃ i, ReadAt b i r ∧ r ∉ b.par ∧ r ∉ (b.body.take i).filterMap aliasDst) ∨
      ∃ j ∈ getJmps b.fin, Live G j.there r ∧ r ∉ blockDefs b := by
  cases h with
  | read hb' hr hp hd => rw [hb] at hb'; cases hb'; exact Or.inl ⟨_, hr, hp, hd⟩
  | edge hb' hj hl hd => rw [hb] at hb'; cases hb'; exact Or.inr ⟨_, hj, hl, hd⟩

/-- **(K-BELOW)**: a change of the blocks at the labels `T` changes nothing of what is live at a block that
reaches no label of `T`. -/
theorem Live.under {G G' : BG} {T : Nat → Prop} (hsame : ∀ k, ¬ T k → G' k = G k) {k r : Nat}
    (hT : ∀ t, T t → ¬ GFrom G k t) : Live G' k r ↔ Live G k r := by
  constructor
  · intro h
    induction h with
    | read hb hr hp hd =>
      have hk : ¬ T _ := fun ht => hT _ ht (GFrom.refl _)
      rw [hsame _ hk] at hb
      exact Live.read hb hr hp hd
    | edge hb hj _ hd ih =>
      have hk : ¬ T _ := fun ht => hT _ ht (GFrom.refl _)
      rw [hsame _ hk] at hb
      exact Live.edge hb hj (ih (fun t ht hg => hT t ht (GFrom.step hb hj hg))) hd
  · intro h
    induction h with
    | read hb hr hp hd =>
      have hk : ¬ T _ := fun ht => hT _ ht (GFrom.refl _)
      exact Live.read (by rw [hsame _ hk]; exact hb) hr hp hd
    | edge hb hj _ hd ih =>
      have hk : ¬ T _ := fun ht => hT _ ht (GFrom.refl _)
      exact Live.edge (by rw [hsame _ hk]; exact hb) hj
        (ih (fun t ht hg => hT t ht (GFrom.step hb hj hg))) hd

/-- **(K-BODY)**, on a scope: the block at `o` is put anew (ops in front, a fill, a request, a proxy); when its
reads and what is owed to its targets are owed to `o` before, are defined in it, or are of a set `N`, the scope
grows by `N` at the blocks that reach `o`. -/
theorem Scope.put_body {G G' : BG} {Av : Nat → Nat → Prop} {o : Nat} {b' : Blob} (hS : Scope G Av)
    (hsame : ∀ k, k ≠ o → G' k = G k) (hb' : G' o = some b') (N : Nat → Prop)
    (hread : ∀ i r, ReadAt b' i r → Av o r ∨ N r ∨ r ∈ b'.par ∨ r ∈ (b'.body.take i).filterMap aliasDst)
    (hedge : ∀ j ∈ getJmps b'.fin, ∀ r, Av j.there r → Av o r ∨ N r ∨ r ∈ blockDefs b') :
    Scope G' (fun k r => Av k r ∨ (N r ∧ GFrom G' k o)) := by
  refine ⟨fun k b j hb hj r hr => ?_, fun k b i r hb hr => ?_⟩
  · rcases hr with hr | ⟨hn, hg⟩
    · by_cases hk : k = o
      · rw [hk, hb'] at hb; cases hb
        rcases hedge j hj r hr with h | h | h
        · exact Or.inl (Or.inl (hk ▸ h))
        · exact Or.inl (Or.inr ⟨h, hk ▸ GFrom.refl _⟩)
        · exact Or.inr h
      · rw [hsame k hk] at hb
        rcases hS.edge k b j hb hj r hr with h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inr h
    · exact Or.inl (Or.inr ⟨hn, GFrom.step hb hj hg⟩)
  · by_cases hk : k = o
    · rw [hk, hb'] at hb; cases hb
      rcases hread i r hr with h | h | h | h
      · exact Or.inl (Or.inl (hk ▸ h))
      · exact Or.inl (Or.inr ⟨h, hk ▸ GFrom.refl _⟩)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · rw [hsame k hk] at hb
      rcases hS.read k b i r hb hr with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)

/-- **(K-BODY)**: what is live behind at a block was live before, or is of `N` and the block reaches `o`. -/
theorem Live.put_body {G G' : BG} {o : Nat} {b' : Blob} (hsame : ∀ k, k ≠ o → G' k = G k) (hb' : G' o = some b')
    (N : Nat → Prop)
    (hread : ∀ i r, ReadAt b' i r → Live G o r ∨ N r ∨ r ∈ b'.par ∨ r ∈ (b'.body.take i).filterMap aliasDst)
    (hedge : ∀ j ∈ getJmps b'.fin, ∀ r, Live G j.there r → Live G o r ∨ N r ∨ r ∈ blockDefs b') {k r : Nat}
    (h : Live G' k r) : Live G k r ∨ (N r ∧ GFrom G' k o) :=
  Live.le (Scope.put_body (Live.scope G) hsame hb' N hread hedge) h

theorem viewE_viewOf (ents : List (LazyEnt LS)) (s : GenSf TM) {k : Nat} {b : Blob} (hb : viewE ents s k = some b) :
    ∃ b0, HoonMap.get s.g.blocks k = some b0 ∧ ∀ j ∈ getJmps b.fin, j.there ∈ finTargets b0.fin := by
  unfold viewE noZero at hb
  by_cases hk : k = 0
  · rw [if_pos hk] at hb; cases hb
  · rw [if_neg hk] at hb; exact preViewN_viewOf _ s k b hk hb

/-- No block below `bo-gen` reaches a label at or above it. -/
theorem viewE_from_lt {ents : List (LazyEnt LS)} {s : GenSf TM}
    (hlab : ∀ o b0, HoonMap.get s.g.blocks o = some b0 → o < s.g.bo ∧ ∀ t ∈ finTargets b0.fin, t < s.g.bo)
    {k z : Nat} (h : GFrom (viewE ents s) k z) (hk : k < s.g.bo) : z < s.g.bo := by
  induction h with
  | refl x => exact hk
  | step hb hj _ ih =>
    obtain ⟨b0, hb0, hjj⟩ := viewE_viewOf ents s hb
    exact ih ((hlab _ b0 hb0).2 _ (hjj _ hj))

theorem viewE_emitS_old (ents : List (LazyEnt LS)) (s : GenSf TM) (b : Blob) {k : Nat} (hk : k ≠ s.g.bo) :
    viewE ents (emitS s b) k = viewE ents s k := by
  unfold viewE noZero
  by_cases h0 : k = 0
  · rw [if_pos h0, if_pos h0]
  · rw [if_neg h0, if_neg h0]
    unfold preViewN
    rw [if_neg h0, if_neg h0]
    show (HoonMap.get (HoonMap.put s.g.blocks s.g.bo b) k).map _ = _
    rw [HoonMap.get_put, if_neg hk]
    rfl

/-- The view of the block that `+emit` put: the block, proxies read as their bases, when no entry in flight and no
request is at the new label. -/
theorem viewE_emitS_new (ents : List (LazyEnt LS)) (s : GenSf TM) (b : Blob) (h0 : s.g.bo ≠ 0)
    (hown : entOwn ⟨⟨Sure.bunt, ents⟩, jmp0 0⟩ s s.g.bo = [])
    (hsoft : entSoft ⟨⟨Sure.bunt, ents⟩, jmp0 0⟩ s s.g.bo = []) (hreq : reqOps s.soft s.g.bo = []) :
    viewE ents (emitS s b) s.g.bo = some (renBlob (unproxy s.g.cond) b) := by
  unfold viewE noZero
  rw [if_neg h0]
  unfold preViewN
  rw [if_neg h0]
  show (HoonMap.get (HoonMap.put s.g.blocks s.g.bo b) s.g.bo).map _ = _
  rw [HoonMap.get_put, if_pos rfl]
  have e1 : entOwn ⟨⟨Sure.bunt, ents⟩, jmp0 0⟩ (emitS s b) s.g.bo = [] := hown
  have e2 : entSoft ⟨⟨Sure.bunt, ents⟩, jmp0 0⟩ (emitS s b) s.g.bo = [] := hsoft
  have e3 : reqOps (emitS s b).soft s.g.bo = [] := hreq
  simp only [Option.map_some, e1, e2, e3, fillOps, List.map_nil, List.nil_append, List.append_nil, renBlob]
  rfl

/-- **(K-EMIT), the old blocks**: `+emit` changes nothing of what is live at a block below `bo-gen`. -/
theorem Live.emitS_old {ents : List (LazyEnt LS)} {s : GenSf TM} {b : Blob}
    (hlab : ∀ o b0, HoonMap.get s.g.blocks o = some b0 → o < s.g.bo ∧ ∀ t ∈ finTargets b0.fin, t < s.g.bo)
    {k r : Nat} (hk : k < s.g.bo) : Live (viewE ents (emitS s b)) k r ↔ Live (viewE ents s) k r :=
  Live.under (T := fun t => t = s.g.bo) (fun k hk => viewE_emitS_old ents s b hk)
    (fun t ht hg => by
      have := viewE_from_lt hlab hg hk
      omega)

/-- **(K-EMIT), the new block**: what is live at the block that `+emit` put is read in it before a definition, or
was live at a target of it and is not defined in it. -/
theorem Live.emitS_new {ents : List (LazyEnt LS)} {s : GenSf TM} {b : Blob}
    (hlab : ∀ o b0, HoonMap.get s.g.blocks o = some b0 → o < s.g.bo ∧ ∀ t ∈ finTargets b0.fin, t < s.g.bo)
    (h0 : s.g.bo ≠ 0) (hown : entOwn ⟨⟨Sure.bunt, ents⟩, jmp0 0⟩ s s.g.bo = [])
    (hsoft : entSoft ⟨⟨Sure.bunt, ents⟩, jmp0 0⟩ s s.g.bo = []) (hreq : reqOps s.soft s.g.bo = [])
    (hself : ∀ t ∈ finTargets b.fin, t < s.g.bo) {r : Nat} (h : Live (viewE ents (emitS s b)) s.g.bo r) :
    (∃ i, ReadAt (renBlob (unproxy s.g.cond) b) i r ∧ r ∉ (renBlob (unproxy s.g.cond) b).par ∧
        r ∉ ((renBlob (unproxy s.g.cond) b).body.take i).filterMap aliasDst) ∨
      ∃ j ∈ getJmps (renBlob (unproxy s.g.cond) b).fin, Live (viewE ents s) j.there r ∧
        r ∉ blockDefs (renBlob (unproxy s.g.cond) b) := by
  rcases Live.inv h (viewE_emitS_new ents s b h0 hown hsoft hreq) with h | ⟨j, hj, hl, hd⟩
  · exact Or.inl h
  · exact Or.inr ⟨j, hj, (Live.emitS_old hlab (hself _ (renFin_tgt hj))).1 hl, hd⟩

theorem FlightOK.le {sa sb : GenSf TM} {F : List (LazyEnt LS)} (h : FlightOK sa F) (hle : sa.g.bo ≤ sb.g.bo) :
    FlightOK sb F := fun e he => Nat.lt_of_lt_of_le (h e he) hle

/-- No entry in flight is at the label `k`: no fill in front of the block `k`. -/
theorem entOwn_nil {ents : List (LazyEnt LS)} {s : GenSf TM} {k : Nat} (h : ∀ e ∈ ents, e.o ≠ k) :
    entOwn ⟨⟨Sure.bunt, ents⟩, jmp0 0⟩ s k = [] := by
  have e0 : (ents.filter fun e => softHome s e.o == Option.none && e.o == k) = [] := by
    apply List.filter_eq_nil_iff.2
    intro e he
    simp [h e he]
  show ((ents.filter fun e => softHome s e.o == Option.none && e.o == k).flatMap _) = []
  rw [e0]; rfl

/-- No open soft call has its head at `k`: no fill of an entry at a soft label at the end of the block `k`. -/
theorem entSoft_nil {ents : List (LazyEnt LS)} {s : GenSf TM} {k : Nat}
    (h : ∀ o c, HoonMap.get s.soft o = some c → c.head ≠ k) : entSoft ⟨⟨Sure.bunt, ents⟩, jmp0 0⟩ s k = [] := by
  have e0 : (ents.filter fun e => softHome s e.o == some k) = [] := by
    apply List.filter_eq_nil_iff.2
    intro e he
    have : softHome s e.o ≠ some k := by
      intro hs
      unfold softHome at hs
      cases hp : HoonMap.get s.sofp e.o with
      | none => rw [hp] at hs; cases hs
      | some p =>
        rw [hp] at hs
        cases hc : HoonMap.get s.soft p.o with
        | none => simp [hc] at hs
        | some c =>
          simp [hc] at hs
          exact h p.o c hc hs
    simpa using this
  show ((ents.filter fun e => softHome s e.o == some k).flatMap _) = []
  rw [e0]; rfl

/-- No open soft call has its head at `k`: no request op at the block `k`. -/
theorem reqOps_nil {soft : TM SoftCall} {k : Nat} (h : ∀ o c, HoonMap.get soft o = some c → c.head ≠ k) :
    reqOps soft k = [] := by
  have e0 : ((TreapMap.tap soft).filter fun p => p.2.head == k) = [] := by
    apply List.filter_eq_nil_iff.2
    intro p hp
    have := h p.1 p.2 ((Formalization.Compiler.TreapMap.mem_tap _ p.1 p.2).mp hp)
    simpa using this
  unfold reqOps
  rw [e0]; rfl

/-- **(K-EMIT), general: (LIVE-REL) of `+emit`** of a block `b` toward heads `H` with the registers `gs` of the
goal's sure need, handing back the new label with the registers `s'`: every register that `b` reads before it
defines it is handed up; every target of `b` is a head of the goal; every register of the goal's sure need is
defined by `b` or handed up.  For every list of entries in flight below `bo-gen`. -/
theorem LiveRel.emitOf {ents : List (LazyEnt LS)} {s : GenSf TM} {b : Blob} {H gs s' : List Nat}
    (hlab : ∀ o b0, HoonMap.get s.g.blocks o = some b0 → o < s.g.bo ∧ ∀ t ∈ finTargets b0.fin, t < s.g.bo)
    (h0 : s.g.bo ≠ 0) (hF : FlightOK s ents) (hhead : ∀ o c, HoonMap.get s.soft o = some c → c.head ≠ s.g.bo)
    (hself : ∀ t ∈ finTargets b.fin, t < s.g.bo)
    (hread : ∀ i r, ReadAt (renBlob (unproxy s.g.cond) b) i r → r ∉ (renBlob (unproxy s.g.cond) b).par →
      r ∉ ((renBlob (unproxy s.g.cond) b).body.take i).filterMap aliasDst → r ∈ s')
    (htgt : ∀ t ∈ finTargets b.fin, t ∈ H)
    (hdef : ∀ r ∈ gs, r ∉ blockDefs (renBlob (unproxy s.g.cond) b) → r ∈ s') :
    LiveRel (viewE ents s) (viewE ents (emitS s b)) H gs [s.g.bo] s' := by
  intro h' hh' r hr
  have e : h' = s.g.bo := List.mem_singleton.1 hh'
  subst e
  rcases Live.emitS_new hlab h0 (entOwn_nil (fun e he => Nat.ne_of_lt (hF e he))) (entSoft_nil hhead)
      (reqOps_nil hhead) hself hr with ⟨i, hi, hp, hd⟩ | ⟨j, hj, hl, hd⟩
  · exact Or.inl (hread i r hi hp hd)
  · by_cases hg : r ∈ gs
    · exact Or.inl (hdef r hg hd)
    · exact Or.inr ⟨hg, j.there, htgt _ (renFin_tgt hj), hl⟩

/-- **(LIVE-REL) of a step that leaves the view the same** (or only shrinks what is live), handing back heads of
the goal with at least the registers of the goal's sure need. -/
theorem LiveRel.same {Ga Gb : BG} {H gs H' s' : List Nat} (hG : ∀ k r, Live Gb k r → Live Ga k r)
    (hH : ∀ h' ∈ H', h' ∈ H) (hs : ∀ r ∈ gs, r ∈ s') : LiveRel Ga Gb H gs H' s' := by
  intro h' hh' r hr
  by_cases hg : r ∈ gs
  · exact Or.inl (hs r hg)
  · exact Or.inr ⟨hg, h', hH h' hh', hG h' r hr⟩

/-- The flat field of a top run gives (LIVE-END). -/
theorem LiveFieldFlat.liveEnd {sa sb : GenSf TM} {nex : NextL LS} (h : LiveFieldFlat sa sb [] nex) :
    LiveEnd nex sb := by
  have h' := h [] (fun e he => by cases he)
  rw [List.append_nil] at h'
  exact LiveRel.liveEnd h' (List.mem_singleton.2 rfl)

/-! ## From `RunViewOfArg.lean` -/

/-- Reach from a label that is not 0, in a graph with no jump to the label 0, is reach in the graph without its
block 0. -/
theorem gFrom_noZero {G : BG} (h0 : ∀ o b j, G o = some b → j ∈ getJmps b.fin → j.there ≠ 0) :
    ∀ {x z : Nat}, GFrom G x z → x ≠ 0 → GFrom (noZero G) x z ∧ z ≠ 0 := by
  intro x z h
  induction h with
  | refl x => exact fun hx => ⟨GFrom.refl _, hx⟩
  | step hb hj _ ih =>
    intro hx
    obtain ⟨h1, h2⟩ := ih (h0 _ _ _ hb hj)
    exact ⟨GFrom.step (by rw [noZero_ne _ hx]; exact hb) hj h1, h2⟩

/-- **(K-ARG)**, the shape of `downParV_grow`: a step from the view `G` to the view `G'` keeps (ARG-ND) when
* (`hold`) a block at a label of `Old` keeps its jumps;
* (`hdef`) what is defined behind at or below the target of an old jump was defined there before, or is of a set
  `Nw` of registers that no old jump passes toward that target (new registers; the goal's sure registers at the
  goal's target, by (ARG-NS) before);
* (`hnew`) the jumps of the other blocks pass nothing that is defined at or below their targets (new registers,
  `NoDef`; a register of their own block, `argND_own`). -/
theorem ArgND.step {G G' : BG} (h : ArgND G) (Old : Nat → Prop) (Nw : Nat → Nat → Prop)
    (hold : ∀ y b' j, Old y → G' y = some b' → j ∈ getJmps b'.fin → ∃ b, G y = some b ∧ j ∈ getJmps b.fin)
    (hdef : ∀ y b j r, Old y → G y = some b → j ∈ getJmps b.fin → some r ∈ j.args → DefB G' j.there r →
      DefB G j.there r ∨ Nw j.there r)
    (hNw : ∀ y b j r, Old y → G y = some b → j ∈ getJmps b.fin → some r ∈ j.args → ¬ Nw j.there r)
    (hnew : ∀ y b' j r, ¬ Old y → G' y = some b' → j ∈ getJmps b'.fin → some r ∈ j.args → ¬ DefB G' j.there r) :
    ArgND G' := by
  intro y b' j hb' hj r hr hd
  by_cases hy : Old y
  · obtain ⟨b, hb, hj0⟩ := hold y b' j hy hb' hj
    rcases hdef y b j r hy hb hj0 hr hd with h1 | h1
    · exact h y b j hb hj0 r hr h1
    · exact hNw y b j r hy hb hj0 hr h1
  · exact hnew y b' j r hy hb' hj hr hd

/-- The flat field of a top run, from a state whose view passes no argument, gives (ARG-ND) of the end state. -/
theorem ArgFieldFlat.argND {sa sb : GenSf TM} {nex : NextL LS} (h : ArgFieldFlat sa sb [] nex)
    (h0 : ArgND (viewE [] sa)) : ArgND (viewE nex.laz.ents sb) := by
  have := (h [] [] (fun e he => by cases he) (fun e he => by cases he) (fun r hr => by cases hr) h0
    (fun x hx => by cases hx)).1
  rwa [List.append_nil] at this

/-! ## From `RunViewOfKit.lean` -/

theorem take_app_ge {α : Type} : ∀ {l₁ l₂ : List α} {i : Nat}, l₁.length ≤ i →
    (l₁ ++ l₂).take i = l₁ ++ l₂.take (i - l₁.length)
  | [], l₂, i, _ => by simp
  | a :: l, l₂, 0, h => by simp at h
  | a :: l, l₂, i + 1, h => by
    have h' : l.length ≤ i := by simpa using h
    simp [List.take_succ_cons, take_app_ge h']

theorem take_app_lt {α : Type} : ∀ {l₁ l₂ : List α} {i : Nat}, i < l₁.length → (l₁ ++ l₂).take i = l₁.take i
  | [], l₂, i, h => by simp at h
  | a :: l, l₂, 0, _ => by simp
  | a :: l, l₂, i + 1, h => by
    have h' : i < l.length := by simpa using h
    simp [List.take_succ_cons, take_app_lt h']

/-- **(K-FRONT)**: what is live at the head of a block that got the ops `K` in front. -/
theorem Live.front {G G' : BG} {o : Nat} {b : Blob} {K : List Pole} (hsame : ∀ k, k ≠ o → G' k = G k)
    (hb : G o = some b) (hb' : G' o = some ⟨b.par, K ++ b.body, b.fin⟩)
    (hacy : ∀ j ∈ getJmps b.fin, ¬ GFrom G j.there o) {r : Nat} (h : Live G' o r) :
    (∃ i op, K[i]? = some op ∧ r ∈ aliasReads op ∧ r ∉ b.par ∧ r ∉ (K.take i).filterMap aliasDst) ∨
      (Live G o r ∧ r ∉ K.filterMap aliasDst) := by
  rcases Live.inv h hb' with ⟨i, hr, hp, hd⟩ | ⟨j, hj, hl, hd⟩
  · rcases readAt_prefV hr with ⟨op, hop, hro⟩ | ⟨hle, hq⟩
    · have hi : i < K.length := by
        rcases Nat.lt_or_ge i K.length with h1 | h1
        · exact h1
        · rw [List.getElem?_eq_none h1] at hop; cases hop
      refine Or.inl ⟨i, op, hop, hro, hp, ?_⟩
      have e : (K ++ b.body).take i = K.take i := take_app_lt hi
      rw [← e]; exact hd
    · have e : (K ++ b.body).take i = K ++ b.body.take (i - K.length) := take_app_ge hle
      have hd' : r ∉ (K ++ b.body.take (i - K.length)).filterMap aliasDst := by rw [← e]; exact hd
      rw [List.filterMap_append] at hd'
      have hr0 : ReadAt ⟨b.par, b.body, b.fin⟩ (i - K.length) r := by
        have := hq []
        simpa using this
      exact Or.inr ⟨Live.read hb hr0 hp (fun hm => hd' (List.mem_append_right _ hm)),
        fun hm => hd' (List.mem_append_left _ hm)⟩
  · have hd' : r ∉ b.par ++ (K ++ b.body).filterMap aliasDst := hd
    rw [List.filterMap_append] at hd'
    have hl0 : Live G j.there r :=
      (Live.under (T := fun k => k = o) (fun k hk => hsame k hk) (fun t ht => by rw [ht]; exact hacy j hj)).1 hl
    refine Or.inr ⟨Live.edge hb hj hl0 (fun hm => ?_),
      fun hm => hd' (List.mem_append_right _ (List.mem_append_left _ hm))⟩
    have hm' : r ∈ b.par ++ b.body.filterMap aliasDst := hm
    rcases List.mem_append.1 hm' with h1 | h1
    · exact hd' (List.mem_append_left _ h1)
    · exact hd' (List.mem_append_right _ (List.mem_append_right _ h1))

/-- **(K-FRONT): (LIVE-REL) of ops put in front of the goal's target** `t`, handing back the same target with the
registers `s'`: every register that `K` reads before it defines it is handed up, and every register of the goal's
sure need is defined by `K` or handed up. -/
theorem LiveRel.front {G G' : BG} {t : Nat} {b : Blob} {K : List Pole} {gs s' : List Nat}
    (hsame : ∀ k, k ≠ t → G' k = G k) (hb : G t = some b) (hb' : G' t = some ⟨b.par, K ++ b.body, b.fin⟩)
    (hacy : ∀ j ∈ getJmps b.fin, ¬ GFrom G j.there t)
    (hread : ∀ i op r, K[i]? = some op → r ∈ aliasReads op → r ∉ b.par → r ∉ (K.take i).filterMap aliasDst →
      r ∈ s')
    (hdef : ∀ r ∈ gs, r ∉ K.filterMap aliasDst → r ∈ s') : LiveRel G G' [t] gs [t] s' := by
  intro h' hh' r hr
  have e : h' = t := by simpa using hh'
  subst e
  rcases Live.front hsame hb hb' hacy hr with ⟨i, op, hop, hro, hp, hd⟩ | ⟨hl, hk⟩
  · exact Or.inl (hread i op r hop hro hp hd)
  · by_cases hg : r ∈ gs
    · exact Or.inl (hdef r hg hk)
    · exact Or.inr ⟨hg, h', List.mem_singleton.2 rfl, hl⟩

end Formalization.SkaModel.Total

#print axioms Formalization.SkaModel.Total.Live.le
#print axioms Formalization.SkaModel.Total.LiveRel.then
#print axioms Formalization.SkaModel.Total.Live.under
#print axioms Formalization.SkaModel.Total.Live.put_body
#print axioms Formalization.SkaModel.Total.Live.emitS_old
#print axioms Formalization.SkaModel.Total.Live.emitS_new
#print axioms Formalization.SkaModel.Total.LiveRel.emitOf
#print axioms Formalization.SkaModel.Total.LiveRel.same
#print axioms Formalization.SkaModel.Total.LiveFieldFlat.liveEnd
#print axioms Formalization.SkaModel.Total.ArgND.step
#print axioms Formalization.SkaModel.Total.ArgFieldFlat.argND
#print axioms Formalization.SkaModel.Total.Live.front
#print axioms Formalization.SkaModel.Total.LiveRel.front
