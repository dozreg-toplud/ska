import proofs.Sound.Analysis.RegsKeep
import proofs.Sound.Analysis.PokeConv

/-!
# The formulas of the analysis' identities are cells

`+ska-callgraph` analyses the root of a `%full` poke, whose formula is a cell
(`+poke` takes `fol=^`), and the identities of direct calls, which `fol-loop`
makes only on a formula that is a cell (`callStep`: `[& fa fb]`); the loop of
`resolve` keeps the formula (`recursiveCall_cases`).  So every identity of
the graph has a formula that is a cell: `GCell`, an instance of the one
induction `allKeep` (`proofs/Sound/Analysis/RegsKeep.lean`) at `armsKeep_cells`.  With it:

* `skaCallgraph_cells`: the identities of the graph `+ska-callgraph` returns;
* `skaPoke_cells`: **`+ska-poke` keeps `MemoCells`** (every formula of the
  persistent memo that has an entry is a cell: `pokeMemo_spec`, the pruned
  graph is part of the graph, `pruneLoop_spec`).

With `skaPokeB_keys` (`proofs/Sound/Analysis/PokeBake.lean`) this is why the keys `+ska-poke`
adds to the code table are bells `+validate-bell` keeps.
-/

namespace Formalization
namespace SkaModel
namespace Ana

open Nock

variable {M : Type → Type → Type} [Treap M] {R : Type}

/-- The formula of an identity is a cell. -/
def FCell (i : Ident) : Prop := ∃ a b, i.2 = C a b

/-- Every identity of the graph, of the stack and of the lists of the functions in progress has a formula that is a
cell. -/
def GCell (st : SkaState M R) : Prop :=
  (∀ i d, Treap.get st.g i = some d → FCell i) ∧ (∀ i ∈ st.stk, FCell i) ∧
    ∀ f, ∀ i ∈ Treap.gut st.fam f [], FCell i

/-- Every formula of the persistent memo that has an entry is a cell. -/
def MemoCells (memo : Memo M) : Prop :=
  ∀ f ms s ent, Treap.get memo f = some ms → Treap.get ms s = some ent → ∃ a b, f = C a b

theorem put_cell {g : Callgraph M} {k : Ident} {v : FDatum M} (hg : ∀ i d, Treap.get g i = some d → FCell i)
    (hk : FCell k) : ∀ i d, Treap.get (Treap.put g k v) i = some d → FCell i := by
  intro i d h
  rw [Treap.get_put] at h
  split at h
  · rename_i e; rw [e]; exact hk
  · exact hg i d h

theorem runEnd_gcell {id : Ident} {data : FDatum M} {out : FolOut} {gen : GenS M R}
    {r : (Nat × Bool × Bool) × SkaState M R} (hi : FCell id) (hp : GCell gen.st)
    (hr : runEnd id data out gen = some r) : GCell r.2 := by
  obtain ⟨_, hs, _, dn, hg⟩ := runEnd_fields hr
  refine ⟨fun i d h => ?_, fun i h => hp.2.1 i (hs ▸ h), fun f i h => hp.2.2 f i (by rw [runEnd_fam hr] at h; exact h)⟩
  rw [hg] at h
  exact put_cell hp.1 hi i d h

theorem cull_gcell {n : Nat} {id : Ident} {st st' : SkaState M R} (hp : GCell st) (h : cull n id st = some st') :
    GCell st' := by
  unfold cull at h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨ab, _, live, _, e⟩ := h
  subst e
  split
  · exact hp
  · have key : ∀ (l : List (Ident × Unit)) (s : SkaState M R), GCell s →
        GCell (l.foldl (fun st i => { st with order := Treap.del st.order i.1, ticks := Treap.del st.ticks i.1, kons := Treap.del st.kons i.1, g := Treap.del st.g i.1 }) s) := by
      intro l
      induction l with
      | nil => intro s hs; exact hs
      | cons x l ih =>
        intro s hs
        refine ih _ ⟨fun i d h => ?_, hs.2⟩
        have h' : Treap.get (Treap.del s.g x.1) i = some d := h
        rw [Treap.get_del] at h'
        split at h'
        · cases h'
        · exact hs.1 i d h'
    exact key _ _ ⟨hp.1, fun i hi => hp.2.1 i (List.mem_filter.1 hi).1,
      fun f i hi => hp.2.2 f i (famDrop_mem _ _ hi).1⟩

theorem popGo_gcell {id : Ident} : ∀ (l : List Ident) (st st' : SkaState M R), (∀ t ∈ l, FCell t) →
    (∀ i d, Treap.get st.g i = some d → FCell i) → (∀ f, ∀ i ∈ Treap.gut st.fam f [], FCell i) →
    popGo id l st = some st' → GCell st'
  | [], _, _, _, _, _, h => by cases h
  | top :: rest, st, st', hl, hg, hf, h => by
    dsimp only [popGo] at h
    split at h
    · cases h
      exact ⟨put_cell hg (hl top List.mem_cons_self), fun t ht => hl t (List.mem_cons_of_mem _ ht),
        fun f i hi => hf f i (famDrop_mem [top] _ hi).1⟩
    · exact popGo_gcell rest _ _ (fun t ht => hl t (List.mem_cons_of_mem _ ht))
        (put_cell hg (hl top List.mem_cons_self)) (fun f i hi => hf f i (famDrop_mem [top] _ hi).1) h

/-- **`ArmsKeep` of `GCell`**, at the identities whose formula is a cell. -/
theorem armsKeep_cells (env : Env R) : ArmsKeep env (GCell (M := M) (R := R)) FCell where
  fast := fun _ _ _ _ hp _ => hp
  tries := fun _ _ _ _ h => h
  stats := fun _ _ hp => hp
  call := fun _ fa fb => ⟨fa, fb, rfl⟩
  fold := fun _ _ hi _ => by obtain ⟨a, b, e⟩ := hi; exact ⟨a, b, e⟩
  recur := fun idT st f gc cap top kith b i hi hp h => by
    rcases recursiveCall_cases h with ⟨-, hm, -⟩ | ⟨-, j, -, -, -, he⟩
    · exact hp.2.2 f i hm
    · obtain ⟨a, b', e⟩ := hi
      exact ⟨a, b', he.trans e⟩
  find := fun _ _ _ _ _ _ hp => hp
  hit := fun st id d dn kn hi hp => ⟨put_cell hp.1 hi, hp.2⟩
  push := fun st id nx od hi hp => ⟨put_cell hp.1 hi, fun i h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact hi
    · exact hp.2.1 i h, fun f i h => by
    by_cases e : f = id.2
    · subst e
      simp only [famPush, Treap.gut, Treap.get_put, ite_true, Option.getD_some, List.mem_cons] at h
      rcases h with rfl | h
      · exact hi
      · exact hp.2.2 _ i h
    · exact hp.2.2 f i (by simpa [famPush, Treap.gut, Treap.get_put, e] using h)⟩
  runEnd := fun id data out gen r hi hp h => runEnd_gcell hi hp h
  cull := fun n id st st' hp h => cull_gcell hp h
  pop := fun id st st' hp h => popGo_gcell _ _ _ hp.2.1 hp.1 hp.2.2 h
  members := fun n id st ab ms hp hab hms m hm => by
    obtain ⟨ab0, rest, rfl, hstk, -⟩ := above_eq hab
    refine hp.2.1 m ?_
    rw [hstk]
    rcases sweep_mem hms m hm with rfl | h
    · simp
    · rcases List.mem_append.1 ((Treap.has_silt _ _).1 h) with h1 | h1
      · exact List.mem_append_left _ h1
      · have e : m = id := by simpa using h1
        subst e; simp

/-- **Every identity of the graph `+ska-callgraph` returns has a formula that is a cell**, when
the root's is. -/
theorem skaCallgraph_cells {env : Env R} {n : Nat} {root : Ident} {memoF : Memo M} {reg : R}
    {gr : Callgraph M × R} (hr : FCell root) (h : skaCallgraph env n root memoF reg = some gr) :
    ∀ i d, Treap.get gr.1 i = some d → FCell i := by
  unfold skaCallgraph at h
  obtain ⟨r, hr', rfl⟩ := Option.map_eq_some_iff.1 h
  have h0 : GCell (SkaState.init env root reg : SkaState M R) :=
    ⟨fun i d h => by simp [SkaState.init, Treap.get_empty] at h, fun i h => by simp [SkaState.init] at h,
      fun f i h => by simp [SkaState.init, Treap.gut, Treap.get_empty] at h⟩
  exact ((allKeep env memoF (armsKeep_cells env) n).2.2.1 root _ hr h0 r hr').1

/-- **`+ska-poke` keeps `MemoCells`** on a root whose formula is a cell: a new entry of the memo
is the `+memo-final-entry` of an entry of the pruned graph, under its identity's formula. -/
theorem skaPoke_cells {env : Env R} {n : Nat} {root : Ident} {memo : Memo M} {reg : R}
    {r : Callgraph M × M Bell (FDatum M) × Memo M × FDatum M × R} (hr : FCell root) (hm : MemoCells memo)
    (h : skaPoke env n root memo reg = some r) : MemoCells r.2.2.1 := by
  unfold skaPoke at h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨gr, hg, pruned, hpr, rd, _, rfl⟩ := h
  intro f ms s ent h1 h2
  rcases (pokeMemo_spec pruned memo).2.2 f ms s ent h1 h2 with ⟨ms', h3, h4⟩ | ⟨i, d, hi, -, rfl⟩
  · exact hm f ms' s ent h3 h4
  · unfold pruneCallgraph at hpr
    have hsub := (pruneLoop_spec gr.1 n [root] Treap.empty pruned hpr
      (fun i d h => by simp [Treap.get_empty] at h) (fun i d h => by simp [Treap.get_empty] at h)).1
    exact skaCallgraph_cells hr hg i d (hsub i d hi)

end Ana
end SkaModel
end Formalization
