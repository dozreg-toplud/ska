import lemmas.Ska.CompFinishF

/-!
# `+coerce-lazy` over a whole lazy tree

`entries laz` lists every lazy block of a lazy need with the need taken
there, at any depth, in the order in which `+coerce-lazy` visits them: the
bonds first, each followed by its own entries, then the forks, the yes
branch and its entries before the no branch and its entries.  `+coerce-lazy`
is `+coerce-lazy` of the sure need at the block of the `next` followed by the
same on every entry (`coerceLazyL_flat`).

`coerceSpecK` is `coerceSpec` of `CompTopOK.lean` with one more fact: the
ops change no register allocated before them outside the lazy need's own
(`FillSem`).  With it, `coerceLazyL_spec`: every lazy block gets in front
of its body one piece of ops per entry at its label (`FilledAt`, up to
order), each filling the need taken there from registers that hold the
subject as the input need asks and keeping the input registers, and no
other block changes.  Track B20: the labels may repeat (a `+past-fork`
shell over its inner tree, at a hinted `%6` test); with the labels apart
each label has one piece (`FilledAt.ofNodup`, the old statement).
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-! ## The entries of a lazy need -/

mutual
/-- Every lazy block of a lazy need with the need taken there, at any
depth, in the order of `+coerce-lazy`. -/
def entries : Lazy S → List (Nat × Lazy S)
  | mk _ f b => bondEntries b ++ forkEntries f

/-- The entries of a list of bonds. -/
def bondEntries : List (Nat × Lazy S) → List (Nat × Lazy S)
  | [] => []
  | (o, l) :: rest => ((o, l) :: entries l) ++ bondEntries rest

/-- The entries of a list of forks. -/
def forkEntries : List (ForkE S) → List (Nat × Lazy S)
  | [] => []
  | ((oy, y), (on, n)) :: rest => ((oy, y) :: entries y) ++ ((on, n) :: entries n) ++ forkEntries rest
end

theorem entries_ofSure (s : Sure S) : entries (ofSure s) = [] := by
  simp [ofSure, entries, bondEntries, forkEntries]

/-- `+coerce-lazy` of the sure need of each entry, in order. -/
def coerceList (ned : Need) (less : Cape) : List (Nat × Lazy S) → CM Map Unit
  | [] => pure ()
  | (o, l) :: rest => do
    coerceLazy ned o l.sure less
    coerceList ned less rest

theorem coerceList_append (ned : Need) (less : Cape) : ∀ (a b : List (Nat × Lazy S)),
    (coerceList ned less (a ++ b) : CM Map Unit) = (do coerceList ned less a; coerceList ned less b)
  | [], b => by simp [coerceList]
  | (o, l) :: rest, b => by
    simp only [List.cons_append, coerceList, bind_assoc]
    rw [coerceList_append ned less rest b]

mutual
/-- **`+coerce-lazy` is the coercion of the sure need, then of every
entry.** -/
theorem coerceLazyL_flat (ned : Need) (less : Cape) : ∀ (o : Nat) (l : Lazy S),
    (coerceLazyL ned less o l : CM Map Unit) =
      (do coerceLazy ned o l.sure less; coerceList ned less (entries l))
  | o, mk s f b => by
    unfold coerceLazyL
    simp only [sure_mk, entries]
    congr 1
    funext u
    split
    · rename_i hfb
      simp only [Bool.and_eq_true, List.isEmpty_iff] at hfb
      obtain ⟨rfl, rfl⟩ := hfb
      simp [bondEntries, forkEntries, coerceList]
    · rw [coerceBonds_flat ned less b, coerceForks_flat ned less f, coerceList_append]

theorem coerceBonds_flat (ned : Need) (less : Cape) : ∀ (b : List (Nat × Lazy S)),
    (coerceBonds ned less b : CM Map Unit) = coerceList ned less (bondEntries b)
  | [] => by simp [coerceBonds, bondEntries, coerceList]
  | (o, l) :: rest => by
    unfold coerceBonds
    simp only [bondEntries, List.cons_append, coerceList]
    rw [coerceLazyL_flat ned less o l, coerceBonds_flat ned less rest, coerceList_append, bind_assoc]

theorem coerceForks_flat (ned : Need) (less : Cape) : ∀ (f : List (ForkE S)),
    (coerceForks ned less f : CM Map Unit) = coerceList ned less (forkEntries f)
  | [] => by simp [coerceForks, forkEntries, coerceList]
  | ((oy, y), (on, n)) :: rest => by
    unfold coerceForks
    rw [coerceLazyL_flat ned less oy y, coerceLazyL_flat ned less on n, coerceForks_flat ned less rest]
    simp only [forkEntries, List.cons_append, List.append_assoc, coerceList, coerceList_append, bind_assoc]
end

/-! ## What the ops of one coercion do -/

/-- **What the ops `A` in front of a lazy block do** for the need `L`
taken there: from registers that hold the subject `s0` as the input need
`ned` asks, they fill `L` for the noun `s` and keep the input registers and
every register below `lo` outside `L`'s, or crash when `s` has not `L`'s
shape and looks.  `s0` is the subject of the whole function and `s` the
subject of the run that owns the lazy block: the ops of `+coerce-lazy` fill
for `s0` itself, and in `[7 p q]` the lazy blocks of `q` are filled for the
product of `p`. -/
def FillSem (lib : Lib) {σ : Type} (O : Oracle σ) (c : Straight Map) (gul : Noun) (st : σ) (t : Trace)
    (ned : Need) (lo : Nat) (L : Sure S) (A : List Pole) (s0 s : Noun) : Prop :=
  ∀ R : Map (Option Noun), HoldsN ned R s0 →
    (FitsS L s → ∃ R', Runs lib O c gul st t A R R' ∧ HoldsS L R' s ∧
      ∀ x, (NMem ned x ∨ x < lo) → ¬ NMem L.ned x → SkaModel.read x R' = SkaModel.read x R) ∧
    (¬ FitsS L s → Crashes lib O c gul st t A R)

theorem FillSem.mono {lib : Lib} {σ : Type} {O : Oracle σ} {c : Straight Map} {gul : Noun} {st : σ}
    {t : Trace} {ned : Need} {lo lo' : Nat} {L : Sure S} {A : List Pole} {s0 s : Noun}
    (h : FillSem lib O c gul st t ned lo L A s0 s) (hl : lo' ≤ lo) : FillSem lib O c gul st t ned lo' L A s0 s :=
  fun R hR => ⟨fun f => by
    obtain ⟨R', r, hh, k⟩ := (h R hR).1 f
    exact ⟨R', r, hh, fun x hx hn => k x (hx.elim Or.inl fun e => Or.inr (Nat.lt_of_lt_of_le e hl)) hn⟩,
    (h R hR).2⟩

/-- **`coerceSpec` with the registers it keeps.** -/
theorem coerceSpecK {ned : Need} {o : Nat} {laz : Sure S} {less : Cape} {g g' : Gen Map}
    (h : coerceLazy ned o laz less g = some ((), g')) (hd : g.drop = false) (_dn : Distinct ned)
    (dl : Distinct laz.ned) (ll : ∀ r, NMem laz.ned r → r < g.re) (ln : ∀ r, NMem ned r → r < g.re)
    (nd : ∀ r, NMem ned r → ¬ NMem laz.ned r) :
    ∃ A, Front o g g' A ∧ ∀ (lib : Lib) (σ : Type) (O : Oracle σ) (c : Straight Map) gul st t s,
      CapeAxes less s → FillSem lib O c gul st t ned g.re laz A s s := by
  simp only [coerceLazy] at h
  obtain ⟨lok, g1, h1, h⟩ := bind_some h
  obtain ⟨l, hl, e⟩ := Option.map_eq_some_iff.mp h1
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  rw [coerceLok_eq] at hl
  obtain ⟨C1, C2, _⟩ := coerceFold_spec less ned _ _ _ hl
  obtain ⟨tgt, g2, h2, h3⟩ := bind_some h
  have L := sureRequireLook_spec h2
  obtain ⟨k, rfl⟩ := L.gen
  obtain ⟨A, F, sem⟩ := sureLoop_spec Option.none ned tgt _ g' () h3 hd
  have F' := (front_reg (o := o) g L.le).trans F
  simp only [List.append_nil] at F'
  refine ⟨A, F', ?_⟩
  have dt : Distinct tgt := L.dist dl ll
  have lt : ∀ x, NMem tgt x → x < k := fun x hx =>
    (L.mem x hx).elim (fun h => Nat.lt_of_lt_of_le (ll x h) L.le) (fun h => h.2)
  have SS := sem dt lt (fun x hx => Nat.lt_of_lt_of_le (ln x hx) L.le)
    (fun x hx ht => (L.mem x ht).elim (fun h => nd x hx h) (fun h => by have := ln x hx; simp at h; omega)) nofun
  intro lib σ O c gul st t s hca R hs
  have S1 := SS lib σ O c gul st t R s hs (upHolds_none R s)
  have sub : ∀ y ∈ HoonSet.toList l, y ∈ HoonSet.toList laz.lok := fun y hy =>
    (C1 y hy).elim (fun h => absurd h (HoonSet.mem_empty y)) id
  refine ⟨fun hf => ?_, fun hf => S1.2 fun ft => hf ?_⟩
  · have ft : Comp.Fits tgt s := (L.fits s).mpr ⟨hf.1, fun x hx => hf.2 x (sub x hx)⟩
    obtain ⟨R', hr, hh, fr⟩ := S1.1 ft
    refine ⟨R', hr, ⟨L.holds R' s hh, hf.2⟩, fun x hx hnl => ?_⟩
    have hxg : x < g.re := hx.elim (ln x) id
    refine fr x (Nat.lt_of_lt_of_le hxg L.le) fun ht => ?_
    exact (L.mem x ht).elim hnl (fun h => by simp at h; omega)
  · have F2 := (L.fits s).mp ft
    refine ⟨F2.1, fun y hy => ?_⟩
    obtain ⟨hy0, hy⟩ := C2 y hy
    rcases hy with hc | hn | hm
    · exact hca y (by omega) hc
    · exact slot_of_axeInNeed y (by omega) ned s (fits_of_holds ned hs) hn
    · exact F2.2 y hm

/-! ## The coercion of a list of entries -/

/-- What `+coerce-lazy` assumes of an entry: its need's registers are
distinct, allocated, and apart from the input registers. -/
def EntryRegs (ned : Need) (lim : Nat) (e : Nat × Lazy S) : Prop :=
  Distinct e.2.sure.ned ∧ (∀ r, NMem e.2.sure.ned r → r < lim) ∧ ∀ r, NMem ned r → ¬ NMem e.2.sure.ned r

theorem EntryRegs.mono {ned : Need} {a b : Nat} {e : Nat × Lazy S} (h : EntryRegs ned a e) (hab : a ≤ b) :
    EntryRegs ned b e :=
  ⟨h.1, fun r hr => Nat.lt_of_lt_of_le (h.2.1 r hr) hab, h.2.2⟩

/-! ## The entries at one label -/

/-- The sure needs of the entries of `es` at the label `o`. -/
def atL (es : List (Nat × Lazy S)) (o : Nat) : List (Sure S) :=
  (es.filter fun e => decide (e.1 = o)).map fun e => e.2.sure

theorem atL_append (es1 es2 : List (Nat × Lazy S)) (o : Nat) : atL (es1 ++ es2) o = atL es1 o ++ atL es2 o := by
  simp only [atL, List.filter_append, List.map_append]

theorem filter_fst_nil {α : Type} (l : List (Nat × α)) (o : Nat) (h : o ∉ l.map Prod.fst) :
    l.filter (fun x => decide (x.1 = o)) = [] :=
  List.filter_eq_nil_iff.mpr fun x hx hd => h (List.mem_map.mpr ⟨x, hx, of_decide_eq_true hd⟩)

theorem filter_fst_single {α : Type} : ∀ (l : List (Nat × α)) (e : Nat × α), (l.map Prod.fst).Nodup → e ∈ l →
    l.filter (fun x => decide (x.1 = e.1)) = [e]
  | [], _, _, he => by simp at he
  | x :: xs, e, hnd, he => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp he with rfl | he'
    · rw [List.filter_cons_of_pos (by simp), filter_fst_nil xs _ hnd.1]
    · have hx : x.1 ≠ e.1 := fun h => hnd.1 (by rw [h]; exact List.mem_map.mpr ⟨e, he', rfl⟩)
      rw [List.filter_cons_of_neg (by simpa using hx)]
      exact filter_fst_single xs e hnd.2 he'

theorem atL_nodup {es : List (Nat × Lazy S)} {e : Nat × Lazy S} (hnd : (es.map Prod.fst).Nodup) (he : e ∈ es) :
    atL es e.1 = [e.2.sure] := by
  simp only [atL, filter_fst_single _ e hnd he, List.map_cons, List.map_nil]

theorem atL_none {es : List (Nat × Lazy S)} {o : Nat} (h : ∀ e ∈ es, e.1 ≠ o) : atL es o = [] := by
  unfold atL
  rw [List.filter_eq_nil_iff.mpr (fun e he hd => h e he (of_decide_eq_true hd))]
  rfl

theorem atL_cons_ne {e : Nat × Lazy S} {es : List (Nat × Lazy S)} {o : Nat} (h : e.1 ≠ o) :
    atL (e :: es) o = atL es o := by
  simp [atL, List.filter_cons, h]

theorem atL_cons_eq (e : Nat × Lazy S) (es : List (Nat × Lazy S)) : atL (e :: es) e.1 = e.2.sure :: atL es e.1 := by
  simp [atL, List.filter_cons]

theorem atL_cons_nil (es : List (Nat × Lazy S)) {o : Nat} (l : Lazy S) (h : o ∉ es.map Prod.fst) :
    atL ((o, l) :: es) o = [l.sure] := by
  simp only [atL, List.filter_cons, decide_true, ↓reduceIte, filter_fst_nil _ _ h, List.map_cons, List.map_nil]

/-- **What the coercion of the entries does at the label `o`**, whose
entries' sure needs are `Ls`: in front of the block's body, one piece of ops
per entry there (up to order), each filling that entry's need.  Track B20:
a label may repeat (a `+past-fork` shell over its inner tree, whose looks the
shell's piece checks); with one entry at `o` it is one piece
(`FilledAt.single`). -/
def FilledAt (ned : Need) (less : Cape) (lo : Nat) (g g' : Gen Map) (o : Nat) (Ls : List (Sure S)) : Prop :=
  ∀ B fin, HoonMap.get g.blocks o = some ⟨[], B, fin⟩ → ∃ As : List (Sure S × List Pole),
    HoonMap.get g'.blocks o = some ⟨[], (As.map Prod.snd).flatten ++ B, fin⟩ ∧ (As.map Prod.fst).Perm Ls ∧
    ∀ p ∈ As, ∀ (lib : Lib) (σ : Type) (O : Oracle σ) (c : Straight Map) gul st t s,
      CapeAxes less s → FillSem lib O c gul st t ned lo p.1 p.2 s s

/-- **One entry at the label**: one piece. -/
theorem FilledAt.single {ned : Need} {less : Cape} {lo : Nat} {g g' : Gen Map} {o : Nat} {L : Sure S}
    (h : FilledAt ned less lo g g' o [L]) :
    ∀ B fin, HoonMap.get g.blocks o = some ⟨[], B, fin⟩ → ∃ A, HoonMap.get g'.blocks o = some ⟨[], A ++ B, fin⟩ ∧
      ∀ (lib : Lib) (σ : Type) (O : Oracle σ) (c : Straight Map) gul st t s,
        CapeAxes less s → FillSem lib O c gul st t ned lo L A s s := by
  intro B fin hb
  obtain ⟨As, h1, h2, h3⟩ := h B fin hb
  rw [List.perm_singleton] at h2
  obtain ⟨p, rfl, hp⟩ := List.map_eq_singleton_iff.mp h2
  refine ⟨p.2, by simpa using h1, ?_⟩
  have := h3 p List.mem_cons_self
  rw [hp] at this
  exact this

/-- **The coercion of a list of entries, per label** (track B20: the labels
may repeat; with them apart each label has one piece, `FilledAt.single`). -/
theorem coerceList_spec (ned : Need) (less : Cape) : ∀ (es : List (Nat × Lazy S)) (g g' : Gen Map),
    coerceList ned less es g = some ((), g') → g.drop = false → Distinct ned → (∀ r, NMem ned r → r < g.re) →
    (∀ e ∈ es, EntryRegs ned g.re e) →
    g'.bo = g.bo ∧ g'.drop = g.drop ∧ g.re ≤ g'.re ∧
    (∀ o, o ∉ es.map Prod.fst → HoonMap.get g'.blocks o = HoonMap.get g.blocks o) ∧
    ∀ o, FilledAt ned less g.re g g' o (atL es o)
  | [], g, g', h, _, _, _, _ => by
    simp only [coerceList, pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h
    exact ⟨rfl, rfl, Nat.le_refl _, fun _ _ => rfl, fun o B fin hb => ⟨[], by simpa using hb, by simp [atL],
      fun _ h => by simp at h⟩⟩
  | (o, l) :: rest, g, g', h, hd, dn, ln, he => by
    simp only [coerceList] at h
    obtain ⟨u, g1, h1, h2⟩ := bind_some h
    have e0 := he (o, l) List.mem_cons_self
    obtain ⟨A, F, sem⟩ := coerceSpecK h1 hd dn e0.1 e0.2.1 ln e0.2.2
    have hd1 : g1.drop = false := F.drop.trans hd
    obtain ⟨IHbo, IHdr, IHle, IHo, IHf⟩ := coerceList_spec ned less rest g1 g' h2 hd1 dn
      (fun r hr => Nat.lt_of_lt_of_le (ln r hr) F.le)
      (fun e hm => (he e (List.mem_cons_of_mem _ hm)).mono F.le)
    refine ⟨IHbo.trans F.bo, IHdr.trans F.drop, Nat.le_trans F.le IHle, fun o' ho' => ?_, fun o' => ?_⟩
    · simp only [List.map_cons, List.mem_cons, not_or] at ho'
      rw [IHo o' ho'.2, F.other o' ho'.1]
    · intro B fin hb
      by_cases eo : o' = o
      · subst eo
        obtain ⟨As, h1', p1, q1⟩ := IHf o' (A ++ B) fin (F.blk B fin hb)
        refine ⟨As ++ [(l.sure, A)], by simpa using h1', ?_, fun p hp => ?_⟩
        · simp only [atL, List.filter_cons, decide_true, ↓reduceIte, List.map_cons, List.map_append,
            List.map_nil]
          exact (p1.append_right _).trans List.perm_append_comm
        · rcases List.mem_append.mp hp with hp | hp
          · exact fun lib σ O c gul st t s hs => (q1 p hp lib σ O c gul st t s hs).mono F.le
          · rw [List.mem_singleton.mp hp]; exact sem
      · rw [atL_cons_ne (e := (o, l)) (Ne.symm eo)]
        rw [← F.other o' eo] at hb
        obtain ⟨As, h1', p1, q1⟩ := IHf o' B fin hb
        exact ⟨As, h1', p1, fun p hp lib σ O c gul st t s hs => (q1 p hp lib σ O c gul st t s hs).mono F.le⟩

/-- **`+coerce-lazy` over a whole lazy tree, per label**: at the label of
the `next` and at every entry's label, one piece per entry there (track B20:
the labels may repeat). -/
theorem coerceLazyL_spec {ned : Need} {less : Cape} {o : Nat} {laz : Lazy S} {g g' : Gen Map}
    (h : coerceLazyL ned less o laz g = some ((), g')) (hd : g.drop = false) (dn : Distinct ned)
    (ln : ∀ r, NMem ned r → r < g.re) (e0 : EntryRegs ned g.re (o, laz))
    (he : ∀ e ∈ entries laz, EntryRegs ned g.re e) :
    g'.bo = g.bo ∧ g'.drop = g.drop ∧ g.re ≤ g'.re ∧
    (∀ o', o' ≠ o → o' ∉ (entries laz).map Prod.fst → HoonMap.get g'.blocks o' = HoonMap.get g.blocks o') ∧
    ∀ o', FilledAt ned less g.re g g' o' (atL ((o, laz) :: entries laz) o') := by
  rw [coerceLazyL_flat] at h
  have h' : (coerceList ned less ((o, laz) :: entries laz) : CM Map Unit) g = some ((), g') := by
    simp only [coerceList]; exact h
  obtain ⟨b1, b2, b3, b4, b5⟩ := coerceList_spec ned less ((o, laz) :: entries laz) g g' h' hd dn ln
    (fun e hm => (List.mem_cons.mp hm).elim (fun eq => eq ▸ e0) (he e))
  refine ⟨b1, b2, b3, fun o' h1 h2 => b4 o' ?_, b5⟩
  simp only [List.map_cons, List.mem_cons, not_or]; exact ⟨h1, h2⟩

/-- **With the labels apart, one piece per label** (the old form of
`coerceLazyL_spec`): at the label of the `next` and at every entry. -/
theorem FilledAt.ofNodup {ned : Need} {less : Cape} {o : Nat} {laz : Lazy S} {g g' : Gen Map}
    (F : ∀ o', FilledAt ned less g.re g g' o' (atL ((o, laz) :: entries laz) o'))
    (hnd : (o :: (entries laz).map Prod.fst).Nodup) (e : Nat × Lazy S) (he : e ∈ (o, laz) :: entries laz) :
    ∀ B fin, HoonMap.get g.blocks e.1 = some ⟨[], B, fin⟩ → ∃ A, HoonMap.get g'.blocks e.1 = some ⟨[], A ++ B, fin⟩ ∧
      ∀ (lib : Lib) (σ : Type) (O : Oracle σ) (c : Straight Map) gul st t s,
        CapeAxes less s → FillSem lib O c gul st t ned g.re e.2.sure A s s := by
  have := F e.1
  rw [atL_nodup (by simpa using hnd) he] at this
  exact this.single

end Comp
end SkaModel
end Formalization
