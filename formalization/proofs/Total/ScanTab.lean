import proofs.Sound.Analysis.PokeLeavesAnalysis
import proofs.Total.DrvStatic

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The clauses of the code table that the scan gives

The model of the scan that carries `calls.long-ska` is `LongB M` of `proofs/Sound/Analysis/PokeBake.lean`: its `code` is a map
from a bell to a `VarEntry` (`nomm`, `calls`, `seek`), written by `skaPokeB` (`+ska-poke` up to the code table: the
analysis, `+bake-graph`, `new-code`).  Its invariant across pokes is `InvB lib L` (kept by `skaPokeB_sound`).

Here, against that model and with no new scan model:

* `scan_a10`, `scan_closed`, `scan_less`: (T-A10), (T-CLOSED) with (T-CLOSED-M) (every callee of a nomm of the
  table, a direct call or a `%mean`, is a bell of the table), and (T-LESS) are THEOREMS of `InvB` on the table
  `realOf L.code`: the first two by the annotation `CodeOK` (`Annot.n10` asks the axis not to be 0, `Annot.direct`
  and `Annot.mean` ask a nomm of the callee), the third is the field `bellNV`;
* `CallsCover code`, (CALLS-COVER): every callee of the nomm of an entry is in the `calls` of the same entry.  It is
  NOT a clause of `InvB`.  It is proved here to hold of the empty table (`callsCover_empty`) and to be kept by
  `skaPokeB` (`skaPokeB_cover`): `+know` pushes the site `[b k]` whenever it writes `(res b k)` into a nomm
  (`knowGo_cover`), and the final pass of `+bake-graph` writes the set of `res` of every site as `calls`
  (`finalFold_cover`);
* `scan_self`, (CALLS-SELF): a bell whose nomm calls it directly is in its own `calls`, from the cover.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Ana Formalization.SkaModel.Bake

variable {M : Type → Type → Type} [Treap M] {R : Type}

/-! ## The callees of a nomm are the sites of `+know` -/

theorem mem_callB_siteBells : ∀ (nm : Nomm) (b : Bell), b ∈ callB nm ↔ b ∈ siteBells nm := by
  intro nm
  induction nm with
  | n2 p q info ihp ihq =>
    intro b
    rcases info with _ | ⟨c, k⟩ <;>
      simp [callB, siteBells, ihp, ihq, or_comm, or_left_comm]
  | _ => intro b; simp_all [callB, siteBells, or_left_comm]

/-- **(N10-AXIS) of an annotated nomm**: `Annot.n10` asks the axis not to be 0. -/
theorem annot_axis10 {lib : Lib} {code : Bell → Option Nomm} {P : Noun → Prop} {f : Noun} {n : Nomm}
    (h : Annot lib code P f n) : Axis10 n := by
  induction h <;> simp_all [Axis10]

/-! ## (T-A10), (T-CLOSED), (T-CLOSED-M), (T-LESS) from the invariant of the scan -/

/-- **(T-A10) is a theorem of `InvB`.** -/
theorem scan_a10 {lib : Lib} {L : LongB M} (h : InvB lib L) :
    ∀ b m, realOf L.code b = some m → Axis10 m :=
  fun b m hb => annot_axis10 (h.codeOK b m hb)

/-- **(T-CLOSED) and (T-CLOSED-M) are a theorem of `InvB`**: every callee of a nomm of the table (a direct call or
a `%mean`) is a bell of the table. -/
theorem scan_closed {lib : Lib} {L : LongB M} (h : InvB lib L) :
    ∀ b m, realOf L.code b = some m → ∀ k, k ∈ callB m → ∃ m', realOf L.code k = some m' :=
  fun b m hb k hk => PokeM.annot_siteBells (h.codeOK b m hb) k ((mem_callB_siteBells m k).mp hk)

/-- **(T-LESS) is a clause of `InvB`.** -/
theorem scan_less {lib : Lib} {L : LongB M} (h : InvB lib L) :
    ∀ b m, realOf L.code b = some m → b.less ≠ Sock.void :=
  h.bellNV

/-- **(T-WF) is a clause of `InvB`**: the sock of a bell of the code table is well formed (no part of it is a cell
cape over atom data).  `+eval-finalized` and `+mean-konst` need it of the bell they are run on, because they pass
socks cut from the sock of the bell through `+fold-dark`. -/
theorem scan_wf {lib : Lib} {L : LongB M} (h : InvB lib L) :
    ∀ b m, realOf L.code b = some m → WellFormed b.less :=
  h.bellWF

/-! ## (CALLS-COVER) -/

/-- **(CALLS-COVER)**: every callee of the nomm of an entry of the code table (a direct call or a `%mean`) is in
the `calls` of the same entry. -/
def CallsCover (code : M Bell (VarEntry M)) : Prop :=
  ∀ b e, Treap.get code b = some e → ∀ k, k ∈ callB e.nomm → Treap.has e.calls k = true

theorem callsCover_empty : CallsCover (Treap.empty : M Bell (VarEntry M)) :=
  fun b e hb => by simp [Treap.get_empty] at hb

/-- Every callee of the nomm is `res` of a site of the list. -/
def Cov (res : Bell → Sock → Option Bell) (n : Nomm) (st : List Site) : Prop :=
  ∀ k, k ∈ callB n → ∃ s ∈ st, res s.1 s.2 = some k

theorem Cov.mono {res : Bell → Sock → Option Bell} {n : Nomm} {st st' : List Site} (h : Cov res n st)
    (hs : st <:+ st') : Cov res n st' :=
  fun k hk => let ⟨s, h1, h2⟩ := h k hk; ⟨s, hs.subset h1, h2⟩

section CovRules

variable {res : Bell → Sock → Option Bell} {st : List Site}

theorem cov_n0 {a : Nat} : Cov res (Nomm.n0 a) st := fun k hk => by simp [callB] at hk
theorem cov_n1 {x : Noun} : Cov res (Nomm.n1 x) st := fun k hk => by simp [callB] at hk

theorem cov_cons {p q : Nomm} (hp : Cov res p st) (hq : Cov res q st) : Cov res (Nomm.cons p q) st :=
  fun k hk => by
    simp only [callB, List.mem_append] at hk
    exact hk.elim (hp k) (hq k)

theorem cov_n2n {p q : Nomm} (hp : Cov res p st) (hq : Cov res q st) : Cov res (Nomm.n2 p q none) st :=
  fun k hk => by
    simp only [callB, List.mem_append] at hk
    exact hk.elim (hp k) (hq k)

theorem cov_n2s {p q : Nomm} {v : Bell} {mk : Option Noun} {a : SiteK} (hp : Cov res p st) (hq : Cov res q st)
    (hv : ∃ s ∈ st, res s.1 s.2 = some v) : Cov res (Nomm.n2 p q (some (v, mk, a))) st :=
  fun k hk => by
    simp only [callB, List.mem_cons, List.mem_append] at hk
    rcases hk with rfl | hk
    · exact hv
    · exact hk.elim (hp k) (hq k)

theorem cov_n3 {p : Nomm} (hp : Cov res p st) : Cov res (Nomm.n3 p) st := fun k hk => hp k (by simpa [callB] using hk)
theorem cov_n4 {p : Nomm} (hp : Cov res p st) : Cov res (Nomm.n4 p) st := fun k hk => hp k (by simpa [callB] using hk)

theorem cov_n5 {p q : Nomm} (hp : Cov res p st) (hq : Cov res q st) : Cov res (Nomm.n5 p q) st :=
  fun k hk => by
    simp only [callB, List.mem_append] at hk
    exact hk.elim (hp k) (hq k)

theorem cov_n6 {p q r : Nomm} (hp : Cov res p st) (hq : Cov res q st) (hr : Cov res r st) :
    Cov res (Nomm.n6 p q r) st :=
  fun k hk => by
    simp only [callB, List.mem_append] at hk
    exact hk.elim (hp k) (fun h => h.elim (hq k) (hr k))

theorem cov_n7 {p q : Nomm} (hp : Cov res p st) (hq : Cov res q st) : Cov res (Nomm.n7 p q) st :=
  fun k hk => by
    simp only [callB, List.mem_append] at hk
    exact hk.elim (hp k) (hq k)

theorem cov_n10 {a : Nat} {p q : Nomm} (hp : Cov res p st) (hq : Cov res q st) : Cov res (Nomm.n10 a p q) st :=
  fun k hk => by
    simp only [callB, List.mem_append] at hk
    exact hk.elim (hp k) (hq k)

theorem cov_n11s {t : Nat} {q : Nomm} {f : Noun} (hq : Cov res q st) : Cov res (Nomm.n11s t q f) st :=
  fun k hk => hq k (by simpa [callB] using hk)

theorem cov_n11d {t : Nat} {p q : Nomm} {f : Noun} (hp : Cov res p st) (hq : Cov res q st) :
    Cov res (Nomm.n11d t p q f) st :=
  fun k hk => by
    simp only [callB, List.mem_append] at hk
    exact hk.elim (hp k) (hq k)

theorem cov_n12 {p q : Nomm} (hp : Cov res p st) (hq : Cov res q st) : Cov res (Nomm.n12 p q) st :=
  fun k hk => by
    simp only [callB, List.mem_append] at hk
    exact hk.elim (hp k) (hq k)

theorem cov_mean {p q : Nomm} {v : Bell} {f : Noun} {mk : Option Noun} (hp : Cov res p st) (hq : Cov res q st)
    (hv : ∃ s ∈ st, res s.1 s.2 = some v) : Cov res (Nomm.mean p v q f mk) st :=
  fun k hk => by
    simp only [callB, List.mem_cons, List.mem_append] at hk
    rcases hk with rfl | hk
    · exact hv
    · exact hk.elim (hp k) (hq k)

end CovRules

/-- **`+know` lists a site for every callee it writes**: in the nomm that `knowGo` returns, the bell of a direct
call or of a `%mean` is `(res b k)` of a site `[b k]` of the list it returns (Hoon `+know`, the `%2` case
`v=(res b k)` with the site pushed, and the `%mean` case the same). -/
theorem knowGo_cover (fold : Bool) (dat : Bell → Option Datum) (res : Bell → Sock → Option Bell) :
    ∀ (nm : Nomm) (sub : Anno) (st : List Site) (r : (Nomm × Anno) × List Site),
      knowGo fold dat res nm sub st = some r → Cov res r.1.1 r.2 := by
  intro nm
  induction nm with
  | cons p q ihp ihq =>
    intro sub st r h
    simp only [knowGo, Option.bind_eq_some_iff] at h
    obtain ⟨l, hl, r', hr, h⟩ := h
    have c1 := (ihp _ _ _ hl).mono (knowGo_suffix fold dat res _ _ _ _ hr)
    have c2 := ihq _ _ _ hr
    split at h <;> (cases h; first | exact cov_n1 | exact cov_cons c1 c2)
  | n0 p =>
    intro sub st r h
    simp only [knowGo] at h
    split at h
    · cases h; exact cov_n0
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨_, _, h⟩ := h
      split at h <;> (cases h; first | exact cov_n1 | exact cov_n0)
  | n1 p => intro sub st r h; simp only [knowGo, Option.some.injEq] at h; cases h; exact cov_n1
  | n2 p q info ihp ihq =>
    intro sub st r h
    simp only [knowGo, Option.bind_eq_some_iff] at h
    obtain ⟨s, hs, f, hf, h⟩ := h
    have c1 := (ihp _ _ _ hs).mono (knowGo_suffix fold dat res _ _ _ _ hf)
    have c2 := ihq _ _ _ hf
    split at h
    · cases h; exact cov_n2n c1 c2
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨_, _, v, hv, h⟩ := h
      cases h
      exact cov_n2s (c1.mono (List.suffix_cons _ _)) (c2.mono (List.suffix_cons _ _))
        ⟨_, List.mem_cons_self, hv⟩
  | n3 p ih =>
    intro sub st r h
    simp only [knowGo, Option.map_eq_some_iff] at h
    obtain ⟨r', hr, h⟩ := h
    have c := ih _ _ _ hr
    split at h <;> (cases h; first | exact cov_n1 | exact cov_n3 c)
  | n4 p ih =>
    intro sub st r h
    simp only [knowGo, Option.map_eq_some_iff] at h
    obtain ⟨r', hr, h⟩ := h
    have c := ih _ _ _ hr
    split at h <;> (cases h; first | exact cov_n1 | exact cov_n4 c)
  | n5 p q ihp ihq =>
    intro sub st r h
    simp only [knowGo, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, b, hb, h⟩ := h
    have c1 := (ihp _ _ _ ha).mono (knowGo_suffix fold dat res _ _ _ _ hb)
    have c2 := ihq _ _ _ hb
    split at h <;> (cases h; first | exact cov_n1 | exact cov_n5 c1 c2)
  | n6 p q r ihp ihq ihr =>
    intro sub st out h
    simp only [knowGo, Option.bind_eq_some_iff] at h
    obtain ⟨a, ha, h⟩ := h
    have c1 := ihp _ _ _ ha
    split at h
    · exact ihq _ _ _ h
    · exact ihr _ _ _ h
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨b, hb, c, hc, h⟩ := h
      have s2 := knowGo_suffix _ _ _ _ _ _ _ hb
      have s3 := knowGo_suffix _ _ _ _ _ _ _ hc
      cases h
      exact cov_n6 (c1.mono (s2.trans s3)) ((ihq _ _ _ hb).mono s3) (ihr _ _ _ hc)
  | n7 p q ihp ihq =>
    intro sub st r h
    simp only [knowGo, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, b, hb, h⟩ := h
    have c1 := (ihp _ _ _ ha).mono (knowGo_suffix fold dat res _ _ _ _ hb)
    have c2 := ihq _ _ _ hb
    split at h <;> (cases h; first | exact c2 | exact cov_n7 c1 c2)
  | n10 ax v q ihv ihq =>
    intro sub st r h
    simp only [knowGo, Option.bind_eq_some_iff] at h
    obtain ⟨a, ha, b, hb, h⟩ := h
    have c1 := (ihv _ _ _ ha).mono (knowGo_suffix fold dat res _ _ _ _ hb)
    have c2 := ihq _ _ _ hb
    split at h
    · cases h; exact cov_n1
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨_, _, h⟩ := h
      cases h; exact cov_n10 c1 c2
  | n11s tag q body ih =>
    intro sub st r h
    simp only [knowGo, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, h⟩ := h
    have c := ih _ _ _ ha
    split at h <;> (cases h; first | exact c | exact cov_n11s c)
  | n11d tag hh q body ihh ihq =>
    intro sub st r h
    simp only [knowGo, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, b, hb, h⟩ := h
    have c1 := (ihh _ _ _ ha).mono (knowGo_suffix fold dat res _ _ _ _ hb)
    have c2 := ihq _ _ _ hb
    split at h <;> (cases h; first | exact c2 | exact cov_n11d c1 c2)
  | n12 p q ihp ihq =>
    intro sub st r h
    simp only [knowGo, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, b, hb, h⟩ := h
    have c1 := (ihp _ _ _ ha).mono (knowGo_suffix fold dat res _ _ _ _ hb)
    have c2 := ihq _ _ _ hb
    cases h
    exact cov_n12 c1 c2
  | mean p b q body k ihp ihq =>
    intro sub st r h
    simp only [knowGo, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, v, hv, c, hc, h⟩ := h
    have s2 := knowGo_suffix fold dat res _ _ _ _ hc
    have c1 := (ihp _ _ _ ha).mono ((List.suffix_cons _ _).trans s2)
    have c2 := ihq _ _ _ hc
    cases h
    exact cov_mean c1 c2 ⟨_, s2.subset List.mem_cons_self, hv⟩

theorem know_cover {fold : Bool} {nomm nm' : Nomm} {sub : Sock} {dat : Bell → Option Datum}
    {res : Bell → Sock → Option Bell} {sites : List Site} (h : know fold nomm sub dat res = some (nm', sites)) :
    Cov res nm' sites := by
  unfold know at h
  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨r, hr, rfl, rfl⟩ := h
  exact knowGo_cover fold dat res _ _ _ _ hr

/-- **The final pass of `+bake-graph` keeps the cover**: the entry it puts has the nomm of `+know` and, as
`calls`, the set of `res` of every site of that `+know`. -/
theorem finalFold_cover (E : BEnv M) (st : BSt M) :
    ∀ (l : List (Bell × Sock)) (out0 out : M Bell (VarEntry M)) (vars0 vars : M Bell (M Bell Unit)),
      l.foldl (finalStep E st) (some (out0, vars0)) = some (out, vars) → CallsCover out0 → CallsCover out
  | [], out0, out, vars0, vars, h, h0 => by
    simp only [List.foldl_nil, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact h0
  | e :: l, out0, out, vars0, vars, h, h0 => by
    simp only [List.foldl_cons] at h
    cases h1 : finalStep E st (some (out0, vars0)) e with
    | none => rw [h1, finalFold_none] at h; cases h
    | some p =>
    obtain ⟨out1, vars1⟩ := p
    rw [h1] at h
    refine finalFold_cover E st l out1 out vars1 vars h ?_
    simp only [finalStep, Option.bind_some, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h1
    obtain ⟨d, hd, ⟨nomm, sites⟩, hk, vs, hvs, he⟩ := h1
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    intro b en hb k hk'
    rw [Treap.get_put] at hb
    split at hb
    · cases hb
      obtain ⟨s, hs, hr⟩ := know_cover hk k hk'
      obtain ⟨y, hy, he⟩ := mapM_mem _ sites vs hvs s hs
      rw [hr] at he
      cases he
      exact (Treap.has_silt vs k).mpr hy
    · exact h0 b en hb k hk'

theorem bakeGraph_cover {E : BEnv M} {n : Nat} {bg : M Bell (VarEntry M) × M Bell (M Bell Unit)}
    (h : bakeGraph E n = some bg) : CallsCover bg.1 := by
  unfold bakeGraph at h
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨st, -, h⟩ := h
  obtain ⟨out, vars⟩ := bg
  exact finalFold_cover E st _ _ _ _ _ h callsCover_empty

/-- **(CALLS-COVER) is kept by `+ska-poke`** (the model `skaPokeB`): an old entry is kept whole, a new one is the
entry of `+bake-graph`. -/
theorem skaPokeB_cover {env : Env R} {jet : (Bell → Option Datum) → R → Bell → Bool} {fold frozen : Bool}
    {n : Nat} {bf : BEnv M → Nat} {root : Ident} {L L' : LongB M} {reg reg' : R} {rb : Bell}
    (hc : CallsCover L.code) (h : skaPokeB env jet fold frozen n bf root L reg = some (rb, L', reg')) :
    CallsCover L'.code := by
  unfold skaPokeB at h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨⟨pr, dats, memo', rd, reg''⟩, -, ⟨baked, vars'⟩, hbg, he⟩ := h
  simp only [Prod.mk.injEq] at he
  obtain ⟨-, rfl, -⟩ := he
  dsimp only at hbg ⊢
  intro b e hb
  rw [addCode_get] at hb
  cases hg : Treap.get L.code b with
  | some e0 =>
    simp only [hg, Option.some.injEq] at hb
    subst hb
    exact hc b _ hg
  | none =>
    simp only [hg] at hb
    exact bakeGraph_cover hbg b e hb

/-- **(CALLS-SELF) from the cover**: a bell whose nomm calls it directly is in its own `calls`. -/
theorem scan_self {code : M Bell (VarEntry M)} (hc : CallsCover code) :
    ∀ b e, Treap.get code b = some e → b ∈ infoB e.nomm → Treap.has e.calls b = true :=
  fun b e hb h => hc b e hb b (infoB_sub_callB _ _ h)

end Formalization.SkaModel.Total
