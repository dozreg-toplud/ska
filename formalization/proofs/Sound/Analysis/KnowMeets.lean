import proofs.Sound.Analysis.PokeAna

/-!
# `+know` without folding returns, and what the data of a poke have

* `knowGo_nf_some`: a run of `+know` returns whenever no `%10` of the nomm has axis `0`, with or without folding:
  with `idc`, the only crash of `+know` is `+darn:so` at axis `0` (`darnDown_some`, `darn_some`).
* `DatInhab`: every datum's product sock has a noun (`+pop` turns `%void` into `|+~`).
* `LessInhab`: every code bell with a datum has a code requirement with a noun.
* `NoAx0Dat`: no `%10` of a datum's nomm has axis `0` (the analysis turns those into `[0 0]`, see `Analysis.lean`,
  and the Hoon type of `nomm` says `p.p != 0`).
* `poke_datFacts`: the three hold for the data of every poke from a state with `InvB`.

`BakeTotal.lean` uses them to prove that `+bake-graph` returns.
-/

namespace Formalization
namespace SkaModel

open Nock Ana

namespace Bake

/-! ## `+darn:so` crashes only at axis `0` -/

/-! `darnDown_some` is the loop that goes down along the axis. -/

/-! `darn_some` is the arm itself. -/

theorem darnDown_some : ∀ (axe : Nat) (one two : Sock) (acc : List (Nat × Sock)), axe ≠ 0 →
    ∃ s, So.darnDown one axe two acc = some s := by
  intro axe
  induction axe using Nat.strongRecOn with
  | _ axe ih =>
  intro one two acc h0
  rw [So.darnDown.eq_def]
  split
  · exact ⟨_, rfl⟩
  · rename_i hstop
    have h2' : 2 ≤ axe := by omega
    have hm : mas axe ≠ 0 := by have := mas_pos axe h2'; omega
    split
    · exact ih _ (mas_lt axe h2') _ _ _ hm
    · exact ih _ (mas_lt axe h2') _ _ _ hm

/-- `+darn:so` crashes only at axis `0`. -/
theorem darn_some (one two : Sock) {axe : Nat} (h0 : axe ≠ 0) : ∃ s, So.darn one axe two = some s := by
  unfold So.darn
  split
  · exact ⟨_, rfl⟩
  · split
    · exact ⟨_, rfl⟩
    · exact darnDown_some axe one two [] h0

/-! ## `+know` returns -/

/-- `+sock-of:ev` crashes only on a part at the axis `0`. -/
theorem evSockOf_some (k : Sock) : ∀ v : EvVal, v.NoAx0 → ∃ s, evSockOf k v = some s := by
  intro v
  induction v with
  | konst n => intro _; exact ⟨_, rfl⟩
  | rest a => intro h; have h' : a ≠ 0 := h; cases k <;> simp [evSockOf, So.pull, h']
  | pair x y ihx ihy =>
    intro h
    obtain ⟨s1, h1⟩ := ihx h.1
    obtain ⟨s2, h2⟩ := ihy h.2
    exact ⟨_, by simp only [evSockOf, h1, h2, Option.bind_some, Option.map_some]; rfl⟩

/-! The run of `+know` here is the one with `idc`.

`NoAx0` (no `%10` of the nomm has axis `0`) is defined in `DatFacts.lean`. -/

/-- **`+know` with `idc` never crashes** on a nomm with no `%10` at axis
`0`, with or without folding: its only crash is `+darn:so` there (a fold
only takes one branch of a `%6` or drops a computation). -/
theorem knowGo_nf_some (fold : Bool) (dat : Bell → Option Datum) :
    ∀ (nm : Nomm), NoAx0 nm → ∀ (sub : Anno) (st : List Site), ∃ r, knowGo fold dat idc nm sub st = some r := by
  intro nm
  induction nm with
  | cons p q ihp ihq =>
    intro hn sub st
    obtain ⟨l, hl⟩ := ihp hn.1 sub st
    obtain ⟨r, hr⟩ := ihq hn.2 sub l.2
    simp only [knowGo, hl, hr, Option.bind_some]
    split <;> exact ⟨_, rfl⟩
  | n0 p =>
    intro _ sub st
    by_cases h0 : p = 0
    · subst h0; simp [knowGo]
    · by_cases h1 : p = 1
      · subst h1; simp [knowGo]
      · obtain ⟨s, src⟩ := sub
        cases s <;> simp [knowGo, h0, h1, So.pull]
  | n1 p => intro _ sub st; simp [knowGo]
  | n2 p q info ihp ihq =>
    intro hn sub st
    obtain ⟨s, hs⟩ := ihp hn.1 sub st
    obtain ⟨f, hf⟩ := ihq hn.2.1 sub s.2
    rcases info with _ | ⟨b, mk, a⟩
    · simp [knowGo, hs, hf]
    · obtain ⟨pr, hpr⟩ : ∃ pr, siteProd (dat b) a.val s.1.2.sock s.1.2.src = some pr := by
        unfold siteProd
        cases hv : a.val with
        | none => exact ⟨_, rfl⟩
        | some v =>
          obtain ⟨k, hk⟩ := evSockOf_some s.1.2.sock v (hn.2.2 _ rfl v hv)
          exact ⟨_, by simp only [hk, Option.map_some]; rfl⟩
      simp [knowGo, hs, hf, idc, hpr]
  | n3 p ih =>
    intro hn sub st
    obtain ⟨a, ha⟩ := ih hn sub st
    simp [knowGo, ha]
  | n4 p ih =>
    intro hn sub st
    obtain ⟨a, ha⟩ := ih hn sub st
    simp [knowGo, ha]
  | n5 p q ihp ihq =>
    intro hn sub st
    obtain ⟨a, ha⟩ := ihp hn.1 sub st
    obtain ⟨b, hb⟩ := ihq hn.2 sub a.2
    simp [knowGo, ha, hb]
  | n6 p q r0 ihp ihq ihr =>
    intro hn sub st
    obtain ⟨a, ha⟩ := ihp hn.1 sub st
    simp only [knowGo, ha, Option.bind_some]
    split
    · exact ihq hn.2.1 sub a.2
    · exact ihr hn.2.2 sub a.2
    · obtain ⟨b, hb⟩ := ihq hn.2.1 sub a.2
      obtain ⟨c, hc⟩ := ihr hn.2.2 sub b.2
      simp [hb, hc]
  | n7 p q ihp ihq =>
    intro hn sub st
    obtain ⟨a, ha⟩ := ihp hn.1 sub st
    obtain ⟨b, hb⟩ := ihq hn.2 a.1.2 a.2
    simp [knowGo, ha, hb]
  | n10 ax v q ihv ihq =>
    intro hn sub st
    obtain ⟨a, ha⟩ := ihv hn.2.1 sub st
    obtain ⟨b, hb⟩ := ihq hn.2.2 sub a.2
    obtain ⟨s, hs⟩ := darn_some b.1.2.sock a.1.2.sock hn.1
    rw [← darnK_of_ne b.1.2.sock a.1.2.sock b.1.2.src a.1.2.src hn.1] at hs
    simp only [knowGo, ha, hb, Option.bind_some]
    split
    · exact ⟨_, rfl⟩
    · simp [hs]
  | n11s tag q body ih =>
    intro hn sub st
    obtain ⟨a, ha⟩ := ih hn sub st
    simp [knowGo, ha]
  | n11d tag hh q body ihh ihq =>
    intro hn sub st
    obtain ⟨a, ha⟩ := ihh hn.1 sub st
    obtain ⟨b, hb⟩ := ihq hn.2 sub a.2
    simp [knowGo, ha, hb]
  | n12 p q ihp ihq =>
    intro hn sub st
    obtain ⟨a, ha⟩ := ihp hn.1 sub st
    obtain ⟨b, hb⟩ := ihq hn.2 sub a.2
    simp [knowGo, ha, hb]
  | mean p b q body k ihp ihq =>
    intro hn sub st
    obtain ⟨a, ha⟩ := ihp hn.1 sub st
    obtain ⟨c, hc⟩ := ihq hn.2 sub ((b, a.1.2.sock) :: a.2)
    simp [knowGo, ha, hc, idc]

/-! ## Three properties of the data of a poke -/

/-! They are stated for the environment `BEnv` of `+bake-graph`, whose `dat` gives the datum of a bell. -/

section Env

variable {M : Type → Type → Type} [Treap M]

/-- **Every datum's product sock has a noun** (`+pop` turns `%void` into
`|+~`). -/
def DatInhab (E : BEnv M) : Prop := ∀ b d, E.dat b = some d → ∃ y, Fits d.prod y

/-- **Every code bell with a datum has a code requirement with a noun.** -/
def LessInhab (E : BEnv M) : Prop := ∀ cur d, E.dat cur = some d → ∃ y, Fits cur.less y

/-- **No `%10` of a datum's nomm has axis `0`.** -/
def NoAx0Dat (E : BEnv M) : Prop := ∀ cur d, E.dat cur = some d → NoAx0 d.nomm

end Env

/-! ## The data of a poke have the three properties -/

section Residue

variable {M : Type → Type → Type} [Treap M]

end Residue

end Bake

namespace PokeM

open Bake

variable {M : Type → Type → Type} [Treap M] {J H R : Type}

/-! ## The three facts about the datums, proved

`dat` of a poke reads this poke's datums (`skaPoke_dat`: entries of the final
graph) and the persistent memo after the poke (`PokeInv.dat`, kept by
`skaPoke_sound`), so the three facts are the invariant `MemoDat` of the memo
(a field of `PokeInv`, hence of `InvB`) and `CInv.dat` of the analysis: every
entry of the graph is a memo hit, or has a nomm without `%10` at axis `0`
(`folLoop_noAx0`), a code requirement `+app:ca` of its subject sock, which
has a noun (`wf_inhab`), and once popped a product that is not `%void`.  For
example the datum of `[0 0]` has the product `|+~` after `+pop`. -/

/-- **What `dat` gives in a poke**: a datum with no `%10` at axis `0` and a
product with a noun, for a code bell whose code requirement has a noun. -/
theorem pokeDat_dat {dats : M Bell (FDatum M)} {memo : Memo M}
    (hds : ∀ bl d, Treap.get dats bl = some d →
      bl.less = d.less ∧ NoAx0 d.nomm ∧ (∃ y, Fits d.less y) ∧ ∃ y, Fits d.prod y)
    (hmd : Ana.MemoDat memo) (hlk : LessKeys memo) {t : Bell} {d : Datum}
    (h : pokeDat dats memo t = some d) : NoAx0 d.nomm ∧ (∃ y, Fits t.less y) ∧ ∃ y, Fits d.prod y := by
  unfold pokeDat at h
  split at h
  · rename_i d' hd'
    cases h
    obtain ⟨e, n1, n2, n3⟩ := hds t d' hd'
    exact ⟨n1, by rw [e]; exact n2, n3⟩
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨ent, he, rfl⟩ := h
    unfold gutMi Treap.gut at he
    cases hm : Treap.get memo t.fol with
    | none => simp [hm, Treap.get_empty] at he
    | some ms =>
      simp only [hm, Option.getD_some] at he
      obtain ⟨n1, n2, n3⟩ := hmd _ _ _ _ hm he
      have hl : ent.2.less = t.less := hlk _ _ _ _ hm he
      exact ⟨n1, by rw [← hl]; exact n2, n3⟩

/-- **`DatInhab`, `LessInhab` and `NoAx0Dat` of every poke** from a state
that satisfies `InvB`. -/
theorem poke_datFacts {lib : Lib} {env : Env R} {jet : H → J → (Bell → Option Datum) → R → Bell → Bool}
    {fold frozen : Bool} {s f : Noun} {L : LongB M} {j : J} {hot : H} {n : Nat} {reg : R}
    {pr : Callgraph M} {dats : M Bell (FDatum M)} {memo' : Memo M} {rd : FDatum M} {reg' : R}
    (hI : InvB lib L) (hs : skaPoke env n (Sock.mk Cape.yes s, f) L.memo reg = some (pr, dats, memo', rd, reg')) :
    DatInhab (anaEnv jet fold frozen s f L j hot dats memo' rd reg') ∧
    LessInhab (anaEnv jet fold frozen s f L j hot dats memo' rd reg') ∧
    NoAx0Dat (anaEnv jet fold frozen s f L j hot dats memo' rd reg') := by
  obtain ⟨code, hpi, -⟩ := hI.ghost
  have hroot : (Sock.mk Cape.yes s, f).1 ≠ Sock.void := Sock.noConfusion
  have hds := Ana.skaPoke_dat env hpi (wf_root s) (normSock_yes s) hroot hs
  have hmd := (Ana.skaPoke_sound env hpi (wf_root s) (normSock_yes s) hroot hs).1.dat
  have hlk : LessKeys memo' := by
    unfold skaPoke at hs
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hs
    obtain ⟨_, _, pr', _, _, _, he⟩ := hs
    simp only [Prod.mk.injEq] at he
    obtain ⟨-, -, rfl, -, -⟩ := he
    exact lessKeys_pokeMemo _ hI.lessKeys
  have key : ∀ t d, pokeDat dats memo' t = some d →
      NoAx0 d.nomm ∧ (∃ y, Fits t.less y) ∧ ∃ y, Fits d.prod y :=
    fun t d h => pokeDat_dat hds hmd hlk h
  exact ⟨fun b d h => (key b d h).2.2, fun cur d h => (key cur d h).2.1, fun cur d h => (key cur d h).1⟩

end PokeM

end SkaModel
end Formalization
