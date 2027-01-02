import proofs.Sound.Compile.FinEnvTab
import proofs.Sound.Rets.RetsTab
import proofs.Sound.Rets.RetsLeaf

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# `+rets-scc` on a table of the driver, and the table of shapes the model driver compiles with

`+compile-scc-in` runs `+rets-scc` in front of the sweeps of an SCC, so `member` finds the shape of its own
product (`(~(got by rets.cache) b)`) and `+callee-rets` the shapes of its direct callees.  The model driver
(`Drv.compileScc`, `proofs/Sound/Compile/FinEnvDef.lean`) does not run `+rets-scc`: its caller hands it a cache
whose `rets` has the entries already.  The model driver also compiles SCCs that the Hoon never compiles (the plan
has every bell that can be asked), and such a bell is no key of the Hoon's `rets.cache`.  So the table handed to
the driver is not the state's table: it is **`drvRets`**, `+rets-scc` at the SCC of EVERY bell of the code table,
started from the state's table.  It is a function of the state's table and of the tables of the driver alone, it
keeps every entry of the state's table (`retsTab_ext`), and it has an entry for every bell with code and for
every callee of its inlined nomm and of its nomm as written (`retsTab_has`), so `Drv.RetsCover` holds at every
list of bells with code (`retsTab_cover`).

* `retsKids`, `retsTab`: the parameters of `+rets-scc` (`retsAll`, `proofs/Model/Ska/Rets.lean`) read off a
  `Drv.Tab` and a table of SCCs.
* (`rget_eq_get`, the reader of `rets.cache` in the model of `+rets-scc` is `Drv.get`, is in `FinEnvTab.lean`.)
* `kidRank_of_reach`: `KidRank` on the tables of the driver from reachability in the graph of `calls`.
* `retsTab_good`, `retsTab_ext`, `retsTab_has`, `retsTab_cover`, `retsTab_isSome`: `retsAll_good` and
  `retsAll_isSome` at these parameters.
* `drvRets_coverAll`: the cover at every list of bells with code (`Drv.RetsCoverAll`), the premise of the laws
  "the driver returns" at the instance.
* `drvRets_sound`: every entry of the table of the driver is true of the products of its function (P1).  In the
  words of the laws of `+run` (`EnvRets`, the field `rets` of `EnvOK`; `RetsAt` of the shape `mine` of a member):
  `envRets_of_sound`, `Drv.retsAt_mine`, `proofs/Sound/Compile/FinRetsAt.lean`.
* `drvRets_le_shapeAt`: an entry of the table of the driver is the shape of its bell (`shapeAt`, the table of the
  contract); `retsTab_le_drv`: an entry that `+rets-scc` writes into the state is the entry of the table of the
  driver; `retsTab_inv`, `retsTab_inv_new`: `+rets-scc` at the SCCs compiled keeps the invariant of `rets.cache`.
* `mine_one_of_tailAtom`: the shape `mine` of a member with a `%3`, `%4` or `%5` at a returning leaf is `~`.
* `RetsGood.agree_tabs`: two tables of shapes, made at two tables of the driver that agree at the bells of the
  smaller one (a poke that only adds code), give a bell the same shape where both have an entry.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.RunSpec

theorem retsHas_iff (r : RTbl) (b : Bell) : RetsHas r b ↔ ∃ v, Drv.get r b = some v := by
  unfold RetsHas
  rw [rget_eq_get]
  exact Option.isSome_iff_exists

/-- The callees `+rets-scc` takes of a member: those of the inlined nomm and those of the nomm as written
(`(~(uni in (nomm-callees n)) (nomm-callees nomm))`). -/
def retsKids (T : Drv.Tab) (m : Bell) : List Bell :=
  ((T.inl m).elim [] nommCallees) ++ ((T.code m).elim [] nommCallees)

theorem retsKids_inl {T : Drv.Tab} {m : Bell} {nm : Nomm} (h : T.inl m = some nm) {c : Bell}
    (hc : c ∈ nommCallees nm) : c ∈ retsKids T m := by
  unfold retsKids
  rw [h]
  exact List.mem_append_left _ hc

theorem retsKids_code {T : Drv.Tab} {m : Bell} {nm : Nomm} (h : T.code m = some nm) {c : Bell}
    (hc : c ∈ nommCallees nm) : c ∈ retsKids T m := by
  unfold retsKids
  rw [h]
  exact List.mem_append_right _ hc

/-- `+rets-scc` at the SCCs `l`, one after the other, on the tables of the driver: `S` gives a bell its SCC,
`n` bounds the depth of the descent into callee SCCs. -/
def retsTab (T : Drv.Tab) (S : Bell → List Bell × List Bell) (n : Nat) (l : List (List Bell)) (r : RTbl) :
    Option RTbl :=
  retsAll T.inl (fun b => (T.hot b).isSome) (retsKids T) (fun b => (S b).1) n l r

/-- The SCCs of the bells `bs`. -/
def allSccs (S : Bell → List Bell × List Bell) (bs : List Bell) : List (List Bell) := bs.map fun b => (S b).1

/-- **The table of shapes the model driver compiles with**: `+rets-scc` at the SCC of every bell of `bs` (the
bells of the code table), from the table `r` of the state; where that does not return, `none`. -/
def drvRets (T : Drv.Tab) (S : Bell → List Bell × List Bell) (n : Nat) (bs : List Bell) (r : RTbl) : Option RTbl :=
  retsTab T S n (allSccs S bs) r

section

variable {T : Drv.Tab} {S : Bell → List Bell × List Bell} {D : Bell → Prop} {rk : Bell → Nat}

/-- **The rank of the callees (`KidRank`) on the tables of the driver, from reachability**: `R` is reachability
in the graph of `calls` (reflexive); the SCC of a bell is the bells it reaches that reach it, one list for two
bells that reach each other; the rank is the same for two bells that reach each other and falls strictly to a
bell that is reached and does not reach back; every callee of the inlined nomm and of the nomm as written has
code and is reached. -/
theorem kidRank_of_reach (R : Bell → Bell → Prop) (hrefl : ∀ b, R b b)
    (hS : ∀ b x, x ∈ (S b).1 ↔ R b x ∧ R x b) (hS2 : ∀ b k, R b k → R k b → (S k).1 = (S b).1)
    (hD : ∀ b x, D b → x ∈ (S b).1 → D x) (hlt : ∀ b k, R b k → ¬ R k b → rk k < rk b)
    (heq : ∀ b k, R b k → R k b → rk k = rk b) (hkids : ∀ m c, D m → c ∈ retsKids T m → D c ∧ R m c) :
    KidRank D (retsKids T) (fun b => (S b).1) rk where
  kid := fun m c hm hc => by
    obtain ⟨hDc, hr⟩ := hkids m c hm hc
    refine ⟨hDc, ?_⟩
    by_cases hb : R c m
    · exact Or.inl ((hS m c).mpr ⟨hr, hb⟩)
    · exact Or.inr (hlt m c hr hb)
  self := fun c _ => (hS c c).mpr ⟨hrefl c, hrefl c⟩
  cls := fun c m hc hm => by
    obtain ⟨h1, h2⟩ := (hS c m).mp hm
    exact ⟨hD c m hc hm, heq c m h1 h2, hS2 c m h1 h2⟩

/-- `retsAll_good` on the tables of the driver. -/
theorem retsTab_good (hK : KidRank D (retsKids T) (fun b => (S b).1) rk) {n : Nat} {l : List (List Bell)}
    {r rt : RTbl} (hcl : ∀ X, X ∈ l → ∀ m, m ∈ X → D m ∧ (S m).1 = X)
    (hg : RetsGood T.inl (fun b => (T.hot b).isSome) D (retsKids T) (fun b => (S b).1) r)
    (h : retsTab T S n l r = some rt) :
    RetsGood T.inl (fun b => (T.hot b).isSome) D (retsKids T) (fun b => (S b).1) rt ∧ RetsExt r rt ∧
      ∀ X, X ∈ l → ∀ m, m ∈ X → RetsHas rt m ∧ ∀ c, c ∈ retsKids T m → RetsHas rt c :=
  retsAll_good hK (fun _ _ hm _ hc => retsKids_inl hm hc) hcl hg h

/-- The table keeps every entry it started from. -/
theorem retsTab_ext (hK : KidRank D (retsKids T) (fun b => (S b).1) rk) {n : Nat} {l : List (List Bell)}
    {r rt : RTbl} (hcl : ∀ X, X ∈ l → ∀ m, m ∈ X → D m ∧ (S m).1 = X)
    (hg : RetsGood T.inl (fun b => (T.hot b).isSome) D (retsKids T) (fun b => (S b).1) r)
    (h : retsTab T S n l r = some rt) {b : Bell} {v : Rets} (hv : Drv.get r b = some v) : Drv.get rt b = some v := by
  rw [← rget_eq_get] at hv ⊢
  exact (retsTab_good hK hcl hg h).2.1 b v hv

/-- The SCCs of bells of `D` are classes of `D`. -/
theorem allSccs_cls (hK : KidRank D (retsKids T) (fun b => (S b).1) rk) {bs : List Bell} (hbs : ∀ b, b ∈ bs → D b) :
    ∀ X, X ∈ allSccs S bs → ∀ m, m ∈ X → D m ∧ (S m).1 = X := by
  intro X hX m hm
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hX
  obtain ⟨h1, -, h3⟩ := hK.cls b m (hbs b hb) hm
  exact ⟨h1, h3⟩

/-- **The table of the driver has every bell of the list and every callee of one**, of its inlined nomm and of
its nomm as written. -/
theorem drvRets_has (hK : KidRank D (retsKids T) (fun b => (S b).1) rk) {n : Nat} {bs : List Bell}
    (hbs : ∀ b, b ∈ bs → D b) {r rt : RTbl}
    (hg : RetsGood T.inl (fun b => (T.hot b).isSome) D (retsKids T) (fun b => (S b).1) r)
    (h : drvRets T S n bs r = some rt) {b : Bell} (hb : b ∈ bs) :
    (∃ v, Drv.get rt b = some v) ∧ ∀ c, c ∈ retsKids T b → ∃ v, Drv.get rt c = some v := by
  obtain ⟨-, -, hcov⟩ := retsTab_good hK (allSccs_cls hK hbs) hg h
  obtain ⟨h1, h2⟩ := hcov (S b).1 (List.mem_map.mpr ⟨b, hb, rfl⟩) b (hK.self b (hbs b hb))
  exact ⟨(retsHas_iff rt b).mp h1, fun c hc => (retsHas_iff rt c).mp (h2 c hc)⟩

/-- **(O9) The shape `mine` of a member whose inlined nomm hands back an atom at a returning leaf is `~`**, at a
cache whose `rets` is a table that `+rets-scc` left: the asserts `?>  =(~ mine)` of `+run` at `[%3]`, `[%4]`,
`[%5]` toward `%done` hold of every member compile of the driver. -/
theorem mine_one_of_tailAtom (hK : KidRank D (retsKids T) (fun b => (S b).1) rk) {rt : RTbl}
    (hg : RetsGood T.inl (fun b => (T.hot b).isSome) D (retsKids T) (fun b => (S b).1) rt) {c : Drv.Cache}
    (hc : c.rets = rt) {b : Bell} {mi : Rets} (hm : Drv.mineOf c b = some mi) {nm : Nomm}
    (hnm : T.inl b = some nm) (ht : tailAtom nm = true) : mi = Rets.one := by
  unfold Drv.mineOf at hm
  rw [hc, ← rget_eq_get] at hm
  exact hg.tailAtom_one hm (hK.self b (hg.dom b (by unfold RetsHas; rw [hm]; rfl))) hnm ht

/-- **The cover of `rets.cache`** (`Drv.RetsCover`) at a cache whose `rets` is the table of the driver, for every
list of bells of the code table: `member` finds its own entry and `+callee-rets` those of the callees of the
inlined nomm. -/
theorem drvRets_cover (hK : KidRank D (retsKids T) (fun b => (S b).1) rk) {n : Nat} {bs : List Bell}
    (hbs : ∀ b, b ∈ bs → D b) {r rt : RTbl}
    (hg : RetsGood T.inl (fun b => (T.hot b).isSome) D (retsKids T) (fun b => (S b).1) r)
    (h : drvRets T S n bs r = some rt) {c : Drv.Cache} (hc : c.rets = rt) {l : List Bell}
    (hl : ∀ b, b ∈ l → b ∈ bs) : Drv.RetsCover T c l where
  mine := fun b hb => by
    unfold Drv.mineOf
    rw [hc]
    exact (drvRets_has hK hbs hg h (hl b hb)).1
  kids := fun b hb nm hnm k hk => by
    rw [hc]
    exact (drvRets_has hK hbs hg h (hl b hb)).2 k (retsKids_inl hnm hk)
  tail := fun b _ mi nm hm hnm ht =>
    mine_one_of_tailAtom hK (retsTab_good hK (allSccs_cls hK hbs) hg h).1 hc hm hnm ht

/-- The cover for `+compile-unary`: the callees of the nomm as written. -/
theorem drvRets_coverU (hK : KidRank D (retsKids T) (fun b => (S b).1) rk) {n : Nat} {bs : List Bell}
    (hbs : ∀ b, b ∈ bs → D b) {r rt : RTbl}
    (hg : RetsGood T.inl (fun b => (T.hot b).isSome) D (retsKids T) (fun b => (S b).1) r)
    (h : drvRets T S n bs r = some rt) {c : Drv.Cache} (hc : c.rets = rt) {func : Bell} (hf : func ∈ bs) :
    Drv.RetsCoverU T c func := by
  intro nm hnm k hk
  rw [hc]
  exact (drvRets_has hK hbs hg h hf).2 k (retsKids_code hnm hk)

/-- **The table of the driver exists**, at a bound above the ranks of the bells. -/
theorem drvRets_isSome (hK : KidRank D (retsKids T) (fun b => (S b).1) rk)
    (hinl : ∀ m, D m → ∃ nm, T.inl m = some nm ∧ Bake.NoEdit0 nm) {n : Nat} {bs : List Bell}
    (hbs : ∀ b, b ∈ bs → D b) (hrk : ∀ m, D m → rk m < n) (hn : n ≠ 0) (r : RTbl) :
    (drvRets T S n bs r).isSome = true := by
  have hcl := allSccs_cls hK hbs
  exact retsAll_isSome hK hinl (allSccs S bs) r
    (fun X hX m hm => ⟨(hcl X hX m hm).1, hrk m (hcl X hX m hm).1, (hcl X hX m hm).2⟩) hn

/-- **The cover at every bell with code** (`Drv.RetsCoverAll`), at a cache whose `rets` is the table of the
driver over a list `bs` that has every bell with code. -/
theorem drvRets_coverAll (hK : KidRank D (retsKids T) (fun b => (S b).1) rk) {n : Nat} {bs : List Bell}
    (hbs : ∀ b, b ∈ bs → D b) (hall : ∀ b m, T.code b = some m → b ∈ bs) {r rt : RTbl}
    (hg : RetsGood T.inl (fun b => (T.hot b).isSome) D (retsKids T) (fun b => (S b).1) r)
    (h : drvRets T S n bs r = some rt) {c : Drv.Cache} (hc : c.rets = rt) : Drv.RetsCoverAll T c :=
  fun _ hl => drvRets_cover hK hbs hg h hc fun b hb =>
    let ⟨m, hm⟩ := hl b hb
    hall b m hm

/-- **An entry of the table of the driver is the shape of its bell** (`shapeAt`, the table of the contract, a
function of the state's table). -/
theorem drvRets_le_shapeAt (hK : KidRank D (retsKids T) (fun b => (S b).1) rk)
    (hinl : ∀ m, D m → ∃ nm, T.inl m = some nm ∧ Bake.NoEdit0 nm) {n fuel : Nat} {bs : List Bell}
    (hbs : ∀ b, b ∈ bs → D b) {r rt : RTbl}
    (hg : RetsGood T.inl (fun b => (T.hot b).isSome) D (retsKids T) (fun b => (S b).1) r)
    (h : drvRets T S n bs r = some rt) {b : Bell} {w : Rets} (hw : Drv.get rt b = some w) (hf : rk b < fuel) :
    shapeAt T.inl (fun b => (T.hot b).isSome) (retsKids T) (fun b => (S b).1) fuel r b = some w := by
  rw [← rget_eq_get] at hw
  exact retsAll_le_shapeAt hK (fun _ _ hm _ hc => retsKids_inl hm hc) hinl (allSccs_cls hK hbs) hg h hw hf

/-- **An entry that `+rets-scc` at the SCCs `l` leaves is the entry of the table of the driver**, both run from
the table `r` of the state: the state gets back, of the table the model driver compiled with, the entries the
Hoon writes. -/
theorem retsTab_le_drv (hK : KidRank D (retsKids T) (fun b => (S b).1) rk) {n1 n2 : Nat} {l : List (List Bell)}
    {bs : List Bell} (hcl : ∀ X, X ∈ l → ∀ m, m ∈ X → D m ∧ (S m).1 = X) (hbs : ∀ b, b ∈ bs → D b)
    (hall : ∀ b, D b → b ∈ bs) {r rs rt : RTbl}
    (hg : RetsGood T.inl (fun b => (T.hot b).isSome) D (retsKids T) (fun b => (S b).1) r)
    (h1 : retsTab T S n1 l r = some rs) (h2 : drvRets T S n2 bs r = some rt) {b : Bell} {v : Rets}
    (hv : Drv.get rs b = some v) : Drv.get rt b = some v := by
  have hgs := (retsTab_good hK hcl hg h1).1
  rw [← rget_eq_get] at hv
  have hD : D b := hgs.dom b (by unfold RetsHas; rw [hv]; rfl)
  obtain ⟨w, hw⟩ := (drvRets_has hK hbs hg h2 (hall b hD)).1
  rw [hw]
  rw [← rget_eq_get] at hw
  exact congrArg some (retsAll_agree hK (fun _ _ hm _ hc => retsKids_inl hm hc) hcl (allSccs_cls hK hbs) hg h1 h2
    hv hw).symm

variable {lib : Lib} {code : Bell → Option Nomm} {nary : Bell → Prop}

/-- **Every entry of the table of the driver is true** of the products of its function (P1), from a state's table
whose entries are. -/
theorem drvRets_sound (hc : CodeOK lib code)
    (hinl : ∀ m nm, T.inl m = some nm → Annot lib code (Fits m.less) m.fol nm) {n : Nat} {bs : List Bell}
    {r rt : RTbl} (hs : RetsAllSound lib (rget r)) (h : drvRets T S n bs r = some rt) :
    RetsAllSound lib (Drv.get rt) := by
  have h' := retsAll_sound hc hinl hs h
  intro b v hv
  exact h' b v (by rw [rget_eq_get]; exact hv)

/-- **`+rets-scc` at the SCCs `l` keeps the invariant of `rets.cache`** on the tables of the driver; behind it the
members of the SCCs may enter `nary.cache`. -/
theorem retsTab_inv (hK : KidRank D (retsKids T) (fun b => (S b).1) rk) (hc : CodeOK lib code)
    (hinl : ∀ m nm, T.inl m = some nm → Annot lib code (Fits m.less) m.fol nm) {n : Nat} {l : List (List Bell)}
    {r rs : RTbl} (hcl : ∀ X, X ∈ l → ∀ m, m ∈ X → D m ∧ (S m).1 = X)
    (h : RetsInv lib T.inl (fun b => (T.hot b).isSome) D (retsKids T) (fun b => (S b).1) nary r)
    (hr : retsTab T S n l r = some rs) :
    RetsInv lib T.inl (fun b => (T.hot b).isSome) D (retsKids T) (fun b => (S b).1)
        (fun b => nary b ∨ ∃ X, X ∈ l ∧ b ∈ X) rs ∧ RetsExt r rs :=
  retsAll_inv hK (fun _ _ hm _ hc => retsKids_inl hm hc) hc hinl hcl h hr

/-- The same at the SCCs of the bells `new` (the bells compiled: `retsBack` of the arms): the bells `new` may
enter `nary.cache`. -/
theorem retsTab_inv_new (hK : KidRank D (retsKids T) (fun b => (S b).1) rk) (hc : CodeOK lib code)
    (hinl : ∀ m nm, T.inl m = some nm → Annot lib code (Fits m.less) m.fol nm) {n : Nat} {new : List Bell}
    (hnew : ∀ b, b ∈ new → D b) {r rs : RTbl}
    (h : RetsInv lib T.inl (fun b => (T.hot b).isSome) D (retsKids T) (fun b => (S b).1) nary r)
    (hr : retsTab T S n (allSccs S new) r = some rs) :
    RetsInv lib T.inl (fun b => (T.hot b).isSome) D (retsKids T) (fun b => (S b).1)
        (fun b => nary b ∨ b ∈ new) rs ∧ RetsExt r rs := by
  obtain ⟨hi, he⟩ := retsTab_inv hK hc hinl (allSccs_cls hK hnew) h hr
  exact ⟨hi.mono fun b hb => hb.imp id fun hb =>
    ⟨(S b).1, List.mem_map.mpr ⟨b, hb, rfl⟩, hK.self b (hnew b hb)⟩, he⟩

end

end Formalization.SkaModel.Total

namespace Formalization.SkaModel

/-- **Two tables of shapes, made at two tables of the compiler that agree at the bells of the smaller one, give a
bell the same shape** where both have an entry: `r1` is good at the tables before a poke that only adds code, `r2`
at the tables behind it. -/
theorem RetsGood.agree_tabs {inl inl' : Bell → Option Nomm} {hot hot' : Bell → Bool} {kids kids' S S' : Bell → List Bell}
    {D D' : Bell → Prop} {rk rk' : Bell → Nat} (hK : KidRank D kids S rk)
    (hT : RetsTabs D inl inl' hot hot' kids kids' S S') (hDD : ∀ b, D b → D' b)
    (hK' : KidRank D' kids' S' rk')
    (hsub' : ∀ m nm, inl' m = some nm → ∀ c, c ∈ nommCallees nm → c ∈ kids' m)
    {r1 r2 : RTbl} (hg : RetsGood inl hot D kids S r1) (hg2 : RetsGood inl' hot' D' kids' S' r2)
    {b : Bell} {v1 v2 : Rets} (e1 : rget r1 b = some v1) (e2 : rget r2 b = some v2) : v1 = v2 :=
  retsGood_agree hK' hsub' (hg.tabs hT hDD (fun b m hb hm => (hK.cls b m hb hm).1)) hg2 (rk' b) b v1 v2
    (Nat.le_refl _) e1 e2

end Formalization.SkaModel
