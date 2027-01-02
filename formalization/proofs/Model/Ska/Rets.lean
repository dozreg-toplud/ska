import proofs.Model.Ska.NommSem

/-! Definitions only (products in parts): the model of the analysis that finds the shape a function returns its
product in, `+form-*`, `+rets-trim`, `+nomm-callees` and `+rets-scc` of `nock-compilation.hoon`, arm for arm.
Nothing is proved here.  The laws are in `proofs/Sound/Rets`.

A crash of the Hoon is `none`.  The three arms that walk an axis (`+form-slot`, `+form-know`, `+form-edit`) crash
at the axis `0`, in `(cap 0)`, where they reach it.  `+form-of` gives `+form-slot` and `+form-know` no axis `0`
(it tests `=(0 p.nomm)` at a `%0`, and `+form-test` tests `!=(0 p.p.nomm)`), and gives `+form-edit` the axis of a
`%10`, which is never `0` in a nomm of the analysis. -/

namespace Formalization
namespace SkaModel

open Nock

/-- `+rets-max`: the registers of a product, at most. -/
def retsMax : Nat := 6

/-- `+form-depth`: the depth of the forms followed. -/
def formDepth : Nat := 4

/-- `+form-pair`. -/
def formPair (made : Bool) (h t : ProdForm) : ProdForm :=
  if made then ProdForm.c h t else ProdForm.n h t

/-- `+form-atom`: `%a`, or a constant that is an atom. -/
def formAtom : ProdForm → Bool
  | ProdForm.a => true
  | ProdForm.k (Noun.atom _) => true
  | _ => false

/-- `+form-half`: the halves of a form, where it is a pair. -/
def formHalf : ProdForm → Option (ProdForm × ProdForm)
  | ProdForm.c h t => some (h, t)
  | ProdForm.n h t => some (h, t)
  | ProdForm.k (Noun.cell x y) => some (ProdForm.k x, ProdForm.k y)
  | _ => none

/-- `?=([%c *] f)`. -/
def formMade : ProdForm → Bool
  | ProdForm.c _ _ => true
  | _ => false

/-- `+form-meet`: the meet of the forms of two paths, followed to the depth `d`. -/
def formMeet (a b : ProdForm) (d : Nat) : ProdForm :=
  if a = ProdForm.top then b else
  if b = ProdForm.top then a else
  if a = b then a else
  if formAtom a && formAtom b then ProdForm.a else
  if formAtom a || formAtom b then ProdForm.one else
  if a = ProdForm.one ∨ b = ProdForm.one then ProdForm.one else
  match d with
  | 0 => ProdForm.one
  | d + 1 =>
    match formHalf a, formHalf b with
    | some ha, some hb =>
      formPair (formMade a || formMade b) (formMeet ha.1 hb.1 d) (formMeet ha.2 hb.2 d)
    | _, _ => ProdForm.one

/-- `+form-slot`: the form of the part at an axis.  `none`: the crash of `(cap 0)`. -/
def formSlot (axe : Nat) (f : ProdForm) : Option ProdForm :=
  if h1 : axe = 1 then some f else
  match f with
  | ProdForm.a => some ProdForm.top
  | ProdForm.top => some ProdForm.top
  | ProdForm.one => some ProdForm.one
  | f =>
    match formHalf f with
    | Option.none => some ProdForm.top
    | some h =>
      if h0 : axe = 0 then Option.none else
      if cap axe = 2 then formSlot (mas axe) h.1 else formSlot (mas axe) h.2
termination_by axe
decreasing_by all_goals exact mas_lt axe (by omega)

/-- `+form-edit`: the form of a noun `rec` with `don` put at an axis.  `none`: the crash of `(cap 0)`. -/
def formEdit (axe : Nat) (don rec : ProdForm) : Option ProdForm :=
  if h1 : axe = 1 then some don else
  match rec with
  | ProdForm.top => some ProdForm.top
  | ProdForm.a => some ProdForm.top
  | rec =>
    match (if rec = ProdForm.one then some (ProdForm.one, ProdForm.one) else formHalf rec) with
    | Option.none => some ProdForm.top
    | some h =>
      if h0 : axe = 0 then Option.none else
      if cap axe = 2 then (formEdit (mas axe) don h.1).map fun x => ProdForm.c x h.2
      else (formEdit (mas axe) don h.2).map fun x => ProdForm.c h.1 x
termination_by axe
decreasing_by all_goals exact mas_lt axe (by omega)

/-- `+form-cap`: a form cut at the depth `d`. -/
def formCap : ProdForm → Nat → ProdForm
  | ProdForm.c _ _, 0 => ProdForm.one
  | ProdForm.n _ _, 0 => ProdForm.one
  | ProdForm.c h t, d + 1 => ProdForm.c (formCap h d) (formCap t d)
  | ProdForm.n h t, d + 1 => ProdForm.n (formCap h d) (formCap t d)
  | f, _ => f

/-- `+form-rets`: the shape a form is returned in, the pairs that were made. -/
def formRets : ProdForm → Rets
  | ProdForm.c h t => Rets.pair (formRets h) (formRets t)
  | _ => Rets.one

/-- `+rets-form`. -/
def retsForm : Rets → ProdForm
  | Rets.one => ProdForm.one
  | Rets.pair p q => ProdForm.c (retsForm p) (retsForm q)

/-- `+rets-trim`: a shape cut down to `n` registers at most.  The Hoon's `(sub n (rets-size h))` does not
underflow: the head has `n - 1` registers at most. -/
def retsTrim : Rets → Nat → Rets
  | Rets.one, _ => Rets.one
  | Rets.pair p q, n =>
    if n < 2 then Rets.one else
    let h := retsTrim p (n - 1)
    Rets.pair h (retsTrim q (n - h.size))

/-- `+rets-ord`: the shape as a need, one register a leaf. -/
def retsOrd : Rets → NeedOrd
  | Rets.one => NeedOrd.this
  | Rets.pair p q => NeedOrd.pair (retsOrd p) (retsOrd q)

/-- `+form-know`: what a fetch of `axe` tells of the noun fetched from, which has cells down to the axis; `cel`:
the noun at the axis is a cell too.  `none`: the crash of `(cap 0)`. -/
def formKnow (axe : Nat) (f : ProdForm) (cel : Bool) : Option ProdForm :=
  match f with
  | ProdForm.top => some ProdForm.top
  | ProdForm.a => some (if cel || axe != 1 then ProdForm.top else ProdForm.a)
  | ProdForm.k x => some (ProdForm.k x)
  | f =>
    if h1 : axe = 1 then
      some (if !cel then f else if f = ProdForm.one then ProdForm.n ProdForm.one ProdForm.one else f)
    else
      let h : Bool × ProdForm × ProdForm := match f with
        | ProdForm.c h t => (true, h, t)
        | ProdForm.n h t => (false, h, t)
        | _ => (false, ProdForm.one, ProdForm.one)
      if h0 : axe = 0 then Option.none else
      if cap axe = 2 then (formKnow (mas axe) h.2.1 cel).map fun x => formPair h.1 x h.2.2
      else (formKnow (mas axe) h.2.2 cel).map fun x => formPair h.1 h.2.1 x
termination_by axe
decreasing_by all_goals exact mas_lt axe (by omega)

/-- `+form-test`: what a test tells each branch of the subject: the yes branch of a cell test `[%3 %0 axe]` has a
cell at `axe`. -/
def formTest : Nomm → ProdForm → Option (ProdForm × ProdForm)
  | Nomm.n3 (Nomm.n0 axe), sub =>
    if axe = 0 then some (sub, sub) else (formKnow axe sub true).map fun y => (y, sub)
  | _, sub => some (sub, sub)

/-- The form of the product of a call, in case `%2` of `+form-of`: any noun for an indirect call and for a
memoized call, the form so far of a member of the SCC (`%top` with no entry), the shape of a function outside
(`~` with no entry). -/
def formCall (scc : List Bell) (loc : Bell → Option ProdForm) (ext : Bell → Option Rets) :
    Option (Bell × Option Noun × SiteK) → ProdForm
  | Option.none => ProdForm.one
  | some (_, some _, _) => ProdForm.one
  | some (bl, Option.none, _) =>
    if bl ∈ scc then (loc bl).getD ProdForm.top else retsForm ((ext bl).getD Rets.one)

/-- The loop of `+form-of`: the form of the product and the form of the subject as the formula has refined it.
`scc`: the members of the SCC; `loc`: their forms so far (`%top` for a member with no entry); `ext`: the shapes of
the functions outside (`~` for a bell with no entry). -/
def formGo (scc : List Bell) (loc : Bell → Option ProdForm) (ext : Bell → Option Rets) :
    Nomm → ProdForm → Option (ProdForm × ProdForm)
  | Nomm.cons p q, sub =>
    (formGo scc loc ext p sub).bind fun a =>
    (formGo scc loc ext q a.2).map fun b => (ProdForm.c a.1 b.1, b.2)
  | Nomm.n0 p, sub =>
    if p = 0 then some (ProdForm.top, ProdForm.top) else
    (formKnow p sub false).bind fun s => (formSlot p s).map fun x => (x, s)
  | Nomm.n1 p, sub => some (ProdForm.k p, sub)
  | Nomm.n2 p q info, sub =>
    (formGo scc loc ext p sub).bind fun a =>
    (formGo scc loc ext q a.2).map fun b =>
      (formCall scc loc ext info, b.2)
  | Nomm.n3 p, sub => (formGo scc loc ext p sub).map fun a => (ProdForm.a, a.2)
  | Nomm.n4 p, sub => (formGo scc loc ext p sub).map fun a => (ProdForm.a, a.2)
  | Nomm.n5 p q, sub =>
    (formGo scc loc ext p sub).bind fun a =>
    (formGo scc loc ext q a.2).map fun b => (ProdForm.a, b.2)
  | Nomm.n6 p q r, sub =>
    (formGo scc loc ext p sub).bind fun c =>
    (formTest p c.2).bind fun yn =>
    (formGo scc loc ext q yn.1).bind fun y =>
    (formGo scc loc ext r yn.2).map fun n =>
      if y.1 = ProdForm.top then n else
      if n.1 = ProdForm.top then y else
      (formMeet y.1 n.1 formDepth, c.2)
  | Nomm.n7 p q, sub =>
    (formGo scc loc ext p sub).bind fun a =>
    (formGo scc loc ext q a.1).map fun b => (b.1, a.2)
  | Nomm.n10 axe v q, sub =>
    (formGo scc loc ext v sub).bind fun a =>
    (formGo scc loc ext q a.2).bind fun b =>
    (formEdit axe a.1 b.1).map fun x => (x, b.2)
  | Nomm.n11s _ q _, sub => formGo scc loc ext q sub
  | Nomm.n11d _ h q _, sub =>
    (formGo scc loc ext h sub).bind fun a => formGo scc loc ext q a.2
  | Nomm.n12 p q, sub =>
    (formGo scc loc ext p sub).bind fun a =>
    (formGo scc loc ext q a.2).map fun b => (ProdForm.one, b.2)
  | Nomm.mean p _ q _ _, sub =>
    (formGo scc loc ext p sub).bind fun a => formGo scc loc ext q a.2

/-- `+form-of`: the form of the product of a formula on a subject of the form `sub`. -/
def formOf (nomm : Nomm) (sub : ProdForm) (scc : List Bell) (loc : Bell → Option ProdForm)
    (ext : Bell → Option Rets) : Option ProdForm :=
  (formGo scc loc ext nomm sub).map (·.1)

/-- `+nomm-callees`: the functions a piece of code calls directly (a set in the Hoon; here in the order of the
walk, with repeats). -/
def nommCallees : Nomm → List Bell
  | Nomm.cons p q => nommCallees p ++ nommCallees q
  | Nomm.n0 _ => []
  | Nomm.n1 _ => []
  | Nomm.n2 p q info => (match info with | some (b, _, _) => [b] | Option.none => []) ++ nommCallees p ++ nommCallees q
  | Nomm.n3 p => nommCallees p
  | Nomm.n4 p => nommCallees p
  | Nomm.n5 p q => nommCallees p ++ nommCallees q
  | Nomm.n6 p q r => nommCallees p ++ nommCallees q ++ nommCallees r
  | Nomm.n7 p q => nommCallees p ++ nommCallees q
  | Nomm.n10 _ v q => nommCallees v ++ nommCallees q
  | Nomm.n11s _ q _ => nommCallees q
  | Nomm.n11d _ h q _ => nommCallees h ++ nommCallees q
  | Nomm.n12 p q => nommCallees p ++ nommCallees q
  | Nomm.mean p _ q _ _ => nommCallees p ++ nommCallees q

/-! ## `+rets-scc`

`inl`: the entry of `inl.cache` (`(~(got by inl.cache) m)`, the nomm that `+inlined` gives and `member` compiles);
`hot`: the bell has a ring with a driver (`hot` of the arm); `scc`: the members, in the order of `~(tap in scc)`;
`ext`: `rets.cache`. -/

/-- `.loc` of `+rets-scc`: the forms of the members so far. -/
abbrev Loc := Bell → Option ProdForm

/-- `(~(put by loc) m f)`. -/
def Loc.put (loc : Loc) (m : Bell) (f : ProdForm) : Loc := fun b => if b = m then some f else loc b

/-- `.loc` at the start: `%one` for the members with a driver. -/
def retsLoc0 (hot : Bell → Bool) (scc : List Bell) : Loc :=
  fun b => if b ∈ scc ∧ hot b = true then some ProdForm.one else Option.none

/-- One member of a round of the loop of `+rets-scc`: its form on the forms so far, capped; `any` is set where
the form differs from the one before. -/
def retsStep (inl : Bell → Option Nomm) (hot : Bell → Bool) (scc : List Bell) (ext : Bell → Option Rets)
    (x : Bool × Loc) (m : Bell) : Option (Bool × Loc) :=
  if hot m = true then some x else
  (inl m).bind fun nm =>
  (formOf nm ProdForm.one scc x.2 ext).map fun f0 =>
    let f := formCap f0 formDepth
    if f = (x.2 m).getD ProdForm.top then x else (true, x.2.put m f)

/-- One round: every member in turn. -/
def retsRound (inl : Bell → Option Nomm) (hot : Bell → Bool) (scc : List Bell) (ext : Bell → Option Rets)
    (loc : Loc) : Option (Bool × Loc) :=
  scc.foldlM (retsStep inl hot scc ext) (false, loc)

/-- The loop of `+rets-scc`: rounds until one changes nothing, `fuel + 1` rounds at most; when the fuel runs out
in a round that changed a form, no member has a form (`=?  loc.res  any.res  ~`). -/
def retsLoop (inl : Bell → Option Nomm) (hot : Bell → Bool) (scc : List Bell) (ext : Bell → Option Rets) :
    Nat → Loc → Option Loc
  | 0, loc => (retsRound inl hot scc ext loc).map fun res => if res.1 then (fun _ => Option.none) else res.2
  | fuel + 1, loc =>
    (retsRound inl hot scc ext loc).bind fun res =>
      if res.1 then retsLoop inl hot scc ext fuel res.2 else some res.2

/-- `fuel` of `+rets-scc`. -/
def retsFuel : Nat := 32

/-- The shape of a member at the end: the pairs its form has made, cut down to `rets-max` registers. -/
def retsOf (loc : Loc) (b : Bell) : Rets := retsTrim (formRets ((loc b).getD ProdForm.top)) retsMax

/-- `rets.cache` as a list of entries: the first entry of a bell is its value (the `Tbl` of the driver model,
`proofs/Sound/Compile/FinEnvDef.lean`). -/
abbrev RTbl := List (Bell × Rets)

/-- `(~(get by rets.cache) b)`. -/
def rget : RTbl → Bell → Option Rets
  | [], _ => Option.none
  | (k, v) :: l, b => if k = b then some v else rget l b

/-- The entries that `+rets-scc` writes for the members at the end (`(turn mem ..)`). -/
def retsNew (loc : Loc) (scc : List Bell) : RTbl := scc.map fun b => (b, retsOf loc b)

/-- The fixed point of `+rets-scc` for one SCC whose callees have their shapes in `ext`: the new `rets.cache`
(`(~(gas by rets.cache) ..)`). -/
def retsFix (inl : Bell → Option Nomm) (hot : Bell → Bool) (scc : List Bell) (ext : RTbl) : Option RTbl :=
  (retsLoop inl hot scc (rget ext) retsFuel (retsLoc0 hot scc)).map fun loc => retsNew loc scc ++ ext

/-- **`+rets-scc`**: the shapes of the products of an SCC into `rets.cache`, those of its callees first.
`kids m`: the callees of the member `m` in the order the Hoon takes them, `~(tap in (~(uni in (nomm-callees n))
(nomm-callees nomm)))` of the inlined nomm and of the nomm of the code table; `S c`: the SCC of `c` (`+scc-of`), in
the order of `~(tap in s)`.  `inl m` is `none` where `+inlined` crashes (the bell has no code).  The first
argument bounds the depth of the recursion over the SCCs of the callees; `none` is a crash, or that bound. -/
def retsScc (inl : Bell → Option Nomm) (hot : Bell → Bool) (kids : Bell → List Bell) (S : Bell → List Bell) :
    Nat → List Bell → RTbl → Option RTbl
  | 0, _, _ => Option.none
  | fuel + 1, scc, rets =>
    if scc.all (fun m => (rget rets m).isSome) then some rets else
    (scc.foldlM (fun rets m =>
      (inl m).bind fun _ =>
        (kids m).foldlM (fun rets c =>
          if c ∈ scc ∨ (rget rets c).isSome = true then some rets
          else retsScc inl hot kids S fuel (S c) rets) rets) rets).bind fun rets1 =>
    retsFix inl hot scc rets1

/-- `+rets-scc` at the SCCs of a list, one after the other, each on the table the one before left. -/
def retsAll (inl : Bell → Option Nomm) (hot : Bell → Bool) (kids : Bell → List Bell) (S : Bell → List Bell)
    (fuel : Nat) (l : List (List Bell)) (r : RTbl) : Option RTbl :=
  l.foldlM (fun r X => retsScc inl hot kids S fuel X r) r

/-- **The shape of a bell, from a table of `rets.cache`**: what `+rets-scc` at the SCC of the bell leaves for it,
run from the table `r`.  At a key of `r` it is the entry; at a bell that the compiler never asked `+rets-scc` for
(a function that only the model of the driver compiles) it is the entry that `+rets-scc` would write. -/
def shapeAt (inl : Bell → Option Nomm) (hot : Bell → Bool) (kids : Bell → List Bell) (S : Bell → List Bell)
    (fuel : Nat) (r : RTbl) (b : Bell) : Option Rets :=
  (retsScc inl hot kids S fuel (S b) r).bind fun r' => rget r' b

end SkaModel
end Formalization
