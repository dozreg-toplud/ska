import proofs.Link.Entries.BodyShape
import proofs.Link.SccOf.Whole

namespace Formalization.Link.Entries.Cold
open Nock SkaModel SkaModel.Comp Compiler SkaModel.Total SkaModel.Ana SkaModel.Bake
noncomputable section

abbrev Classes := FinMap Bell (FinMap Bell Unit)
abbrev Find := Bell → Classes → Option (FinMap Bell Unit × Classes)

def update (c : CacheX) (s : Classes) : CacheX := { c with sccs := s }

theorem updated_eta (c : CacheX) (s : Classes) :
    C (FinMap.toNoun Straight.toNoun c.nary) (C (FinMap.toNoun Straight.toNoun c.mono)
      (C (FinMap.toNoun FinMap.setNoun s)
        (C (FinMap.toNoun Nomm.toNoun c.rest.inl) (C (FinMap.toNoun NeedOrd.toNoun c.rest.sure)
          (C (FinMap.toNoun FinMap.setNoun c.rest.live) (FinMap.toNoun NeedOrd.toNoun c.rest.shapes)))))) = Frame.cacheNoun (update c s) :=
  rfl

def coldWalk (find : Find) (hot : Bell → Bool) (calls : Bell → List Bell)
    (rec : Bell → CacheX → Option (Nomm × CacheX)) :
    Nomm → CacheX → Option (Nomm × CacheX)
  | Nomm.cons p q, c =>
    (coldWalk find hot calls rec p c).bind fun a => (coldWalk find hot calls rec q a.2).map fun d => (Nomm.cons a.1 d.1, d.2)
  | Nomm.n0 a, c => some (Nomm.n0 a, c)
  | Nomm.n1 x, c => some (Nomm.n1 x, c)
  | Nomm.n2 p q info, c =>
    (coldWalk find hot calls rec p c).bind fun a => (coldWalk find hot calls rec q a.2).bind fun d =>
      match info with
      | Option.none => some (Nomm.n2 a.1 d.1 Option.none, d.2)
      | some (cb, k, ka) =>
        if (k.isNone && safeFolFol q && !hot cb) = true then
          (find cb d.2.sccs).bind fun sc =>
            let next := update d.2 sc.2
            if (oneB sc.1 && !((calls cb).contains cb)) = true then
              (rec cb next).map fun m =>
                (if inlineMax < nommSize m.1 then Nomm.n2 a.1 d.1 (some (cb, k, ka)) else Nomm.n7 a.1 m.1, m.2)
            else some (Nomm.n2 a.1 d.1 (some (cb, k, ka)), next)
        else some (Nomm.n2 a.1 d.1 (some (cb, k, ka)), d.2)
  | Nomm.n3 p, c => (coldWalk find hot calls rec p c).map fun a => (Nomm.n3 a.1, a.2)
  | Nomm.n4 p, c => (coldWalk find hot calls rec p c).map fun a => (Nomm.n4 a.1, a.2)
  | Nomm.n5 p q, c =>
    (coldWalk find hot calls rec p c).bind fun a => (coldWalk find hot calls rec q a.2).map fun d => (Nomm.n5 a.1 d.1, d.2)
  | Nomm.n6 p q r, c =>
    (coldWalk find hot calls rec p c).bind fun a => (coldWalk find hot calls rec q a.2).bind fun d =>
      (coldWalk find hot calls rec r d.2).map fun e => (Nomm.n6 a.1 d.1 e.1, e.2)
  | Nomm.n7 p q, c =>
    (coldWalk find hot calls rec p c).bind fun a => (coldWalk find hot calls rec q a.2).map fun d => (Nomm.n7 a.1 d.1, d.2)
  | Nomm.n10 ax v q, c =>
    (coldWalk find hot calls rec v c).bind fun a => (coldWalk find hot calls rec q a.2).map fun d =>
      (Nomm.n10 ax a.1 d.1, d.2)
  | Nomm.n11s tag q body, c => (coldWalk find hot calls rec q c).map fun d => (Nomm.n11s tag d.1 body, d.2)
  | Nomm.n11d tag h q body, c =>
    (coldWalk find hot calls rec h c).bind fun a => (coldWalk find hot calls rec q a.2).map fun d =>
      (Nomm.n11d tag a.1 d.1 body, d.2)
  | Nomm.n12 p q, c =>
    (coldWalk find hot calls rec p c).bind fun a => (coldWalk find hot calls rec q a.2).map fun d => (Nomm.n12 a.1 d.1, d.2)
  | Nomm.mean p b q body k, c =>
    (coldWalk find hot calls rec p c).bind fun a => (coldWalk find hot calls rec q a.2).map fun d =>
      (Nomm.mean a.1 b d.1 body k, d.2)

/-- **The body of the gate of `+inlined`, once** (Hoon 3419 to 3429): the hit of `inl.cache`, else the walk over
the nomm of `b` and the write of its nomm at `b`; `rec` is the arm at a callee. -/
def coldStep (code : Bell → Option Nomm) (find : Find) (hot : Bell → Bool) (calls : Bell → List Bell)
    (rec : Bell → CacheX → Option (Nomm × CacheX)) (b : Bell)
    (c : CacheX) : Option (Nomm × CacheX) :=
  match Treap.get c.rest.inl b with
  | some nm => some (nm, c)
  | Option.none =>
    (code b).bind fun nm => (coldWalk find hot calls rec nm c).map fun r =>
      (r.1, setInl r.2 (Treap.put r.2.rest.inl b r.1))


def query (L : LongB FinMap) : Find := fun b s => sccArmF (sccFuelX b L s) b L s

def run (L : LongB FinMap) : Nat → Bell → CacheX → Option (Nomm × CacheX)
  | 0, _, _ => Option.none
  | k + 1, b, c => coldStep (realOf L.code) (query L) (fun _ => false)
      (inlCallsF L.code (fun e => e.calls)) (run L k) b c

end
end Formalization.Link.Entries.Cold
