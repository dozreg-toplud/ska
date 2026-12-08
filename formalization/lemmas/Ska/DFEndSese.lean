import lemmas.Ska.DefFirstRunK1

/-!
# `+soft-emit` keeps the structural facts of the entries still to emit (track DF1)

`SoftK1Facts.sese` (`Ska/DefFirstRun.lean`) asked, at every entry `(o, s)` of kind 1 or 0 with tries, that the
entries after it keep `SoftSese` on the blocks `+soft-emit` leaves.  It is a theorem here, **`softEmit_sese`**.

`+soft-emit` at `(o, s)` re-points three old blocks (the head, `last`, and at kind 0 `plain`) and adds fresh ones.
Read as a graph, the old edges `head -> o`, `last -> plain`, `plain -> out` become paths through fresh blocks with
the same ends (`+soft-free` holds: `last -> tries -> plain`, every try failing to `fail -> pes (-> merge -> out)`;
it fails: `head -> tries with flags -> o`, `last -> plain | fail`), every fresh block is on such a path, and a fresh
block jumps to a fresh block or to one of those ends.  **`softSese_keep`** is the graph argument: the region of
another entry `(p, c)` (`SoftReg`, the labels its key reaches before its `last`) keeps its old labels, a fresh block
is in it when the old block it hangs from is, and so the five clauses of `SoftSese` are kept.  It needs no nesting
fact about the two entries: `SoftSese.into` and `SoftSese.plain` of `c` before the step say what an edge of `s` into
`c`'s labels means.  The fresh blocks are all reached (`FSeg`, the chains of `monoTryLoop`, `softTry`,
`softFlagLoop` and the fold of `+mono-try-call`): a tried need is a cell (`softTriesP_pair`), so its chain starts
with a `%clq` that reaches the fail block.
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp

variable {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-! ## Paths through a set of labels -/

/-- **A path from `a` whose inner labels are in `F`**: one edge, or a path to `m ∈ F` and an edge of `m`. -/
inductive Thru (bl : Map Blob) (F : Nat → Prop) (a : Nat) : Nat → Prop
  | one {b : Blob} {j : Jmp} : HoonMap.get bl a = some b → j ∈ getJmps b.fin → Thru bl F a j.there
  | step {m : Nat} {b : Blob} {j : Jmp} : Thru bl F a m → F m → HoonMap.get bl m = some b →
      j ∈ getJmps b.fin → Thru bl F a j.there

/-- A path from a label of a region, through labels that are not its `last`, ends in the region or at `last`. -/
theorem Thru.reg {bl : Map Blob} {F : Nat → Prop} {p las a k : Nat} (h : Thru bl F a k)
    (ha : SoftReg bl p las a) (hF : ∀ m, F m → m ≠ las) : k ≠ las → SoftReg bl p las k := by
  induction h with
  | one hb hj => exact fun hk => SoftReg.step ha hb hj hk
  | step _ hm hb hj ih => exact fun hk => SoftReg.step (ih (hF _ hm)) hb hj hk

/-- A path stays one in a map that keeps the blocks of its start and of `F`, through a bigger set. -/
theorem Thru.mono {bl bl2 : Map Blob} {F F2 : Nat → Prop} {a k : Nat} (h : Thru bl F a k)
    (hb : ∀ m, (m = a ∨ F m) → HoonMap.get bl2 m = HoonMap.get bl m) (hF : ∀ m, F m → F2 m) :
    Thru bl2 F2 a k := by
  induction h with
  | one hb' hj => exact Thru.one (by rw [hb _ (Or.inl rfl)]; exact hb') hj
  | step _ hm hb' hj ih => exact Thru.step ih (hF _ hm) (by rw [hb _ (Or.inr hm)]; exact hb') hj

theorem Thru.trans {bl : Map Blob} {F : Nat → Prop} {a m k : Nat} (h1 : Thru bl F a m) (hm : F m)
    (h2 : Thru bl F m k) : Thru bl F a k := by
  induction h2 with
  | one hb hj => exact Thru.step h1 hm hb hj
  | step _ hm' hb hj ih => exact Thru.step ih hm' hb hj

/-! ## The graph argument -/

/-- **`SoftSese` of an entry `(p, c)` is kept by a step that re-points three blocks `sh`, `sl`, `sp` of another
entry through fresh blocks** (track DF1).  Before (`bl`, labels and jump targets below `bo`): `sh` jumps to `o`
only, `sl` to `sp` only, `sp` to the labels `So` only, and it has each of these edges.  After (`bl'`): the other
old blocks are kept; the fresh blocks are of two classes, `Fh` reached from `sh` and `Fl` reached from `sl`
(`Thru`); `sh` and `Fh` jump into `Fh` or to `o`, and `sh` reaches `o` through `Fh`; `sl`, `sp` and `Fl` jump
into `Fl`, to `sp` or to `So`, `sl` reaches `sp` and `sp` reaches `So` through `Fl`.  The three labels are apart
from the head of `c`, and `sh`, `sp` from its `last` and `plain`. -/
theorem softSese_keep {bl bl' : Map Blob} {bo e o sh sl sp p : Nat} {c : SoftCall} {So Fh Fl : Nat → Prop}
    (C : SoftSese bl e p c)
    (hlab : ∀ k b, HoonMap.get bl k = some b → k < bo)
    (hjmp : ∀ k b (j : Jmp), HoonMap.get bl k = some b → j ∈ getJmps b.fin → j.there < bo)
    (hp : p < bo) (he : e < bo) (hcl : c.last < bo) (hcp : c.plain < bo)
    (hold : ∀ k, k < bo → k ≠ sh → k ≠ sl → k ≠ sp → HoonMap.get bl' k = HoonMap.get bl k)
    (xh : ∀ b (j : Jmp), HoonMap.get bl sh = some b → j ∈ getJmps b.fin → j.there = o)
    (xhE : ∃ b, ∃ j : Jmp, HoonMap.get bl sh = some b ∧ j ∈ getJmps b.fin ∧ j.there = o)
    (xl : ∀ b (j : Jmp), HoonMap.get bl sl = some b → j ∈ getJmps b.fin → j.there = sp)
    (xlE : ∃ b, ∃ j : Jmp, HoonMap.get bl sl = some b ∧ j ∈ getJmps b.fin ∧ j.there = sp)
    (xp : ∀ b (j : Jmp), HoonMap.get bl sp = some b → j ∈ getJmps b.fin → So j.there)
    (xpE : ∀ x, So x → ∃ b, ∃ j : Jmp, HoonMap.get bl sp = some b ∧ j ∈ getJmps b.fin ∧ j.there = x)
    (fh : ∀ k, Fh k → bo ≤ k) (fl : ∀ k, Fl k → bo ≤ k) (fd : ∀ k, Fh k → ¬ Fl k)
    (cov : ∀ k b, HoonMap.get bl' k = some b → bo ≤ k → Fh k ∨ Fl k)
    (eh : ∀ k b (j : Jmp), HoonMap.get bl' k = some b → j ∈ getJmps b.fin → (k = sh ∨ Fh k) →
      Fh j.there ∨ j.there = o)
    (el : ∀ k b (j : Jmp), HoonMap.get bl' k = some b → j ∈ getJmps b.fin → (k = sl ∨ k = sp ∨ Fl k) →
      Fl j.there ∨ j.there = sp ∨ So j.there)
    (rh : ∀ k, Fh k → Thru bl' Fh sh k) (sH : Thru bl' Fh sh o)
    (rl : ∀ k, Fl k → Thru bl' Fl sl k) (sL : Thru bl' Fl sl sp) (sP : ∀ x, So x → Thru bl' Fl sp x)
    (d1 : sh ≠ c.head) (d2 : sl ≠ c.head) (d3 : sp ≠ c.head) (d4 : sh ≠ c.last) (d5 : sp ≠ c.last)
    (d6 : sp ≠ c.plain) : SoftSese bl' e p c := by
  obtain ⟨bH, jH, hbH, hjH, eH⟩ := xhE
  obtain ⟨bL, jL, hbL, hjL, eL⟩ := xlE
  have ho : o < bo := eH ▸ hjmp _ _ _ hbH hjH
  have hsh : sh < bo := hlab _ _ hbH
  have hsl : sl < bo := hlab _ _ hbL
  have hsp : sp < bo := eL ▸ hjmp _ _ _ hbL hjL
  have nH : ∀ m, Fh m → m ≠ c.last := fun m hm e => by have := fh m hm; omega
  have nL : ∀ m, Fl m → m ≠ c.last := fun m hm e => by have := fl m hm; omega
  have RpL : SoftReg bl p c.last sl → SoftReg bl p c.last sp := fun r =>
    eL ▸ SoftReg.step r hbL hjL (by rw [eL]; exact d5)
  have RlP : SoftReg bl p c.last sp → SoftReg bl p c.last sl := fun r => by
    rcases C.into sl bL jL hbL hjL (Or.inl (by rw [eL]; exact r)) with r' | ⟨e', -⟩
    · exact r'
    · exact absurd e' d2
  have RoH : SoftReg bl p c.last sh → o ≠ c.last → SoftReg bl p c.last o := fun r hn =>
    eH ▸ SoftReg.step r hbH hjH (by rw [eH]; exact hn)
  have RxP : ∀ x, So x → SoftReg bl p c.last sp → x ≠ c.last → SoftReg bl p c.last x := fun x hx r hn => by
    obtain ⟨b0, j0, hb0, hj0, e0⟩ := xpE x hx
    exact e0 ▸ SoftReg.step r hb0 hj0 (by rw [e0]; exact hn)
  have xlt : ∀ x, So x → x < bo := fun x hx => by
    obtain ⟨b0, j0, hb0, hj0, e0⟩ := xpE x hx
    exact e0 ▸ hjmp _ _ _ hb0 hj0
  have oldE : ∀ k, ¬ (k = sh ∨ Fh k) → ¬ (k = sl ∨ k = sp ∨ Fl k) → ∀ b, HoonMap.get bl' k = some b →
      k < bo ∧ HoonMap.get bl k = some b := fun k h1 h2 b hb => by
    have kb : k < bo := Nat.lt_of_not_le fun hge =>
      (cov k b hb hge).elim (fun h => h1 (Or.inr h)) (fun h => h2 (Or.inr (Or.inr h)))
    exact ⟨kb, by
      rw [← hold k kb (fun e => h1 (Or.inl e)) (fun e => h2 (Or.inl e)) (fun e => h2 (Or.inr (Or.inl e)))]
      exact hb⟩
  -- the old region is in the new one
  have fwd : ∀ k, SoftReg bl p c.last k → SoftReg bl' p c.last k := by
    intro k r
    induction r with
    | key hn => exact SoftReg.key hn
    | @step k b j _ hb hj hn ih =>
      by_cases k1 : k = sh
      · rw [k1] at hb ih
        have e := xh b j hb hj
        rw [e] at hn ⊢; exact sH.reg ih nH hn
      by_cases k2 : k = sl
      · rw [k2] at hb ih
        have e := xl b j hb hj
        rw [e] at hn ⊢; exact sL.reg ih nL hn
      by_cases k3 : k = sp
      · rw [k3] at hb ih
        exact (sP _ (xp b j hb hj)).reg ih nL hn
      exact SoftReg.step ih (by rw [hold k (hlab _ _ hb) k1 k2 k3]; exact hb) hj hn
  -- the new region: an old label of it is in the old one, a fresh one hangs from `sh` or `sl` of the old one
  have bwd : ∀ k, SoftReg bl' p c.last k → (k < bo → SoftReg bl p c.last k) ∧
      (Fh k → SoftReg bl p c.last sh) ∧ (Fl k → SoftReg bl p c.last sl) := by
    intro k r
    induction r with
    | key hn =>
      exact ⟨fun _ => SoftReg.key hn, fun h => absurd (fh _ h) (by omega), fun h => absurd (fl _ h) (by omega)⟩
    | @step m b j _ hb hj hn ih =>
      obtain ⟨i1, i2, i3⟩ := ih
      by_cases mH : m = sh ∨ Fh m
      · have Rsh : SoftReg bl p c.last sh := by
          rcases mH with e | h
          · rw [e] at i1; exact i1 hsh
          · exact i2 h
        rcases eh m b j hb hj mH with hT | hT
        · exact ⟨fun h => absurd (fh _ hT) (by omega), fun _ => Rsh, fun h => absurd h (fd _ hT)⟩
        · rw [hT] at hn ⊢
          exact ⟨fun _ => RoH Rsh hn, fun h => absurd (fh _ h) (by omega), fun h => absurd (fl _ h) (by omega)⟩
      by_cases mL : m = sl ∨ m = sp ∨ Fl m
      · have Rsl : SoftReg bl p c.last sl := by
          rcases mL with e | e | h
          · rw [e] at i1; exact i1 hsl
          · rw [e] at i1; exact RlP (i1 hsp)
          · exact i3 h
        rcases el m b j hb hj mL with hT | hT | hT
        · exact ⟨fun h => absurd (fl _ hT) (by omega), fun h => absurd hT (fd _ h), fun _ => Rsl⟩
        · rw [hT] at hn ⊢
          exact ⟨fun _ => RpL Rsl, fun h => absurd (fh _ h) (by omega), fun h => absurd (fl _ h) (by omega)⟩
        · have := xlt _ hT
          exact ⟨fun _ => RxP _ hT (RpL Rsl) hn, fun h => absurd (fh _ h) (by omega),
            fun h => absurd (fl _ h) (by omega)⟩
      · obtain ⟨kb, hb'⟩ := oldE m mH mL b hb
        have := hjmp _ _ _ hb' hj
        exact ⟨fun _ => SoftReg.step (i1 kb) hb' hj hn, fun h => absurd (fh _ h) (by omega),
          fun h => absurd (fl _ h) (by omega)⟩
  obtain ⟨bc, jc, hbc, hfc, hjc⟩ := C.head
  have hch : c.head < bo := hlab _ _ hbc
  refine ⟨⟨bc, jc, by rw [hold _ hch (Ne.symm d1) (Ne.symm d2) (Ne.symm d3)]; exact hbc, hfc, hjc⟩,
    ⟨C.hd.1, fun r => C.hd.2 ((bwd _ r).1 hch)⟩,
    ⟨fun r => C.ent.1 ((bwd _ r).1 he), C.ent.2.1, C.ent.2.2⟩, ?_, ?_⟩
  · intro k b j hb hj hin
    by_cases kH : k = sh ∨ Fh k
    · have Rsh : SoftReg bl p c.last sh := by
        rcases eh k b j hb hj kH with hT | hT
        · exact (bwd _ (hin.elim id fun e => absurd e (nH _ hT))).2.1 hT
        · rw [hT] at hin
          rcases C.into sh bH jH hbH hjH (by rw [eH]; exact hin.imp_left fun r => (bwd _ r).1 ho) with r | ⟨e', -⟩
          · exact r
          · exact absurd e' d1
      rcases kH with e | h
      · rw [e]; exact Or.inl (fwd _ Rsh)
      · exact Or.inl ((rh k h).reg (fwd _ Rsh) nH (nH _ h))
    by_cases kL : k = sl ∨ k = sp ∨ Fl k
    · have Rsl : SoftReg bl p c.last sl := by
        rcases el k b j hb hj kL with hT | hT | hT
        · exact (bwd _ (hin.elim id fun e => absurd e (nL _ hT))).2.2 hT
        · rw [hT] at hin
          exact RlP ((bwd _ (hin.elim id fun e => absurd e d5)).1 hsp)
        · obtain ⟨b0, j0, hb0, hj0, e0⟩ := xpE _ hT
          rcases C.into sp b0 j0 hb0 hj0 (by rw [e0]; exact hin.imp_left fun r => (bwd _ r).1 (xlt _ hT))
            with r | ⟨e', -⟩
          · exact RlP r
          · exact absurd e' d3
      rcases kL with e | e | h
      · rw [e]; exact Or.inl (fwd _ Rsl)
      · rw [e]; exact Or.inl (fwd _ (RpL Rsl))
      · exact Or.inl ((rl k h).reg (fwd _ Rsl) nL (nL _ h))
    · obtain ⟨kb, hb'⟩ := oldE k kH kL b hb
      have := hjmp _ _ _ hb' hj
      rcases C.into k b j hb' hj (hin.imp_left fun r => (bwd _ r).1 this) with r | h
      · exact Or.inl (fwd _ r)
      · exact Or.inr h
  · intro k b j hb hj hT
    by_cases kH : k = sh ∨ Fh k
    · rcases eh k b j hb hj kH with h | h
      · have := fh _ h; omega
      · exact absurd (C.plain sh bH jH hbH hjH (by rw [eH, ← h, hT])) d4
    by_cases kL : k = sl ∨ k = sp ∨ Fl k
    · rcases el k b j hb hj kL with h | h | h
      · have := fl _ h; omega
      · exact absurd (h.symm.trans hT) d6
      · obtain ⟨b0, j0, hb0, hj0, e0⟩ := xpE _ h
        exact absurd (C.plain sp b0 j0 hb0 hj0 (by rw [e0, hT])) d5
    · obtain ⟨kb, hb'⟩ := oldE k kH kL b hb
      exact C.plain k b j hb' hj hT

/-! ## Chains of fresh blocks -/

/-- **A chain of fresh blocks** at the labels `lo ≤ k < hi` of `bl`, started at `a`, going on to `o`: its blocks
jump into the chain or to `Out`; the start is in it, or the chain is empty and the start is `o`; every label of
it is reached from the start through it, and so is `o`. -/
structure FSeg (bl : Map Blob) (lo hi a o : Nat) (Out : Nat → Prop) : Prop where
  e : ∀ k b (j : Jmp), lo ≤ k → k < hi → HoonMap.get bl k = some b → j ∈ getJmps b.fin →
    (lo ≤ j.there ∧ j.there < hi) ∨ Out j.there
  s : (lo ≤ a ∧ a < hi) ∨ (a = o ∧ hi = lo)
  r : ∀ k, lo ≤ k → k < hi → k = a ∨ Thru bl (fun k => lo ≤ k ∧ k < hi) a k
  x : a = o ∨ Thru bl (fun k => lo ≤ k ∧ k < hi) a o

theorem FSeg.nil (bl : Map Blob) (lo o : Nat) (Out : Nat → Prop) : FSeg bl lo lo o o Out :=
  ⟨fun _ _ _ h1 h2 => absurd h2 (by omega), Or.inr ⟨rfl, rfl⟩, fun _ h1 h2 => absurd h2 (by omega), Or.inl rfl⟩

theorem FSeg.mono {bl : Map Blob} {lo hi a o : Nat} {Out Out' : Nat → Prop} (h : FSeg bl lo hi a o Out)
    (hO : ∀ y, Out y → Out' y) : FSeg bl lo hi a o Out' :=
  ⟨fun k b j h1 h2 hb hj => (h.e k b j h1 h2 hb hj).imp_right (hO _), h.s, h.r, h.x⟩

/-- **Two chains in a row**: the first (`b0 ≤ k < b1`, in `blA`, from `a1` on to `o`), then the second
(`b1 ≤ k < b2`, in `bl'` that keeps the labels below `b1`, from `x` on to `a1`), are one chain from `x` on to
`o`; and what the first start reaches through the first chain, `x` reaches through both. -/
theorem FSeg.seq {blA bl' : Map Blob} {b0 b1 b2 a1 x o : Nat} {OA OB : Nat → Prop}
    (A : FSeg blA b0 b1 a1 o OA) (hO : OA o) (B : FSeg bl' b1 b2 x a1 (fun y => y = a1 ∨ OB y))
    (h01 : b0 ≤ b1) (h12 : b1 ≤ b2) (keep : ∀ k, k < b1 → HoonMap.get bl' k = HoonMap.get blA k) :
    FSeg bl' b0 b2 x o (fun y => OA y ∨ OB y) ∧
    ((b0 ≤ a1 ∧ a1 < b1) → ∀ y, Thru blA (fun k => b0 ≤ k ∧ k < b1) a1 y →
      Thru bl' (fun k => b0 ≤ k ∧ k < b2) x y) := by
  have T1 : x = a1 ∨ Thru bl' (fun k => b0 ≤ k ∧ k < b2) x a1 :=
    B.x.imp_right fun t => t.mono (fun _ _ => rfl) (fun m hm => ⟨by omega, hm.2⟩)
  have lift : (b0 ≤ a1 ∧ a1 < b1) → ∀ y, Thru blA (fun k => b0 ≤ k ∧ k < b1) a1 y →
      Thru bl' (fun k => b0 ≤ k ∧ k < b2) x y := fun hin y t => by
    have t' : Thru bl' (fun k => b0 ≤ k ∧ k < b2) a1 y :=
      t.mono (fun m hm => keep m (by rcases hm with e | hm; · rw [e]; exact hin.2
                                     · exact hm.2)) (fun m hm => ⟨hm.1, by omega⟩)
    rcases T1 with e | t1
    · rw [e]; exact t'
    · exact t1.trans ⟨hin.1, by omega⟩ t'
  have X : x = o ∨ Thru bl' (fun k => b0 ≤ k ∧ k < b2) x o := by
    rcases A.s with hin | ⟨e, -⟩
    · rcases A.x with e | t
      · rw [← e]; exact T1
      · exact Or.inr (lift hin o t)
    · rw [← e]; exact T1
  refine ⟨⟨fun k b j h1 h2 hb hj => ?_, ?_, fun k h1 h2 => ?_, X⟩, lift⟩
  · by_cases kb : k < b1
    · rw [keep k kb] at hb
      rcases A.e k b j h1 kb hb hj with h | h
      · exact Or.inl ⟨h.1, by omega⟩
      · exact Or.inr (Or.inl h)
    · rcases B.e k b j (by omega) h2 hb hj with h | h | h
      · exact Or.inl ⟨by omega, h.2⟩
      · rcases A.s with hin | ⟨e, -⟩
        · exact Or.inl ⟨by omega, by omega⟩
        · exact Or.inr (Or.inl (by rw [h, e]; exact hO))
      · exact Or.inr (Or.inr h)
  · rcases B.s with h | ⟨e, e2⟩
    · exact Or.inl ⟨by omega, h.2⟩
    · rcases A.s with hin | ⟨e', e3⟩
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inr ⟨e.trans e', by omega⟩
  · by_cases kb : k < b1
    · rcases A.s with hin | ⟨-, e3⟩
      · rcases A.r k h1 kb with e | t
        · rcases T1 with e1 | t1
          · exact Or.inl (e.trans e1.symm)
          · exact Or.inr (by rw [e]; exact t1)
        · exact Or.inr (lift hin k t)
      · omega
    · rcases B.r k (by omega) h2 with e | t
      · exact Or.inl e
      · exact Or.inr (t.mono (fun _ _ => rfl) (fun m hm => ⟨by omega, hm.2⟩))

/-- The cell case of `monoTryLoop`: the tail's chain, the head's chain, the fetch block and the `%clq`. -/
private theorem seg_cell {fail o ot oh r b0 b1 b2 : Nat} {bl1 bl2 bl' : Map Blob} {bs : List Pole}
    (h01 : b0 ≤ b1) (h12 : b1 ≤ b2)
    (k1 : ∀ k, k < b1 → HoonMap.get bl2 k = HoonMap.get bl1 k)
    (k2 : ∀ k, k < b2 → HoonMap.get bl' k = HoonMap.get bl2 k)
    (gs : HoonMap.get bl' b2 = some ⟨[], bs, Termin.hop (jmp0 oh)⟩)
    (gt : HoonMap.get bl' (b2 + 1) = some ⟨[], [], Termin.clq r (jmp0 b2) (jmp0 fail)⟩)
    (At : FSeg bl1 b0 b1 ot o (fun y => y = o ∨ y = fail))
    (Ah : FSeg bl2 b1 b2 oh ot (fun y => y = ot ∨ y = fail)) :
    FSeg bl' b0 (b2 + 1 + 1) (b2 + 1) o (fun y => y = o ∨ y = fail) ∧
    ((b0 ≤ b2 + 1 ∧ b2 + 1 < b2 + 1 + 1) ∧ Thru bl' (fun k => b0 ≤ k ∧ k < b2 + 1 + 1) (b2 + 1) fail) := by
  obtain ⟨S1, -⟩ := FSeg.seq (OB := fun y => y = fail) At (Or.inl rfl) Ah h01 h12 k1
  have T : Thru bl' (fun k => b2 ≤ k ∧ k < b2 + 1 + 1) (b2 + 1) b2 :=
    Thru.one (j := jmp0 b2) gt (by simp [getJmps])
  have B : FSeg bl' b2 (b2 + 1 + 1) (b2 + 1) oh (fun y => y = oh ∨ y = fail) := by
    refine ⟨fun k b j h1 h2 hb hj => ?_, Or.inl ⟨by omega, by omega⟩, fun k h1 h2 => ?_,
      Or.inr (Thru.step (j := jmp0 oh) T ⟨by omega, by omega⟩ gs (by simp [getJmps]))⟩
    · rcases (by omega : k = b2 ∨ k = b2 + 1) with e | e
      · rw [e, gs] at hb; cases hb
        simp only [getJmps, List.mem_singleton] at hj; subst hj
        exact Or.inr (Or.inl rfl)
      · rw [e, gt] at hb; cases hb
        simp only [getJmps, List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with e' | e'
        · rw [e']; exact Or.inl ⟨Nat.le_refl _, by show b2 < b2 + 1 + 1; omega⟩
        · rw [e']; exact Or.inr (Or.inr rfl)
    · rcases (by omega : k = b2 ∨ k = b2 + 1) with e | e
      · rw [e]; exact Or.inr T
      · exact Or.inl e
  obtain ⟨S2, -⟩ := FSeg.seq (OB := fun y => y = fail) S1 (Or.inl (Or.inl rfl)) B (by omega) (by omega) k2
  refine ⟨S2.mono fun y hy => ?_, ⟨by omega, by omega⟩, Thru.one (j := jmp0 fail) gt (by simp [getJmps])⟩
  rcases hy with ((h | h) | h) | h
  · exact Or.inl h
  · exact Or.inr h
  · exact Or.inr h
  · exact Or.inr h

/-- **The blocks of `monoTryLoop fail ned r o` are a chain** from the label it returns on to `o`, jumping out
to `o` and `fail` only; at a cell need the chain is not empty and reaches `fail` (its first block is the `%clq`). -/
theorem monoTryLoop_seg (fail : Nat) : ∀ (ned : Need) (r o : Nat) (g g' : Comp.Gen Map) (o' : Nat),
    g.drop = false → (monoTryLoop fail ned r o : CM Map Nat) g = some (o', g') →
    FSeg g'.blocks g.bo g'.bo o' o (fun y => y = o ∨ y = fail) ∧
    ((∃ h t, ned = Need.pair h t) → (g.bo ≤ o' ∧ o' < g'.bo) ∧
      Thru g'.blocks (fun k => g.bo ≤ k ∧ k < g'.bo) o' fail) := by
  intro ned
  induction ned with
  | none =>
    intro r o g g' o' _ h
    simp only [monoTryLoop, pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨FSeg.nil _ _ _ _, fun ⟨_, _, e⟩ => by cases e⟩
  | this rn =>
    intro r o g g' o' hd h
    simp only [monoTryLoop] at h
    split at h
    · exact absurd h (by simp [crashM])
    · rw [emit_apply] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have gb := emitted_get_self g ⟨[], [Pole.mov r rn], Termin.hop (jmp0 o)⟩ hd
      refine ⟨⟨fun k b j h1 h2 hb hj => ?_, Or.inl ⟨Nat.le_refl _, by simp only [emitted_bo]; omega⟩,
        fun k h1 h2 => Or.inl ?_, Or.inr (Thru.one (j := jmp0 o) gb (by simp [getJmps]))⟩,
        fun ⟨_, _, e⟩ => by cases e⟩
      · simp only [emitted_bo] at h2
        have e : k = g.bo := by omega
        rw [e, gb] at hb; cases hb
        simp only [getJmps, List.mem_singleton] at hj; subst hj
        exact Or.inr (Or.inl rfl)
      · simp only [emitted_bo] at h2; omega
  | pair hn tn ihh iht =>
    intro r o g g' o' hd h
    simp only [monoTryLoop] at h
    obtain ⟨rt, ga, h1, h⟩ := bind_some h
    rw [re_apply] at h1; simp only [Option.some.injEq, Prod.mk.injEq] at h1; obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨rh, gb, h1, h⟩ := bind_some h
    rw [re_apply] at h1; simp only [Option.some.injEq, Prod.mk.injEq] at h1; obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨ot, g1, ht, h⟩ := bind_some h
    obtain ⟨oh, g2, hh, h⟩ := bind_some h
    obtain ⟨os, g3, he, h⟩ := bind_some h
    rw [emit_apply] at he h; simp only [Option.some.injEq, Prod.mk.injEq] at he h
    obtain ⟨rfl, rfl⟩ := he; obtain ⟨rfl, rfl⟩ := h
    obtain ⟨d1, -, b1, -⟩ := monoTryLoop_mono _ _ _ _ _ _ ht
    obtain ⟨d2, -, b2, k2⟩ := monoTryLoop_mono _ _ _ _ _ _ hh
    simp only at d1 b1
    have hd1 : g1.drop = false := d1.trans hd
    have hd2 : g2.drop = false := d2.trans hd1
    obtain ⟨R1, R2⟩ := seg_cell (bl' := ((g2.emitted ⟨[], [Pole.hed r (g.re + 1), Pole.tal r g.re], Termin.hop (jmp0 oh)⟩).emitted
        ⟨[], [], Termin.clq r (jmp0 g2.bo) (jmp0 fail)⟩).blocks) b1 b2 k2
      (fun k hk => by
        rw [emitted_get_ne _ _ (by simp only [emitted_bo]; omega), emitted_get_ne _ _ (by omega)])
      (by rw [emitted_get_ne _ _ (by simp only [emitted_bo]; omega)]; exact emitted_get_self _ _ hd2)
      (emitted_get_self (g2.emitted _) _ hd2)
      ((fun hd' => iht _ _ _ _ _ hd' ht) hd).1 (ihh _ _ _ _ _ hd1 hh).1
    exact ⟨R1, fun _ => R2⟩
  | both rn hn tn ihh iht =>
    intro r o g g' o' hd h
    simp only [monoTryLoop] at h
    obtain ⟨rt, ga, h1, h⟩ := bind_some h
    rw [re_apply] at h1; simp only [Option.some.injEq, Prod.mk.injEq] at h1; obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨rh, gb, h1, h⟩ := bind_some h
    rw [re_apply] at h1; simp only [Option.some.injEq, Prod.mk.injEq] at h1; obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨ot, g1, ht, h⟩ := bind_some h
    obtain ⟨oh, g2, hh, h⟩ := bind_some h
    split at h
    · exact absurd h (by simp [crashM])
    obtain ⟨os, g3, he, h⟩ := bind_some h
    rw [emit_apply] at he h; simp only [Option.some.injEq, Prod.mk.injEq] at he h
    obtain ⟨rfl, rfl⟩ := he; obtain ⟨rfl, rfl⟩ := h
    obtain ⟨d1, -, b1, -⟩ := monoTryLoop_mono _ _ _ _ _ _ ht
    obtain ⟨d2, -, b2, k2⟩ := monoTryLoop_mono _ _ _ _ _ _ hh
    simp only at d1 b1
    have hd1 : g1.drop = false := d1.trans hd
    have hd2 : g2.drop = false := d2.trans hd1
    obtain ⟨R1, -⟩ := seg_cell (bl' := ((g2.emitted ⟨[], [Pole.hed r (g.re + 1), Pole.tal r g.re, Pole.mov r rn], Termin.hop (jmp0 oh)⟩).emitted
        ⟨[], [], Termin.clq r (jmp0 g2.bo) (jmp0 fail)⟩).blocks) b1 b2 k2
      (fun k hk => by
        rw [emitted_get_ne _ _ (by simp only [emitted_bo]; omega), emitted_get_ne _ _ (by omega)])
      (by rw [emitted_get_ne _ _ (by simp only [emitted_bo]; omega)]; exact emitted_get_self _ _ hd2)
      (emitted_get_self (g2.emitted _) _ hd2)
      ((fun hd' => iht _ _ _ _ _ hd' ht) hd).1 (ihh _ _ _ _ _ hd1 hh).1
    exact ⟨R1, fun ⟨_, _, e⟩ => by cases e⟩

/-- **The blocks of `+soft-try` at a cell need are a chain** from the label it returns on to `nxt`: the `%clq`
chain reaches the good and the bad side, both reach the merge block, which hops to `nxt`. -/
theorem softTry_seg {src : Nat} {ned : Need} {pre f nxt : Nat} {g g' : Comp.Gen Map} {x : Nat}
    (hd : g.drop = false) (hp : ∃ h t, ned = Need.pair h t)
    (h : (softTry src ned pre f nxt : CM Map Nat) g = some (x, g')) :
    FSeg g'.blocks g.bo g'.bo x nxt (fun y => y = nxt) ∧ (g.bo ≤ x ∧ x < g'.bo) := by
  unfold softTry at h
  obtain ⟨mg, g1, h1, h⟩ := bind_some h
  obtain ⟨tem, g2, h2, h⟩ := bind_some h
  obtain ⟨good, g3, h3, h⟩ := bind_some h
  obtain ⟨zero, g4, h4, h⟩ := bind_some h
  obtain ⟨one, g5, h5, h⟩ := bind_some h
  obtain ⟨bad, g6, h6, h⟩ := bind_some h
  obtain ⟨rfl, o1, d1, b1, -⟩ := emit_put hd h1
  obtain ⟨⟨k2, e2⟩, -, -, -⟩ := needOrdAllocRegs_spec _ _ _ _ h2
  have o2 : g2.bo = g1.bo := by rw [e2]
  have d2 : g2.drop = false := by rw [e2]; exact d1.trans hd
  have b2 : g2.blocks = g1.blocks := by rw [e2]
  obtain ⟨rfl, o3, d3, b3, -⟩ := emit_put d2 h3
  obtain ⟨b4, o4, d4, -⟩ := re_keep h4
  obtain ⟨b5, o5, d5, -⟩ := re_keep h5
  have hd5 : g5.drop = false := by rw [d5, d4, d3]; exact d2
  obtain ⟨rfl, o6, d6, b6, -⟩ := emit_put hd5 h6
  have hd6 : g6.drop = false := by rw [d6]; exact hd5
  have ht : ∃ h t, tem = Need.pair h t := by
    have e := needOrdAllocRegs_ord _ _ _ _ h2
    obtain ⟨hh, tt, rfl⟩ := hp
    cases tem <;> simp only [needToOrd, reduceCtorEq] at e
    exact ⟨_, _, rfl⟩
  have h' : (monoTryLoop g5.bo tem src g2.bo : CM Map Nat) g6 = some (x, g') := h
  obtain ⟨M, Mp⟩ := monoTryLoop_seg _ _ _ _ _ _ _ hd6 h'
  obtain ⟨Min, Mf⟩ := Mp ht
  obtain ⟨-, -, -, kM⟩ := monoTryLoop_mono _ _ _ _ _ _ h'
  -- the three blocks before the chain
  have gM : HoonMap.get g'.blocks g.bo = some ⟨flattenNeed ned ++ [f], [], Termin.hop (jmp0 nxt)⟩ := by
    rw [kM _ (by omega), b6, HoonMap.get_put, if_neg (by omega), b5, b4, b3, HoonMap.get_put, if_neg (by omega),
      b2, b1, HoonMap.get_put, if_pos rfl]
  have gG : HoonMap.get g'.blocks g2.bo =
      some ⟨[], [], Termin.hop ⟨(flattenNeed tem).map some ++ [some pre], g.bo⟩⟩ := by
    rw [kM _ (by omega), b6, HoonMap.get_put, if_neg (by omega), b5, b4, b3, HoonMap.get_put, if_pos rfl]
  have gB : ∃ bd ar, HoonMap.get g'.blocks g5.bo = some ⟨[], bd, Termin.hop ⟨ar, g.bo⟩⟩ :=
    ⟨_, _, by rw [kM _ (by omega), b6, HoonMap.get_put, if_pos rfl]⟩
  obtain ⟨bd, ar, gB⟩ := gB
  have sub : ∀ m, (g6.bo ≤ m ∧ m < g'.bo) → (g.bo ≤ m ∧ m < g'.bo) := fun m hm => ⟨by omega, hm.2⟩
  have Tb : Thru g'.blocks (fun k => g.bo ≤ k ∧ k < g'.bo) x g5.bo := Mf.mono (fun _ _ => rfl) sub
  have Tg : Thru g'.blocks (fun k => g.bo ≤ k ∧ k < g'.bo) x g2.bo := by
    rcases M.x with e | t
    · omega
    · exact t.mono (fun _ _ => rfl) sub
  have Tm : Thru g'.blocks (fun k => g.bo ≤ k ∧ k < g'.bo) x g.bo :=
    Thru.step (j := ⟨(flattenNeed tem).map some ++ [some pre], g.bo⟩) Tg ⟨by omega, by omega⟩ gG
      (by simp [getJmps])
  refine ⟨⟨fun k b j k1 k2 hb hj => ?_, Or.inl ⟨by omega, Min.2⟩, fun k k1 k2 => ?_,
    Or.inr (Thru.step (j := jmp0 nxt) Tm ⟨by omega, by omega⟩ gM (by simp [getJmps]))⟩, by omega, Min.2⟩
  · by_cases c0 : k = g.bo
    · rw [c0, gM] at hb; cases hb
      simp only [getJmps, List.mem_singleton] at hj; subst hj
      exact Or.inr rfl
    by_cases c1 : k = g2.bo
    · rw [c1, gG] at hb; cases hb
      simp only [getJmps, List.mem_singleton] at hj; subst hj
      exact Or.inl ⟨Nat.le_refl _, by show g.bo < g'.bo; omega⟩
    by_cases c2 : k = g5.bo
    · rw [c2, gB] at hb; cases hb
      simp only [getJmps, List.mem_singleton] at hj; subst hj
      exact Or.inl ⟨Nat.le_refl _, by show g.bo < g'.bo; omega⟩
    rcases M.e k b j (by omega) k2 hb hj with h | h | h
    · exact Or.inl ⟨by omega, h.2⟩
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inl ⟨by omega, by omega⟩
  · by_cases c0 : k = g.bo
    · rw [c0]; exact Or.inr Tm
    by_cases c1 : k = g2.bo
    · rw [c1]; exact Or.inr Tg
    by_cases c2 : k = g5.bo
    · rw [c2]; exact Or.inr Tb
    rcases M.r k (by omega) k2 with e | t
    · exact Or.inl e
    · exact Or.inr (t.mono (fun _ _ => rfl) sub)

/-- **The blocks of the loop of `flag` are a chain** from its first label on to `nxt`, at cell needs. -/
theorem softFlagLoop_seg (f0 : Nat) : ∀ (tops : List (Nat × Nat × Need)) (fla : List Nat) (nxt : Nat)
    (g g' : Comp.Gen Map) (x : Nat × Nat), fla.length = tops.length → g.drop = false →
    (∀ a ∈ tops, ∃ h t, a.2.2 = Need.pair h t) →
    (softFlagLoop f0 tops fla nxt : CM Map (Nat × Nat)) g = some (x, g') →
    FSeg g'.blocks g.bo g'.bo x.1 nxt (fun y => y = nxt)
  | [], fla, nxt, g, g', x, _, _, _, h => by
    simp only [softFlagLoop, pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact FSeg.nil _ _ _ _
  | _ :: _, [], _, _, _, _, hl, _, _, _ => by simp at hl
  | (q, r, ned) :: tops, fl :: fla, nxt, g, g', x, hl, hd, hp, h => by
    simp only [softFlagLoop] at h
    obtain ⟨n, g1, h1, h⟩ := bind_some h
    obtain ⟨pre, h1⟩ : ∃ pre, (softTry r ned pre fl nxt : CM Map Nat) g = some (n, g1) := by
      cases fla with
      | nil => exact ⟨f0, h1⟩
      | cons p _ => exact ⟨p, h1⟩
    obtain ⟨⟨fir, f'⟩, g2, h2, h⟩ := bind_some h
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨-, -, A2, A3, -⟩ := softTry_live hd h1
    have hd1 : g1.drop = false := A3.trans hd
    have hl' : fla.length = tops.length := by simpa using hl
    obtain ⟨-, B1, B2, -⟩ := softFlagLoop_live f0 tops fla n g1 g2 (fir, f') hl' hd1 h2
    obtain ⟨A, -⟩ := softTry_seg hd (hp _ List.mem_cons_self) h1
    have B := softFlagLoop_seg f0 tops fla n g1 g2 (fir, f') hl' hd1
      (fun a ha => hp a (List.mem_cons_of_mem _ ha)) h2
    obtain ⟨S, -⟩ := FSeg.seq (OB := fun _ => False) A rfl (B.mono fun y hy => Or.inl hy) A2 B2
      (fun k hk => B1 k (Or.inl hk))
    exact S.mono fun y hy => hy.elim id False.elim

/-- **The blocks of the fold of `+mono-try-call` are a chain** from its last label on to `o`, jumping out to `o`
and `fail`; with a try, at cell needs, the chain is not empty and reaches `fail`. -/
theorem tryFold_seg {α : Type} (R : α → Nat) (Nd : α → Need) (fail : Nat) : ∀ (l : List α) (o : Nat)
    (g g' : Comp.Gen Map) (x : Nat), g.drop = false → (∀ a ∈ l, ∃ h t, Nd a = Need.pair h t) →
    (l.foldlM (fun nxt a => monoTryCall (Nd a) nxt (R a) fail) o : CM Map Nat) g = some (x, g') →
    FSeg g'.blocks g.bo g'.bo x o (fun y => y = o ∨ y = fail) ∧
    (l ≠ [] → (g.bo ≤ x ∧ x < g'.bo) ∧ Thru g'.blocks (fun k => g.bo ≤ k ∧ k < g'.bo) x fail) := by
  intro l
  induction l with
  | nil =>
    intro o g g' x _ _ h
    simp only [List.foldlM_nil, pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨FSeg.nil _ _ _ _, fun h => absurd rfl h⟩
  | cons a rest ih =>
    intro o g g' x hd hp h
    simp only [List.foldlM_cons] at h
    obtain ⟨o1, g1, h1, h⟩ := bind_some h
    have h1' : (monoTryLoop fail (Nd a) (R a) o : CM Map Nat) g = some (o1, g1) := h1
    obtain ⟨d1, -, b1, -⟩ := monoTryLoop_mono _ _ _ _ _ _ h1'
    have hd1 : g1.drop = false := d1.trans hd
    obtain ⟨-, B1, B2, -⟩ := tryFold_live R Nd fail rest o1 g1 g' x hd1 h
    obtain ⟨A, Ap⟩ := monoTryLoop_seg fail _ _ _ _ _ _ hd h1'
    obtain ⟨Ain, Af⟩ := Ap (hp a List.mem_cons_self)
    obtain ⟨B, -⟩ := ih o1 g1 g' x hd1 (fun a' ha => hp a' (List.mem_cons_of_mem _ ha)) h
    obtain ⟨S, lift⟩ := FSeg.seq (OB := fun y => y = fail) A (Or.inl rfl) B b1 B2 (fun k hk => B1 k (Or.inl hk))
    refine ⟨S.mono fun y hy => ?_, fun _ => ⟨?_, lift Ain fail Af⟩⟩
    · rcases hy with (h | h) | h
      · exact Or.inl h
      · exact Or.inr h
      · exact Or.inr h
    · rcases S.s with h | ⟨_, e⟩
      · exact h
      · omega

/-- A tried need is a cell (`tries` keeps the cells, a `%both` as its pair). -/
theorem softTriesP_pair {tops : List (Nat × Nat × Need)} {a : Nat × Nat × Need} (h : a ∈ softTriesP tops) :
    ∃ hh t, a.2.2 = Need.pair hh t := by
  obtain ⟨⟨q, r, n⟩, -, e⟩ := List.mem_filterMap.mp h
  cases n <;> simp only [Option.some.injEq, reduceCtorEq] at e <;> subst e <;> exact ⟨_, _, rfl⟩

/-- **The blocks of the `pes` part of `+soft-emit`** (kind 1: the tail jump on `rub`; kind 0: the merge block,
`plain` re-emitted, the call on `rub`): they and `plain` jump among themselves or (kind 0) to `out`; they are
reached from `pes`; at kind 0 `pes` and `plain` reach `out` through them. -/
theorem softPes_seg {s : SoftCall} {rub pes : Nat} {g4 g5 : Comp.Gen Map} (hk : s.kin ≤ 1)
    (hd : g4.drop = false) (hpl : s.kin = 0 → s.plain < g4.bo)
    (e5 : ((if s.kin = 1 then emit ⟨[], [], jumpOpR s.b s.rin (some rub) []⟩
      else if s.kin = 0 then do
        let proOpt ← re
        let proPes ← re
        let merged ← re
        let merge ← emit ⟨[merged], [Pole.mov merged s.pro], Termin.hop (jmp0 s.out)⟩
        emir s.plain ⟨[], [callOpR s.b s.rin Option.none Option.none (flattenNeed s.ned) proOpt],
          Termin.hop ⟨[some proOpt], merge⟩⟩
        emit ⟨[], [callOpR s.b s.rin Option.none (some rub) [] proPes], Termin.hop ⟨[some proPes], merge⟩⟩
      else crashM : CM Map Nat)) g4 = some (pes, g5)) :
    (∀ k b (j : Jmp), (g4.bo ≤ k ∧ k < g5.bo) ∨ (s.kin = 0 ∧ k = s.plain) → HoonMap.get g5.blocks k = some b →
      j ∈ getJmps b.fin → s.kin = 0 ∧ ((g4.bo ≤ j.there ∧ j.there < g5.bo) ∨ j.there = s.out)) ∧
    (∀ k, g4.bo ≤ k → k < g5.bo → k = pes ∨ Thru g5.blocks (fun k => g4.bo ≤ k ∧ k < g5.bo) pes k) ∧
    (s.kin = 0 → Thru g5.blocks (fun k => g4.bo ≤ k ∧ k < g5.bo) pes s.out ∧
      Thru g5.blocks (fun k => g4.bo ≤ k ∧ k < g5.bo) s.plain s.out) := by
  by_cases h1 : s.kin = 1
  · rw [if_pos h1] at e5
    obtain ⟨rfl, o5, -, b5, -⟩ := emit_put hd e5
    refine ⟨fun k b j hk' hb hj => ?_, fun k k1 k2 => Or.inl (by omega), fun h0 => by omega⟩
    rcases hk' with hk' | ⟨h0, -⟩
    · have e : k = g4.bo := by omega
      rw [e, b5, HoonMap.get_put, if_pos rfl] at hb; cases hb
      rw [getJmps_jumpOpR] at hj; cases hj
    · omega
  have h0 : s.kin = 0 := by omega
  rw [if_neg h1, if_pos h0] at e5
  obtain ⟨proOpt, ga, ea, e5⟩ := bind_some e5
  obtain ⟨proPes, gb, eb, e5⟩ := bind_some e5
  obtain ⟨merged, gc, ec, e5⟩ := bind_some e5
  obtain ⟨merge, gd, ed, e5⟩ := bind_some e5
  obtain ⟨u, ge, ee, e5⟩ := bind_some e5
  obtain ⟨ba, oa, da, -⟩ := re_keep ea
  obtain ⟨bb, ob, db, -⟩ := re_keep eb
  obtain ⟨bc, oc, dc, -⟩ := re_keep ec
  have hdc : gc.drop = false := by rw [dc, db, da]; exact hd
  obtain ⟨rfl, od, dd, bd, -⟩ := emit_put hdc ed
  have hdd : gd.drop = false := by rw [dd]; exact hdc
  obtain ⟨be, oe, de⟩ := emir_eq hdd ee
  have hde : ge.drop = false := by rw [de]; exact hdd
  obtain ⟨rfl, o5, -, b5, -⟩ := emit_put hde e5
  have pl := hpl h0
  have gP : HoonMap.get g5.blocks ge.bo =
      some ⟨[], [callOpR s.b s.rin Option.none (some rub) [] proPes], Termin.hop ⟨[some proPes], gc.bo⟩⟩ := by
    rw [b5, HoonMap.get_put, if_pos rfl]
  have gL : HoonMap.get g5.blocks s.plain = some ⟨[], [callOpR s.b s.rin Option.none Option.none
      (flattenNeed s.ned) proOpt], Termin.hop ⟨[some proOpt], gc.bo⟩⟩ := by
    rw [b5, HoonMap.get_put, if_neg (by omega), be, HoonMap.get_put, if_pos rfl]
  have gM : HoonMap.get g5.blocks gc.bo = some ⟨[merged], [Pole.mov merged s.pro], Termin.hop (jmp0 s.out)⟩ := by
    rw [b5, HoonMap.get_put, if_neg (by omega), be, HoonMap.get_put, if_neg (by omega), bd, HoonMap.get_put,
      if_pos rfl]
  have TP : Thru g5.blocks (fun k => g4.bo ≤ k ∧ k < g5.bo) ge.bo gc.bo :=
    Thru.one (j := ⟨[some proPes], gc.bo⟩) gP (by simp [getJmps])
  have TL : Thru g5.blocks (fun k => g4.bo ≤ k ∧ k < g5.bo) s.plain gc.bo :=
    Thru.one (j := ⟨[some proOpt], gc.bo⟩) gL (by simp [getJmps])
  have inM : g4.bo ≤ gc.bo ∧ gc.bo < g5.bo := ⟨by omega, by omega⟩
  refine ⟨fun k b j hk' hb hj => ⟨h0, ?_⟩, fun k k1 k2 => ?_,
    fun _ => ⟨Thru.step (j := jmp0 s.out) TP inM gM (by simp [getJmps]),
      Thru.step (j := jmp0 s.out) TL inM gM (by simp [getJmps])⟩⟩
  · rcases hk' with hk' | ⟨-, e⟩
    · rcases (by omega : k = gc.bo ∨ k = ge.bo) with e | e
      · rw [e, gM] at hb; cases hb
        simp only [getJmps, List.mem_singleton] at hj; subst hj
        exact Or.inr rfl
      · rw [e, gP] at hb; cases hb
        simp only [getJmps, List.mem_singleton] at hj; subst hj
        exact Or.inl inM
    · rw [e, gL] at hb; cases hb
      simp only [getJmps, List.mem_singleton] at hj; subst hj
      exact Or.inl inM
  · rcases (by omega : k = gc.bo ∨ k = ge.bo) with e | e
    · rw [e]; exact Or.inr TP
    · exact Or.inl e

/-- **`+soft-emit` at an entry `(o, s)` of kind 1 or 0 with tries keeps `SoftSese` of another entry `(p, c)`**
(track DF1; it was the field `sese` of `SoftK1Facts`).  The state facts are those of `softInv_k1`
(`softPre_facts`); the labels of `c` are old, its head is none of the head, `last`, `plain` of `s`, and its `last`
and `plain` are not the head or `plain` of `s`.  Both branches of `+soft-free` are instances of `softSese_keep`:
when it holds, every fresh block hangs from `last` (`first`, the tries, `fail`, `pes`, the merge block); when it
fails, the tries with their flags hang from the head and `fail`, `pes`, the merge block from `last`. -/
theorem softEmit_sese [MapKeys Map] {e o p : Nat} {s c : SoftCall} {g g' : Comp.Gen Map} {x : Unit}
    (h : (softEmit o s : CM Map Unit) g = some (x, g')) (hK : SoftK1 s g) (hd : g.drop = false)
    (Ss : SoftSese g.blocks e o s) (C : SoftSese g.blocks e p c)
    (Flab : LabLt g) (Fjmp : JmpLt g) (Fent : e < g.bo)
    (Flast : ∃ lb, HoonMap.get g.blocks s.last = some lb ∧ lb.fin = Termin.hop (jmp0 s.plain))
    (Fhp : s.head ≠ s.plain)
    (Fk0 : s.kin = 0 → HoonMap.get g.blocks s.plain =
      some ⟨[], [callOpR s.b s.rin Option.none Option.none (flattenNeed s.ned) s.pro], Termin.hop (jmp0 s.out)⟩)
    (Fk1 : s.kin = 1 → HoonMap.get g.blocks s.plain =
      some ⟨[], [], jumpOpR s.b s.rin Option.none (flattenNeed s.ned)⟩)
    (hcl : c.last < g.bo) (hcp : c.plain < g.bo)
    (d1 : s.head ≠ c.head) (d2 : s.last ≠ c.head) (d3 : s.plain ≠ c.head) (d4 : s.head ≠ c.last)
    (d5 : s.plain ≠ c.last) (d6 : s.plain ≠ c.plain) : SoftSese g'.blocks e p c := by
  obtain ⟨hk1, opsC, topsC, g1, e1, hT⟩ := hK
  have H := softCutsM_scut e1
  unfold softEmit at h
  split at h
  · rename_i hr; exfalso; rw [hr] at e1
    simp only [softCutsM, pure_apply, Option.some.injEq, Prod.mk.injEq] at e1
    obtain ⟨⟨-, rfl⟩, -⟩ := e1; exact hT rfl
  obtain ⟨⟨opsC', topsC'⟩, g1', e1', h⟩ := bind_some h
  rw [e1] at e1'
  simp only [Option.some.injEq, Prod.mk.injEq] at e1'
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := e1'
  obtain ⟨⟨hed, ht⟩, g2, e2, h⟩ := bind_some h
  obtain ⟨e21, hh, hp, hf, ha⟩ := hopOf_eq e2
  subst g2
  dsimp only at h
  split at h
  · rename_i hn; exact absurd hn hT
  obtain ⟨⟨lb, lt⟩, g3, e3, h⟩ := bind_some h
  have lbody := hopOf_body e3
  obtain ⟨e31, lh, lp, lf, la⟩ := hopOf_eq e3
  subst g3
  obtain ⟨⟨kon, rub⟩, g4, e4, h⟩ := bind_some h
  split at h
  · rename_i h2; omega
  obtain ⟨pes, g5, e5, h⟩ := bind_some h
  obtain ⟨fail, g6, e6, h⟩ := bind_some h
  obtain ⟨g7, g7', e7, h⟩ := bind_some h
  obtain ⟨rfl, rfl⟩ : g6 = g7 ∧ g6 = g7' := by cases e7; exact ⟨rfl, rfl⟩
  obtain ⟨K4, -⟩ := softConsM_ops _ _ _ _ _ _ _ _ e4
  have b1 : g1.blocks = g.blocks := by rw [H.st]
  have o1 : g1.bo = g.bo := by rw [H.st]
  have dr1 : g1.drop = false := by rw [H.st]; exact hd
  have b4 : g4.blocks = g.blocks := by rw [K4, b1]
  have o4 : g4.bo = g.bo := by rw [K4, o1]
  have d4' : g4.drop = false := by rw [K4, dr1]
  have hg1 : HoonMap.get g.blocks s.head = some hed := by rw [← b1]; exact hh
  have lg1 : HoonMap.get g.blocks s.last = some lb := by rw [← b1]; exact lh
  have ltE : lt = jmp0 s.plain := by
    obtain ⟨lb', hlb', lfin⟩ := Flast
    rw [lg1] at hlb'; cases hlb'
    rw [lf] at lfin
    exact Termin.hop.inj lfin
  have hto : ht.there = o := by
    obtain ⟨bh, jh, hbh, efh, ejh⟩ := Ss.head
    rw [hg1] at hbh; cases hbh; rw [hf] at efh; cases efh; exact ejh
  have hne := Ss.hd.1
  have hlt : s.head < g.bo := Flab _ _ hg1
  have llt : s.last < g.bo := Flab _ _ lg1
  have pl : s.plain < g.bo := by
    have := Fjmp _ _ lt lg1 (by rw [lf]; simp [getJmps])
    rw [ltE] at this; exact this
  have pL : s.plain ≠ s.last := fun e => by
    rcases Nat.lt_or_ge s.kin 1 with h0 | h1
    · have := Fk0 (by omega); rw [e, lg1] at this; cases this; simp at lbody
    · have := Fk1 (by omega); rw [e, lg1] at this; cases this
      have hj := congrArg getJmps lf
      dsimp only at hj
      rw [getJmps_jumpOpR] at hj
      simp [getJmps] at hj
  obtain ⟨E5, R5, X5⟩ := softPes_seg hk1 d4' (fun h0 => by rw [o4]; exact pl) e5
  obtain ⟨-, d5', -, op5, o5, keep5, -⟩ := softPes_step hk1 d4' (fun h0 => by rw [o4]; exact pl) e5
  obtain ⟨rfl, o6, d6', b6, -⟩ := emit_put d5' e6
  have hd6 : g6.drop = false := by rw [d6']; exact d5'
  have old6 : ∀ k, k < g.bo → (s.kin = 0 → k ≠ s.plain) → HoonMap.get g6.blocks k = HoonMap.get g.blocks k :=
    fun k hk hp => by rw [b6, HoonMap.get_put, if_neg (by omega), keep5 k (Or.inl ⟨by omega, hp⟩), b4]
  have new6 : ∀ k b, g6.bo ≤ k → HoonMap.get g6.blocks k = some b → False := fun k b hk hb => by
    rw [b6, HoonMap.get_put, if_neg (by omega), keep5 k (Or.inr (by omega)), b4] at hb
    have := Flab _ _ hb; omega
  have g6fail : HoonMap.get g6.blocks g5.bo = some ⟨[], kon, Termin.hop (jmp0 pes)⟩ := by
    rw [b6, HoonMap.get_put, if_pos rfl]
  have g6low : ∀ k, k < g5.bo → HoonMap.get g6.blocks k = HoonMap.get g5.blocks k := fun k hk => by
    rw [b6, HoonMap.get_put, if_neg (by omega)]
  have triesPair : ∀ a ∈ softTriesP topsC, ∃ hh t, a.2.2 = Need.pair hh t := fun a ha => softTriesP_pair ha
  -- the old edges of `plain`
  have xp : ∀ b (j : Jmp), HoonMap.get g.blocks s.plain = some b → j ∈ getJmps b.fin →
      s.kin = 0 ∧ j.there = s.out := by
    intro b j hb hj
    rcases Nat.lt_or_ge s.kin 1 with h0 | h1
    · rw [Fk0 (by omega)] at hb; cases hb
      simp only [getJmps, List.mem_singleton] at hj; subst hj
      exact ⟨by omega, rfl⟩
    · rw [Fk1 (by omega)] at hb; cases hb
      rw [getJmps_jumpOpR] at hj; cases hj
  have hpb : p < g.bo := by
    obtain ⟨b, j, hb, hf', hj⟩ := C.head
    have := Fjmp _ _ j hb (by rw [hf']; simp [getJmps])
    rw [hj] at this; exact this
  -- what the two branches share: the old blocks, `plain`, the blocks of `pes` and the fail block
  have common : ∀ (m : Map Blob) (BH BL : Blob) (Fh Fl : Nat → Prop),
      (∀ bl' : Map Blob, HoonMap.get bl' s.head = some BH → HoonMap.get bl' s.last = some BL →
        (∀ k, k ≠ s.head → k ≠ s.last → HoonMap.get bl' k = HoonMap.get m k) →
        (∀ k, k < g6.bo → HoonMap.get m k = HoonMap.get g6.blocks k) ∧
        (∀ k, g.bo ≤ k → k < g6.bo → Fl k) ∧
        (∀ k, Fh k → g6.bo ≤ k) ∧ (∀ k, Fl k → g.bo ≤ k) ∧ (∀ k, Fh k → ¬ Fl k) ∧
        (∀ k b, HoonMap.get bl' k = some b → g.bo ≤ k → Fh k ∨ Fl k) ∧
        (∀ k b (j : Jmp), HoonMap.get bl' k = some b → j ∈ getJmps b.fin → (k = s.head ∨ Fh k) →
          Fh j.there ∨ j.there = o) ∧
        (∀ b (j : Jmp), HoonMap.get bl' s.last = some b → j ∈ getJmps b.fin → Fl j.there ∨ j.there = s.plain) ∧
        (∀ k b (j : Jmp), HoonMap.get bl' k = some b → j ∈ getJmps b.fin → Fl k → g6.bo ≤ k →
          Fl j.there ∨ j.there = s.plain) ∧
        (∀ k, Fh k → Thru bl' Fh s.head k) ∧ Thru bl' Fh s.head o ∧
        Thru bl' Fl s.last g5.bo ∧ (∀ k, Fl k → g6.bo ≤ k → Thru bl' Fl s.last k) ∧
        Thru bl' Fl s.last s.plain) →
      SoftSese (HoonMap.put (HoonMap.put m s.head BH) s.last BL) e p c := by
    intro m BH BL Fh Fl hB
    have gH : HoonMap.get (HoonMap.put (HoonMap.put m s.head BH) s.last BL) s.head = some BH := by
      rw [HoonMap.get_put, if_neg hne, HoonMap.get_put, if_pos rfl]
    have gL : HoonMap.get (HoonMap.put (HoonMap.put m s.head BH) s.last BL) s.last = some BL := by
      rw [HoonMap.get_put, if_pos rfl]
    have gO : ∀ k, k ≠ s.head → k ≠ s.last →
        HoonMap.get (HoonMap.put (HoonMap.put m s.head BH) s.last BL) k = HoonMap.get m k := fun k h1 h2 => by
      rw [HoonMap.get_put, if_neg h2, HoonMap.get_put, if_neg h1]
    generalize HoonMap.put (HoonMap.put m s.head BH) s.last BL = bl' at gH gL gO ⊢
    obtain ⟨P6, sub, fh, fl, fd, cov, eh, elL, elF, rh, sH, Tfail, rlF, sL⟩ := hB bl' gH gL gO
    have a6 : ∀ k, g.bo ≤ k → k < g6.bo → HoonMap.get bl' k = HoonMap.get g6.blocks k := fun k k1 k2 => by
      rw [gO k (by omega) (by omega), P6 k k2]
    have aP : HoonMap.get bl' s.plain = HoonMap.get g6.blocks s.plain := by
      rw [gO _ (Ne.symm Fhp) pL, P6 _ (by omega)]
    have inF : ∀ k, g4.bo ≤ k → k < g5.bo → Fl k := fun k k1 k2 => sub k (by omega) (by omega)
    have a5 : ∀ k, (k = pes ∨ (g4.bo ≤ k ∧ k < g5.bo)) → HoonMap.get bl' k = HoonMap.get g5.blocks k :=
        fun k hk => by
      have hin : g4.bo ≤ k ∧ k < g5.bo := by
        rcases hk with e | hk
        · omega
        · exact hk
      rw [a6 k (by omega) (by omega), g6low k hin.2]
    have Tpes : Thru bl' Fl s.last pes :=
      Thru.step (j := jmp0 pes) Tfail (sub _ (by omega) (by omega))
        (by rw [a6 _ (by omega) (by omega)]; exact g6fail) (by simp [getJmps])
    refine softSese_keep (bo := g.bo) (o := o) (sh := s.head) (sl := s.last) (sp := s.plain)
      (So := fun y => s.kin = 0 ∧ y = s.out) (Fh := Fh) (Fl := Fl) C Flab Fjmp hpb Fent hcl hcp
      (fun k hk h1 h2 h3 => by rw [gO k h1 h2, P6 k (by omega), old6 k hk (fun _ => h3)])
      (fun b j hb hj => by
        rw [hg1] at hb; cases hb; rw [hf] at hj
        simp only [getJmps, List.mem_singleton] at hj; rw [hj]; exact hto)
      ⟨hed, ht, hg1, by rw [hf]; simp [getJmps], hto⟩
      (fun b j hb hj => by
        rw [lg1] at hb; cases hb; rw [lf, ltE] at hj
        simp only [getJmps, List.mem_singleton] at hj; rw [hj]; rfl)
      ⟨lb, lt, lg1, by rw [lf]; simp [getJmps], by rw [ltE]; rfl⟩
      xp
      (fun y hy => ⟨_, jmp0 s.out, Fk0 hy.1, by simp [getJmps], hy.2.symm⟩)
      (fun k hk => by have := fh k hk; omega) fl fd cov eh ?_ rh sH ?_ sL ?_ d1 d2 d3 d4 d5 d6
    · intro k b j hb hj hk
      rcases hk with e | e | hk
      · rw [e] at hb
        exact (elL b j hb hj).imp_right Or.inl
      · rw [e, aP] at hb
        rcases Nat.lt_or_ge s.kin 1 with h0 | h1
        · rw [g6low _ (by omega)] at hb
          obtain ⟨-, h | h⟩ := E5 s.plain b j (Or.inr ⟨by omega, rfl⟩) hb hj
          · exact Or.inl (inF _ h.1 h.2)
          · exact Or.inr (Or.inr ⟨by omega, h⟩)
        · rw [old6 _ pl (fun h0 => by omega)] at hb
          exact Or.inr (Or.inr (xp b j hb hj))
      · by_cases k6 : k < g6.bo
        · have kg := fl k hk
          rw [a6 k kg k6] at hb
          by_cases kf : k = g5.bo
          · rw [kf, g6fail] at hb; cases hb
            simp only [getJmps, List.mem_singleton] at hj; subst hj
            exact Or.inl (inF pes op5 (by omega))
          · rw [g6low k (by omega)] at hb
            obtain ⟨h0, h | h⟩ := E5 k b j (Or.inl ⟨by omega, by omega⟩) hb hj
            · exact Or.inl (inF _ h.1 h.2)
            · exact Or.inr (Or.inr ⟨h0, h⟩)
        · exact (elF k b j hb hj hk (by omega)).imp_right Or.inl
    · intro k hk
      by_cases k6 : k < g6.bo
      · have kg := fl k hk
        by_cases kf : k = g5.bo
        · rw [kf]; exact Tfail
        · rcases R5 k (by omega) (by omega) with e | t
          · rw [e]; exact Tpes
          · exact Tpes.trans (inF _ op5 (by omega)) (t.mono a5 fun m hm => inF m hm.1 hm.2)
      · exact rlF k hk (by omega)
    · rintro y ⟨h0, rfl⟩
      exact (X5 h0).2.mono (fun m hm => by
        rcases hm with e | hm
        · rw [e, aP, g6low _ (by omega)]
        · exact a5 m (Or.inr hm)) (fun m hm => inF m hm.1 hm.2)
  -- the branch of `+soft-free`
  generalize hw : softFreeF g6.blocks s.last _ (softFuel g6.blocks) [o] [] = w at h
  rcases w with _ | _ | _
  · cases h
  · ---- `+soft-free` fails: the tries with their flags hang from the head
    dsimp only at h
    obtain ⟨fF, g8, e8, h⟩ := bind_some h
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    unfold softFlag at e8
    obtain ⟨f0, g7a, e7a, e8⟩ := bind_some e8
    obtain ⟨fla, g7b, e7b, e8⟩ := bind_some e8
    obtain ⟨⟨first, f⟩, g7c, e7c, e8⟩ := bind_some e8
    obtain ⟨u1, g7d, e7d, e8⟩ := bind_some e8
    obtain ⟨u2, g7e, e7e, e8⟩ := bind_some e8
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e8
    obtain ⟨-, rfl⟩ := e8
    rw [re_apply] at e7a; simp only [Option.some.injEq, Prod.mk.injEq] at e7a; obtain ⟨rfl, rfl⟩ := e7a
    rw [reN_eq] at e7b; simp only [Option.some.injEq, Prod.mk.injEq] at e7b; obtain ⟨rfl, rfl⟩ := e7b
    have hlen : (List.range' (g6.re + 1) (softTriesP topsC).length).reverse.length =
        (softTriesP topsC).reverse.length := by simp
    obtain ⟨-, L1', L2', L3', -⟩ := softFlagLoop_live g6.re (softTriesP topsC).reverse _ ht.there _ g7c
      (first, f) hlen (by exact hd6) e7c
    have L1 : ∀ k, (k < g6.bo ∨ g7c.bo ≤ k) → HoonMap.get g7c.blocks k = HoonMap.get g6.blocks k := L1'
    have L2 : g6.bo ≤ g7c.bo := L2'
    have SF' := softFlagLoop_seg g6.re (softTriesP topsC).reverse _ ht.there _ g7c (first, f) hlen
      (by exact hd6) (fun a ha => triesPair a (List.mem_reverse.mp ha)) e7c
    have SF : FSeg g7c.blocks g6.bo g7c.bo first ht.there (fun y => y = ht.there) := SF'
    have d7 : g7c.drop = false := by rw [L3']; exact hd6
    simp only [emir, d7, Bool.false_eq_true, if_false, Option.some.injEq, Prod.mk.injEq] at e7d
    obtain ⟨-, rfl⟩ := e7d
    simp only [emir, Bool.false_eq_true, if_false, Option.some.injEq, Prod.mk.injEq] at e7e
    obtain ⟨-, rfl⟩ := e7e
    refine common g7c.blocks _ _ (fun k => g6.bo ≤ k ∧ k < g7c.bo) (fun k => g.bo ≤ k ∧ k < g6.bo)
      fun bl' gH gL gO => ?_
    have Tfirst : Thru bl' (fun k => g6.bo ≤ k ∧ k < g7c.bo) s.head first :=
      Thru.one (j := jmp0 first) gH (by simp [getJmps])
    have liftT : ∀ y, (g6.bo ≤ first ∧ first < g7c.bo) →
        Thru g7c.blocks (fun k => g6.bo ≤ k ∧ k < g7c.bo) first y →
        Thru bl' (fun k => g6.bo ≤ k ∧ k < g7c.bo) s.head y := fun y hin t =>
      Tfirst.trans hin (t.mono (fun m hm => gO m (by rcases hm with e | hm <;> omega)
        (by rcases hm with e | hm <;> omega)) (fun m hm => hm))
    refine ⟨fun k hk => L1 k (Or.inl hk), fun k k1 k2 => ⟨k1, k2⟩, fun k hk => hk.1, fun k hk => hk.1,
      fun k h1 h2 => by omega, fun k b hb hk => ?_, fun k b j hb hj hk => ?_, fun b j hb hj => ?_,
      fun k b j hb hj hk k6 => by omega, fun k hk => ?_, ?_,
      Thru.one (j := jmp0 g5.bo) gL (by simp [getJmps]), fun k hk k6 => by omega, ?_⟩
    · by_cases k6 : k < g6.bo
      · exact Or.inr ⟨hk, k6⟩
      · refine Or.inl ⟨by omega, Nat.lt_of_not_le fun hge => ?_⟩
        rw [gO k (by omega) (by omega), L1 k (Or.inr hge)] at hb
        exact new6 k b (by omega) hb
    · rcases hk with e | hk
      · rw [e, gH] at hb; cases hb
        simp only [getJmps, List.mem_singleton] at hj; rw [hj]
        rcases SF.s with hin | ⟨e', -⟩
        · exact Or.inl hin
        · exact Or.inr (e'.trans hto)
      · rw [gO k (by omega) (by omega)] at hb
        rcases SF.e k b j hk.1 hk.2 hb hj with h | h
        · exact Or.inl h
        · exact Or.inr (h.trans hto)
    · rw [gL] at hb; cases hb
      simp only [getJmps, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with e | e
      · rw [e, ltE]; exact Or.inr rfl
      · rw [e]; exact Or.inl ⟨by show g.bo ≤ g5.bo; omega, by show g5.bo < g6.bo; omega⟩
    · rcases SF.s with hin | ⟨-, e'⟩
      · rcases SF.r k hk.1 hk.2 with e | t
        · rw [e]; exact Tfirst
        · exact liftT k hin t
      · omega
    · rcases SF.s with hin | ⟨e', -⟩
      · rcases SF.x with e | t
        · have := Tfirst; rw [e, hto] at this; exact this
        · have := liftT _ hin t; rw [hto] at this; exact this
      · have := Tfirst; rw [e', hto] at this; exact this
    · have := Thru.one (F := fun k => g.bo ≤ k ∧ k < g6.bo) (j := lt) gL (by simp [getJmps])
      rw [ltE] at this; exact this
  · ---- `+soft-free` holds: the tries hang from `last`
    dsimp only at h
    obtain ⟨first, g8, e8, h⟩ := bind_some h
    obtain ⟨u9, g9, e9, h⟩ := bind_some h
    have e8' : ((softTriesP topsC).foldlM (fun nxt (a : Nat × Nat × Need) => monoTryCall a.2.2 nxt a.2.1 g5.bo)
        lt.there : CM Map Nat) g6 = some (first, g8) := e8
    obtain ⟨-, F1, F2, F3, -⟩ :=
      tryFold_live (fun a : Nat × Nat × Need => a.2.1) (fun a => a.2.2) g5.bo _ _ g6 g8 first hd6 e8'
    obtain ⟨TF, TFp⟩ :=
      tryFold_seg (fun a : Nat × Nat × Need => a.2.1) (fun a => a.2.2) g5.bo _ _ g6 g8 first hd6 triesPair e8'
    obtain ⟨Fin, Ff⟩ := TFp hT
    have d8 : g8.drop = false := by rw [F3]; exact hd6
    simp only [emir, d8, Bool.false_eq_true, if_false, Option.some.injEq, Prod.mk.injEq] at e9
    obtain ⟨-, rfl⟩ := e9
    simp only [emir, Bool.false_eq_true, if_false, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    refine common g8.blocks _ _ (fun _ => False) (fun k => g.bo ≤ k ∧ k < g8.bo) fun bl' gH gL gO => ?_
    have Tfirst : Thru bl' (fun k => g.bo ≤ k ∧ k < g8.bo) s.last first :=
      Thru.one (j := jmp0 first) gL (by simp [getJmps])
    have liftT : ∀ y, Thru g8.blocks (fun k => g6.bo ≤ k ∧ k < g8.bo) first y →
        Thru bl' (fun k => g.bo ≤ k ∧ k < g8.bo) s.last y := fun y t =>
      Tfirst.trans ⟨by omega, Fin.2⟩ (t.mono (fun m hm => gO m (by rcases hm with e | hm <;> omega)
        (by rcases hm with e | hm <;> omega)) (fun m hm => ⟨by omega, hm.2⟩))
    refine ⟨fun k hk => F1 k (Or.inl hk), fun k k1 k2 => ⟨k1, by omega⟩, nofun, fun k hk => hk.1, nofun,
      fun k b hb hk => Or.inr ⟨hk, Nat.lt_of_not_le fun hge => ?_⟩, fun k b j hb hj hk => ?_,
      fun b j hb hj => ?_, fun k b j hb hj hk k6 => ?_, nofun, ?_, liftT _ Ff, fun k hk k6 => ?_, ?_⟩
    · rw [gO k (by omega) (by omega), F1 k (Or.inr hge)] at hb
      exact new6 k b (by omega) hb
    · rcases hk with e | hk
      · rw [e, gH] at hb; cases hb
        dsimp only at hj; rw [hf] at hj
        simp only [getJmps, List.mem_singleton] at hj; rw [hj]
        exact Or.inr hto
      · exact hk.elim
    · rw [gL] at hb; cases hb
      simp only [getJmps, List.mem_singleton] at hj; rw [hj]
      exact Or.inl ⟨by show g.bo ≤ first; omega, Fin.2⟩
    · rw [gO k (by omega) (by omega)] at hb
      rcases TF.e k b j k6 hk.2 hb hj with h | h | h
      · exact Or.inl ⟨by omega, h.2⟩
      · exact Or.inr (by rw [h, ltE]; rfl)
      · exact Or.inl ⟨by omega, by omega⟩
    · have := Thru.one (F := fun _ => False) (j := ht) gH (by show ht ∈ getJmps hed.fin; rw [hf]; simp [getJmps])
      rw [hto] at this; exact this
    · rcases TF.r k k6 hk.2 with e | t
      · rw [e]; exact Tfirst
      · exact liftT k t
    · rcases TF.x with e | t
      · rw [ltE] at e
        have e' : first = s.plain := e
        omega
      · have := liftT _ t; rw [ltE] at this; exact this


#check @Thru.reg
#check @Thru.mono
#check @Thru.trans
#check @softSese_keep
#check @FSeg.nil
#check @FSeg.mono
#check @FSeg.seq
#check @monoTryLoop_seg
#check @softTry_seg
#check @softFlagLoop_seg
#check @tryFold_seg
#check @softTriesP_pair
#check @softPes_seg
#check @softEmit_sese

end Raw
end SkaModel
end Formalization
