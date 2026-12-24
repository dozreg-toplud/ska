import lemmas.Bwd.BwdHyb

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # (BWD), part thirteen: `ArgsDet` is a theorem (track BWD, run one, 2026-12-22)

`ArgsDet` (`BwdDef.lean`: of two subjects that fit the bell and split alike by its need, where the reference
returns on one it returns on the other, blur-equal) was a named premise of the hybrid (`hybL_exact`).  It follows
from (NEED-DET) in its two directions (`NeedDet`, `NeedDetT`): two subjects that fit one sock and split alike by a
need have ONE rebuilt subject in common (`canon`: at a leaf that the need does not have, the data of the sock;
`Reb` allows it there), so the reference goes from the first subject to the common one (`NeedDet`) and from the
common one to the second (`NeedDetT`).

* `canon`, `reb_canon`, `canon_split`: the common rebuilt subject.
* `argsDet_of_needDet`: `NeedDet → NeedDetT → ArgsDet`.
* `finBwd_of_exactN`, `finMonoBwd_of_exactN`: `finBwd_of_exact` without the premise `ArgsDet`. -/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck

variable {gul : Noun}

/-- The subject rebuilt for a need under a sock with the data of the sock at every leaf that the need does not
have. -/
def canon : NeedOrd → Sock → Noun → Noun
  | NeedOrd.none, Sock.mk _ d, _ => d
  | NeedOrd.none, Sock.void, x => x
  | NeedOrd.pair p q, k, Noun.cell a b => C (canon p (So.hed k) a) (canon q (So.tel k) b)
  | NeedOrd.pair _ _, _, Noun.atom a => Noun.atom a
  | NeedOrd.this, _, x => x
  | NeedOrd.both _ _, _, x => x
  | NeedOrd.lax _ _, _, x => x

/-- It is a subject that `+soft-cons` may rebuild. -/
theorem reb_canon : ∀ (nd : NeedOrd) (k : Sock) (x : Noun), Reb nd k x (canon nd k x)
  | NeedOrd.none, Sock.mk c d, _ => Or.inr ⟨c, d, rfl, rfl⟩
  | NeedOrd.none, Sock.void, _ => Or.inl rfl
  | NeedOrd.pair p q, k, Noun.cell a b => Or.inr ⟨_, _, rfl, reb_canon p (So.hed k) a, reb_canon q (So.tel k) b⟩
  | NeedOrd.pair _ _, _, Noun.atom _ => rfl
  | NeedOrd.this, _, _ => rfl
  | NeedOrd.both _ _, _, _ => rfl
  | NeedOrd.lax _ _, _, _ => rfl

/-- The number of arguments of a need. -/
def nlen : NeedOrd → Nat
  | NeedOrd.none => 0
  | NeedOrd.this => 1
  | NeedOrd.pair p q => nlen p + nlen q
  | NeedOrd.both p q => 1 + (nlen p + nlen q)
  | NeedOrd.lax _ _ => 0

theorem split_len : ∀ (nd : NeedOrd) (x : Noun) (v : List Noun), split nd x = some v → v.length = nlen nd
  | NeedOrd.none, _, v, h => by
    have e : some [] = some v := h
    cases e; rfl
  | NeedOrd.this, x, v, h => by
    have e : some [x] = some v := h
    cases e; rfl
  | NeedOrd.pair p q, Noun.cell a b, v, h => by
    have h' : (split p a).bind (fun va => (split q b).bind fun vb => some (va ++ vb)) = some v := h
    cases ha : split p a with
    | none => rw [ha] at h'; cases h'
    | some va =>
      cases hb : split q b with
      | none => rw [ha, hb] at h'; cases h'
      | some vb =>
        rw [ha, hb] at h'
        cases h'
        rw [List.length_append, split_len p a va ha, split_len q b vb hb]; rfl
  | NeedOrd.both p q, Noun.cell a b, v, h => by
    have h' : (split p a).bind (fun va => (split q b).bind fun vb => some (C a b :: (va ++ vb))) = some v := h
    cases ha : split p a with
    | none => rw [ha] at h'; cases h'
    | some va =>
      cases hb : split q b with
      | none => rw [ha, hb] at h'; cases h'
      | some vb =>
        rw [ha, hb] at h'
        cases h'
        rw [List.length_cons, List.length_append, split_len p a va ha, split_len q b vb hb]
        show nlen p + nlen q + 1 = 1 + (nlen p + nlen q)
        omega
  | NeedOrd.pair _ _, Noun.atom _, _, h => by cases h
  | NeedOrd.both _ _, Noun.atom _, _, h => by cases h
  | NeedOrd.lax _ _, _, _, h => by cases h

/-- **Two subjects that fit one sock and split alike by a need have the same rebuilt subject.** -/
theorem canon_split : ∀ (nd : NeedOrd) (k : Sock) (x x' : Noun) (vals : List Noun),
    SkaModel.Fits k x → SkaModel.Fits k x' → split nd x = some vals → split nd x' = some vals →
    canon nd k x = canon nd k x'
  | NeedOrd.none, Sock.mk _ _, _, _, _, _, _, _, _ => rfl
  | NeedOrd.none, Sock.void, _, _, _, hx, _, _, _ => hx.elim
  | NeedOrd.this, _, x, x', vals, _, _, h, h' => by
    have e : some [x] = some vals := h
    have e' : some [x'] = some vals := h'
    cases e; cases e'; rfl
  | NeedOrd.pair p q, k, Noun.cell a b, Noun.cell a' b', vals, hx, hx', h, h' => by
    obtain ⟨fa, fb⟩ := fits_hed_tel hx
    obtain ⟨fa', fb'⟩ := fits_hed_tel hx'
    have h1 : (split p a).bind (fun va => (split q b).bind fun vb => some (va ++ vb)) = some vals := h
    have h2 : (split p a').bind (fun va => (split q b').bind fun vb => some (va ++ vb)) = some vals := h'
    cases ha : split p a with
    | none => rw [ha] at h1; cases h1
    | some va =>
      cases hb : split q b with
      | none => rw [ha, hb] at h1; cases h1
      | some vb =>
        rw [ha, hb] at h1
        cases h1
        cases ha' : split p a' with
        | none => rw [ha'] at h2; cases h2
        | some va' =>
          cases hb' : split q b' with
          | none => rw [ha', hb'] at h2; cases h2
          | some vb' =>
            rw [ha', hb'] at h2
            have e : va' ++ vb' = va ++ vb := Option.some.inj h2
            have hl : va'.length = va.length := by rw [split_len p a' va' ha', split_len p a va ha]
            obtain ⟨e1, e2⟩ := List.append_inj e hl
            subst e1; subst e2
            show C (canon p (So.hed k) a) (canon q (So.tel k) b) = C (canon p (So.hed k) a') (canon q (So.tel k) b')
            rw [canon_split p (So.hed k) a a' _ fa fa' ha ha', canon_split q (So.tel k) b b' _ fb fb' hb hb']
  | NeedOrd.both p q, _, Noun.cell a b, Noun.cell a' b', vals, _, _, h, h' => by
    have h1 : (split p a).bind (fun va => (split q b).bind fun vb => some (C a b :: (va ++ vb))) = some vals := h
    have h2 : (split p a').bind (fun va => (split q b').bind fun vb => some (C a' b' :: (va ++ vb))) = some vals :=
      h'
    cases ha : split p a with
    | none => rw [ha] at h1; cases h1
    | some va =>
      cases hb : split q b with
      | none => rw [ha, hb] at h1; cases h1
      | some vb =>
        rw [ha, hb] at h1
        cases h1
        cases ha' : split p a' with
        | none => rw [ha'] at h2; cases h2
        | some va' =>
          cases hb' : split q b' with
          | none => rw [ha', hb'] at h2; cases h2
          | some vb' =>
            rw [ha', hb'] at h2
            have e : C a' b' :: (va' ++ vb') = C a b :: (va ++ vb) := Option.some.inj h2
            exact (List.cons.inj e).1.symm
  | NeedOrd.pair _ _, _, Noun.atom _, _, _, _, _, h, _ => by cases h
  | NeedOrd.pair _ _, _, Noun.cell _ _, Noun.atom _, _, _, _, _, h' => by cases h'
  | NeedOrd.both _ _, _, Noun.atom _, _, _, _, _, h, _ => by cases h
  | NeedOrd.both _ _, _, Noun.cell _ _, Noun.atom _, _, _, _, _, h' => by cases h'
  | NeedOrd.lax _ _, _, _, _, _, _, _, h, _ => by cases h

/-- **`ArgsDet` from (NEED-DET) in its two directions.** -/
theorem argsDet_of_needDet {code : Bell → Option Nomm} {need : Bell → Option NeedOrd}
    (h1 : NeedDet (gul := gul) code need) (h2 : NeedDetT (gul := gul) code need) : ArgsDet (gul := gul) code need := by
  intro b nm x y vals t m r hcb hx hy hsx hsy hr
  cases hn : need b with
  | none => rw [hn] at hsx; cases hsx
  | some nd =>
    rw [hn] at hsx hsy
    have hsx' : split nd x = some vals := hsx
    have hsy' : split nd y = some vals := hsy
    have ec := canon_split nd b.less x y vals hx hy hsx' hsy'
    obtain ⟨r1, hr1, hb1⟩ := h1 b nm nd x (canon nd b.less x) t m r hcb hn hx (reb_canon nd b.less x) hr
    have hyr : Reb nd b.less y (canon nd b.less x) := by rw [ec]; exact reb_canon nd b.less y
    obtain ⟨m', hm'⟩ := h2 b nm nd y (canon nd b.less x) t m hcb hn hy hyr (by rw [hr1]; rfl)
    obtain ⟨r2, hr2⟩ := Option.isSome_iff_exists.1 hm'
    obtain ⟨r3, hr3, hb3⟩ := h1 b nm nd y (canon nd b.less x) t m' r2 hcb hn hy hyr hr2
    have e13 : r1 = r3 := nommF_det code gul hr1 hr3
    refine ⟨m', r2, hr2, ?_⟩
    rw [← hb3, ← e13, hb1]

/-- `finBwd_of_exact` with `ArgsDet` derived. -/
theorem finBwd_of_exactN {need : Bell → Option NeedOrd} {code : Bell → Option Nomm} {b : Bell} {nm : Nomm}
    {str : Straight TM} (h1 : NeedDet (gul := gul) code need) (h2 : NeedDetT (gul := gul) code need) (h : FinBwdX (gul := gul) need code b nm str) :
    FinBwd (gul := gul) need code b nm str :=
  finBwd_of_exact (gul := gul) h1 h2 (argsDet_of_needDet h1 h2) h

/-- `finMonoBwd_of_exact` with `ArgsDet` derived. -/
theorem finMonoBwd_of_exactN {need : Bell → Option NeedOrd} {code : Bell → Option Nomm} {nm : Nomm}
    {str : Straight TM} (h1 : NeedDet (gul := gul) code need) (h2 : NeedDetT (gul := gul) code need) (h : FinMonoBwdX (gul := gul) need code nm str) :
    FinMonoBwd (gul := gul) need code nm str :=
  finMonoBwd_of_exact (gul := gul) h1 h2 (argsDet_of_needDet h1 h2) h

end Formalization.SkaModel.RunSpec

open Formalization.SkaModel.RunSpec in
#print axioms argsDet_of_needDet
open Formalization.SkaModel.RunSpec in
#print axioms finBwd_of_exactN
