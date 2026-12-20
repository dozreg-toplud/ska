import lemmas.Run.Model.Ska.SccLoopSoftTry

/-! # `+soft-emit` for a call none of whose parts is walked (a PROOF DEVICE, not a model)

Track RL2 (Fable 5.2, 2026-12-20), the relink of the Hoon round of 2026-12-20.

The round changed the cold path of `+soft-cons` (Hoon 5818): a part handed on to the fall of a soft call is walked
along the callee's need where the need below it has a part with nothing in it (`softWalkM`), by blocks emitted
in front of the block `fail`.  The model is `softConsM` / `softEmit` of `lemmas/Run/Model/Ska`.

Where no part is walked the text of `softEmit` is the text before the round.  That text is kept here under the
names `softConsO`, `softEmitMeanO`, `softEmitO`: the one-call laws of (SOFT-EMIT) (`RunSoftEmitCons.lean` to
`RunSoftSubj.lean`) are proved of it, and `soft_emit_one` (`RunSoftDone.lean`) uses them where `softEmit` gives
what `softEmitO` gives.  Where it does not (a walk is emitted) the one-call law is the named hypothesis
`WalkLaw` there (debt (WALK-LAW) of the track's report), until the laws are ported to the walk.

Nothing here is compared with the compiler: the model of the Hoon is `softEmit`. -/

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]

/-- `softConsM` with no walk: every part of `tom` is handed on whole. -/
def softConsO (tom : List (Nat × Nat)) : Need → Nat → Sock → CM Map (List Pole × Nat)
  | ned, axe, k => match tom.lookup axe with
    | some r => pure ([], r)
    | none => match ned with
      | Need.this r => pure ([], r)
      | Need.both r _ _ => pure ([], r)
      | Need.none => do
        let r ← re
        match k with
        | Sock.mk _ d => pure ([Pole.imm d r], r)
        | Sock.void => crashM
      -- `%lax-in-a-shape`: the need of a callee holds no `%lax`
      | Need.lax _ _ _ _ => crashM
      | Need.pair h t => do
        let (oh, rh) ← softConsO tom h (Hoon.pegF axe 2) (So.hed k)
        let (ot, rt) ← softConsO tom t (Hoon.pegF axe 3) (So.tel k)
        let r ← re
        pure (oh ++ ot ++ [Pole.con rh rt r], r)

/-- `softEmitMean` with no walk in front of `fail`. -/
def softEmitMeanO (aux : Option (Nat × Noun)) (out plain : Nat) (flag : Nat → CM Map Nat)
    (kon : List Pole) (rub : Nat) : CM Map Unit :=
  match aux with
  | Option.none => crashM
  | some (epil, body) => do
    let rum ← re
    let join ← emit ⟨[rum], [], Termin.hop (jmp0 out)⟩
    let fail ← emit ⟨[], kon ++ [Pole.hdp Tag.mean rub body], Termin.hop ⟨[some rub], join⟩⟩
    let pla ← blobAt plain
    if pla.par ≠ [] ∨ (hopJmp pla.fin).map (·.args) ≠ some [] then crashM else do
    emir plain ⟨[], pla.body, Termin.hop ⟨[Option.none], join⟩⟩
    let f ← flag fail
    let epi ← blobAt epil
    if epi.par ≠ [] ∨ hopJmp epi.fin = Option.none then crashM else do
    let epa ← emit epi
    let epb ← emit ⟨[], [Pole.hde Tag.mean rum body], epi.fin⟩
    emir epil ⟨[], [], Termin.brz f (jmp0 epa) (jmp0 epb)⟩

/-- `softEmit` with `softConsO`: no walk in front of `fail`. -/
def softEmitO [HoonMapKeys Map] (o : Nat) (s : SoftCall) : CM Map Unit :=
  if s.req = [] then pure () else
  match softAxes s.ned 1 [] with
  | Option.none => crashM
  | some axs => do
  let (opsC, topsC) ← softCutsM axs s.sur s.b.less s.req.reverse [] [] ([], [])
  -- one noun for each node of the callee's subject
  if !(tagsOnce (topsC.map fun e => e.1)) then crashM else do
  let ops := opsC ++ softMoves topsC
  let tries := softTriesP topsC
  let (hed, ht) ← hopOf s.head true
  let ops := hed.body ++ ops
  if tries = [] then emir s.head ⟨[], ops, hed.fin⟩ else do
  let (_, lt) ← hopOf s.last false
  let tom := (topsC.map fun (q, r, _) => (q, r)).reverse
  let (kon, rub) ← softConsO tom s.ned 1 s.b.less
  if s.kin = 2 then softEmitMeanO s.aux s.out s.plain (fun fail => softFlag s ops tries ht lt fail) kon rub else do
  let pes ← (if s.kin = 1 then emit ⟨[], [], jumpOpR s.b s.rin (some rub) []⟩
    else if s.kin = 0 then do
      let proOpt ← re
      let proPes ← re
      let merged ← re
      let merge ← emit ⟨[merged], [Pole.mov merged s.pro], Termin.hop (jmp0 s.out)⟩
      emir s.plain ⟨[], [match s.key with
          | some k => Pole.cam s.b (flattenNeed s.ned) proOpt k
          | Option.none => callOpR s.b s.rin Option.none Option.none (flattenNeed s.ned) proOpt],
        Termin.hop ⟨[some proOpt], merge⟩⟩
      emit ⟨[], [match s.key with
          | some k => Pole.csm s.b rub proPes k
          | Option.none => callOpR s.b s.rin Option.none (some rub) [] proPes],
        Termin.hop ⟨[some proPes], merge⟩⟩
    else crashM : CM Map Nat)
  let fail ← emit ⟨[], kon, Termin.hop (jmp0 pes)⟩
  let dfn := (tries.map fun (_, _, n) => flattenNeed n).flatten
  let g ← get
  match softFreeF g.blocks s.last dfn (softFuel g.blocks) [o] [] with
  | none => crashM
  | some false => do
    let _ ← softFlag s ops tries ht lt fail
    pure ()
  | some true => do
    let first ← tries.foldlM (fun nxt (_, r, n) => monoTryCall n nxt r fail) lt.there
    emir s.head ⟨[], ops, hed.fin⟩
    emir s.last ⟨[], [], Termin.hop (jmp0 first)⟩

end Comp
end SkaModel
end Formalization
