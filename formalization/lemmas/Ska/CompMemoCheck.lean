import lemmas.Ska.CompRingCheck

/-!
# The direct call with a memo key against the real compiler (generated)

Written by `tools/gen/ringcheck.py memo` from the output of `tools/hoon/memodump.hoon` (track K,
README Gaps 19 (h), 2026-11-30); do not edit by hand.

Every `~+` whose hint is safe and known becomes in `+fol-loop` the direct call `[2 [0 1] [1 f] [~ b
[~ k]]]`, `k` the hint's value.  The roots, on an unknown subject `[| 0]`: `ma` `~+` (key `0`) at
the top, `mn` under `%4`, `mc` in the head of a cons (key `7`), `mb` in a branch of a `%6`, `mp` as
its test, `mt` on a callee that reads two parts; `mk`, `mj`, `ms`, `mu` the same with the CELL key
`[5 6]` (persistent memoization: `b-ned` is `this`, the op is `%csm`).

For each root, `ringMono` (`finishLUCMR` on the dumped nomm) against the raw blocks of
`+compiled-mono` (`%cam` / `%csm` in the optimistic and `%csm` in the pessimistic call block),
`ringNary` (`finishLFCR` on the dumped inlined nomm, the dumped need and cape) against those of
`+compiled-nary`, and for every callee its n-ary code against `nary.cache`.  The environment:
`envRing` of each callee's dumped need, with no ring (`.noRing`).  At each root `ringEraseMono` is
FALSE: the plain model `finishLUCM` (`callDM`, `callL`) has no memo-key case, so `RingEraseU`
fails at a memo-keyed nomm.
-/

set_option linter.unusedSectionVars false
set_option maxRecDepth 4000

namespace Formalization
namespace SkaModel
namespace Comp

open Nock

/-- The environment of `ma`. -/
def env_ma : CallEnv := (envRing [((C (C (A 1) (A 0)) (C (A 4) (C (A 0) (A 1)))), (C (A 1936287860) (A 0)), (A 0))]).noRing

/-- The nomm of `ma`. -/
def nomm_ma : Nomm := (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (C (A 4) (C (A 0) (A 1)))) (some (bellN (C (C (A 1) (A 0)) (C (A 4) (C (A 0) (A 1)))), (some (A 0)))))

/-- The inlined nomm of `ma` (`inl.cache`). -/
def inl_ma : Nomm := (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (C (A 4) (C (A 0) (A 1)))) (some (bellN (C (C (A 1) (A 0)) (C (A 4) (C (A 0) (A 1)))), (some (A 0)))))

/- `ma`, the whole-subject code (`+compiled-mono`). -/
#guard ringMono env_ma nomm_ma 7 ==
  some ((C (A 1936287860) (A 0)), 1,
    [(C (A 0) (C (A 0) (C (C (C (A 7761773) (C (A 0) (A 5))) (A 0)) (C (A 7368552) (C (A 0) (A 6)))))),
    (C (A 1) (C (A 0) (C (A 0) (C (A 7237476) (A 2))))),
    (C (A 2) (C (A 0) (C (C (C (A 7761773) (C (A 3) (A 2))) (A 0)) (C (A 7368552) (C (A 0) (A 1)))))),
    (C (A 3) (C (C (A 4) (A 0)) (C (C (C (A 7761773) (C (A 4) (A 3))) (A 0)) (C (A 7368552) (C (A 0) (A 2)))))),
    (C (A 4) (C (A 0) (C (C (C (A 7168355) (C (C (C (A 1) (A 0)) (C (A 4) (C (A 0) (A 1)))) (C (C (A 1) (A 0)) (C (A 6) (A 0))))) (A 0)) (C (A 7368552) (C (C (C (A 0) (A 6)) (A 0)) (A 3)))))),
    (C (A 5) (C (A 0) (C (C (C (A 7172963) (C (C (C (A 1) (A 0)) (C (A 4) (C (A 0) (A 1)))) (C (A 5) (C (A 7) (A 0))))) (A 0)) (C (A 7368552) (C (C (C (A 0) (A 7)) (A 0)) (A 3)))))),
    (C (A 6) (C (A 0) (C (C (C (A 7761773) (C (A 5) (A 1))) (A 0)) (C (A 7368552) (C (A 0) (A 4))))))])

#guard !ringEraseMono env_ma nomm_ma 7

/- `ma`, the n-ary code (`+compiled-nary`). -/
#guard ringNary env_ma inl_ma (C (A 1936287860) (A 0)) (C (A 1) (A 0)) 4 ==
  some ((C (A 1936287860) (A 0)), 1,
    [(C (A 0) (C (A 0) (C (C (C (A 7761773) (C (A 0) (A 1))) (A 0)) (C (A 7368552) (C (A 0) (A 3)))))),
    (C (A 1) (C (A 0) (C (A 0) (C (A 7237476) (A 2))))),
    (C (A 2) (C (A 0) (C (C (C (A 7761773) (C (A 3) (A 2))) (A 0)) (C (A 7368552) (C (A 0) (A 1)))))),
    (C (A 3) (C (A 0) (C (C (C (A 7168355) (C (C (C (A 1) (A 0)) (C (A 4) (C (A 0) (A 1)))) (C (C (A 1) (A 0)) (C (A 3) (A 0))))) (A 0)) (C (A 7368552) (C (A 0) (A 2))))))])

#guard !ringEraseNary env_ma inl_ma (C (A 1936287860) (A 0)) (C (A 1) (A 0)) 4

/- `ma`, the n-ary code of its callee 0 (`nary.cache`, from its `inl.cache` nomm). -/
#guard ringNary env_ma (Nomm.n4 (Nomm.n0 1)) (C (A 1936287860) (A 0)) (C (A 1) (A 0)) 1 ==
  some ((C (A 1936287860) (A 0)), 1,
    [(C (A 0) (C (A 0) (C (C (C (A 7761773) (C (A 0) (A 2))) (C (C (A 6516329) (C (A 2) (A 1))) (A 0))) (C (A 7237476) (A 1)))))])

#guard ringEraseNary env_ma (Nomm.n4 (Nomm.n0 1)) (C (A 1936287860) (A 0)) (C (A 1) (A 0)) 1

/-- The environment of `mn`. -/
def env_mn : CallEnv := (envRing [((C (C (A 1) (A 0)) (C (A 4) (C (A 0) (A 1)))), (C (A 1936287860) (A 0)), (A 0))]).noRing

/-- The nomm of `mn`. -/
def nomm_mn : Nomm := (Nomm.n4 (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (C (A 4) (C (A 0) (A 1)))) (some (bellN (C (C (A 1) (A 0)) (C (A 4) (C (A 0) (A 1)))), (some (A 0))))))

/-- The inlined nomm of `mn` (`inl.cache`). -/
def inl_mn : Nomm := (Nomm.n4 (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (C (A 4) (C (A 0) (A 1)))) (some (bellN (C (C (A 1) (A 0)) (C (A 4) (C (A 0) (A 1)))), (some (A 0))))))

/- `mn`, the whole-subject code (`+compiled-mono`). -/
#guard ringMono env_mn nomm_mn 7 ==
  some ((C (A 1936287860) (A 0)), 1,
    [(C (A 0) (C (A 0) (C (C (C (A 7761773) (C (A 0) (A 6))) (A 0)) (C (A 7368552) (C (A 0) (A 6)))))),
    (C (A 1) (C (A 0) (C (C (C (A 6516329) (C (A 2) (A 1))) (A 0)) (C (A 7237476) (A 1))))),
    (C (A 2) (C (A 0) (C (C (C (A 7761773) (C (A 4) (A 2))) (A 0)) (C (A 7368552) (C (A 0) (A 1)))))),
    (C (A 3) (C (C (A 5) (A 0)) (C (C (C (A 7761773) (C (A 5) (A 4))) (A 0)) (C (A 7368552) (C (A 0) (A 2)))))),
    (C (A 4) (C (A 0) (C (C (C (A 7168355) (C (C (C (A 1) (A 0)) (C (A 4) (C (A 0) (A 1)))) (C (C (A 3) (A 0)) (C (A 7) (A 0))))) (A 0)) (C (A 7368552) (C (C (C (A 0) (A 7)) (A 0)) (A 3)))))),
    (C (A 5) (C (A 0) (C (C (C (A 7172963) (C (C (C (A 1) (A 0)) (C (A 4) (C (A 0) (A 1)))) (C (A 6) (C (A 8) (A 0))))) (A 0)) (C (A 7368552) (C (C (C (A 0) (A 8)) (A 0)) (A 3)))))),
    (C (A 6) (C (A 0) (C (C (C (A 7761773) (C (A 6) (A 3))) (A 0)) (C (A 7368552) (C (A 0) (A 4))))))])

#guard !ringEraseMono env_mn nomm_mn 7

/- `mn`, the n-ary code (`+compiled-nary`). -/
#guard ringNary env_mn inl_mn (C (A 1936287860) (A 0)) (C (A 1) (A 0)) 4 ==
  some ((C (A 1936287860) (A 0)), 1,
    [(C (A 0) (C (A 0) (C (C (C (A 7761773) (C (A 0) (A 3))) (A 0)) (C (A 7368552) (C (A 0) (A 3)))))),
    (C (A 1) (C (A 0) (C (C (C (A 6516329) (C (A 2) (A 1))) (A 0)) (C (A 7237476) (A 1))))),
    (C (A 2) (C (A 0) (C (C (C (A 7761773) (C (A 4) (A 2))) (A 0)) (C (A 7368552) (C (A 0) (A 1)))))),
    (C (A 3) (C (A 0) (C (C (C (A 7168355) (C (C (C (A 1) (A 0)) (C (A 4) (C (A 0) (A 1)))) (C (C (A 3) (A 0)) (C (A 4) (A 0))))) (A 0)) (C (A 7368552) (C (A 0) (A 2))))))])

#guard !ringEraseNary env_mn inl_mn (C (A 1936287860) (A 0)) (C (A 1) (A 0)) 4

/-- The environment of `mc`. -/
def env_mc : CallEnv := (envRing [((C (C (A 1) (A 0)) (C (A 4) (C (A 0) (A 1)))), (C (A 1936287860) (A 0)), (A 0))]).noRing

/-- The nomm of `mc`. -/
def nomm_mc : Nomm := (Nomm.cons (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (C (A 4) (C (A 0) (A 1)))) (some (bellN (C (C (A 1) (A 0)) (C (A 4) (C (A 0) (A 1)))), (some (A 7))))) (Nomm.n0 1))

/-- The inlined nomm of `mc` (`inl.cache`). -/
def inl_mc : Nomm := (Nomm.cons (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (C (A 4) (C (A 0) (A 1)))) (some (bellN (C (C (A 1) (A 0)) (C (A 4) (C (A 0) (A 1)))), (some (A 7))))) (Nomm.n0 1))

/- `mc`, the whole-subject code (`+compiled-mono`). -/
#guard ringMono env_mc nomm_mc 9 ==
  some ((C (A 1936287860) (A 0)), 1,
    [(C (A 0) (C (A 0) (C (C (C (A 7761773) (C (A 0) (A 7))) (A 0)) (C (A 7368552) (C (A 0) (A 8)))))),
    (C (A 1) (C (A 0) (C (A 0) (C (A 7237476) (A 1))))),
    (C (A 2) (C (A 0) (C (C (C (A 7237475) (C (A 2) (C (A 3) (A 1)))) (A 0)) (C (A 7368552) (C (A 0) (A 1)))))),
    (C (A 3) (C (A 0) (C (C (C (A 7761773) (C (A 0) (A 3))) (A 0)) (C (A 7368552) (C (A 0) (A 2)))))),
    (C (A 4) (C (A 0) (C (C (C (A 7761773) (C (A 5) (A 2))) (A 0)) (C (A 7368552) (C (A 0) (A 3)))))),
    (C (A 5) (C (C (A 6) (A 0)) (C (C (C (A 7761773) (C (A 6) (A 5))) (A 0)) (C (A 7368552) (C (A 0) (A 4)))))),
    (C (A 6) (C (A 0) (C (C (C (A 7168355) (C (C (C (A 1) (A 0)) (C (A 4) (C (A 0) (A 1)))) (C (C (A 4) (A 0)) (C (A 8) (A 7))))) (A 0)) (C (A 7368552) (C (C (C (A 0) (A 8)) (A 0)) (A 5)))))),
    (C (A 7) (C (A 0) (C (C (C (A 7172963) (C (C (C (A 1) (A 0)) (C (A 4) (C (A 0) (A 1)))) (C (A 7) (C (A 9) (A 7))))) (A 0)) (C (A 7368552) (C (C (C (A 0) (A 9)) (A 0)) (A 5)))))),
    (C (A 8) (C (A 0) (C (C (C (A 7761773) (C (A 7) (A 4))) (A 0)) (C (A 7368552) (C (A 0) (A 6))))))])

#guard !ringEraseMono env_mc nomm_mc 9

/- `mc`, the n-ary code (`+compiled-nary`). -/
#guard ringNary env_mc inl_mc (C (A 1936287860) (A 0)) (C (A 1) (A 0)) 6 ==
  some ((C (A 1936287860) (A 0)), 1,
    [(C (A 0) (C (A 0) (C (C (C (A 7761773) (C (A 0) (A 4))) (A 0)) (C (A 7368552) (C (A 0) (A 5)))))),
    (C (A 1) (C (A 0) (C (A 0) (C (A 7237476) (A 1))))),
    (C (A 2) (C (A 0) (C (C (C (A 7237475) (C (A 2) (C (A 3) (A 1)))) (A 0)) (C (A 7368552) (C (A 0) (A 1)))))),
    (C (A 3) (C (A 0) (C (C (C (A 7761773) (C (A 0) (A 3))) (A 0)) (C (A 7368552) (C (A 0) (A 2)))))),
    (C (A 4) (C (A 0) (C (C (C (A 7761773) (C (A 5) (A 2))) (A 0)) (C (A 7368552) (C (A 0) (A 3)))))),
    (C (A 5) (C (A 0) (C (C (C (A 7168355) (C (C (C (A 1) (A 0)) (C (A 4) (C (A 0) (A 1)))) (C (C (A 4) (A 0)) (C (A 5) (A 7))))) (A 0)) (C (A 7368552) (C (A 0) (A 4))))))])

#guard !ringEraseNary env_mc inl_mc (C (A 1936287860) (A 0)) (C (A 1) (A 0)) 6

/-- The environment of `mb`. -/
def env_mb : CallEnv := (envRing [((C (C (A 1) (A 0)) (C (A 0) (A 1))), (C (A 1936287860) (A 0)), (A 0))]).noRing

/-- The nomm of `mb`. -/
def nomm_mb : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n0 1) (Nomm.n1 (A 5))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (C (A 0) (A 1))) (some (bellN (C (C (A 1) (A 0)) (C (A 0) (A 1))), (some (A 0))))) (Nomm.n1 (A 0)))

/-- The inlined nomm of `mb` (`inl.cache`). -/
def inl_mb : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n0 1) (Nomm.n1 (A 5))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (C (A 0) (A 1))) (some (bellN (C (C (A 1) (A 0)) (C (A 0) (A 1))), (some (A 0))))) (Nomm.n1 (A 0)))

/- `mb`, the whole-subject code (`+compiled-mono`). -/
#guard ringMono env_mb nomm_mb 13 ==
  some ((C (A 1936287860) (A 0)), 1,
    [(C (A 0) (C (A 0) (C (C (C (A 7761773) (C (A 0) (A 9))) (A 0)) (C (A 7368552) (C (A 0) (A 12)))))),
    (C (A 1) (C (A 0) (C (C (C (A 7171433) (C (A 0) (A 1))) (A 0)) (C (A 7237476) (A 1))))),
    (C (A 2) (C (A 0) (C (A 0) (C (A 7237476) (A 3))))),
    (C (A 3) (C (A 0) (C (C (C (A 7761773) (C (A 4) (A 3))) (A 0)) (C (A 7368552) (C (A 0) (A 2)))))),
    (C (A 4) (C (C (A 5) (A 0)) (C (C (C (A 7761773) (C (A 5) (A 4))) (A 0)) (C (A 7368552) (C (A 0) (A 3)))))),
    (C (A 5) (C (A 0) (C (C (C (A 7168355) (C (C (C (A 1) (A 0)) (C (A 0) (A 1))) (C (C (A 2) (A 0)) (C (A 7) (A 0))))) (A 0)) (C (A 7368552) (C (C (C (A 0) (A 7)) (A 0)) (A 4)))))),
    (C (A 6) (C (A 0) (C (C (C (A 7172963) (C (C (C (A 1) (A 0)) (C (A 0) (A 1))) (C (A 6) (C (A 8) (A 0))))) (A 0)) (C (A 7368552) (C (C (C (A 0) (A 8)) (A 0)) (A 4)))))),
    (C (A 7) (C (A 0) (C (C (C (A 7761773) (C (A 6) (A 2))) (A 0)) (C (A 7368552) (C (A 0) (A 5)))))),
    (C (A 9) (C (A 0) (C (C (C (A 7761773) (C (A 0) (A 6))) (A 0)) (C (A 7368552) (C (A 0) (A 7)))))),
    (C (A 11) (C (A 0) (C (A 0) (C (A 7434597) (C (A 9) (C (A 10) (C (C (A 0) (A 9)) (C (A 0) (A 1))))))))),
    (C (A 12) (C (A 0) (C (C (C (A 7171433) (C (A 5) (A 10))) (A 0)) (C (A 7368552) (C (A 0) (A 11))))))])

#guard !ringEraseMono env_mb nomm_mb 13

/- `mb`, the n-ary code (`+compiled-nary`). -/
#guard ringNary env_mb inl_mb (C (A 1936287860) (A 0)) (C (A 1) (A 0)) 10 ==
  some ((C (A 1936287860) (A 0)), 1,
    [(C (A 0) (C (A 0) (C (C (C (A 7761773) (C (A 0) (A 5))) (A 0)) (C (A 7368552) (C (A 0) (A 9)))))),
    (C (A 1) (C (A 0) (C (C (C (A 7171433) (C (A 0) (A 1))) (A 0)) (C (A 7237476) (A 1))))),
    (C (A 2) (C (A 0) (C (A 0) (C (A 7237476) (A 3))))),
    (C (A 3) (C (A 0) (C (C (C (A 7761773) (C (A 4) (A 3))) (A 0)) (C (A 7368552) (C (A 0) (A 2)))))),
    (C (A 4) (C (A 0) (C (C (C (A 7168355) (C (C (C (A 1) (A 0)) (C (A 0) (A 1))) (C (C (A 2) (A 0)) (C (A 4) (A 0))))) (A 0)) (C (A 7368552) (C (A 0) (A 3)))))),
    (C (A 6) (C (A 0) (C (C (C (A 7761773) (C (A 0) (A 2))) (A 0)) (C (A 7368552) (C (A 0) (A 4)))))),
    (C (A 8) (C (A 0) (C (A 0) (C (A 7434597) (C (A 5) (C (A 6) (C (C (A 0) (A 6)) (C (A 0) (A 1))))))))),
    (C (A 9) (C (A 0) (C (C (C (A 7171433) (C (A 5) (A 6))) (A 0)) (C (A 7368552) (C (A 0) (A 8))))))])

#guard !ringEraseNary env_mb inl_mb (C (A 1936287860) (A 0)) (C (A 1) (A 0)) 10

/- `mb`, the n-ary code of its callee 0 (`nary.cache`, from its `inl.cache` nomm). -/
#guard ringNary env_mb (Nomm.n0 1) (C (A 1936287860) (A 0)) (C (A 1) (A 0)) 1 ==
  some ((C (A 1936287860) (A 0)), 1,
    [(C (A 0) (C (A 0) (C (C (C (A 7761773) (C (A 0) (A 1))) (A 0)) (C (A 7237476) (A 1)))))])

#guard ringEraseNary env_mb (Nomm.n0 1) (C (A 1936287860) (A 0)) (C (A 1) (A 0)) 1

/-- The environment of `mp`. -/
def env_mp : CallEnv := (envRing [((C (C (A 1) (A 0)) (C (A 5) (C (C (A 0) (A 1)) (C (A 1) (A 5))))), (C (A 1936287860) (A 0)), (A 0))]).noRing

/-- The nomm of `mp`. -/
def nomm_mp : Nomm := (Nomm.n6 (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (C (A 5) (C (C (A 0) (A 1)) (C (A 1) (A 5))))) (some (bellN (C (C (A 1) (A 0)) (C (A 5) (C (C (A 0) (A 1)) (C (A 1) (A 5))))), (some (A 0))))) (Nomm.n1 (A 7)) (Nomm.n1 (A 8)))

/-- The inlined nomm of `mp` (`inl.cache`). -/
def inl_mp : Nomm := (Nomm.n6 (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (C (A 5) (C (C (A 0) (A 1)) (C (A 1) (A 5))))) (some (bellN (C (C (A 1) (A 0)) (C (A 5) (C (C (A 0) (A 1)) (C (A 1) (A 5))))), (some (A 0))))) (Nomm.n1 (A 7)) (Nomm.n1 (A 8)))

/- `mp`, the whole-subject code (`+compiled-mono`). -/
#guard ringMono env_mp nomm_mp 11 ==
  some ((C (A 1936287860) (A 0)), 1,
    [(C (A 0) (C (A 0) (C (C (C (A 7761773) (C (A 0) (A 7))) (A 0)) (C (A 7368552) (C (A 0) (A 10)))))),
    (C (A 1) (C (A 0) (C (C (C (A 7171433) (C (A 8) (A 1))) (A 0)) (C (A 7237476) (A 1))))),
    (C (A 2) (C (A 0) (C (C (C (A 7171433) (C (A 7) (A 2))) (A 0)) (C (A 7237476) (A 2))))),
    (C (A 5) (C (A 0) (C (A 0) (C (A 7238242) (C (A 4) (C (C (A 0) (A 2)) (C (A 0) (A 1)))))))),
    (C (A 6) (C (A 0) (C (C (C (A 7761773) (C (A 5) (A 4))) (A 0)) (C (A 7368552) (C (A 0) (A 5)))))),
    (C (A 7) (C (C (A 6) (A 0)) (C (C (C (A 7761773) (C (A 6) (A 5))) (A 0)) (C (A 7368552) (C (A 0) (A 6)))))),
    (C (A 8) (C (A 0) (C (C (C (A 7168355) (C (C (C (A 1) (A 0)) (C (A 5) (C (C (A 0) (A 1)) (C (A 1) (A 5))))) (C (C (A 3) (A 0)) (C (A 8) (A 0))))) (A 0)) (C (A 7368552) (C (C (C (A 0) (A 8)) (A 0)) (A 7)))))),
    (C (A 9) (C (A 0) (C (C (C (A 7172963) (C (C (C (A 1) (A 0)) (C (A 5) (C (C (A 0) (A 1)) (C (A 1) (A 5))))) (C (A 7) (C (A 9) (A 0))))) (A 0)) (C (A 7368552) (C (C (C (A 0) (A 9)) (A 0)) (A 7)))))),
    (C (A 10) (C (A 0) (C (C (C (A 7761773) (C (A 7) (A 3))) (A 0)) (C (A 7368552) (C (A 0) (A 8))))))])

#guard !ringEraseMono env_mp nomm_mp 11

/- `mp`, the n-ary code (`+compiled-nary`). -/
#guard ringNary env_mp inl_mp (C (A 1936287860) (A 0)) (C (A 1) (A 0)) 8 ==
  some ((C (A 1936287860) (A 0)), 1,
    [(C (A 0) (C (A 0) (C (C (C (A 7761773) (C (A 0) (A 3))) (A 0)) (C (A 7368552) (C (A 0) (A 7)))))),
    (C (A 1) (C (A 0) (C (C (C (A 7171433) (C (A 8) (A 1))) (A 0)) (C (A 7237476) (A 1))))),
    (C (A 2) (C (A 0) (C (C (C (A 7171433) (C (A 7) (A 2))) (A 0)) (C (A 7237476) (A 2))))),
    (C (A 5) (C (A 0) (C (A 0) (C (A 7238242) (C (A 4) (C (C (A 0) (A 2)) (C (A 0) (A 1)))))))),
    (C (A 6) (C (A 0) (C (C (C (A 7761773) (C (A 5) (A 4))) (A 0)) (C (A 7368552) (C (A 0) (A 5)))))),
    (C (A 7) (C (A 0) (C (C (C (A 7168355) (C (C (C (A 1) (A 0)) (C (A 5) (C (C (A 0) (A 1)) (C (A 1) (A 5))))) (C (C (A 3) (A 0)) (C (A 5) (A 0))))) (A 0)) (C (A 7368552) (C (A 0) (A 6))))))])

#guard !ringEraseNary env_mp inl_mp (C (A 1936287860) (A 0)) (C (A 1) (A 0)) 8

/- `mp`, the n-ary code of its callee 0 (`nary.cache`, from its `inl.cache` nomm). -/
#guard ringNary env_mp (Nomm.n5 (Nomm.n0 1) (Nomm.n1 (A 5))) (C (A 1936287860) (A 0)) (C (A 1) (A 0)) 5 ==
  some ((C (A 1936287860) (A 0)), 1,
    [(C (A 0) (C (A 0) (C (C (C (A 7761773) (C (A 0) (A 1))) (A 0)) (C (A 7368552) (C (A 0) (A 4)))))),
    (C (A 1) (C (A 0) (C (C (C (A 7171433) (C (A 0) (A 3))) (A 0)) (C (A 7237476) (A 3))))),
    (C (A 2) (C (A 0) (C (C (C (A 7171433) (C (A 1) (A 4))) (A 0)) (C (A 7237476) (A 4))))),
    (C (A 3) (C (A 0) (C (A 0) (C (A 7434597) (C (A 1) (C (A 2) (C (C (A 0) (A 1)) (C (A 0) (A 2))))))))),
    (C (A 4) (C (A 0) (C (C (C (A 7171433) (C (A 5) (A 2))) (A 0)) (C (A 7368552) (C (A 0) (A 3))))))])

#guard ringEraseNary env_mp (Nomm.n5 (Nomm.n0 1) (Nomm.n1 (A 5))) (C (A 1936287860) (A 0)) (C (A 1) (A 0)) 5

/-- The environment of `mt`. -/
def env_mt : CallEnv := (envRing [((C (C (A 1) (A 0)) (C (C (A 4) (C (A 0) (A 2))) (C (A 4) (C (A 0) (A 3))))), (C (C (A 1936287860) (A 0)) (C (A 1936287860) (A 0))), (A 0))]).noRing

/-- The nomm of `mt`. -/
def nomm_mt : Nomm := (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (C (C (A 4) (C (A 0) (A 2))) (C (A 4) (C (A 0) (A 3))))) (some (bellN (C (C (A 1) (A 0)) (C (C (A 4) (C (A 0) (A 2))) (C (A 4) (C (A 0) (A 3))))), (some (A 0)))))

/-- The inlined nomm of `mt` (`inl.cache`). -/
def inl_mt : Nomm := (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (C (C (A 4) (C (A 0) (A 2))) (C (A 4) (C (A 0) (A 3))))) (some (bellN (C (C (A 1) (A 0)) (C (C (A 4) (C (A 0) (A 2))) (C (A 4) (C (A 0) (A 3))))), (some (A 0)))))

/- `mt`, the whole-subject code (`+compiled-mono`). -/
#guard ringMono env_mt nomm_mt 10 ==
  some ((C (A 1936287860) (A 0)), 1,
    [(C (A 0) (C (A 0) (C (C (C (A 7761773) (C (A 0) (A 6))) (A 0)) (C (A 7368552) (C (A 0) (A 9)))))),
    (C (A 1) (C (A 0) (C (A 0) (C (A 7237476) (A 3))))),
    (C (A 2) (C (A 0) (C (C (C (A 7761773) (C (A 4) (A 3))) (A 0)) (C (A 7368552) (C (A 0) (A 1)))))),
    (C (A 3) (C (C (A 5) (A 0)) (C (C (C (A 7761773) (C (A 5) (A 4))) (A 0)) (C (A 7368552) (C (A 0) (A 2)))))),
    (C (A 4) (C (A 0) (C (C (C (A 7168355) (C (C (C (A 1) (A 0)) (C (C (A 4) (C (A 0) (A 2))) (C (A 4) (C (A 0) (A 3))))) (C (C (A 1) (C (A 2) (A 0))) (C (A 7) (A 0))))) (A 0)) (C (A 7368552) (C (C (C (A 0) (A 7)) (A 0)) (A 3)))))),
    (C (A 5) (C (A 0) (C (C (C (A 7172963) (C (C (C (A 1) (A 0)) (C (C (A 4) (C (A 0) (A 2))) (C (A 4) (C (A 0) (A 3))))) (C (A 6) (C (A 8) (A 0))))) (A 0)) (C (A 7368552) (C (C (C (A 0) (A 8)) (A 0)) (A 3)))))),
    (C (A 6) (C (A 0) (C (C (C (A 7761773) (C (A 9) (A 2))) (A 0)) (C (A 7368552) (C (A 0) (A 4)))))),
    (C (A 7) (C (A 0) (C (C (C (A 7761773) (C (A 10) (A 1))) (A 0)) (C (A 7368552) (C (A 0) (A 6)))))),
    (C (A 8) (C (A 0) (C (C (C (A 6579560) (C (A 6) (A 10))) (C (C (A 7102836) (C (A 6) (A 9))) (A 0))) (C (A 7368552) (C (A 0) (A 7)))))),
    (C (A 9) (C (A 0) (C (A 0) (C (A 7433315) (C (A 6) (C (C (A 0) (A 8)) (C (A 0) (A 5))))))))])

#guard !ringEraseMono env_mt nomm_mt 10

/- `mt`, the n-ary code (`+compiled-nary`). -/
#guard ringNary env_mt inl_mt (C (C (A 1936287860) (A 0)) (C (A 1936287860) (A 0))) (C (A 1) (A 0)) 4 ==
  some ((C (C (A 1936287860) (A 0)) (C (A 1936287860) (A 0))), 2,
    [(C (A 0) (C (A 0) (C (C (C (A 7761773) (C (A 1) (A 3))) (C (C (A 7761773) (C (A 0) (A 2))) (A 0))) (C (A 7368552) (C (A 0) (A 3)))))),
    (C (A 1) (C (A 0) (C (A 0) (C (A 7237476) (A 4))))),
    (C (A 2) (C (A 0) (C (C (C (A 7761773) (C (A 5) (A 4))) (A 0)) (C (A 7368552) (C (A 0) (A 1)))))),
    (C (A 3) (C (A 0) (C (C (C (A 7168355) (C (C (C (A 1) (A 0)) (C (C (A 4) (C (A 0) (A 2))) (C (A 4) (C (A 0) (A 3))))) (C (C (A 2) (C (A 3) (A 0))) (C (A 5) (A 0))))) (A 0)) (C (A 7368552) (C (A 0) (A 2))))))])

#guard !ringEraseNary env_mt inl_mt (C (C (A 1936287860) (A 0)) (C (A 1936287860) (A 0))) (C (A 1) (A 0)) 4

/- `mt`, the n-ary code of its callee 0 (`nary.cache`, from its `inl.cache` nomm). -/
#guard ringNary env_mt (Nomm.cons (Nomm.n4 (Nomm.n0 2)) (Nomm.n4 (Nomm.n0 3))) (C (C (A 1936287860) (A 0)) (C (A 1936287860) (A 0))) (C (A 1) (A 0)) 5 ==
  some ((C (C (A 1936287860) (A 0)) (C (A 1936287860) (A 0))), 2,
    [(C (A 0) (C (A 0) (C (C (C (A 7761773) (C (A 1) (A 5))) (C (C (A 7761773) (C (A 0) (A 6))) (A 0))) (C (A 7368552) (C (A 0) (A 4)))))),
    (C (A 1) (C (A 0) (C (A 0) (C (A 7237476) (A 2))))),
    (C (A 2) (C (A 0) (C (C (C (A 7237475) (C (A 3) (C (A 4) (A 2)))) (A 0)) (C (A 7368552) (C (A 0) (A 1)))))),
    (C (A 3) (C (A 0) (C (C (C (A 6516329) (C (A 5) (A 4))) (A 0)) (C (A 7368552) (C (A 0) (A 2)))))),
    (C (A 4) (C (A 0) (C (C (C (A 6516329) (C (A 6) (A 3))) (A 0)) (C (A 7368552) (C (A 0) (A 3))))))])

#guard ringEraseNary env_mt (Nomm.cons (Nomm.n4 (Nomm.n0 2)) (Nomm.n4 (Nomm.n0 3))) (C (C (A 1936287860) (A 0)) (C (A 1936287860) (A 0))) (C (A 1) (A 0)) 5

/-- The environment of `mk`. -/
def env_mk : CallEnv := (envRing []).noRing

/-- The nomm of `mk`. -/
def nomm_mk : Nomm := (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (C (A 4) (C (A 0) (A 1)))) (some (bellN (C (C (A 1) (A 0)) (C (A 4) (C (A 0) (A 1)))), (some (C (A 5) (A 6))))))

/-- The inlined nomm of `mk` (`inl.cache`). -/
def inl_mk : Nomm := (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (C (A 4) (C (A 0) (A 1)))) (some (bellN (C (C (A 1) (A 0)) (C (A 4) (C (A 0) (A 1)))), (some (C (A 5) (A 6))))))

/- `mk`, the whole-subject code (`+compiled-mono`). -/
#guard ringMono env_mk nomm_mk 7 ==
  some ((C (A 1936287860) (A 0)), 1,
    [(C (A 0) (C (A 0) (C (C (C (A 7761773) (C (A 0) (A 5))) (A 0)) (C (A 7368552) (C (A 0) (A 6)))))),
    (C (A 1) (C (A 0) (C (A 0) (C (A 7237476) (A 2))))),
    (C (A 2) (C (A 0) (C (C (C (A 7761773) (C (A 3) (A 2))) (A 0)) (C (A 7368552) (C (A 0) (A 1)))))),
    (C (A 3) (C (C (A 4) (A 0)) (C (C (C (A 7761773) (C (A 4) (A 3))) (A 0)) (C (A 7368552) (C (A 0) (A 2)))))),
    (C (A 4) (C (A 0) (C (C (C (A 7172963) (C (C (C (A 1) (A 0)) (C (A 4) (C (A 0) (A 1)))) (C (A 1) (C (A 6) (C (A 5) (A 6)))))) (A 0)) (C (A 7368552) (C (C (C (A 0) (A 6)) (A 0)) (A 3)))))),
    (C (A 5) (C (A 0) (C (C (C (A 7172963) (C (C (C (A 1) (A 0)) (C (A 4) (C (A 0) (A 1)))) (C (A 5) (C (A 7) (C (A 5) (A 6)))))) (A 0)) (C (A 7368552) (C (C (C (A 0) (A 7)) (A 0)) (A 3)))))),
    (C (A 6) (C (A 0) (C (C (C (A 7761773) (C (A 5) (A 1))) (A 0)) (C (A 7368552) (C (A 0) (A 4))))))])

#guard !ringEraseMono env_mk nomm_mk 7

/- `mk`, the n-ary code (`+compiled-nary`). -/
#guard ringNary env_mk inl_mk (C (A 1936287860) (A 0)) (C (A 1) (A 0)) 4 ==
  some ((C (A 1936287860) (A 0)), 1,
    [(C (A 0) (C (A 0) (C (C (C (A 7761773) (C (A 0) (A 1))) (A 0)) (C (A 7368552) (C (A 0) (A 3)))))),
    (C (A 1) (C (A 0) (C (A 0) (C (A 7237476) (A 2))))),
    (C (A 2) (C (A 0) (C (C (C (A 7761773) (C (A 3) (A 2))) (A 0)) (C (A 7368552) (C (A 0) (A 1)))))),
    (C (A 3) (C (A 0) (C (C (C (A 7172963) (C (C (C (A 1) (A 0)) (C (A 4) (C (A 0) (A 1)))) (C (A 1) (C (A 3) (C (A 5) (A 6)))))) (A 0)) (C (A 7368552) (C (A 0) (A 2))))))])

#guard !ringEraseNary env_mk inl_mk (C (A 1936287860) (A 0)) (C (A 1) (A 0)) 4

/-- The environment of `mj`. -/
def env_mj : CallEnv := (envRing []).noRing

/-- The nomm of `mj`. -/
def nomm_mj : Nomm := (Nomm.cons (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (C (A 4) (C (A 0) (A 1)))) (some (bellN (C (C (A 1) (A 0)) (C (A 4) (C (A 0) (A 1)))), (some (C (A 5) (A 6)))))))

/-- The inlined nomm of `mj` (`inl.cache`). -/
def inl_mj : Nomm := (Nomm.cons (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (C (A 4) (C (A 0) (A 1)))) (some (bellN (C (C (A 1) (A 0)) (C (A 4) (C (A 0) (A 1)))), (some (C (A 5) (A 6)))))))

/- `mj`, the whole-subject code (`+compiled-mono`). -/
#guard ringMono env_mj nomm_mj 9 ==
  some ((C (A 1936287860) (A 0)), 1,
    [(C (A 0) (C (A 0) (C (C (C (A 7761773) (C (A 0) (A 7))) (A 0)) (C (A 7368552) (C (A 0) (A 8)))))),
    (C (A 1) (C (A 0) (C (A 0) (C (A 7237476) (A 1))))),
    (C (A 2) (C (A 0) (C (C (C (A 7237475) (C (A 2) (C (A 3) (A 1)))) (A 0)) (C (A 7368552) (C (A 0) (A 1)))))),
    (C (A 3) (C (A 0) (C (C (C (A 7761773) (C (A 0) (A 2))) (A 0)) (C (A 7368552) (C (A 0) (A 2)))))),
    (C (A 4) (C (A 0) (C (C (C (A 7761773) (C (A 5) (A 3))) (A 0)) (C (A 7368552) (C (A 0) (A 3)))))),
    (C (A 5) (C (C (A 6) (A 0)) (C (C (C (A 7761773) (C (A 6) (A 5))) (A 0)) (C (A 7368552) (C (A 0) (A 4)))))),
    (C (A 6) (C (A 0) (C (C (C (A 7172963) (C (C (C (A 1) (A 0)) (C (A 4) (C (A 0) (A 1)))) (C (A 4) (C (A 8) (C (A 5) (A 6)))))) (A 0)) (C (A 7368552) (C (C (C (A 0) (A 8)) (A 0)) (A 5)))))),
    (C (A 7) (C (A 0) (C (C (C (A 7172963) (C (C (C (A 1) (A 0)) (C (A 4) (C (A 0) (A 1)))) (C (A 7) (C (A 9) (C (A 5) (A 6)))))) (A 0)) (C (A 7368552) (C (C (C (A 0) (A 9)) (A 0)) (A 5)))))),
    (C (A 8) (C (A 0) (C (C (C (A 7761773) (C (A 7) (A 4))) (A 0)) (C (A 7368552) (C (A 0) (A 6))))))])

#guard !ringEraseMono env_mj nomm_mj 9

/- `mj`, the n-ary code (`+compiled-nary`). -/
#guard ringNary env_mj inl_mj (C (A 1936287860) (A 0)) (C (A 1) (A 0)) 6 ==
  some ((C (A 1936287860) (A 0)), 1,
    [(C (A 0) (C (A 0) (C (C (C (A 7761773) (C (A 0) (A 4))) (A 0)) (C (A 7368552) (C (A 0) (A 5)))))),
    (C (A 1) (C (A 0) (C (A 0) (C (A 7237476) (A 1))))),
    (C (A 2) (C (A 0) (C (C (C (A 7237475) (C (A 2) (C (A 3) (A 1)))) (A 0)) (C (A 7368552) (C (A 0) (A 1)))))),
    (C (A 3) (C (A 0) (C (C (C (A 7761773) (C (A 0) (A 2))) (A 0)) (C (A 7368552) (C (A 0) (A 2)))))),
    (C (A 4) (C (A 0) (C (C (C (A 7761773) (C (A 5) (A 3))) (A 0)) (C (A 7368552) (C (A 0) (A 3)))))),
    (C (A 5) (C (A 0) (C (C (C (A 7172963) (C (C (C (A 1) (A 0)) (C (A 4) (C (A 0) (A 1)))) (C (A 4) (C (A 5) (C (A 5) (A 6)))))) (A 0)) (C (A 7368552) (C (A 0) (A 4))))))])

#guard !ringEraseNary env_mj inl_mj (C (A 1936287860) (A 0)) (C (A 1) (A 0)) 6

/-- The environment of `ms`. -/
def env_ms : CallEnv := (envRing []).noRing

/-- The nomm of `ms`. -/
def nomm_ms : Nomm := (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (C (C (A 4) (C (A 0) (A 2))) (C (A 4) (C (A 0) (A 3))))) (some (bellN (C (C (A 1) (A 0)) (C (C (A 4) (C (A 0) (A 2))) (C (A 4) (C (A 0) (A 3))))), (some (C (A 5) (A 6))))))

/-- The inlined nomm of `ms` (`inl.cache`). -/
def inl_ms : Nomm := (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (C (C (A 4) (C (A 0) (A 2))) (C (A 4) (C (A 0) (A 3))))) (some (bellN (C (C (A 1) (A 0)) (C (C (A 4) (C (A 0) (A 2))) (C (A 4) (C (A 0) (A 3))))), (some (C (A 5) (A 6))))))

/- `ms`, the whole-subject code (`+compiled-mono`). -/
#guard ringMono env_ms nomm_ms 7 ==
  some ((C (A 1936287860) (A 0)), 1,
    [(C (A 0) (C (A 0) (C (C (C (A 7761773) (C (A 0) (A 5))) (A 0)) (C (A 7368552) (C (A 0) (A 6)))))),
    (C (A 1) (C (A 0) (C (A 0) (C (A 7237476) (A 2))))),
    (C (A 2) (C (A 0) (C (C (C (A 7761773) (C (A 3) (A 2))) (A 0)) (C (A 7368552) (C (A 0) (A 1)))))),
    (C (A 3) (C (C (A 4) (A 0)) (C (C (C (A 7761773) (C (A 4) (A 3))) (A 0)) (C (A 7368552) (C (A 0) (A 2)))))),
    (C (A 4) (C (A 0) (C (C (C (A 7172963) (C (C (C (A 1) (A 0)) (C (C (A 4) (C (A 0) (A 2))) (C (A 4) (C (A 0) (A 3))))) (C (A 1) (C (A 6) (C (A 5) (A 6)))))) (A 0)) (C (A 7368552) (C (C (C (A 0) (A 6)) (A 0)) (A 3)))))),
    (C (A 5) (C (A 0) (C (C (C (A 7172963) (C (C (C (A 1) (A 0)) (C (C (A 4) (C (A 0) (A 2))) (C (A 4) (C (A 0) (A 3))))) (C (A 5) (C (A 7) (C (A 5) (A 6)))))) (A 0)) (C (A 7368552) (C (C (C (A 0) (A 7)) (A 0)) (A 3)))))),
    (C (A 6) (C (A 0) (C (C (C (A 7761773) (C (A 5) (A 1))) (A 0)) (C (A 7368552) (C (A 0) (A 4))))))])

#guard !ringEraseMono env_ms nomm_ms 7

/- `ms`, the n-ary code (`+compiled-nary`). -/
#guard ringNary env_ms inl_ms (C (A 1936287860) (A 0)) (C (A 1) (A 0)) 4 ==
  some ((C (A 1936287860) (A 0)), 1,
    [(C (A 0) (C (A 0) (C (C (C (A 7761773) (C (A 0) (A 1))) (A 0)) (C (A 7368552) (C (A 0) (A 3)))))),
    (C (A 1) (C (A 0) (C (A 0) (C (A 7237476) (A 2))))),
    (C (A 2) (C (A 0) (C (C (C (A 7761773) (C (A 3) (A 2))) (A 0)) (C (A 7368552) (C (A 0) (A 1)))))),
    (C (A 3) (C (A 0) (C (C (C (A 7172963) (C (C (C (A 1) (A 0)) (C (C (A 4) (C (A 0) (A 2))) (C (A 4) (C (A 0) (A 3))))) (C (A 1) (C (A 3) (C (A 5) (A 6)))))) (A 0)) (C (A 7368552) (C (A 0) (A 2))))))])

#guard !ringEraseNary env_ms inl_ms (C (A 1936287860) (A 0)) (C (A 1) (A 0)) 4

/-- The environment of `mu`. -/
def env_mu : CallEnv := (envRing []).noRing

/-- The nomm of `mu`. -/
def nomm_mu : Nomm := (Nomm.n4 (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (C (C (A 4) (C (A 0) (A 2))) (C (A 4) (C (A 0) (A 3))))) (some (bellN (C (C (A 1) (A 0)) (C (C (A 4) (C (A 0) (A 2))) (C (A 4) (C (A 0) (A 3))))), (some (C (A 5) (A 6)))))))

/-- The inlined nomm of `mu` (`inl.cache`). -/
def inl_mu : Nomm := (Nomm.n4 (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (C (C (A 4) (C (A 0) (A 2))) (C (A 4) (C (A 0) (A 3))))) (some (bellN (C (C (A 1) (A 0)) (C (C (A 4) (C (A 0) (A 2))) (C (A 4) (C (A 0) (A 3))))), (some (C (A 5) (A 6)))))))

/- `mu`, the whole-subject code (`+compiled-mono`). -/
#guard ringMono env_mu nomm_mu 7 ==
  some ((C (A 1936287860) (A 0)), 1,
    [(C (A 0) (C (A 0) (C (C (C (A 7761773) (C (A 0) (A 6))) (A 0)) (C (A 7368552) (C (A 0) (A 6)))))),
    (C (A 1) (C (A 0) (C (C (C (A 6516329) (C (A 2) (A 1))) (A 0)) (C (A 7237476) (A 1))))),
    (C (A 2) (C (A 0) (C (C (C (A 7761773) (C (A 4) (A 2))) (A 0)) (C (A 7368552) (C (A 0) (A 1)))))),
    (C (A 3) (C (C (A 5) (A 0)) (C (C (C (A 7761773) (C (A 5) (A 4))) (A 0)) (C (A 7368552) (C (A 0) (A 2)))))),
    (C (A 4) (C (A 0) (C (C (C (A 7172963) (C (C (C (A 1) (A 0)) (C (C (A 4) (C (A 0) (A 2))) (C (A 4) (C (A 0) (A 3))))) (C (A 3) (C (A 7) (C (A 5) (A 6)))))) (A 0)) (C (A 7368552) (C (C (C (A 0) (A 7)) (A 0)) (A 3)))))),
    (C (A 5) (C (A 0) (C (C (C (A 7172963) (C (C (C (A 1) (A 0)) (C (C (A 4) (C (A 0) (A 2))) (C (A 4) (C (A 0) (A 3))))) (C (A 6) (C (A 8) (C (A 5) (A 6)))))) (A 0)) (C (A 7368552) (C (C (C (A 0) (A 8)) (A 0)) (A 3)))))),
    (C (A 6) (C (A 0) (C (C (C (A 7761773) (C (A 6) (A 3))) (A 0)) (C (A 7368552) (C (A 0) (A 4))))))])

#guard !ringEraseMono env_mu nomm_mu 7

/- `mu`, the n-ary code (`+compiled-nary`). -/
#guard ringNary env_mu inl_mu (C (A 1936287860) (A 0)) (C (A 1) (A 0)) 4 ==
  some ((C (A 1936287860) (A 0)), 1,
    [(C (A 0) (C (A 0) (C (C (C (A 7761773) (C (A 0) (A 3))) (A 0)) (C (A 7368552) (C (A 0) (A 3)))))),
    (C (A 1) (C (A 0) (C (C (C (A 6516329) (C (A 2) (A 1))) (A 0)) (C (A 7237476) (A 1))))),
    (C (A 2) (C (A 0) (C (C (C (A 7761773) (C (A 4) (A 2))) (A 0)) (C (A 7368552) (C (A 0) (A 1)))))),
    (C (A 3) (C (A 0) (C (C (C (A 7172963) (C (C (C (A 1) (A 0)) (C (C (A 4) (C (A 0) (A 2))) (C (A 4) (C (A 0) (A 3))))) (C (A 3) (C (A 4) (C (A 5) (A 6)))))) (A 0)) (C (A 7368552) (C (A 0) (A 2))))))])

#guard !ringEraseNary env_mu inl_mu (C (A 1936287860) (A 0)) (C (A 1) (A 0)) 4

end Comp
end SkaModel
end Formalization
