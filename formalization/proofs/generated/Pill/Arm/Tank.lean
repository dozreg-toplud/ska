module

public import core.Nock

/-
A part of the pill as Lean definitions: the files of `Nouns/` hold its large nouns, the files of `Arm/` its named
arms (proofs/generated/tools/pill.md, section 3).  Written by the script proofs/generated/tools/pill2lean.py from
pill/steel.pill; do not edit.
-/

/-! The nouns are public and their bodies are not exposed: a file sees the
Nock of an arm only through `import all`, which the arm's own theorem file
does, so a change to the Nock rechecks that file and nothing above it. -/

set_option maxRecDepth 100000

namespace Formalization
namespace Pill

open Nock

public abbrev tank.axis : Nat := 48894

public def tank.h5e9525cb11dc : Noun := C (A 0) (A 6)
public def tank.h42ad67a7e104 : Noun := C (A 1) (A 0x6661656c)
public def tank.h7e3da6a580d3 : Noun := C (A 0) (A 12)
public def tank.ha0cd64e14da6 : Noun := C (A 0) (A 0)
public def tank.h3ce084e0430d : Noun := C (A 0) (A 7)
public def tank.h6dc3efe67260 : Noun := C (A 0) (A 1)
public def tank.h5fb3ec8504fb : Noun := C (A 9) (C (A 48892) tank.h6dc3efe67260)
public def tank.h9d5312e12a2d : Noun := C (A 0) (A 2)
public def tank.h7865ab4ea226 : Noun := C (A 1) (A 0x6d6c6170)
public def tank.hdcffa01abc8b : Noun := C (A 0) (A 3)
public def tank.h4380547a03f0 : Noun := C (A 7) (C tank.hdcffa01abc8b tank.h5fb3ec8504fb)
public def tank.h29904f7fe92d : Noun := C tank.h4380547a03f0 (C tank.h4380547a03f0 tank.h4380547a03f0)
public def tank.h718d5d81c994 : Noun := C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 58))) tank.h9d5312e12a2d)))
public def tank.hc32f26a52696 : Noun := C (A 8) (C (C (A 7) (C tank.h3ce084e0430d (C (A 8) (C (C (A 9) (C (A 1407) tank.hdcffa01abc8b)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C tank.hdcffa01abc8b (C (A 9) (C (A 48894) tank.h6dc3efe67260))))) tank.h9d5312e12a2d)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 59))) tank.h9d5312e12a2d)))))
public def tank.hf1e61b37b746 : Noun := C (A 1) (A 0x65736f72)
public def tank.h0c47e6a1c2cd : Noun := C (A 0) (A 14)
public def tank.battery : Noun := C (A 8) (C (C (A 6) (C (C (A 3) tank.h5e9525cb11dc) (C (C (A 6) (C (C (A 5) (C tank.h42ad67a7e104 tank.h7e3da6a580d3)) (C (C (C (A 6) (C (C (A 5) (C tank.h7e3da6a580d3 tank.h42ad67a7e104)) (C tank.h42ad67a7e104 tank.ha0cd64e14da6))) (C (A 8) (C (C (A 7) (C tank.h3ce084e0430d tank.h5fb3ec8504fb)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 29))) tank.h9d5312e12a2d))))))) (C (A 6) (C (C (A 5) (C tank.h7865ab4ea226 tank.h7e3da6a580d3)) (C (C (C (A 6) (C (C (A 5) (C tank.h7e3da6a580d3 tank.h7865ab4ea226)) (C tank.h7865ab4ea226 tank.ha0cd64e14da6))) (C (C (A 8) (C (C (A 7) (C tank.h3ce084e0430d (C (A 8) (C (C (A 9) (C (A 84) tank.hdcffa01abc8b)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C tank.h4380547a03f0 tank.h29904f7fe92d)) tank.h9d5312e12a2d)))))))) tank.h718d5d81c994)) tank.hc32f26a52696)) (C (C (A 6) (C (C (A 5) (C tank.h7e3da6a580d3 tank.hf1e61b37b746)) (C tank.hf1e61b37b746 tank.ha0cd64e14da6))) (C (C (A 8) (C (C (A 7) (C tank.h3ce084e0430d (C (A 8) (C (C (A 9) (C (A 682) tank.hdcffa01abc8b)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) tank.h29904f7fe92d) tank.h9d5312e12a2d)))))))) tank.h718d5d81c994)) tank.hc32f26a52696)))))))) (C (A 8) (C (C (A 7) (C tank.h3ce084e0430d (C (A 9) (C (A 0x2fbfc) tank.h6dc3efe67260)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) tank.h0c47e6a1c2cd) tank.h9d5312e12a2d))))))))) (C (A 8) (C (C (A 5) (C tank.h0c47e6a1c2cd tank.h9d5312e12a2d)) tank.h5e9525cb11dc)))
public def tank.arm : Noun := C (A 8) (C (C (A 1) (C (A 0x6661656c) (A 0))) (C (C (A 1) tank.battery) (C (A 0) (A 1))))

end Pill
end Formalization
