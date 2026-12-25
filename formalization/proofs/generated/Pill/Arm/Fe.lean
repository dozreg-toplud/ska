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

public abbrev fe.axis : Nat := 670
public abbrev fe.rol.axis : Nat := 188
public abbrev fe.sit.axis : Nat := 44
public abbrev fe.sum.axis : Nat := 4

public def fe.sum.battery : Noun := C (A 8) (C (C (A 9) (C (A 44) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 36) (C (A 0) (A 63)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (A 0) (A 29)))) (C (A 0) (A 2))))))))))) (C (A 0) (A 2)))))))
public def fe.sum.arm : Noun := C (A 8) (C (C (A 1) (C (A 0) (A 0))) (C (C (A 1) fe.sum.battery) (C (A 0) (A 1))))
public def fe.h3ce084e0430d : Noun := C (A 0) (A 7)
public def fe.h554ad0debfc7 : Noun := C (A 9) (C (A 2676) fe.h3ce084e0430d)
public def fe.hdcffa01abc8b : Noun := C (A 0) (A 3)
public def fe.h0c47e6a1c2cd : Noun := C (A 0) (A 14)
public def fe.h9d5312e12a2d : Noun := C (A 0) (A 2)
public def fe.hc5808a113229 : Noun := C (A 9) (C (A 2) (C (A 10) (C (C (A 6) fe.h0c47e6a1c2cd) fe.h9d5312e12a2d)))
public def fe.sit.battery : Noun := C (A 8) (C (C (A 9) (C (A 10711) (C (A 0) (A 31)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 62)) (C (A 0) (A 14)))) (C (A 0) (A 2)))))))
public def fe.sit.arm : Noun := C (A 8) (C (C (A 1) (A 0)) (C (C (A 1) fe.sit.battery) (C (A 0) (A 1))))
public def fe.h2f8564d9a255 : Noun := C (A 1) (A 0)
public def fe.h1ab958300c61 : Noun := C (A 0) (A 63)
public def fe.h9b3b1eb3f0b9 : Noun := C (A 9) (C (A 79) fe.h1ab958300c61)
public def fe.h4bef61d1a9a5 : Noun := C (A 9) (C (A 2398) fe.h1ab958300c61)
public def fe.h10a8643b3502 : Noun := C (A 7) (C fe.hdcffa01abc8b (C (A 9) (C (A 10) fe.h3ce084e0430d)))
public def fe.h89a4bb1fe7d1 : Noun := C (A 9) (C (A 44) fe.h3ce084e0430d)
public def fe.h44bf97f8ba54 : Noun := C (A 8) (C fe.h89a4bb1fe7d1 fe.hc5808a113229)
public def fe.h6dc3efe67260 : Noun := C (A 0) (A 1)
public def fe.ha0cd64e14da6 : Noun := C (A 0) (A 0)
public def fe.h10250342acb9 : Noun := C (A 0) (A 255)
public def fe.h5e9525cb11dc : Noun := C (A 0) (A 6)
public def fe.h17a1f2113002 : Noun := C (A 0) (A 124)
public def fe.h5408924a85f6 : Noun := C (A 0) (A 30)
public def fe.rol.battery : Noun := C (A 8) (C (C (A 8) (C (C (A 9) (C (A 44) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 59))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 2676) (C (A 0) (A 63)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 79) (C (A 0) (A 127)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 126)) (C (A 0) (A 60)))) (C (A 0) (A 2))))))))))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 157) (C (A 0) (A 255)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 250)) (C (A 0) (A 6)))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 9) (C (A 44) (C (A 0) (A 63)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 756) (C (A 0) (A 255)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 663) (C (A 0) (A 255)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (C (A 0) (A 124)) (C (A 0) (A 2))))) (C (A 0) (A 30)))) (C (A 0) (A 2)))))))))) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 21438) (C (A 0) (A 255)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (C (A 0) (A 124)) (C (A 8) (C (C (A 9) (C (A 79) (C (A 0) (A 511)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 14)) (C (A 0) (A 6)))) (C (A 0) (A 2))))))))))) (C (A 0) (A 30)))) (C (A 0) (A 2)))))))))))) (C (A 0) (A 2))))))))))) (C (A 0) (A 2)))))))))))))
public def fe.rol.arm : Noun := C (A 8) (C (C (A 1) (C (A 0) (C (A 0) (A 0)))) (C (C (A 1) fe.rol.battery) (C (A 0) (A 1))))
public def fe.h20692d1a7a77 : Noun := C (A 0) (A 62)
public def fe.h7e3c553cace9 : Noun := C (A 30) fe.h9d5312e12a2d
public def fe.h85cbae09b380 : Noun := C (A 9) (C (A 668) fe.h1ab958300c61)
public def fe.hf3f314846a6c : Noun := C (C (A 8) (C (C (A 1) (C (A 0) fe.ha0cd64e14da6)) (C (C (A 1) (C (A 8) (C (C (A 8) (C fe.h89a4bb1fe7d1 (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 59))) fe.h9d5312e12a2d)))))) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 2676) fe.h1ab958300c61)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C fe.hdcffa01abc8b (C (A 8) (C (C (A 9) (C (A 79) (C (A 0) (A 127)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 126)) (C (A 0) (A 60)))) fe.h9d5312e12a2d))))))))) fe.h9d5312e12a2d)))))) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 157) fe.h10250342acb9)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 250)) fe.h5e9525cb11dc)) fe.h9d5312e12a2d)))))) (C (A 8) (C (C (A 9) (C (A 44) fe.h1ab958300c61)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C fe.hdcffa01abc8b (C (A 8) (C (C (A 9) (C (A 756) fe.h10250342acb9)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C fe.hdcffa01abc8b (C (A 8) (C (C (A 9) (C (A 21438) fe.h10250342acb9)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C fe.hdcffa01abc8b (C fe.h17a1f2113002 fe.h9d5312e12a2d))) fe.h5408924a85f6)) fe.h9d5312e12a2d)))))))) (C (A 7) (C fe.hdcffa01abc8b (C (A 8) (C (C (A 9) (C (A 663) fe.h10250342acb9)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C fe.hdcffa01abc8b (C fe.h17a1f2113002 (C (A 8) (C (C (A 9) (C (A 79) (C (A 0) (A 511)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C fe.h0c47e6a1c2cd fe.h5e9525cb11dc)) fe.h9d5312e12a2d))))))))) fe.h5408924a85f6)) fe.h9d5312e12a2d)))))))))) fe.h9d5312e12a2d))))))))) fe.h9d5312e12a2d))))))))))))) fe.h6dc3efe67260))) (C (C fe.rol.arm (C (A 8) (C (C (A 1) fe.ha0cd64e14da6) (C (C (A 1) (C (A 8) (C fe.h89a4bb1fe7d1 (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C fe.hdcffa01abc8b (C (A 8) (C fe.h9b3b1eb3f0b9 (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C fe.hdcffa01abc8b (C (A 8) (C (C (A 9) (C (A 36) fe.h1ab958300c61)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C fe.h10a8643b3502 (C (A 7) (C fe.hdcffa01abc8b (C (A 8) (C fe.h89a4bb1fe7d1 (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 28))) fe.h9d5312e12a2d)))))))))) fe.h9d5312e12a2d)))))))) (C (A 7) (C fe.hdcffa01abc8b (C (A 8) (C fe.h89a4bb1fe7d1 (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 29))) fe.h9d5312e12a2d)))))))))) fe.h9d5312e12a2d))))))))) fe.h9d5312e12a2d))))))) fe.h6dc3efe67260)))) (C (A 8) (C fe.h2f8564d9a255 (C (C (A 1) (C (A 7) (C (C (A 10) (C (C (A 6) fe.h44bf97f8ba54) fe.h6dc3efe67260)) (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 148) fe.h1ab958300c61)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C fe.h20692d1a7a77 (C (A 7) (C fe.hdcffa01abc8b (C (A 1) (A 3)))))) fe.h9d5312e12a2d)))))) (C fe.h5e9525cb11dc (C (A 8) (C (C (A 8) (C fe.h4bef61d1a9a5 (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) fe.h20692d1a7a77) fe.h9d5312e12a2d)))))) (C (A 8) (C (C (A 9) (C (A 756) fe.h1ab958300c61)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C fe.hdcffa01abc8b (C (A 8) (C (C (A 9) (C (A 663) fe.h1ab958300c61)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C fe.h5e9525cb11dc (C (A 7) (C fe.hdcffa01abc8b (C (A 9) (C (A 2) (C (A 10) (C fe.h7e3c553cace9 (C (A 10) (C (C (A 6) (C (A 8) (C fe.h85cbae09b380 (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C fe.h5e9525cb11dc (C (C (A 7) (C fe.hdcffa01abc8b (C (A 1) fe.h6dc3efe67260))) fe.h5408924a85f6))) fe.h9d5312e12a2d))))))) fe.hdcffa01abc8b)))))))))) fe.h9d5312e12a2d)))))))) (C (A 7) (C fe.hdcffa01abc8b (C (A 9) (C (A 2) (C (A 10) (C fe.h7e3c553cace9 (C (A 10) (C (C (A 6) (C (A 8) (C fe.h85cbae09b380 (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C fe.h5e9525cb11dc (C (C (A 7) (C fe.hdcffa01abc8b (C (A 1) (C (A 1) (A 1))))) fe.h5408924a85f6))) fe.h9d5312e12a2d))))))) fe.hdcffa01abc8b)))))))))) fe.h9d5312e12a2d)))))))))))))) fe.h6dc3efe67260))))
public def fe.battery : Noun := C fe.sum.arm (C (C (A 8) (C fe.h554ad0debfc7 (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C fe.hdcffa01abc8b (C (A 8) (C fe.h554ad0debfc7 fe.hc5808a113229))))) fe.h9d5312e12a2d)))))) (C (C fe.sit.arm (C (A 8) (C fe.h2f8564d9a255 (C (C (A 1) (C (A 8) (C fe.h9b3b1eb3f0b9 (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C fe.hdcffa01abc8b (C (A 8) (C fe.h4bef61d1a9a5 (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) fe.h10a8643b3502) fe.h9d5312e12a2d)))))))) (C (A 7) (C fe.hdcffa01abc8b fe.h44bf97f8ba54)))) fe.h9d5312e12a2d))))))) fe.h6dc3efe67260)))) fe.hf3f314846a6c))
public def fe.arm : Noun := C (A 8) (C (C (A 1) (A 0)) (C (C (A 1) fe.battery) (C (A 0) (A 1))))

end Pill
end Formalization
