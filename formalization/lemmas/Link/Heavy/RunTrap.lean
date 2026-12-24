import lemmas.Link.Gen.RunTrap.L2p12
import lemmas.Link.Gen.RunTrapc_Bcons.L2
import lemmas.Link.Gen.RunTrapc_Bmean.L2
import lemmas.Link.Gen.RunTrapc_Bmeand.L2
import lemmas.Link.Gen.RunTrapc_Bmeank.L2
import lemmas.Link.Gen.RunTrapc_Bn0.L2
import lemmas.Link.Gen.RunTrapc_Bn1.L2
import lemmas.Link.Gen.RunTrapc_Bn10.L2
import lemmas.Link.Gen.RunTrapc_Bn11d.L2
import lemmas.Link.Gen.RunTrapc_Bn11s.L2
import lemmas.Link.Gen.RunTrapc_Bn12.L2
import lemmas.Link.Gen.RunTrapc_Bn2dNa.L2
import lemmas.Link.Gen.RunTrapc_Bn2dNc.L2
import lemmas.Link.Gen.RunTrapc_Bn2dNn0.L2
import lemmas.Link.Gen.RunTrapc_Bn2dNn1.L2
import lemmas.Link.Gen.RunTrapc_Bn2i.L2
import lemmas.Link.Gen.RunTrapc_Bn2p.L2
import lemmas.Link.Gen.RunTrapc_Bn3.L2
import lemmas.Link.Gen.RunTrapc_Bn4.L2
import lemmas.Link.Gen.RunTrapc_Bn5.L2
import lemmas.Link.Gen.RunTrapc_Bn6.L2
import lemmas.Link.Gen.RunTrapc_Bn7.L2
import lemmas.Link.Gen.RunTrapc_Mcons.L2
import lemmas.Link.Gen.RunTrapc_Mmeand.L2
import lemmas.Link.Gen.RunTrapc_Mmeank.L2
import lemmas.Link.Gen.RunTrapc_Mn0.L2
import lemmas.Link.Gen.RunTrapc_Mn1.L2
import lemmas.Link.Gen.RunTrapc_Mn10.L2
import lemmas.Link.Gen.RunTrapc_Mn11d.L2
import lemmas.Link.Gen.RunTrapc_Mn11s.L2
import lemmas.Link.Gen.RunTrapc_Mn12.L2
import lemmas.Link.Gen.RunTrapc_Mn2i.L2
import lemmas.Link.Gen.RunTrapc_Mn2p.L2
import lemmas.Link.Gen.RunTrapc_Mn3.L2
import lemmas.Link.Gen.RunTrapc_Mn4.L2
import lemmas.Link.Gen.RunTrapc_Mn5.L2
import lemmas.Link.Gen.RunTrapc_Mn6.L2
import lemmas.Link.Gen.RunTrapc_Mn7.L2
import lemmas.Link.Gen.RunTrapc_Rcons.L2
import lemmas.Link.Gen.RunTrapc_Rmeank.L2
import lemmas.Link.Gen.RunTrapc_Rn0.L2
import lemmas.Link.Gen.RunTrapc_Rn1.L2
import lemmas.Link.Gen.RunTrapc_Rn10.L2
import lemmas.Link.Gen.RunTrapc_Rn11d.L2
import lemmas.Link.Gen.RunTrapc_Rn11s.L2
import lemmas.Link.Gen.RunTrapc_Rn12.L2
import lemmas.Link.Gen.RunTrapc_Rn2i.L2
import lemmas.Link.Gen.RunTrapc_Rn2p.L2
import lemmas.Link.Gen.RunTrapc_Rn3.L2
import lemmas.Link.Gen.RunTrapc_Rn4.L2
import lemmas.Link.Gen.RunTrapc_Rn5.L2
import lemmas.Link.Gen.RunTrapc_Rn5done.L2
import lemmas.Link.Gen.RunTrapc_Rn5next.L2
import lemmas.Link.Gen.RunTrapc_Rn5pick.L2
import lemmas.Link.Gen.RunTrapc_Rn6.L2
import lemmas.Link.Gen.RunTrapc_Rn6s.L2
import lemmas.Link.Gen.RunTrapc_Rn7.L2
import lemmas.Link.Gen.RunTrapc_Bn2.L2
import lemmas.Link.Gen.RunTrapc_Bn2dDa.L2
import lemmas.Link.Gen.RunTrapc_Bn2dDc.L2
import lemmas.Link.Gen.RunTrapc_Bn2dDn0.L2
import lemmas.Link.Gen.RunTrapc_Bn2dDn1.L2
import lemmas.Link.Gen.RunTrapc_Bn2dPa.L2
import lemmas.Link.Gen.RunTrapc_Bn2dPc.L2
import lemmas.Link.Gen.RunTrapc_Bn2dPn0.L2
import lemmas.Link.Gen.RunTrapc_Bn2dPn1.L2
import lemmas.Link.Gen.RunTrapc_M.L2
import lemmas.Link.Gen.RunTrapc_MT.L2
import lemmas.Link.Gen.RunTrapc_Mn2d.L2
import lemmas.Link.Gen.RunTrapc_Mn2dDa.L2
import lemmas.Link.Gen.RunTrapc_Mn2dDc.L2
import lemmas.Link.Gen.RunTrapc_Mn2dDn0.L2
import lemmas.Link.Gen.RunTrapc_Mn2dDn1.L2
import lemmas.Link.Gen.RunTrapc_Mn2dNa.L2
import lemmas.Link.Gen.RunTrapc_Mn2dNc.L2
import lemmas.Link.Gen.RunTrapc_Mn2dNn0.L2
import lemmas.Link.Gen.RunTrapc_Mn2dNn1.L2
import lemmas.Link.Gen.RunTrapc_Mn2dPa.L2
import lemmas.Link.Gen.RunTrapc_Mn2dPc.L2
import lemmas.Link.Gen.RunTrapc_Mn2dPn0.L2
import lemmas.Link.Gen.RunTrapc_Mn2dPn1.L2
import lemmas.Link.Gen.RunTrapc_s6_comp_run.L2
import lemmas.Link.Gen.RunTrapc_s6_comp_run_0.L2

/-! # The trap of `+run` and its gate, as committed tables

One table `Gen/RunTrapc_TAG` per entry of the line `#PARTS RunTrap` of `tools/linkgen/tables-heavy.txt`, each over the
callee chain `Gen/RunTrap/L2p0 .. L2p12`: 82 case tables.  `R`: the generic case (any run `RR`, any `mono`); `B`: at mono
`|`; `M`: at mono `&`.  They hold the fourteen constructors at both values of `mono`, the leaves of the direct call of
`%2` and its joins (`Bn2`, `Mn2d`), both traps (`s6_comp_run_0`, `MT`) and both gates (`s6_comp_run`, `M`).

From the two gates this folder states the hypotheses of the top and the top itself: `naryPartsAtL_rt : NaryPartsAtL`
(`Heavy/RunParts.lean`), `monoRunL : MonoRunL` (`Heavy/MonoRun.lean`), and `ska_full : Ska.Full` with no hypothesis
(`Heavy/Full.lean`).  The table and these files are built by the heavy audit only (`Heavy/All.lean`): they are
theorems of a head exactly where the heavy audit of that head is green. -/
