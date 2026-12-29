import proofs.Link.Workers.Start
import proofs.Link.Restated.BindLink
import proofs.Link.Library.RunBy

/-! The map-regs gate and the inner gates it constructs. -/
namespace Formalization.Link.Workers.Trim.Rename
open Nock Pill Hoon Gate
attribute [local irreducible] layer2 optimizeContext

def jBody : Noun :=
  (C (A 10) (C (C (A 2) (C (A 8) (C (C (A 9) (C (A 782206) (C (A 0) (A 2097151)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 372) (C (A 0) (A 2097151)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 254))) (C (A 0) (A 2)))))))))))) (C (A 0) (A 2))))))))) (C (A 0) (A 6))))

def pBody : Noun :=
  (C (A 6) (C (C (A 5) (C (C (A 1) (A 7171433)) (C (A 0) (A 12)))) (C (C (A 10) (C (C (A 7) (C (A 8) (C (C (A 0) (A 254)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 59))) (C (A 0) (A 2))))))))) (C (A 0) (A 6)))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7761773)) (C (A 0) (A 12)))) (C (C (A 10) (C (C (A 3) (C (C (A 8) (C (C (A 0) (A 254)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 58))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 0) (A 254)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 59))) (C (A 0) (A 2)))))))))) (C (A 0) (A 6)))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 6516329)) (C (A 0) (A 12)))) (C (C (A 10) (C (C (A 3) (C (C (A 8) (C (C (A 0) (A 254)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 58))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 0) (A 254)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 59))) (C (A 0) (A 2)))))))))) (C (A 0) (A 6)))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7237475)) (C (A 0) (A 12)))) (C (C (A 10) (C (C (A 3) (C (C (A 8) (C (C (A 0) (A 254)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 58))) (C (A 0) (A 2)))))))) (C (C (A 8) (C (C (A 0) (A 254)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 118))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 0) (A 254)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 119))) (C (A 0) (A 2))))))))))) (C (A 0) (A 6)))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 6579560)) (C (A 0) (A 12)))) (C (C (A 10) (C (C (A 3) (C (C (A 8) (C (C (A 0) (A 254)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 58))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 0) (A 254)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 59))) (C (A 0) (A 2)))))))))) (C (A 0) (A 6)))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7102836)) (C (A 0) (A 12)))) (C (C (A 10) (C (C (A 3) (C (C (A 8) (C (C (A 0) (A 254)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 58))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 0) (A 254)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 59))) (C (A 0) (A 2)))))))))) (C (A 0) (A 6)))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7103843)) (C (A 0) (A 12)))) (C (C (A 10) (C (C (A 3) (C (A 8) (C (C (A 0) (A 254)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 29))) (C (A 0) (A 2))))))))) (C (A 0) (A 6)))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 6451052)) (C (A 0) (A 12)))) (C (C (A 10) (C (C (A 3) (C (A 8) (C (C (A 0) (A 254)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 29))) (C (A 0) (A 2))))))))) (C (A 0) (A 6)))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7696741)) (C (A 0) (A 12)))) (C (C (A 10) (C (C (A 3) (C (C (A 8) (C (C (A 0) (A 254)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 58))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 0) (A 254)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 59))) (C (A 0) (A 2)))))))))) (C (A 0) (A 6)))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7369576)) (C (A 0) (A 12)))) (C (C (A 0) (A 6)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 6648680)) (C (A 0) (A 12)))) (C (C (A 0) (A 6)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7365736)) (C (A 0) (A 12)))) (C (C (A 10) (C (C (A 14) (C (A 8) (C (C (A 0) (A 254)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 118))) (C (A 0) (A 2))))))))) (C (A 0) (A 6)))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 6644840)) (C (A 0) (A 12)))) (C (C (A 10) (C (C (A 14) (C (A 8) (C (C (A 0) (A 254)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 118))) (C (A 0) (A 2))))))))) (C (A 0) (A 6)))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7368040)) (C (A 0) (A 12)))) (C (C (A 10) (C (C (A 14) (C (A 8) (C (C (A 9) (C (A 782206) (C (A 0) (A 4194303)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 118)) (C (A 0) (A 510)))) (C (A 0) (A 2))))))))) (C (A 0) (A 6)))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 6647144)) (C (A 0) (A 12)))) (C (C (A 10) (C (C (A 14) (C (A 8) (C (C (A 9) (C (A 782206) (C (A 0) (A 4194303)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 118)) (C (A 0) (A 510)))) (C (A 0) (A 2))))))))) (C (A 0) (A 6)))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7365480)) (C (A 0) (A 12)))) (C (C (A 0) (A 6)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 6644584)) (C (A 0) (A 12)))) (C (C (A 0) (A 6)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7958643)) (C (A 0) (A 12)))) (C (C (A 10) (C (C (A 3) (C (C (A 8) (C (C (A 0) (A 254)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 58))) (C (A 0) (A 2)))))))) (C (C (A 8) (C (C (A 0) (A 254)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 118))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 0) (A 254)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 119))) (C (A 0) (A 2))))))))))) (C (A 0) (A 6)))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7040878)) (C (A 0) (A 12)))) (C (C (A 10) (C (C (A 3) (C (C (A 8) (C (C (A 0) (A 254)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 58))) (C (A 0) (A 2)))))))) (C (C (A 8) (C (C (A 0) (A 254)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 118))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 0) (A 254)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 119))) (C (A 0) (A 2))))))))))) (C (A 0) (A 6)))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7102819)) (C (A 0) (A 12)))) (C (C (A 10) (C (C (A 7) (C (C (A 8) (C (C (A 9) (C (A 782206) (C (A 0) (A 4194303)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 118)) (C (A 0) (A 510)))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 0) (A 254)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 119))) (C (A 0) (A 2)))))))))) (C (A 0) (A 6)))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 6709603)) (C (A 0) (A 12)))) (C (C (A 10) (C (C (A 30) (C (A 8) (C (C (A 0) (A 254)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 238))) (C (A 0) (A 2))))))))) (C (A 10) (C (C (A 14) (C (A 8) (C (C (A 9) (C (A 782206) (C (A 0) (A 4194303)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 118)) (C (A 0) (A 510)))) (C (A 0) (A 2))))))))) (C (A 0) (A 6)))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7168355)) (C (A 0) (A 12)))) (C (C (A 10) (C (C (A 30) (C (A 8) (C (C (A 0) (A 254)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 238))) (C (A 0) (A 2))))))))) (C (A 10) (C (C (A 14) (C (A 8) (C (C (A 9) (C (A 782206) (C (A 0) (A 4194303)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 118)) (C (A 0) (A 510)))) (C (A 0) (A 2))))))))) (C (A 0) (A 6)))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7107427)) (C (A 0) (A 12)))) (C (C (A 10) (C (C (A 7) (C (C (A 8) (C (C (A 0) (A 254)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 118))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 0) (A 254)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 119))) (C (A 0) (A 2)))))))))) (C (A 0) (A 6)))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 6714211)) (C (A 0) (A 12)))) (C (C (A 10) (C (C (A 30) (C (A 8) (C (C (A 0) (A 254)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 238))) (C (A 0) (A 2))))))))) (C (A 10) (C (C (A 14) (C (A 8) (C (C (A 0) (A 254)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 118))) (C (A 0) (A 2))))))))) (C (A 0) (A 6)))))) (C (A 11) (C (C (A 1936945012) (C (A 5) (C (C (A 1) (A 7172963)) (C (A 0) (A 12))))) (C (A 10) (C (C (A 30) (C (A 8) (C (C (A 0) (A 254)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 238))) (C (A 0) (A 2))))))))) (C (A 10) (C (C (A 14) (C (A 8) (C (C (A 0) (A 254)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 118))) (C (A 0) (A 2))))))))) (C (A 0) (A 6))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

def finBody : Noun :=
  (C (A 8) (C (C (A 0) (A 59)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7433315)) (C (A 0) (A 4)))) (C (C (A 10) (C (C (A 3) (C (C (A 8) (C (C (A 0) (A 126)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 26))) (C (A 0) (A 2)))))))) (C (C (A 8) (C (C (A 0) (A 6)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 54))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 0) (A 6)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 55))) (C (A 0) (A 2))))))))))) (C (A 0) (A 2)))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7434597)) (C (A 0) (A 4)))) (C (C (A 10) (C (C (A 3) (C (C (A 8) (C (C (A 0) (A 126)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 26))) (C (A 0) (A 2)))))))) (C (C (A 8) (C (C (A 0) (A 126)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 54))) (C (A 0) (A 2)))))))) (C (C (A 8) (C (C (A 0) (A 6)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 110))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 0) (A 6)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 111))) (C (A 0) (A 2)))))))))))) (C (A 0) (A 2)))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7238242)) (C (A 0) (A 4)))) (C (C (A 10) (C (C (A 3) (C (C (A 8) (C (C (A 0) (A 126)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 26))) (C (A 0) (A 2)))))))) (C (C (A 8) (C (C (A 0) (A 6)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 54))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 0) (A 6)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 55))) (C (A 0) (A 2))))))))))) (C (A 0) (A 2)))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 8024674)) (C (A 0) (A 4)))) (C (C (A 10) (C (C (A 3) (C (C (A 8) (C (C (A 0) (A 126)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 26))) (C (A 0) (A 2)))))))) (C (C (A 8) (C (C (A 0) (A 6)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 54))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 0) (A 6)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 55))) (C (A 0) (A 2))))))))))) (C (A 0) (A 2)))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7368552)) (C (A 0) (A 4)))) (C (C (A 10) (C (C (A 3) (C (A 8) (C (C (A 0) (A 6)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 13))) (C (A 0) (A 2))))))))) (C (A 0) (A 2)))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7368042)) (C (A 0) (A 4)))) (C (C (A 10) (C (C (A 7) (C (A 8) (C (C (A 9) (C (A 782206) (C (A 0) (A 2097151)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 27)) (C (A 0) (A 254)))) (C (A 0) (A 2))))))))) (C (A 0) (A 2)))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 6712682)) (C (A 0) (A 4)))) (C (C (A 10) (C (C (A 14) (C (A 8) (C (C (A 9) (C (A 782206) (C (A 0) (A 2097151)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 54)) (C (A 0) (A 254)))) (C (A 0) (A 2))))))))) (C (A 0) (A 2)))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7369578)) (C (A 0) (A 4)))) (C (C (A 10) (C (C (A 7) (C (A 8) (C (C (A 0) (A 126)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 27))) (C (A 0) (A 2))))))))) (C (A 0) (A 2)))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 6714218)) (C (A 0) (A 4)))) (C (C (A 10) (C (C (A 14) (C (A 8) (C (C (A 0) (A 126)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 54))) (C (A 0) (A 2))))))))) (C (A 0) (A 2)))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7237476)) (C (A 0) (A 4)))) (C (C (A 10) (C (C (A 3) (C (A 8) (C (C (A 0) (A 126)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 13))) (C (A 0) (A 2))))))))) (C (A 0) (A 2)))) (C (A 11) (C (C (A 1936945012) (C (A 5) (C (C (A 1) (A 7171938)) (C (A 0) (A 4))))) (C (A 0) (A 2))))))))))))))))))))))))))))))))))))

def pBunt : Noun :=
  (C (A 7172963) (C (C (C (A 1) (A 0)) (C (A 0) (A 0))) (C (A 0) (C (A 0) (A 0)))))

def bBody : Noun :=
  (C (A 8) (C (C (A 8) (C (C (A 1) (C (A 0) (A 0))) (C (C (A 1) jBody) (C (A 0) (A 1))))) (C (C (A 8) (C (C (A 9) (C (A 782206) (C (A 0) (A 1048575)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 60)) (C (A 0) (A 126)))) (C (A 0) (A 2)))))))) (C (C (A 8) (C (C (A 9) (C (A 782206) (C (A 0) (A 1048575)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 122)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 1) pBunt) (C (C (A 1) pBody) (C (A 0) (A 1))))))))) (C (A 0) (A 2)))))))) finBody))))

def mapBody : Noun :=
  (C (A 7) (C (C (A 8) (C (C (A 1) (C (A 0) (C (A 0) (C (A 7171938) (A 0))))) (C (C (A 1) bBody) (C (A 0) (A 1))))) (C (A 11) (C (C (A 1953718630) (C (A 1) (C (A 8315726778025927021) (C (C (A 0) (A 65535)) (A 0))))) (C (A 0) (A 1))))))

noncomputable def mapArm := (slot? 1525 rctx).getD (A 0)
noncomputable def liftArm := (slot? 372 layer2).getD (A 0)
noncomputable def liftOuter := plainBody liftArm

theorem map_at : slot? 1525 rctx = some mapArm := by
  unfold mapArm rctx optimizeContext
  kernel_rfl

theorem map_gate : nock rctx mapArm = some (C mapBody (C (plainBunt mapArm) rctx)) := by
  have h : PlainArm mapArm := by
    unfold PlainArm plainBody plainBunt mapArm rctx optimizeContext
    kernel_rfl
  have e : plainBody mapArm = mapBody := by
    unfold plainBody mapArm rctx optimizeContext
    kernel_rfl
  rw [← e]; exact plainArm_nock h _

theorem lift_at : slot? 372 layer2 = some liftArm := by
  unfold liftArm layer2
  kernel_rfl

theorem lift_make : nock layer2 liftArm = some (C liftOuter (C (plainBunt liftArm) layer2)) := by
  apply plainArm_nock
  unfold PlainArm plainBody plainBunt liftArm layer2
  kernel_rfl

theorem lift_slam (ren : Noun) :
    nock (C liftOuter (C ren layer2)) liftOuter =
      some (C liftBat (C (A 0) (C liftOuter (C ren layer2)))) := by
  have h : PlainArm liftOuter := by
    unfold PlainArm liftOuter plainBunt plainBody liftArm layer2
    kernel_rfl
  have e : plainBody liftOuter = liftBat := by
    unfold liftOuter plainBody liftArm layer2
    kernel_rfl
  have z : plainBunt liftOuter = A 0 := by
    unfold liftOuter plainBunt plainBody liftArm layer2
    kernel_rfl
  rw [← e,← z]; exact plainArm_nock h _

def bBunt := C (A 0) (C (A 0) (C (A 7171938) (A 0)))

theorem map_slam (ren : Noun) :
    nock (C mapBody (C ren rctx)) mapBody = some (C bBody (C bBunt (C mapBody (C ren rctx)))) := by
  conv => lhs; arg 2; unfold mapBody
  simp [nock_exec,bBunt]

end Formalization.Link.Workers.Trim.Rename
