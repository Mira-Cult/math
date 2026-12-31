import ArithmeticCodingMathlib.SyntaxPR

/-! Numerical construction of the exact finite-roster cut comparator.
The dynamic list of component programs is folded at the level of
serialized constructor syntax, never by evaluating a proof predicate. -/
namespace Aperture.ComputabilityBridge.SerializedComparator
set_option maxHeartbeats 100000
attribute [local irreducible] Aperture.Batch.encode
attribute [local irreducible] Aperture.Code.first Aperture.Code.second Aperture.Code.plus Aperture.Code.minus Aperture.Code.constant
open Aperture Aperture.Bridge Aperture.Batch Aperture.KB Aperture.Code
open Aperture.Graded.PrimitiveDescent.Index
open Aperture.ComputabilityBridge

def comp (m f : Nat) (xs : List Nat) := encode 3 (encode m (encode f (pack xs)))
def oneS (f x : Nat) := comp 1 f [x]
def twoS (f x y : Nat) := comp 2 f [x,y]
def pv (i : Nat) := encode 2 i
def z := serial (PR.zero : PR 1)
def addS (x y : Nat) := twoS (serial plus) y x
def subS (x y : Nat) := twoS (serial minus) y x
def chooseS (x y t : Nat) := comp 3 (serial (.recN (.proj (0 : Fin 2)) (.proj 3))) [x,y,t]
def eqS (x y u v : Nat) := chooseS (addS (subS x y) (subS y x)) u v
def ltS (x y u v : Nat) := chooseS (subS y x) v u
def conS (n : Nat) := serial (constant (n:=1) n)
-- imageRel uses the *same* item decoder on both ports.
def imageItemS (p : Nat) := twoS p (oneS (serial second) (pv 0)) (oneS (serial second) (pv 1))
def dispatchS (base : Nat) (ps : List (Nat × Nat)) : Nat :=
  ps.foldr (fun a r=>eqS (oneS (serial first) (pv 1)) (conS a.1) (imageItemS a.2) r)
    (imageItemS base)
def taggedS (base : Nat) (ps : List (Nat × Nat)) : Nat :=
  ltS (oneS (serial first) (pv 0)) (oneS (serial first) (pv 1)) (oneS (serial PR.succ) z)
    (eqS (oneS (serial first) (pv 0)) (oneS (serial first) (pv 1)) (dispatchS base ps) z)

theorem oneSExact {n} (f : PR 1) (x : PR n) : oneS (serial f) (serial x)=serial (one f x) := rfl
theorem twoSExact {n} (f : PR 2) (x y : PR n) : twoS (serial f) (serial x) (serial y)=serial (two f x y) := rfl
theorem addSExact {n} (x y : PR n) : addS (serial x) (serial y)=serial (add x y) := by
  exact twoSExact _ _ _
theorem subSExact {n} (x y : PR n) : subS (serial x) (serial y)=serial (sub x y) := by
  exact twoSExact _ _ _
theorem chooseSExact {n} (x y t : PR n) : chooseS (serial x) (serial y) (serial t)=serial (chooseZero x y t) := rfl
theorem eqSExact {n} (x y u v : PR n) : eqS (serial x) (serial y) (serial u) (serial v)=serial (eqIf x y u v) := by
  unfold eqS eqIf
  rw [subSExact,subSExact,addSExact,chooseSExact]
theorem ltSExact {n} (x y u v : PR n) : ltS (serial x) (serial y) (serial u) (serial v)=serial (ltIf x y u v) := by
  unfold ltS ltIf
  rw [subSExact,chooseSExact]


theorem pv0 : pv 0=serial (.proj 0 : PR 2) := rfl
theorem pv1 : pv 1=serial (.proj 1 : PR 2) := rfl
theorem z2 : z=serial (.zero : PR 2) := rfl

attribute [local irreducible] serial
theorem compPR : Primrec (fun a : Nat × Nat × List Nat=>comp a.1 a.2.1 a.2.2) :=
  pairPrim.comp (Primrec.const _) (pairPrim.comp Primrec.fst
    (pairPrim.comp (Primrec.fst.comp Primrec.snd) (packPrim.comp (Primrec.snd.comp Primrec.snd))))

theorem oneSPR : Primrec₂ oneS :=
  compPR.comp (Primrec.pair (Primrec.const _) (Primrec.pair Primrec.fst
    (Primrec.list_cons.comp Primrec.snd (Primrec.const []))))
theorem twoSPR : Primrec (fun a : Nat × Nat × Nat=>twoS a.1 a.2.1 a.2.2) :=
  compPR.comp (Primrec.pair (Primrec.const _) (Primrec.pair Primrec.fst
    (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.list_cons.comp (Primrec.snd.comp Primrec.snd) (Primrec.const [])))))
theorem chooseSPR : Primrec (fun a : Nat × Nat × Nat=>chooseS a.1 a.2.1 a.2.2) :=
  compPR.comp (Primrec.pair (Primrec.const _) (Primrec.pair (Primrec.const _)
    (Primrec.list_cons.comp Primrec.fst (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.list_cons.comp (Primrec.snd.comp Primrec.snd) (Primrec.const []))))))
theorem subSPR : Primrec₂ subS :=
  twoSPR.comp (Primrec.pair (Primrec.const _) (Primrec.pair Primrec.snd Primrec.fst))
theorem addSPR : Primrec₂ addS :=
  twoSPR.comp (Primrec.pair (Primrec.const _) (Primrec.pair Primrec.snd Primrec.fst))
theorem eqSPR : Primrec (fun a : Nat × Nat × Nat × Nat=>eqS a.1 a.2.1 a.2.2.1 a.2.2.2) :=
  chooseSPR.comp (Primrec.pair
    (addSPR.comp (subSPR.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (subSPR.comp (Primrec.fst.comp Primrec.snd) Primrec.fst)) (Primrec.snd.comp Primrec.snd))
theorem ltSPR : Primrec (fun a : Nat × Nat × Nat × Nat=>ltS a.1 a.2.1 a.2.2.1 a.2.2.2) :=
  chooseSPR.comp (Primrec.pair (subSPR.comp (Primrec.fst.comp Primrec.snd) Primrec.fst)
    (Primrec.pair (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))))
theorem conSPR : Primrec conS := SyntaxPR.numericalConstant (n:=1) Primrec.id
theorem imageItemSPR : Primrec imageItemS :=
  twoSPR.comp (Primrec.pair Primrec.id (Primrec.const (oneS (serial second) (pv 0),oneS (serial second) (pv 1))))
theorem dispatchSPR : Primrec₂ dispatchS :=
  Primrec.list_foldr Primrec.snd (imageItemSPR.comp Primrec.fst)
    (Primrec.to₂ (eqSPR.comp (Primrec.pair (Primrec.const _)
      (Primrec.pair (conSPR.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))
        (Primrec.pair (imageItemSPR.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))
          (Primrec.snd.comp Primrec.snd))))))
theorem taggedSPR : Primrec₂ taggedS :=
  ltSPR.comp (Primrec.pair (Primrec.const _) (Primrec.pair (Primrec.const _)
    (Primrec.pair (Primrec.const _) (eqSPR.comp (Primrec.pair (Primrec.const _)
      (Primrec.pair (Primrec.const _) (Primrec.pair dispatchSPR (Primrec.const _))))))))


#print axioms taggedSPR
end Aperture.ComputabilityBridge.SerializedComparator
