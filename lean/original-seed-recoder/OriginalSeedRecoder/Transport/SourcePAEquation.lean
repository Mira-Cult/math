import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.SourcePABase

/-! Four recursively-defined PA equations.  Each conversion is checked
inside the extra continuation binder, using the shifted operands. -/
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss)
open BoolCode (both either)
open View
namespace PA
variable {M : Type} [Ops M] [Model M]
variable {B : Backend} {v d D g a b x y p q u w t : M}

def subst (a b y : M) := cvt a b (bindEq y) Z
theorem useSubst {l r : M} (u : Numeric D a) (v : Numeric D b)
    (left : Numeric D l) (right : Numeric D r)
    (law : ∀ f : M, oriented g a b f Z (opened f l) (opened f r)) :
    Cast D g (eqt r r) (eqt l r) (subst a b r) := by
  refine cvtIff.mpr ⟨u,v,.inr ?_⟩
  have z := law (bindEq r)
  rw [bindEqAt left right,bindEqAt right right] at z
  exact z

theorem addZcast (a : Numeric D x) :
    Cast D g (eqt x x) (eqt (sum x (number Z)) x) (subst x (number Z) x) :=
  useSubst a (numLit ..) (a.sumOf (numLit ..)) a fun _ =>
    .inr (.inr (.inr (.inl ⟨rfl,rfl⟩)))
theorem addScast (a : Numeric D x) (b : Numeric D y) :
    Cast D g (eqt (sn (sum x y)) (sn (sum x y)))
        (eqt (sum x (sn y)) (sn (sum x y))) (subst x y (sn (sum x y))) :=
  useSubst a b (a.sumOf b.snOf) (a.sumOf b).snOf fun _ =>
    .inr (.inr (.inr (.inr (.inl ⟨rfl,rfl⟩))))
theorem mulZcast (a : Numeric D x) :
    Cast D g (eqt (number Z) (number Z)) (eqt (times x (number Z)) (number Z))
        (subst x (number Z) (number Z)) :=
  useSubst a (numLit ..) (a.timesOf (numLit ..)) (numLit ..) fun _ =>
    .inr (.inr (.inr (.inr (.inr (.inl ⟨rfl,rfl⟩)))))
theorem mulScast (a : Numeric D x) (b : Numeric D y) :
    Cast D g (eqt (sum (times x y) x) (sum (times x y) x))
        (eqt (times x (sn y)) (sum (times x y) x)) (subst x y (sum (times x y) x)) :=
  useSubst a b (a.timesOf b.snOf) ((a.timesOf b).sumOf a) fun _ =>
    .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl,rfl⟩))))))

def firstX : M := variableN Z
def secondX : M := variableN O
def niZero : M := number Z
def x1 : M := variableN (S Z)
def x2 : M := variableN (S O)

theorem nv1 (D : M) : Numeric (consN O (consN O D)) x1 :=
  Expr.numVar (by rw [slotS,slotZ])
theorem nv1' (D : M) : Numeric (consN O (consN O (consN O D))) x1 :=
  nv1 _
theorem nv2 (D : M) : Numeric (consN O (consN O (consN O D))) x2 :=
  Expr.numVar (by rw [O,slotS,slotS,slotZ])

theorem height1 (a b : M) : height (quant Z (double (eqt a b))) = lit 4 := by
  rw [hQuant,hDouble (vEqt ..),hEqt,qH,condZ,supLeft (show S (S Z) ≤ₚ (lit 3 : M) from leStep _)]
  rfl
theorem height2 (a b : M) : height (quant Z (quant Z (double (eqt a b)))) = lit 5 := by
  rw [hQuant,height1,qH,condZ,supRight (show lit 3 ≤ₚ (lit 4 : M) from leStep _)]
  rfl

theorem bindOne (sz : lit 16 ≤ₚ d) (ok : Neat g)
    (h : Proves B v d (consN O D) (moreN g) t (outerN (width (moreN g))) (double (eqt a b))) :
    Proves B v d D g (introA Num t) (bindN (outerN (S (width g)))) (quant Z (double (eqt a b))) := by
  have m : height (quant Z (double (eqt a b))) ≤ₚ d := by rw [height1];exact size4 sz
  have res := nIntro ok (vDouble (vEqt ..)) m h
  rw [moreN,widthCons,weakLength] at res
  exact res

theorem bindTwo (sz : lit 16 ≤ₚ d) (ok : Neat g)
    (h : Proves B v d (consN O (consN O D)) (moreN (moreN g)) t
      (outerN (width (moreN (moreN g)))) (double (eqt a b))) :
    Proves B v d D g (introA Num (introA Num t)) (bindN (bindN (outerN (S (S (width g))))))
      (quant Z (quant Z (double (eqt a b)))) := by
  have m : height (quant Z (quant Z (double (eqt a b)))) ≤ₚ d := by rw [height2];exact size5 sz
  have res := nIntro ok (vQuant _ (vDouble (vEqt ..))) m (bindOne sz (numN g) h)
  rw [moreN,widthCons,weakLength] at res
  exact res

def addZero (g : M) := introA Num <|
  certEq (moreN g) (sum firstX niZero) firstX (subst x1 niZero x1)
def mulZero (g : M) := introA Num <|
  certEq (moreN g) (times firstX niZero) niZero (subst x1 niZero niZero)
def addSucc (g : M) := introA Num <| introA Num <|
  certEq (moreN (moreN g)) (sum secondX (sn firstX)) (sn (sum secondX firstX))
    (subst x2 x1 (sn (sum x2 x1)))
def mulSucc (g : M) := introA Num <| introA Num <|
  certEq (moreN (moreN g)) (times secondX (sn firstX)) (sum (times secondX firstX) secondX)
    (subst x2 x1 (sum (times x2 x1) x2))

theorem proveAZ (sz : lit 16 ≤ₚ d) (n : Neat g) (u : Var g Z token) :
    Proves B v d D g (addZero g) (bindN (outerN (S (width g))))
      (quant Z (double (eqt (sum firstX niZero) firstX))) := by
  apply bindOne sz n
  refine byEq sz (numN g) (addVar u _) ?_ ?_
  · rw [firstX,wkv];exact nv1 D
  · rw [wkEq,wkSum,firstX,wkv,niZero,wkNum0]
    exact addZcast (nv1 D)

theorem proveMZ (sz : lit 16 ≤ₚ d) (n : Neat g) (u : Var g Z token) :
    Proves B v d D g (mulZero g) (bindN (outerN (S (width g))))
      (quant Z (double (eqt (times firstX niZero) niZero))) := by
  apply bindOne sz n
  refine byEq sz (numN g) (addVar u _) ?_ ?_
  · rw [niZero,wkNum0];exact numLit ..
  · rw [wkEq,wkTimes,firstX,wkv,niZero,wkNum0]
    exact mulZcast (nv1 D)

theorem proveAS (sz : lit 16 ≤ₚ d) (n : Neat g) (u : Var g Z token) :
    Proves B v d D g (addSucc g) (bindN (bindN (outerN (S (S (width g))))))
      (quant Z (quant Z (double (eqt (sum secondX (sn firstX)) (sn (sum secondX firstX)))))) := by
  apply bindTwo sz n
  refine byEq sz (numN (moreN g)) (addVar (addVar u _) _) ?_ ?_
  · rw [wkSn,wkSum,firstX,secondX,wkv,wkv];exact ((nv2 D).sumOf (nv1' D)).snOf
  · simp only [wkEq,wkSum,wkSn,firstX,secondX,wkv]
    exact addScast (nv2 D) (nv1' D)

theorem proveMS (sz : lit 16 ≤ₚ d) (n : Neat g) (u : Var g Z token) :
    Proves B v d D g (mulSucc g) (bindN (bindN (outerN (S (S (width g))))))
      (quant Z (quant Z (double (eqt (times secondX (sn firstX)) (sum (times secondX firstX) secondX))))) := by
  apply bindTwo sz n
  refine byEq sz (numN (moreN g)) (addVar (addVar u _) _) ?_ ?_
  · rw [wkSum,wkTimes,firstX,secondX,wkv,wkv];exact ((nv2 D).timesOf (nv1' D)).sumOf (nv2 D)
  · simp only [wkEq,wkSum,wkTimes,wkSn,firstX,secondX,wkv]
    exact mulScast (nv2 D) (nv1' D)

declare_model_quote qsubst for subst [a, b, c] at z
declare_model_quote qfirstX for firstX [] at z
declare_model_quote qsecondX for secondX [] at z
declare_model_quote qniZero for niZero [] at z
declare_model_quote qx1 for x1 [] at z
declare_model_quote qx2 for x2 [] at z
declare_model_quote qaddZero for addZero [a] at z
declare_model_quote qmulZero for mulZero [a] at z
declare_model_quote qaddSucc for addSucc [a] at z
declare_model_quote qmulSucc for mulSucc [a] at z

#print axioms proveAZ
#print axioms proveAS
#print axioms proveMZ
#print axioms proveMS
end PA
end Aperture.PRA.Finite.Expr.Plain
