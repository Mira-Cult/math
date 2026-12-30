import StockSponsorPRAOriginalIndAssemblePrefix
import StockSponsorPRADelayedExtWire

/-! The exact old q25 MoveClose tree word, before assuming any
semantic property of the tester's original invariant matrix. -/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.PRA.Delayed.IndMoveClose
open Aperture.PRA
open StockSponsor.PRA
open StockSponsor.Static (Rep)
open RichGentzen (E Line Tree)
open ExtShell (arrM)
variable {M : Type} [Ops M] [Model M]
variable {X : Type} {u : X → Nat} {Q a b : X → E} {d : X → Line} {t r : X → Tree}

def impTM (a b onLeft onRight : M) : M :=
  trNotTM (eConjM a (eNegM b)) (trAndFM a (eNegM b) onLeft (trNotFM b onRight))

theorem actualAndF (a₁ : Rep u a) (b₁ : Rep u b) (p : Rep u t) (q : Rep u r) (z : M) :
    at1 (a₁.Tree_andF b₁ p q).out.pr z =
      trAndFM (at1 a₁.out.pr z) (at1 b₁.out.pr z) (at1 p.out.pr z) (at1 q.out.pr z) :=
  args4_M 7 a₁.out b₁.out p.out q.out z

theorem actualImpT (a₁ : Rep u a) (b₁ : Rep u b) (p : Rep u t) (q : Rep u r) (z : M) :
    at1 (a₁.StockPALeavesSymbolicThree_impT b₁ p q).out.pr z =
      impTM (at1 a₁.out.pr z) (at1 b₁.out.pr z) (at1 p.out.pr z) (at1 q.out.pr z) := by
  change at1 ((a₁.E_conj b₁.E_neg).Tree_notT
    (a₁.Tree_andF b₁.E_neg p (b₁.Tree_notF q))).out.pr z = _
  unfold impTM
  simp only [ExtWire.notT, ExtWire.notF, actualAndF, Rep_E_conj_M, Rep_E_neg_M]

theorem actualClash (a₁ : Rep u a) (b₁ : Rep u b) (z : M) :
    at1 (a₁.Tree_clash b₁).out.pr z = trClashM (at1 a₁.out.pr z) (at1 b₁.out.pr z) :=
  args2_M 1 a₁.out b₁.out z

theorem actualClashE (d₁ : Rep u d) (z : M) :
    at1 d₁.Tree_clashE.out.pr z = trClashEM (at1 d₁.out.pr z) := args1_M 2 d₁.out z

theorem actualAllT {s : X → Nat} (s₁ : Rep u s) (a₁ : Rep u a) (b₁ : Rep u b) (p : Rep u t) (z : M) :
    at1 (s₁.Tree_allT a₁ b₁ p).out.pr z =
      trAllTM (at1 s₁.out.pr z) (at1 a₁.out.pr z) (at1 b₁.out.pr z) (at1 p.out.pr z) :=
  args4_M 8 s₁.out a₁.out b₁.out p.out z

def word (q a b d i : M) : M :=
  let A := eApM q a
  let B := eApM q b
  let F := arrM A B
  let R := arrM B A
  let body := impTM (eEqM a b) (eConjM F R) (trClashEM d)
    (trAndTM F R (impTM A B (trClashM q a) (trClashM q b)))
  trAllTM Z (eAllM Z i) a (trAllTM Z (plugM a O i) b body)

theorem actualWord (q : Rep u Q) (a₁ : Rep u a) (b₁ : Rep u b) (line : Rep u d) (z : M) :
    at1 (q.StockPALeavesSymbolicThree_moveClose a₁ b₁ line).out.pr z =
      word (at1 q.out.pr z) (at1 a₁.out.pr z) (at1 b₁.out.pr z)
        (at1 line.out.pr z) (at1 q.StockPALeavesSymbolicThree_invMatrix.out.pr z) := by
  let k := Rep.K (u := u) 0
  let i := q.StockPALeavesSymbolicThree_invMatrix
  let A := q.E_ap a₁
  let B := q.E_ap b₁
  let f := A.E_arr B
  let r := B.E_arr A
  let j := a₁.E_plug (Rep.K 1) i
  let last := A.StockPALeavesSymbolicThree_impT B (q.Tree_clash a₁) (q.Tree_clash b₁)
  let body := (a₁.E_eq b₁).StockPALeavesSymbolicThree_impT (f.E_conj r)
    line.Tree_clashE (f.Tree_andT r last)
  change at1 (k.Tree_allT (k.E_all i) a₁ (k.Tree_allT j b₁ body)).out.pr z = _
  simp only [body, last, j, f, r, A, B, k, actualAllT, actualImpT, actualClashE, actualClash,
    ExtWire.andT, ExtWire.arr, Rep_E_all_M, Rep_E_ap_M, Rep_E_conj_M, Rep_E_plug_M, Rep_E_eq_M,
    Rep_K_M, lit_zero, lit_one] <;> rfl

#print axioms actualImpT
#print axioms actualWord
end StockSponsor.PRA.Delayed.IndMoveClose
