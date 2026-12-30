import OriginalSeedRecoder.Transport.ZeroQuote
import OriginalSeedRecoder.Transport.ZeroLabels
import OriginalSeedRecoder.Arithmetic.PRAFrames
namespace Aperture.PRA.Finite.Expr
open Bridge Code
open Exec (flip gapAt linkAt liftAt pin eqv eqvHit eqvMiss less)
open BoolCode
variable {M : Type} [Ops M] [Model M]

/-! Model-uniform arithmetic on visible types.  Height is a PR
function, not an external recursion over standard syntax. -/

theorem pairEq {a b c d : M} : pairN a b = pairN c d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    have l := congrArg F h
    have r := congrArg G h
    simp only [fstPair,sndPair] at l r
    exact ⟨l,r⟩
  · rintro ⟨rfl,rfl⟩;rfl

theorem treeEq {a b c u v w : M} : tree a b c = tree u v w ↔ a = u ∧ b = v ∧ c = w := by
  constructor
  · intro e
    have t := congrArg head e
    have l := congrArg lo e
    have r := congrArg hi e
    simp only [tagTree,loTree,hiTree] at t l r
    exact ⟨t,l,r⟩
  · rintro ⟨rfl,rfl,rfl⟩;rfl

theorem tagEq {a b : Nat} {c d : M} :
    tagAt a c = tagAt b d ↔ a = b ∧ c = d := by
  rw [tagAt,tagAt,pairEq]
  exact ⟨fun h => ⟨Exec.litInjective a b h.1,h.2⟩,by rintro ⟨rfl,rfl⟩;exact ⟨rfl,rfl⟩⟩

theorem arU : tagAt 1 Z ≠ (tagAt 1 O : M) :=
  fun h => Equations.nz _ (tagEq.mp h).2.symm

theorem eqvTags (n m : Nat) (a b x y : M) :
    eqv (tagAt n a) (tagAt m b) x y = if n = m then eqv a b x y else y := by
  split
  · subst_vars
    by_cases e : a = b
    · rw [eqvHit _ _ (tagEq.mpr ⟨rfl,e⟩),eqvHit _ _ e]
    · rw [eqvMiss _ _ (fun h => e (tagEq.mp h).2),eqvMiss _ _ e]
  · rename_i neq
    exact eqvMiss _ _ (fun h => neq (tagEq.mp h).1)

def supN (x y : M) := less x y y x

theorem supLe {x y t : M} : supN x y ≤ₚ t ↔ x ≤ₚ t ∧ y ≤ₚ t := by
  unfold supN
  rcases Exec.leOrLt y x with h|h
  · rw [Exec.large h]
    exact ⟨fun u => ⟨u,leTrans h u⟩,And.left⟩
  · rw [Exec.small h]
    exact ⟨fun u => ⟨leTrans (leStep _) (leTrans h u),u⟩,And.right⟩

theorem supLt {x y t : M} : supN x y <ₚ t ↔ x <ₚ t ∧ y <ₚ t := by
  unfold supN
  rcases Exec.leOrLt y x with h|h
  · rw [Exec.large h]
    exact ⟨fun u => ⟨u,leTrans (leSucc h) u⟩,And.left⟩
  · rw [Exec.small h]
    exact ⟨fun u => ⟨leTrans h (leTrans (leStep _) u),u⟩,And.right⟩

def hJoin (u : M) :=
  let t := head (F (F u))
  let a := F (G u)
  let b := G (G u)
  eqv t (tagAt 1 Z) (S (supN a b)) (eqv t (tagAt 1 O) (S a) Z)

def sym : PR 1 := .proj 0

theorem hJoinE (u : M) : at1 (hJoin sym) u = hJoin u := by
  change Tracks u (hJoin u) (hJoin sym)
  unfold hJoin;quote_model

def hRec : Recursor := ⟨Z,Z,Z,hJoin sym⟩
def height (x : M) := hRec.go x Z

theorem zeroSym (x : M) : at1 Z x = Z := Tracks.zero x

theorem heightTree (t l r : M) :
    height (tree t l r) =
    eqv t (tagAt 1 Z) (S (supN (height l) (height r))) (eqv t (tagAt 1 O) (S (height l)) Z) := by
  unfold height
  rw [Recursor.fork]
  simp only [show hRec.join = hJoin sym from rfl,show hRec.leftEnv = Z from rfl,show hRec.rightEnv = Z from rfl]
  rw [hJoinE]
  simp only [hJoin,zeroSym,fstPair,sndPair,tagTree]

theorem heightRigid (a : M) : height (rigid a) = Z := by
  rw [rigid,heightTree,eqvTags];simp only [show (3:Nat) ≠ 1 by decide, ↓reduceIte,eqvTags]

theorem heightTagged (c i a : M) : height (tagged c i a) = Z := by
  simp only [tagged,heightTree,eqvTags,show (4:Nat) ≠ 1 by decide, ↓reduceIte]

theorem heightArrow (x y : M) : height (arrow x y) = S (supN (height x) (height y)) := by
  rw [arrow,heightTree,eqvHit _ _ rfl]

theorem heightUni (x : M) : height (uni x) = S (height x) := by
  rw [uni,heightTree,eqvMiss _ _ (Ne.symm arU),eqvHit _ _ rfl]

#print axioms heightArrow
#print axioms heightUni
end Aperture.PRA.Finite.Expr
register_simp_attr omega_quote

