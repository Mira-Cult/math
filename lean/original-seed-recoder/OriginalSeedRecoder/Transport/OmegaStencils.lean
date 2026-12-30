import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.OmegaCardShift
import OriginalSeedRecoder.Transport.SourceEndpoint
import OriginalSeedRecoder.Transport.SourceNumerals
import OriginalSeedRecoder.Transport.PrinterCardWidth
namespace Aperture.PRA.Finite.View
open Bridge Code Expr
open Exec (eqv eqvHit eqvMiss less leOrLt)
variable {M : Type} [Ops M] [Model M]

open Aperture.PRA.Finite.Printer (arrN blankN hitN boxN cardHeight maximumN maxLeft maxRight)
open Aperture.PRA.Finite.Expr.Plain (nativeB Wired hitWN)
local notation "printW" => Aperture.PRA.Finite.Printer.cardN
variable {v d w u z a b x y c i : M}

/-! The hypothesis tests every residual width no larger than the fixed
width d. Each subcard inherits P b, so one certificate is reusable at
two different depths even in a nonstandard object model. -/
def Wire (v d w z a b : M) :=
  ∀ j, j ≤ₚ d → F w ≤ₚ j →
    card d (printW j w) z Z a b ∧ wellWire v (printW j w)

def oneWire (j t : M) :=
  let w := F (G (G t))
  let k := printW j w
  BoolCode.either (BoolCode.lt j (F w))
    (BoolCode.both (Expr.cardN (F (G t)) k (F (G (G (G t)))) Z
      (F (G (G (G (G t))))) (G (G (G (G (G t)))))) (wellWireN (F t) k))

def wireTest : PR 2 := Code.one (oneWire (F sym) (G sym)) (Code.pair (.proj 0) (.proj 1))
def wireN (v d w z a b : M) :=
  at2 (Rows.every wireTest) (S d) (pairN v (pairN d (pairN w (pairN z (pairN a b)))))

theorem oneWireE (j t : M) : at2 wireTest j t = oneWire j t := by
  unfold at2 wireTest
  rw [oneE,pairE,Equations.proj,Equations.proj]
  change at1 (oneWire (F sym) (G sym)) (pairN j t) = _
  simp only [oneWire,omega_quote,fstPair,sndPair]

declare_model_quote qwireN for wireN [a, b, c, d, e, x] at v


theorem wireIff : wireN v d w z a b = O ↔ Wire v d w z a b := by
  simp only [wireN,Rows.everyIff,oneWireE,oneWire,fstPair,sndPair,
    BoolCode.either_iff,BoolCode.lt_iff,BoolCode.both_iff,Wire,card,wellWire]
  constructor
  · intro e j k h
    exact (e j (leSucc k)).resolve_left (fun r => notLT j (leTrans r h))
  · intro e j k
    rcases leOrLt (F w) j with h|h
    · exact .inr (e j (lePred k) h)
    · exact .inl h

theorem Wire.out (h : Wire v d w Z a b) : Wired nativeB v d w a b := by
  intro k
  obtain ⟨e,t⟩ := h d (leR _) k
  exact ⟨actualWires.mpr e,WIff.mpr t⟩

theorem Wire.wk (h : Wire v d w z a b) : Wire v d w z (Expr.wk a) (Expr.wk b) := by
  intro j k m
  obtain ⟨e,t⟩ := h j k m
  exact ⟨cardShift e Z O,t⟩

theorem wireArrow (l : Wire v d w z a x) (r : Wire v d u z b y)
    (m : height (arrow a b) ≤ₚ d) (n : height (arrow x y) ≤ₚ d) :
    Wire v d (arrN w u) z (arrow a b) (arrow x y) := by
  intro j k h
  rw [arrN,fstPair] at h
  obtain ⟨e,f⟩ := branchBound h
  have nz : j ≠ Z := fun p => by rw [p] at h;exact noSuccZ _ h
  have jk : P j ≤ₚ d := leTrans (leStep _) (by rw [← e];exact k)
  have a1 := l _ jk (leTrans (maxLeft ..) f)
  have b1 := r _ jk (leTrans (maxRight ..) f)
  rw [Aperture.PRA.Finite.Printer.cardArr]
  rw [heightArrow] at m n
  exact ⟨(cardArrow ..).mpr ⟨nz,cardHeight ..,cardHeight ..,m,n,a1.1,b1.1⟩,
    (wellWireArr ..).mpr ⟨nz,cardHeight ..,cardHeight ..,a1.2,b1.2⟩⟩

theorem wireArr (l : Wire v d w z a x) (r : Wire v d u z b y)
    (m : height (arr a b) ≤ₚ d) (n : height (arr x y) ≤ₚ d) :
    Wire v d (arrN w u) z (arr a b) (arr x y) :=
  wireArrow l.wk r.wk m n

theorem wireBox (l : Wire v d w (S z) a x)
    (m : height (uni a) ≤ₚ d) (n : height (uni x) ≤ₚ d) :
    Wire v d (boxN w) z (uni a) (uni x) := by
  intro j k h
  rw [boxN,fstPair] at h
  obtain ⟨e,f⟩ := branchBound h
  have nz : j ≠ Z := fun p => by rw [p] at h;exact noSuccZ _ h
  have jk : P j ≤ₚ d := leTrans (leStep _) (by rw [← e];exact k)
  have a1 := l _ jk f
  rw [Aperture.PRA.Finite.Printer.cardBox]
  rw [heightUni] at m n
  exact ⟨(cardUni ..).mpr ⟨nz,cardHeight ..,m,n,a1.1⟩,
    (wellWireBox ..).mpr ⟨nz,cardHeight ..,a1.2⟩⟩

theorem wireBlank (k : mobile z a) (h : height a ≤ₚ d) :
    Wire v d blankN z (ageShift z a) a := by
  intro j _ _
  rw [Aperture.PRA.Finite.Printer.cardBlank]
  exact ⟨(cardBlank ..).mpr (movingFlip (movingGap k h)),wellWireBlank ..⟩

theorem wireHit (h : c ≤ₚ v) (k : pull d c z a b) : Wire v d (hitN c) z a b := by
  intro j _ _
  rw [Aperture.PRA.Finite.Printer.cardHit]
  exact ⟨(cardHit ..).mpr (.inl ⟨rfl,k⟩),(wellWireHit ..).mpr h⟩

theorem hitExact (h : c ≤ₚ v) : hitWN v (S c) = hitN c := by
  rw [hitWN,predS]
  rcases ltOrEq h with p|rfl
  · rw [Exec.small p]
  · rw [Exec.large (leR _)]

theorem hitZero (v : M) (h : read (args a i) x) (k : valid x) (b : height x ≤ₚ d) :
    Wire v d (hitWN v O) Z (atNum a i) x := by
  rw [O,hitExact (leZ v)]
  apply wireHit (leZ _)
  apply pullIntro (Or.inl rfl) h
  rw [Exec.pin,condZ]
  exact movingId k b Z

#print axioms Wire.out
#print axioms wireArr
#print axioms hitZero
end Aperture.PRA.Finite.View
