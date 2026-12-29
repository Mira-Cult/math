import OperationalCommon.WOStrings.StockSponsorLiveWOStrings
import PaidScripts.Graph.Numeric


/-!
**Search terms** · strict finite stack budgets in the literal graph order | order
embedding on all finite words of bounded depth into genuine waiting positions
at width two below every larger width at the same grade.
-/
namespace StockSponsor.Live.WOEditor
open Z3Source Aperture
open Aperture.Bridge (PR test)


namespace Reserve
open Graph (GState GBox GOp follow follow_append)
open KB (Word before)
variable {g d n i j a h : Nat} {l : List GBox} {x y : GBox} {r w : Word}

open Graded.Wide (literal)

theorem samePrefix (u v w : Word) : before (u ++ v) (u ++ w) = before v w := by
  induction u <;> simp_all [before]

theorem compareLetters (i : Nat) (u v : Word) : before (letters i u) (letters i v) = before u v := by
  induction u generalizing v i with
  | nil => rfl
  | cons a u ih =>
    cases v with
    | nil => rfl
    | cons b v =>
      simp only [letters,before,samePrefix,ih]

theorem compareCode (h : Nat) (u v : Word) : before (code h u) (code h v) = before u v := by
  rw [code,code,samePrefix,compareLetters]

def mark (g h : Nat) (w : Word) := Graph.index g 2 (code h w)

theorem legal (g : Nat) (e : w.length ≤ h) : Graph.Legal (mark g h w) := by
  obtain ⟨_,_,_,a⟩ := ask g 0 e
  exact Graph.live a

theorem comparison (g : Nat) (a : w.length ≤ h) (b : r.length ≤ h) :
    test literal (mark g h w) (mark g h r) = 1 ↔ before w r := by
  rw [Graph.Numeric.yes,Graph.lt_iff (legal g a) (legal g b),mark,mark,
    Graph.index_word,Graph.index_word]
  simp [before,compareCode]

theorem below (e : w.length ≤ h) (d' : 2 < d) (a : Graph.Legal (Graph.index g d r)) :
    test literal (mark g h w) (Graph.index g d r) = 1 := by
  rw [Graph.Numeric.yes,Graph.lt_iff (legal g e) a,mark,Graph.index_word,Graph.index_word]
  simp [before,d']

#print axioms comparison
#print axioms below

end Reserve

end StockSponsor.Live.WOEditor
