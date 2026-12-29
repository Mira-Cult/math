import OperationalCommon.WORead.StockSponsorLiveWOReadSlots


/-!
**Search terms** · exact inverse of Formula.represent, arity and slots,
no evaluation, bounded by the number of formula nodes. The speculative
parser can default on malformed syntax. The root check reprints and
compares the entire sentence.
-/
namespace StockSponsor.Live.WOEditor
open Z3Source Aperture
open Aperture.Bridge (PR test)

namespace Decode

open Formula (shift exVec conjunction represent)

def nodes : Fm → Nat
  | .all _ a | .ex _ a | .neg a => nodes a + 1
  | .and a b | .imp a b | .or a b => nodes a + nodes b + 1
  | _ => 1

theorem vecNodes (m : Nat) (a : Fm) : nodes (exVec m a) = nodes a + m := by
  induction m generalizing a with
  | zero => rfl
  | succ m ih => rw [exVec,ih,nodes]; omega

theorem argNodes (m : Nat) (f : Fin m → Fm) (i : Fin m) :
    nodes (f i) ≤ nodes (conjunction m f) := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    rw [conjunction,nodes]
    cases i using Fin.cases with
    | zero => omega
    | succ i =>
      have := ih (fun j => f j.succ) i
      omega

abbrev Reader := (n : Nat) → Slots n → Fm → PR n

def recur (r : Reader) (b f : Fm) : (n : Nat) → Slots n → PR n
  | 0, _ => .zero
  | n+1, s => .recN (r n (base s) b) (r (n+2) (step s) f)

def inc : (n : Nat) → PR n
  | 1 => .succ
  | _ => .zero

def parse (r : Reader) (n : Nat) (s : Slots n) (a : Fm) : PR n :=
  match peel a with
  | (_, .eq .nat _ (.num (.var j))) => ((find n s j).map PR.proj).getD .zero
  | (_, .eq .nat _ (.num (.succ _))) => inc n
  | (m, .and gs f) => .comp (r m (head m) f) (fun i => r n (bump m s) (args m gs i))
  | (_, .all (.set .nat) (.imp (.and (.all .nat (.imp b _))
      (.all .nat (.all .nat (.all .nat (.imp (.and _ f) _))))) _)) => recur r b f n s
  | _ => .zero

def decode : Nat → Reader
  | 0 => fun _ _ _ => .zero
  | z+1 => parse (decode z)

theorem parseComp (m n : Nat) (r : Reader) (s : Slots n) (g : Fin m → Fm) (f : Fm) :
    parse r n s (exVec m (.and (conjunction m g) f)) =
      .comp (r m (head m) f) (fun i => r n (bump m s) (g i)) := by
  unfold parse
  rw [peeled]
  simp only [peel,Nat.zero_add,bundled]

theorem recover {n : Nat} (p : PR n) (s : Slots n) (h : Distinct s) (y : NumTm)
    (z : Nat) (l : nodes (represent p (vars s) y) ≤ z) :
    decode z n s (represent p (vars s) y) = p := by
  induction p generalizing z y with
  | zero => cases z <;> rfl
  | succ =>
    cases z with
    | zero => exact False.elim (Nat.not_succ_le_zero 0 l)
    | succ => rfl
  | proj i =>
    cases z with
    | zero => exact False.elim (Nat.not_succ_le_zero 0 l)
    | succ z =>
      change ((find _ s (s i)).map PR.proj).getD .zero = _
      rw [found h]
      rfl
  | @comp n m f gs hf hg =>
    rw [represent,vecNodes,nodes,bumpVars] at l
    cases z with
    | zero => omega
    | succ z =>
      rw [decode,represent,parseComp]
      refine congr (congrArg (@PR.comp n m) (hf (head m) (headOK m) _ z ?_)) (funext fun i => ?_)
      · unfold vars head at *
        omega
      · rw [bumpVars]
        apply hg i _ (bumpOK m h)
        have q := argNodes m (fun i => represent (gs i) (vars (bump m s)) (.var i)) i
        omega
  | @recN n b f hb hf =>
    rw [represent] at l
    simp only [nodes,baseVars,stepVars] at l
    cases z with
    | zero => omega
    | succ z =>
      rw [decode,represent]
      change PR.recN (decode z n (base s) (represent b _ (.var 0)))
        (decode z (n+2) (step s) (represent f _ (.var 0))) = _
      rw [baseVars,stepVars,hb (base s) (baseOK h) _ z (by omega),
        hf (step s) (stepOK h) _ z (by omega)]

def extract (a : Fm) := decode (nodes a) 2 (head 2) a

theorem formula (p : PR 2) : extract (Formula.formula p) = p := by
  have e : Formula.terms (.var 0) (Formula.terms (.var 1) Fin.elim0) = vars (head 2) := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => cases i using Fin.cases with
      | zero => rfl
      | succ j => exact Fin.elim0 j
  unfold extract Formula.formula
  rw [e]
  exact recover _ _ (headOK _) _ _ (Nat.le_refl _)

#print axioms formula

end Decode

end StockSponsor.Live.WOEditor
