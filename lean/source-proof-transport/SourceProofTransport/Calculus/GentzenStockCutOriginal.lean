import SourceProofTransport.Calculus.GentzenStockCutLogical

namespace Aperture.Tier.GentzenTypedECompositional.StockProfiles
open Z3Source
open Aperture.Pure.Oracle (E)

/-- Exchange the first two ordered seats in both representations.
The distinct formulas may happen to print identically. -/
def Quoted.exchangeR {F R c L a b} {d : Source.Proof c L [a,b]}
    (body : Quoted F R d) :
    Quoted F R (Source.unfocusR 1 (show insertAt? 1 a [b] = some [b,a] from rfl) d) where
  quote p q := body.quote p (.cons q.tail.head (.cons q.head .nil))
  sound Δ l k ρ p q fitL fitK := by
    cases k with
    | add i hi rest =>
      cases rest with
      | add j hj last =>
        cases last
        cases q with
        | cons ki rest =>
          cases rest with
          | cons kj last =>
            cases last
            exact body.sound Δ l (.add j hj (.add i hi .nil)) ρ p
              (.cons kj (.cons ki .nil)) fitL ⟨fitK.2.1,fitK.1,trivial⟩

theorem exchangeRetainsDistinctProfiles {F : Family} {a : Fm}
    (q₀ q₁ : F.Quote a → Nat) (separate : q₀ ≠ q₁) :
    let original : Neg F [a,a] := .cons q₀ (.cons q₁ .nil)
    let exchanged : Neg F [a,a] := .cons original.tail.head (.cons original.head .nil)
    exchanged.head = q₁ ∧ exchanged.head ≠ original.head :=
  ⟨rfl,Ne.symm separate⟩

theorem actual_proof_shape :
    StockHanded.actualCompiler =
      Source.cut
        (Source.wkL StockHanded.A (Source.unfocusR 1 rfl
          (Source.wkR StockHanded.A (Source.equalN StockHanded.c .zero))))
        (Source.moveN StockHanded.c .zero .zero StockHanded.A) := rfl

def actualTree (g : Aperture.Descent.Stream) (w : Source.Assignment) (R : Candidate) :
    Quoted (eqFamily g w R) R StockHanded.actualCompiler := by
  exact (((reflexivity StockHanded.c .zero g w R).weakRight (a:=StockHanded.A)
    |>.exchangeR).weakLeft (a:=StockHanded.A)).cut
      (.moveNum (eqNumProfile g w R) StockHanded.c .zero .zero StockHanded.A
        (eqClosedZeroTransport g w R .zero .zero))

theorem actualTree_quote (g : Aperture.Descent.Stream) (w : Source.Assignment) (R : Candidate)
    (p : Pos (eqFamily g w R) [StockHanded.A]) (q : Neg (eqFamily g w R) [StockHanded.A]) :
    (actualTree g w R).quote p q = q.head p.head + 15 := by
  cases p with
  | cons hp p =>
    cases p
    cases q with
    | cons hq q =>
      cases q
      rfl

theorem actualTree_same_code :
    StockHanded.actualCompiler.term StockHanded.gamma (.add 1 rfl .nil) (.add 0 rfl .nil) =
      .bind (.lam StockHanded.moveBody) (.bind Source.yes (.call 1 0)) :=
  StockHanded.exact_body

/-- This certificate is uniform over every admitted future target.
The closed evaluation at the actual old kept target is separate. -/
theorem actualTree_hereditary {g w R ρ p q}
    (fitL : Fits ρ (eqFamily g w R).Value (.add 1 rfl .nil : Source.Ls StockHanded.gamma [StockHanded.A]) p)
    (fitK : Fits ρ (consumer (eqFamily g w R) R)
      (.add 0 rfl .nil : Source.Rs StockHanded.gamma [StockHanded.A]) q) :
    Budget (.run StockHanded.body ρ) (q.head p.head+15) R := by
  rw [← actualTree_quote g w R p q]
  exact (actualTree g w R).sound StockHanded.gamma _ _ ρ p q fitL fitK

/-- Every hereditary source certificate gives a concrete initial debt
on the actual compiled E job. Older grants are still an independent
policy; the exact Nat invoice sits in one chosen ancestry stratum. -/
theorem Quoted.actual_seed {F R c L K} {d : Source.Proof c L K}
    (cert : Quoted F R d) (Δ : Source.Frame c) (l : Source.Ls Δ L) (k : Source.Rs Δ K)
    (ρ : Env) (p : Pos F L) (q : Neg F K)
    (pos : Fits ρ F.Value l p) (neg : Fits ρ (consumer F R) k q) (ancestry : Nat) :
    Nonempty (Ordinal.Fundamental (d.term Δ l k) ρ (cert.quote p q) ancestry R) := by
  obtain ⟨t,b,valid⟩ := cert.sound Δ l k ρ p q pos neg
  exact ⟨⟨t,b,valid,.push (Ordinal.empty ancestry) [certified b],rfl⟩⟩

#print axioms Quoted.actual_seed
#print axioms Quoted.exchangeR
#print axioms actual_proof_shape
#print axioms actualTree_hereditary

end Aperture.Tier.GentzenTypedECompositional.StockProfiles
