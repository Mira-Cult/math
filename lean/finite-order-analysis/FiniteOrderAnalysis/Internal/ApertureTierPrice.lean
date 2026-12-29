import FiniteOrderAnalysis.Internal.ApertureTierTariff
import FiniteOrderAnalysis.Internal.ApertureTierProofOmega
import FiniteOrderAnalysis.Internal.ApertureTierShell

/-! The complete prescribed launch pair is the maximum, in each
    component, of a relation-only cost and a proof-only cost. The
    latter scans no specialization and builds no reader or CPS types.
    The fixed continuations can use Quick.width at the old ceiling. -/
namespace Aperture.Tier.Source.Target
open Z3Source Bridge Descent
open Native.Ask (Check charge legacy requests libraryCost)
open Native.Ask.Quick (ht pad score exactScore width exactWidth heightEq)
open Pure.Online (library)
open F3 (annotation)
open Pure.Oracle (E)

section
variable {Γ Δ : List Ty} {g h : Nat} {m : E} {a b : Ty} (c : Bool)

private theorem retag (e : Γ = Δ) (p : Check g Δ m a) (w : Check g Γ m a = Check g Δ m a)
    (r : Bool) : charge c (w.mpr p) r = charge c p r := by cases e; rfl

private theorem convertType (e : a = b) (p : Check g Γ m a)
    (w : Check g Γ m a = Check g Γ m b) (r : Bool) :
    charge c (w.mp p) r = charge c p r := by cases e; rfl

private theorem weakenCharge (d : Check g Γ m a) (tail : List Ty) (r : Bool) :
    charge c (weaken d tail) r = charge c d r := by
  induction d generalizing tail r with
  | ret | zero | succ | call | recN => rfl
  | lam _ ih | spec _ _ _ _ ih =>
    rw [weaken,charge,charge,ih]
  | bind _ _ ih jh => rw [weaken,charge,charge,ih,jh]
  | gen _ _ ih =>
    rw [weaken,charge,charge,retag c (List.map_append ..),ih]

private theorem legacyCharge {Δ : List Syntax.Proper} {v a}
    (p : Pure.Oracle.Check Δ v a) (hg : 1 ≤ g) (hh : 1 ≤ h) (r : Bool) :
    charge c (legacy hg p) r = charge c (legacy hh p) r := by
  induction p generalizing r with
  | ret | zero | succ | call | recN => rfl
  | lam _ ih => erw [legacy,legacy,charge,charge,ih]
  | bind _ _ ih jh => erw [legacy,legacy,charge,charge,ih,jh]
  | @gen Γ op m a w d ih =>
    erw [legacy,legacy,charge,charge,retag c (F3.context Γ op).symm,
      retag c (F3.context Γ op).symm,ih]
  | @spec Γ m a x w d ih =>
    erw [legacy,legacy]
    have eq := F3.specialized x a
    have adjust {g : Nat} {Δ : List Ty} (d : Check g Δ m
        (inst (F3.level x.operator) 0 (annotation x.body) (annotation a)))
        (e : Check g Δ m (annotation (Syntax.normalize x a)) =
            Check g Δ m (inst (F3.level x.operator) 0 (annotation x.body) (annotation a))) :
        charge c (e.mpr d) r = charge c d r :=
      convertType c eq d e.symm r
    erw [adjust,adjust,charge,charge,ih]; rfl

private theorem lamEq (p : Check g (a::Γ) m b) (q : Check h (a::Γ) m b)
    (e : charge c p false = charge c q false) :
    charge c (.lam p) false = charge c (.lam q) false := by rw [charge,charge,e]

private theorem bindEq {t : E} (p : Check g Γ m a) (q : Check h Γ m a)
    (w : Check g (a::Γ) t b) (z : Check h (a::Γ) t b)
    (e : charge c p false = charge c q false) (f : charge c w false = charge c z false) :
    charge c (.bind p w) false = charge c (.bind q z) false := by rw [charge,charge,e,f]

private theorem graphCost (n l : Nat) (p : PR 2) :
    charge c (graphTail n p) false = charge c (graphTail l p) false :=
  lamEq c _ _ (legacyCharge c (Analysis.bodyTyped p) _ _ _)

private theorem guardCost (n l : Nat) (p : PR 2) :
    charge c (guardTail n p) false = charge c (guardTail l p) false := by
  unfold guardTail
  refine lamEq c _ _ (bindEq c _ _ _ _ (lamEq c _ _ (lamEq c _ _ ?_)) rfl)
  exact legacyCharge c _ _ _ _

private theorem answerCost (n l : Nat) (p : PR 2) :
    charge c (answerTail n p) false = charge c (answerTail l p) false := by
  unfold answerTail
  refine bindEq c _ _ _ _ (lamEq c _ _ (lamEq c _ _ ?_)) rfl
  exact legacyCharge c _ _ _ _

private def priced (d : Check g Γ m a) :=
  if c then requests d else width d false

private theorem pricedEq (d : Check g Γ m a) : priced c d = charge c d false := by
  cases c
  · exact exactWidth _ _
  · exact (Native.Ask.requested d false).symm

private def stepFee (a b : Ty) (x y : Nat) :=
  max (if c then 0 else max (ht a + 6) (pad b + 12)) (max x y)

private theorem stepEq (a b : Ty) (x y : Nat) : stepFee c a b x y =
    max (Native.Meter.fee c (max (Native.Ask.height a + 6) (Native.Ask.shelf b + 12)))
      (max x y) := by rw [stepFee,pad,heightEq,heightEq]; rfl

private def assembly (n : Nat) (p : PR 2) (x : Nat) :=
  let a := annotation (Positive.ty (Analysis.sentence p))
  let b := annotation (Positive.PreT p)
  let t := annotation Counter.Pre
  stepFee c t .ground
    (stepFee c b t (stepFee c a b x (priced c (graphTail n p))) (priced c (guardTail n p)))
    (priced c (answerTail n p))

def relationCost (p : PR 2) := max (libraryCost c (library p)) (assembly c 3 p 0)

private theorem carry (a b : Ty) (x y z : Nat) :
    stepFee c a b (max x y) z = max x (stepFee c a b y z) := by
  unfold stepFee; ac_rfl

private theorem staticCost (n : Nat) (p : PR 2) (x : Nat) :
    assembly c n p x = max x (assembly c 3 p 0) := by
  dsimp only [assembly]
  rw [←carry,←carry,←carry,Nat.max_zero]
  simp only [pricedEq]
  rw [graphCost c n 3,guardCost c n 3,answerCost c n 3]

variable {n : Nat} (i : Input n)

private theorem fullPrice : charge c (oracle i).typed false =
    assembly c n i.code (charge c (proofTerm i).typed false) := by
  let d := weaken (proofTerm i).typed [annotation Counter.Op]
  let p := agreesTy (OpenLK.Model.Shared.target i.code)
  let e := congrArg (Check (ceiling n) [annotation Counter.Op] (proofTerm i).term) p
  have h := convertType c p d e false
  dsimp only [assembly]
  rw [stepEq,stepEq,stepEq,pricedEq,pricedEq,pricedEq]
  rw [←weakenCharge c (proofTerm i).typed [annotation Counter.Op],← h]
  rfl

def proofCost := if c then requests (proofTerm i).typed else score (proofTerm i).typed

theorem measuredCost :
    max (libraryCost c (library i.code)) (charge c (oracle i).typed false) =
      max (relationCost c i.code) (proofCost c i) := by
  have e : charge c (proofTerm i).typed false = proofCost c i := by
    cases c
    · exact (exactScore _ (proofTerm i).simple).symm
    · exact Native.Ask.requested _ _
  rw [fullPrice,staticCost,e,relationCost]
  ac_rfl
end

variable {n : Nat} (i : Input n)

/-- Price the fixed consumer at the old ceiling, the variable proof
    by its written tolls. A supplied formula or a generated annotation
    can itself be large; no complexity bound in erased Pf size follows. -/
def price :=
  (max (relationCost true i.code) (proofCost true i),
   3 * max (relationCost false i.code) (proofCost false i) + 6)

theorem priceEq : price i = budget i := by
  rw [budget,Native.Ask.launch,measuredCost true i,measuredCost false i]; rfl

theorem programPrice :
    (Factor.used (typed i).proof, guardFor (typed i).proof) = price i :=
  (measured i).trans (priceEq i).symm

def price? (n : Nat) (p : PR 2) (d : Pf) : Option (Nat × Nat) :=
  (read? n p d).map price

theorem priceSpec (n : Nat) (p : PR 2) (d : Pf) :
    price? n p d = budget? n p d := by
  unfold price? budget?
  rw [show (@price n) = @budget n from funext priceEq]

def unionPrice? (p : PR 2) (d : Pf) : Option (Nat × Nat) :=
  price? (Support.level d) p d

theorem unionPriceSpec (p : PR 2) (d : Pf) :
    unionPrice? p d = omega? p d := priceSpec _ p d

end Aperture.Tier.Source.Target
