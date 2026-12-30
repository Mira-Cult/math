import StockSponsorPRADelayedNatRefl
import StockModelSourceSetRefl
import StockSponsorPRADelayedReadDispatch

/-!
**Search terms** · set reflexivity | legacy READ | source-owned equality | guarded singleton
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000
namespace StockSponsor.PRA.Delayed.Linked
open Aperture.Bridge (PR)
open Aperture.PRA
open StockIndexedUnifiedPRScaffold (lookupPR dropPR tailPR)
open StockModelOrderedCat (size len_map)
open StockModelEmptyGuardRoster (binary_m)
open StockWordFields (nth)
open StockIndexedSourcePRScope (natPR)
open Static (Rep)
open RichGentzen (E Br Line)
open Z3Source (Ctx SortTy NumTm Tm)
open StockNatMatrixCov (NumPlan NatPair)
open Numeric (readName describePR)
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Model M]
variable {X : Type} {u : X → Nat} {l : X → Static.Scope} {c : X → Ctx}
variable {t : X → NumTm} {h : X → Tm} {a : X → E} {s : X → SortTy} {C : X → Br}
variable {plan : X → NumPlan} {np : X → NatPair}

open Static.Occurrence (target inferAt)
open StockD4SourceRoofFactor (neg_cons)
open StockD4NominalSourceLegal (nominalScope)
open Closing (inside)
open StockModelCutInference (seqM)
open StockD4OldRootSigned (rootG)

open Static.Provider (make0 make1 make2 make3 make4)
open StockModelSourceSetRefl (rule varCode)
open RelateCodeModel.ReadRank (askJob)
open Static (tick period)
open Static.Relate (clauses)
open Numeric (eqAt)

def readResult (s x y D : M) :=
  G (run (tick clauses.entry clauses.turn)
    (at1 (period clauses.bound) (S (ReadLinear.askLimit s (node2M 0 x y))))
    (launchM clauses.entry (askJob s x y D) Z))

def HigherRead (M : Type) [Ops M] [Model M] :=
  ∀ (s i D : M), let x := ePM (S s) i
    memM (sPosM (eqAt (S s) x x)) D = O →
    memM (sNegM (eqAt (S s) x x)) D = O →
    treeCheckM (readResult (S s) x x D) D = O

theorem higher_word (f : Rep u l) (r : Rep u c) (g : Rep u s) (m : Rep u h) (z : Rep u C)
    (x j : M) (hs : at1 g.out.pr x = S j) :
    let y := Numeric.term (at1 m.out.pr x) (at1 f.out.pr x)
    at1 (f.Provider_refl r g m z).out.pr x = readResult (S j) y y (at1 z.out.pr x) := by
  intro y
  rw [SetRefl.selected_higher _ _ _ _ _ _ _ hs,SetRefl.higher_value_rep _ _ _ _ _ _ hs,
    Numeric.term_eval]
  rfl

theorem higher_make (s i c b D : M) :
    let y := readName b (S s) i
    at1 make3.out.pr (pairN (reqM b c D) (rule s i)) = readResult (S s) y y D := by
  intro y
  unfold make3
  rw [higher_word _ _ _ _ _ _ s]
  · simp only [Rep.Request_target,Rep.Scope_trace,Rep_first_M,Rep_second_M,Rep.requestFields,
      Rep_extract_M,Rep_ofInput_M,reqM,fstPair,sndPair,rule,fieldM_node2_2]
    rw [varCode,Numeric.term_set_eval _ _ (fieldM_node2_0 ..),fieldM_node2_1,fieldM_node2_2]
  rw [Rep_extract_M,Rep_second_M,Rep_ofInput_M,sndPair,rule,fieldM_node2_1]

theorem set_refl (ok : HigherRead M) (s i c b : M) (h : Source 26 (rule s i) c b) :
    let p := rule s i
    treeCheckM (at1 make3.out.pr (requestAt p c b))
      (at1 target.out.pr (pairN p (pairN c b))) = O := by
  intro p
  obtain ⟨eq,fit⟩ := StockModelSourceSetRefl.actual s i c b h.1 h.2.2.1
  have frame := surface p c b Z Z _ _ eq
  have N := frame.2.2.2.2
  rw [neg_cons] at N
  obtain ⟨j,e⟩ := N.here
  have neg := Anchored.original_membership j
  obtain ⟨bound,read⟩ := Roster.guard_hit p c b (S s) i fit
  obtain ⟨k,t⟩ := frame.2.2.1 _ bound
  have guard := Anchored.original_membership k
  rw [t,read,Numeric.guard,condNZ (Equations.nz _)] at guard
  have val : Numeric.term (varCode s i) b = readName b (S s) i := by
    rw [varCode,Numeric.term_set_eval _ _ (fieldM_node2_0 ..),fieldM_node2_1,fieldM_node2_2]
  rw [e] at neg
  change memM (sNegM (render (node3M 1 (S s) (varCode s i) (varCode s i)) b)) _ = O at neg
  rw [Numeric.render_equal,val] at neg
  have atom := Numeric.read_atom b (S s) i h.2.2.2.2
  unfold Numeric.atom at atom
  change treeCheckM (at1 make3.out.pr (pairN (reqM b c _) (rule s i))) _ = O
  rw [higher_make,atom]
  rw [atom] at guard neg
  exact ok _ _ _ guard neg

theorem reflexivity (ok : HigherRead M) : TreeSound (M:=M) 26 make3.out.pr := by
  intro p c b h
  rcases SetRefl.actual_shape p c b h.1 h.2.1 h.2.2.1 with ⟨t,rfl,_⟩|⟨s,i,rfl⟩
  · exact natural_refl t c b h
  exact set_refl ok s i c b h

#print axioms higher_make
#print axioms set_refl
#print axioms reflexivity
end StockSponsor.PRA.Delayed.Linked
