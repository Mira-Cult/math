import PRAL2BridgeMathlib436.LiteralInstantiationTruth
import PRAL2BridgeMathlib436.LiteralVacuousRows

/-! Truth of rows five and eight of the original source verifier on
arbitrary accepted raw instantiation instances. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.CodedOmega.Literal.L2Transfer
open L2Logic.L2 L2Logic.ACA0.Context L2Logic.Arithmetized PALogic.Spec.PA PALogic.PAControls PALogic.PRRepresentation Aperture.Bridge Aperture.Code LogicCommon.Hilbert
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
open ModelArithmetic
variable {T : L2.Form→Prop} {Γ : List L2.Form}
attribute [local instance] Classical.propDecidable
local notation "pair" => Aperture.Code.pair

def safeRowGuard (num : Bool) (i j k : Nat) : PR 1 :=
  two (safePR num) (pair (rowArg i) (rowArg j)) (rowArg k)
def instCode {m : Nat} (num : Bool) (tag : Nat) (x t p : PR m) :=
  code2 3 (code2 tag x p) (subResult num p x t)
def instRowResult (num : Bool) (tag : Nat) := instCode num tag (rowArg 0) (rowArg 1) (rowArg 2)
def instHeightRoster (num : Bool) := if num then [termHeightArg 1,heightArg 2] else [heightArg 2]

theorem rowSafeModel {M : Type} [Ops M] [Model M] (num : Bool) (i j k : Nat) (xs : Fin 4→M) :
    eval (lift2 (axInputGuard (safeRowGuard num i j k))) xs=O→
      safeM num (eval (lift2 (axArg i)) xs) (eval (lift2 (axArg j)) xs) (eval (lift2 (axArg k)) xs)≠Z := by
  intro h
  simp only [lift2M,at2,axInputGuard,nonzeroPRModel,oneE,at1,safeRowGuard,twoE,pairE,rowArg,listArgM,Equations.proj] at h
  simp only [lift2M,at2,axArg,listArgM]
  intro e
  have z:=h
  change (if safeM num (slot (lit i) (eval axInput (Aperture.PRA.push (xs 0) (Aperture.PRA.push (xs 1) Fin.elim0))))
    (slot (lit j) (eval axInput (Aperture.PRA.push (xs 0) (Aperture.PRA.push (xs 1) Fin.elim0))))
    (slot (lit k) (eval axInput (Aperture.PRA.push (xs 0) (Aperture.PRA.push (xs 1) Fin.elim0))))=Z then Z else O)=O at z
  rw [ite_eq_left e] at z
  exact Equations.nz Z z.symm

theorem guardAnd {m : Nat} (p q : PR m) (ts : Fin m→Term)
    (dp:D T Γ (graph p ts (.num 1))) (dq:D T Γ (graph q ts (.num 1))) :
    D T Γ (graph (andPR p q) ts (.num 1)) := by
  apply graphFromModelPredicateImp2 _ _ _ ?_ ts dp dq
  intro M _ _ xs hp hq
  rw [andPRModel,hp,ite_eq_right (show (O:M)≠Z from Equations.nz Z)]
  exact hq

theorem substitutionGuardFromFacts (num : Bool) (i j k : Nat) (e n a b : Term)
    (vp:D T Γ ((formValid (lift2 (axArg k))).compile (terms4 e n a b)))
    (vt:num=true→D T Γ ((termValid (lift2 (axArg j))).compile (terms4 e n a b)))
    (g:D T Γ (graph (lift2 (axInputGuard (safeRowGuard num i j k))) (terms4 e n a b) (.num 1))) :
    D T Γ (graph (subGuard num (lift2 (axArg k)) (lift2 (axArg i)) (lift2 (axArg j))) (terms4 e n a b) (.num 1)) := by
  cases num
  · apply graphFromModelPredicateImp2 _ _ _ ?_ (terms4 e n a b) vp g
    intro M _ _ xs a c
    apply (subGuardIff false _ _ _ xs).mpr
    exact ⟨(formValidModel _ _).mp a,(fun h=>by cases h),rowSafeModel false i j k xs c⟩
  · let p:=formValidProgram (lift2 (axArg k))
    let t:=termValidProgram (lift2 (axArg j))
    have both:=guardAnd p t (terms4 e n a b) vp (vt rfl)
    apply graphFromModelPredicateImp2 _ _ _ ?_ (terms4 e n a b) both g
    intro M _ _ xs a c
    apply (subGuardIff true _ _ _ xs).mpr
    rw [andPRModel] at a
    have np:eval p xs≠Z:=by intro h;rw [ite_eq_left h] at a;exact Equations.nz Z a.symm
    rw [ite_eq_right np] at a
    have pp:eval p xs=O:=by
      apply (formValidModel (lift2 (axArg k)) xs).mpr
      intro ee
      apply np
      have le : eval (one formHeightLiteral (lift2 (axArg k))) xs≤ₚeval (.zero : PR 4) xs:=by
        rw [Equations.zero,oneE]
        change formHeightM (eval (lift2 (axArg k)) xs)≤ₚZ
        rw [ee]; exact leR _
      unfold p formValidProgram
      rw [ltIfNo _ _ _ _ _ le,Equations.zero]
    exact ⟨(formValidModel _ _).mp pp,fun _=>(termValidModel _ _).mp a,rowSafeModel true i j k xs c⟩

theorem instRowResultModel {M : Type} [Ops M] [Model M] (num : Bool) (tag : Nat) (xs : Fin 4→M) :
    eval (lift2 (one (instRowResult num tag) axInput)) xs=
      eval (instCode num tag (lift2 (axArg 0)) (lift2 (axArg 1)) (lift2 (axArg 2))) xs := by
  simp only [lift2M,at2,oneE,at1,instRowResult,instCode,code2,pairE,constE,rowArg,listArgM,Equations.proj,axArg,subResult,twoE]
  rfl

theorem instRowTruth {R S : Nat} (h:InstanceRules T Γ R S) (i : Fin literalRows.length)
    (num : Bool) (tagQ : Nat) (ht:if num then tagQ=5 else tagQ=6)
    (row:literalRows[i]=rowPR 3 (instHeightRoster num) (safeRowGuard num 0 1 2) (instRowResult num tagQ))
    (e n a b c : Term) (ok:D T Γ (graph axChecked (args2 e n) (.num 1)))
    (tag:D T Γ (graph (axTag i.val) (args2 e n) (.num 1))) (dc:D T Γ (graph bodyConclusion (args2 e n) c)) :
    D T Γ (satAt S c a b) := by
  have facts:=axRowFacts i 3 (instHeightRoster num) (safeRowGuard num 0 1 2) (instRowResult num tagQ) row (args2 e n) ok tag
  have vp:=axArgValidLift 2 e n a b (facts.heights _ (by cases num <;> simp [instHeightRoster]))
  have vt : num=true→D T Γ ((termValid (lift2 (axArg 1))).compile (terms4 e n a b)):=by
    intro he
    exact axTermValidLift 1 e n a b (facts.heights _ (by simp [instHeightRoster,he]))
  have g0: D T Γ (graph (lift2 (axInputGuard (safeRowGuard num 0 1 2))) (terms4 e n a b) (.num 1)):=
    (lift2Value _ e n a b _).mpr facts.guardValid
  have g:=substitutionGuardFromFacts num 0 1 2 e n a b vp vt g0
  have d:=computedInstantiation h num tagQ ht (lift2 (axArg 0)) (lift2 (axArg 1)) (lift2 (axArg 2)) (.proj 2) (.proj 3) (terms4 e n a b) g
  have code:=schemaCodeReadback (instRowResult num tagQ) _ e n a b c (fun _ _ _ xs=>instRowResultModel num tagQ xs) dc facts.conclusionMatches
  exact (satValue S _ (.proj 2) (.proj 3) (terms4 e n a b) c a b code (eqRefl _) (eqRefl _)).mp d

theorem row5Truth {R S : Nat} (h:InstanceRules T Γ R S) (e n a b c : Term)
    (ok:D T Γ (graph axChecked (args2 e n) (.num 1))) (tag:D T Γ (graph (axTag 5) (args2 e n) (.num 1)))
    (dc:D T Γ (graph bodyConclusion (args2 e n) c)) : D T Γ (satAt S c a b) :=
  instRowTruth h ⟨5,by decide⟩ true 5 rfl rfl e n a b c ok tag dc

theorem row8Truth {R S : Nat} (h:InstanceRules T Γ R S) (e n a b c : Term)
    (ok:D T Γ (graph axChecked (args2 e n) (.num 1))) (tag:D T Γ (graph (axTag 8) (args2 e n) (.num 1)))
    (dc:D T Γ (graph bodyConclusion (args2 e n) c)) : D T Γ (satAt S c a b) :=
  instRowTruth h ⟨8,by decide⟩ false 6 rfl rfl e n a b c ok tag dc

#print axioms row5Truth
#print axioms row8Truth
end L2Logic.CodedOmega.Literal.L2Transfer
