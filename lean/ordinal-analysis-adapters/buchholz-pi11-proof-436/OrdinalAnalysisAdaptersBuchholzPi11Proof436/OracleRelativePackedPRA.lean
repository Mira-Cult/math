import OrdinalAnalysisAdaptersBuchholzPi11Proof436.OracleRelativeAtomicPRA
import OrdinalAnalysisAdaptersBuchholzPi11Proof436.RuntimeModelCore
import ParameterFreeReadersCoding.OracleEnvRules
import ParameterFreeReadersCoding.OracleLateBound
import ParameterFreeReadersCoding.OracleEntryCorrectRead
import ParameterFreeReadersCoding.OracleReverseEx
import ParameterFreeReadersCoding.OracleTagRead
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows Aperture.PRA.ParameterFreePathModel
open scoped Aperture.PRA.Packed
open _root_.ParameterFreeReaders.Buchholz.ID.PRSource
open _root_.ParameterFreeReaders.Buchholz.ID.ND (pathLookupPR pathSingletonPR pathExtendPR envTermPR bumpPR tableKeyPR clauseBoundPR)
open ParameterFreeReaders.PackedWords (lengthPR)
attribute [local instance] Classical.propDecidable
variable (history : PR 2) (op : PR 3)

theorem envLookupZeroPRA (a e e' : NTerm) :
    ClauseProof history op [graphAtom pathLookupPR [e',.num 0] a,(graphAtom envConsPR [a,e] e').neg] := by
  apply arithmeticImpModel history op _ [graphAtom envConsPR [a,e] e'] (by trivial) (by simp [graphAtom,Formula.arithmeticLiteral])
  intro M _ _ ν h
  have he := (envConsGraphM history op a e e' ν).mp (h _ (by simp))
  apply (pathLookupGraphM history op e' (.num 0) a ν).mpr
  rw [he,modelNTermZero,slotZ]

theorem envLookupSuccPRA (i : Nat) (a e e' x : NTerm) :
    ClauseProof history op [graphAtom pathLookupPR [e',.num (i+1)] x,(graphAtom envConsPR [a,e] e').neg,
      (graphAtom pathLookupPR [e,.num i] x).neg] := by
  apply arithmeticImpModel history op _ [graphAtom envConsPR [a,e] e',graphAtom pathLookupPR [e,.num i] x] (by trivial) (by simp [graphAtom,Formula.arithmeticLiteral])
  intro M _ _ ν h
  have he := (envConsGraphM history op a e e' ν).mp (h _ (by simp))
  have hx := (pathLookupGraphM history op e (.num i) x ν).mp (h _ (by simp))
  apply (pathLookupGraphM history op e' (.num (i+1)) x ν).mpr
  rw [he,numeralTermM,modelNumeral,slotS,←numeralTermM ν i]
  exact hx

theorem bumpModel {M : Type} [Ops M] [Model M] (k : Nat) (p : PR 1) (w : M) :
    at1 (bumpPR k p) w = modelSuccs (at1 p w) k := by
  induction k with
  | zero=>rfl
  | succ k ih=>
    change at1 (inc (bumpPR k p)) w=_
    unfold at1 at *
    rw [incE,ih]
    rfl

theorem envVarModel {M : Type} [Ops M] [Model M] (i : Nat) (w : M) :
    at1 (envTermPR (.var i)) w=slot (modelNumeral i) w := by
  unfold envTermPR at1
  rw [twoE,Equations.proj,constantM]
  change at2 pathLookupPR w (modelNumeral i)=_
  rw [pathLookupM]

theorem envOffsetModel {M : Type} [Ops M] [Model M] (i k : Nat) (w : M) :
    at1 (envTermPR ((.var i : NTerm).add k)) w=modelSuccs (slot (modelNumeral i) w) k := by
  cases k with
  | zero=>exact envVarModel i w
  | succ k=>
    change at1 (bumpPR (k+1) (envTermPR (.var i))) w=_
    rw [bumpModel,envVarModel]

theorem envTermConstPRA (n : Nat) (e : NTerm) :
    ClauseProof history op [graphAtom (envTermPR (.num n)) [e] (.num n)] := by
  apply clauseProofOfModel _ _ _ (by simp [graphAtom,Formula.arithmeticLiteral])
  intro M _ _ ν
  refine ⟨_,by simp,(graphAtomModel history op (envTermPR (.num n)) [e] rfl (.num n) ν).mpr ?_⟩
  rw [numeralTermM,envTermPR,constantM]

theorem envTermVarPRA (i k : Nat) (e x : NTerm) :
    ClauseProof history op [graphAtom (envTermPR ((.var i : NTerm).add k)) [e] (x.add k),
      (graphAtom pathLookupPR [e,.num i] x).neg] := by
  apply arithmeticImpModel history op _ [graphAtom pathLookupPR [e,.num i] x] (by trivial) (by simp [graphAtom,Formula.arithmeticLiteral])
  intro M _ _ ν h
  have hx := (pathLookupGraphM history op e (.num i) x ν).mp (h _ (by simp))
  apply (graphAtomModel history op _ [e] rfl _ ν).mpr
  rw [modelNTermAdd,hx,numeralTermM]
  change _=eval (envTermPR ((.var i : NTerm).add k)) (modelValuation [e] ν 1)
  rw [modelValuationCons]
  have e0 : modelValuation [] ν 0 = (fun i=>Fin.elim0 i) := by funext i; exact i.elim0
  rw [e0]
  change modelSuccs (slot (modelNumeral i) ((praNTerm e).val ν)) k=at1 (envTermPR ((.var i : NTerm).add k)) ((praNTerm e).val ν)
  rw [envOffsetModel]

theorem keyPositivePRA (tag : Nat) (e k : NTerm) :
    ClauseProof history op [.arith ltSymbol [.num 0,k] true,(graphAtom tableKeyPR [.num tag,e] k).neg] := by
  apply arithmeticImpModel history op _ [graphAtom tableKeyPR [.num tag,e] k] (by trivial) (by simp [graphAtom,Formula.arithmeticLiteral])
  intro M _ _ ν h
  have hk := (graphAtomModel history op tableKeyPR [.num tag,e] rfl k ν).mp (h _ (by simp))
  rw [modelValuationCons,modelValuationCons,tableKeyPR,incE,pairE,Equations.proj,Equations.proj] at hk
  apply (ltAtomModel history op (.num 0) k ν).mpr
  rw [modelNTermZero,hk]
  exact leSucc (leZ _)

theorem maxOnModel {M : Type} [Ops M] [Model M] {n : Nat} (is : List (Fin n)) (σ : Fin n→M)
    (i : Fin n) (hi : i∈is) : σ i ≤ₚ eval (ND.maxOn is) σ := by
  induction is with
  | nil=>cases hi
  | cons j is ih=>
    unfold ND.maxOn
    by_cases h : eval (ND.maxOn is) σ <ₚ σ j
    · rw [ltIfYes _ _ _ _ _ (by rwa [Equations.proj]),Equations.proj]
      rcases List.mem_cons.mp hi with rfl|hm
      · exact leR _
      · exact leTrans (ih hm) (leTrans (leStep _) h)
    · have hh : σ j ≤ₚ eval (ND.maxOn is) σ := (leOrLt _ _).resolve_right h
      rw [ltIfNo _ _ _ _ _ (by rwa [Equations.proj])]
      rcases List.mem_cons.mp hi with rfl|hm
      · exact hh
      · exact ih hm

theorem clauseBoundGuardPRA (keys : List NTerm) (k t : NTerm) (ht : t∈keys) :
    ClauseProof history op [.arith ltSymbol [t,k.succ] true,(graphAtom (clauseBoundPR keys.length) keys k).neg] := by
  apply arithmeticImpModel history op _ [graphAtom (clauseBoundPR keys.length) keys k] (by trivial) (by simp [graphAtom,Formula.arithmeticLiteral])
  intro M _ _ ν h
  have hk := (graphAtomModel history op (clauseBoundPR keys.length) keys rfl k ν).mp (h _ (by simp))
  obtain ⟨i,hi⟩ := List.mem_iff_getElem.mp ht
  let idx : Fin keys.length := ⟨i,hi.1⟩
  have hl := maxOnModel (List.finRange keys.length) (modelValuation keys ν keys.length) idx (by simp)
  change modelValuation keys ν keys.length idx≤ₚeval (clauseBoundPR keys.length) (modelValuation keys ν keys.length) at hl
  rw [←hk] at hl
  have he : modelValuation keys ν keys.length idx=(praNTerm t).val ν := by
    unfold modelValuation
    simp [idx,hi.1,hi.2]
  rw [he] at hl
  apply (ltAtomModel history op t k.succ ν).mpr
  rw [modelNTermSucc]
  exact leSucc hl

theorem selectedNumeralPRA (x a : NTerm) :
    ClauseProof history op [.arith eqSymbol [x,a.succ] true,.arith ltSymbol [.num 0,x] false,(graphAtom pred [x] a).neg] := by
  apply arithmeticImpModel history op _ [.arith ltSymbol [.num 0,x] true,graphAtom pred [x] a] (by trivial) (by simp [graphAtom,Formula.arithmeticLiteral])
  intro M _ _ ν h
  have hx := (ltAtomModel history op (.num 0) x ν).mp (h _ (by simp))
  have ha := (graphAtomModel history op pred [x] rfl a ν).mp (h _ (by simp))
  rw [modelValuationCons] at ha
  have e0 : modelValuation [] ν 0 = (fun i=>Fin.elim0 i) := by funext i; exact i.elim0
  rw [e0] at ha
  change (praNTerm a).val ν=Aperture.PRA.P ((praNTerm x).val ν) at ha
  rw [modelNTermZero] at hx
  apply (eqAtomModel history op x a.succ ν).mpr
  rw [modelNTermSucc]
  rcases casesZS ((praNTerm x).val ν) with he|⟨i,he⟩
  · rw [he] at hx
    exact False.elim (notLT _ hx)
  · rw [he,predS] at ha
    rw [he,ha]

theorem tagDistinctPRA (t : NTerm) (m n : Nat) (hne : m≠n) :
    ClauseProof history op [.arith eqSymbol [t,.num m] false,.arith eqSymbol [t,.num n] false] := by
  apply arithmeticImpModel history op _ [.arith eqSymbol [t,.num n] true] (by trivial) (by simp [Formula.arithmeticLiteral])
  intro M _ _ ν h
  have hn := (eqAtomModel history op t (.num n) ν).mp (h _ (by simp))
  apply (eqAtomNegModel history op t (.num m) ν).mpr
  intro hm
  have e:=hm.symm.trans hn
  rw [numeralTermM,numeralTermM] at e
  exact hne (numeralMInj _ _ e)

theorem ltStepSplitAtomicPRA (x y : NTerm) :
    ClauseProof history op [.arith eqSymbol [x,y] true,.arith ltSymbol [x,y] true,.arith ltSymbol [x,y.succ] false] := by
  apply clauseProofOfModel _ _ _ (by simp [Formula.arithmeticLiteral])
  intro M _ _ ν
  by_cases h : (praNTerm x).val ν<ₚ(praNTerm y.succ).val ν
  · rw [modelNTermSucc] at h
    rcases ltOrEq (lePred h) with hl|he
    · exact ⟨_,by simp,(ltAtomModel history op x y ν).mpr hl⟩
    · exact ⟨_,by simp,(eqAtomModel history op x y ν).mpr he⟩
  · exact ⟨_,by simp,(ltAtomNegModel history op x y.succ ν).mpr h⟩

namespace PRAReady
variable {B : Bank} {truth : Nat→List Nat→Bool} {history : PR 2} {op : PR 3}

theorem envLookupZero (parity : GraphParity truth) (a e e' : NTerm) :
    PRAReady history op (ND.envLookupZero (B:=B) parity a e e') := by
  intro A hA
  have he:A=[graphAtom pathLookupPR [e',.num 0] a,(graphAtom envConsPR [a,e] e').neg] := by
    simpa [ND.envLookupZero,ND.guardedArithmetic,StandardProof.atomicRoster] using hA
  subst A
  exact envLookupZeroPRA history op a e e'

theorem envLookupSucc (parity : GraphParity truth) (i : Nat) (a e e' x : NTerm) :
    PRAReady history op (ND.envLookupSucc (B:=B) parity i a e e' x) := by
  intro A hA
  have he:A=[graphAtom pathLookupPR [e',.num (i+1)] x,(graphAtom envConsPR [a,e] e').neg,(graphAtom pathLookupPR [e,.num i] x).neg] := by
    simpa [ND.envLookupSucc,ND.guardedArithmetic,StandardProof.atomicRoster] using hA
  subst A
  exact envLookupSuccPRA history op i a e e' x

theorem envTermGraphConst (parity : GraphParity truth) (n : Nat) (e : NTerm) :
    PRAReady history op (ND.envTermGraphConst (B:=B) parity n e) := by
  intro A hA
  have he:A=[graphAtom (envTermPR (.num n)) [e] (.num n)] := by
    simpa [ND.envTermGraphConst,ND.guardedArithmetic,StandardProof.atomicRoster] using hA
  subst A
  exact envTermConstPRA history op n e

theorem envTermGraphVar (parity : GraphParity truth) (i k : Nat) (e x : NTerm) :
    PRAReady history op (ND.envTermGraphVar (B:=B) parity i k e x) := by
  intro A hA
  have he:A=[graphAtom (envTermPR ((.var i : NTerm).add k)) [e] (x.add k),(graphAtom pathLookupPR [e,.num i] x).neg] := by
    simpa [ND.envTermGraphVar,ND.guardedArithmetic,StandardProof.atomicRoster] using hA
  subst A
  exact envTermVarPRA history op i k e x

theorem keyPositive (parity : GraphParity truth)
    (hLt : ∀ x y,truth ltSymbol [x,y]=true ↔ x<y) (tag : Nat) (e k : NTerm) :
    PRAReady history op (ND.keyPositive (B:=B) parity ltSymbol hLt tag e k) := by
  intro A hA
  have he:A=[.arith ltSymbol [.num 0,k] true,(graphAtom tableKeyPR [.num tag,e] k).neg] := by
    simpa [ND.keyPositive,ND.keyGraph,ND.active,ND.guardedArithmetic,StandardProof.atomicRoster] using hA
  subst A
  exact keyPositivePRA history op tag e k

theorem clauseBoundGuard (parity : GraphParity truth)
    (hLt : ∀ x y,truth ltSymbol [x,y]=true ↔ x<y) (keys : List NTerm) (k t : NTerm) (ht : t∈keys) :
    PRAReady history op (ND.clauseBoundGuard (B:=B) parity ltSymbol hLt keys k t ht) := by
  intro A hA
  have he:A=[.arith ltSymbol [t,k.succ] true,(graphAtom (clauseBoundPR keys.length) keys k).neg] := by
    simpa [ND.clauseBoundGuard,ND.guardedArithmetic,StandardProof.atomicRoster] using hA
  subst A
  exact clauseBoundGuardPRA history op keys k t ht

theorem selectedNumeral (parity : GraphParity truth)
    (hLt : ∀ x y,truth ltSymbol [x,y]=true ↔ x<y)
    (hEq : ∀ x y,truth eqSymbol [x,y]=true ↔ x=y) (x a : NTerm) :
    PRAReady history op (ND.selectedNumeral (B:=B) parity ltSymbol eqSymbol hLt hEq x a) := by
  intro A hA
  have he:A=[.arith eqSymbol [x,a.succ] true,.arith ltSymbol [.num 0,x] false,(graphAtom pred [x] a).neg] := by
    simpa [ND.selectedNumeral,ND.active,Formula.neg,ND.guardedArithmetic,StandardProof.atomicRoster] using hA
  subst A
  exact selectedNumeralPRA history op x a

theorem tagDistinct (hEq : ∀ x y,truth eqSymbol [x,y]=true ↔ x=y) (t : NTerm) (m n : Nat) (hne : m≠n) :
    PRAReady history op (ND.tagDistinct (B:=B) eqSymbol hEq t m n hne) := by
  intro A hA
  have he:A=[.arith eqSymbol [t,.num m] false,.arith eqSymbol [t,.num n] false] := by
    simpa [ND.tagDistinct,ND.guardedArithmetic,StandardProof.atomicRoster] using hA
  subst A
  exact tagDistinctPRA history op t m n hne

theorem ltStepSplit (hLt : ∀ x y,truth ltSymbol [x,y]=true ↔ x<y)
    (hEq : ∀ x y,truth eqSymbol [x,y]=true ↔ x=y) (x y : NTerm) :
    PRAReady history op (ND.ltStepSplit (B:=B) ltSymbol eqSymbol hLt hEq x y) := by
  intro A hA
  have he:A=[.arith eqSymbol [x,y] true,.arith ltSymbol [x,y] true,.arith ltSymbol [x,y.succ] false] := by
    simpa [ND.ltStepSplit,ND.mergeDisj,StandardProof.atomicRoster] using hA
  subst A
  exact ltStepSplitAtomicPRA history op x y

theorem impossibleBetweenZeroOne (hLt : ∀ x y,truth ltSymbol [x,y]=true ↔ x<y) (j : NTerm) (Q : Formula) :
    PRAReady history op (ND.impossibleBetweenZeroOne (B:=B) ltSymbol hLt j Q) := by
  intro A hA
  have he:A=[.arith ltSymbol [.num 0,j] false,.arith ltSymbol [j,.num 1] false] := by
    simpa [ND.impossibleBetweenZeroOne,StandardProof.atomicRoster] using hA
  subst A
  exact impossibleZeroOnePRA history op j

end PRAReady

#print axioms envTermVarPRA
#print axioms clauseBoundGuardPRA
#print axioms selectedNumeralPRA
end ParameterFreeReaders.Buchholz.ID.Candidates
