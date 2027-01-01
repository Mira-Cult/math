import OrdinalAnalysisAdaptersPAClockReflection436.MacroPrefixFamilies
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.MacroPrefix
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Identity
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M] {k:Nat}
attribute [local instance] Classical.propDecidable
attribute [local irreducible] logicalSizePR
/-- A fixed numeral stage bound implies a literal finite stage value
in every PRA model. -/
theorem belowLit (n:Nat)(x:M)(h:x<ₚlit n):∃ i:Nat,i<n∧x=lit i:=by
  induction n with
  | zero=>exact False.elim (noSuccZ _ h)
  | succ n ih=>
    change S x≤ₚS (lit n) at h
    rcases ltOrEq (lePred h) with lt|eq
    · obtain ⟨i,hi,e⟩:=ih lt;exact ⟨i,Nat.lt_succ_of_lt hi,e⟩
    · exact ⟨n,Nat.lt_succ_self n,eq⟩

/-- Exact finite Boolean conjunction of actual original arithmetic
checks, factored for all four static stage guards. -/
theorem macroBitsRead (gs:List (PR k))(v:Fin k→M):eval (allBits gs) v=O↔∀g∈gs,eval g v≠Z:=by
  induction gs with
  | nil=>rw [allBits,constE];exact ⟨fun _ _ h=>False.elim (List.not_mem_nil h),fun _=>rfl⟩
  | cons g gs ih=>
    rw [allBits,chooseE]
    by_cases h:eval g v=Z
    · rw [h,condZ,Equations.zero];exact ⟨fun e=>False.elim (Equations.nz _ e.symm),fun H=>False.elim (H _ List.mem_cons_self h)⟩
    · rw [condNZ h,ih];constructor
      · intro H a ha;rcases List.mem_cons.mp ha with rfl|ha
        · exact h
        · exact H a ha
      · intro H a ha;exact H a (List.mem_cons_of_mem _ ha)

theorem stageLimitRead (p:M)(n:Nat):at1 (ltIf stageP (constant n) (constant 1) .zero) p≠Z↔stage p<ₚlit n:=by
  unfold at1
  let v:=push p Fin.elim0
  change eval _ v≠Z↔_
  by_cases h:stage p<ₚlit n
  · rw [ltIfYes _ _ _ _ v (by rw [constE];exact h),constE];exact ⟨fun _=>h,fun _=>Equations.nz _⟩
  · rw [ltIfNo _ _ _ _ v (by rw [constE];exact (leOrLt _ _).resolve_right h),Equations.zero];exact ⟨fun t=>False.elim (t rfl),fun t=>False.elim (h t)⟩

theorem memberBitRead (a w:M):at2 memberPR' a w≠Z↔member a w:=by
  unfold member memberPR' at2
  simp only [eqIfE',twoE,Equations.proj,constE,Equations.zero]
  change (if deleteM a w=w then Z else O)≠Z↔(if deleteM a w=w then Z else O)=O
  split
  · exact ⟨fun h=>False.elim (h rfl),fun h=>False.elim (Equations.nz _ h.symm)⟩
  · exact ⟨fun _=>rfl,fun _=>Equations.nz _⟩

theorem validFieldsRead (p:M)(root:PR 1)(forms:List (PR 1))(limit:Nat)(extra:PR 1):
    at1 (validFieldsCode root forms limit extra) p=O↔
      stage p<ₚlit limit∧member (rawPos (at1 root p)) (base p)∧at1 extra p≠Z∧∀ f∈forms,at1 formHeightPR (at1 f p)≠Z:=by
  unfold validFieldsCode at1
  rw [macroBitsRead]
  constructor
  · intro H
    have hs:=H (ltIf stageP (constant limit) (constant 1) .zero) (by simp)
    have hm:=H (two memberPR' (positivePR root) baseP) (by simp)
    have me:at2 memberPR' (rawPos (at1 root p)) (base p)≠Z:=by
      rw [twoE,positivePR,pairE,Equations.zero] at hm;exact hm
    refine ⟨(stageLimitRead p limit).mp hs,(memberBitRead _ _).mp me,H extra (by simp),?_⟩
    intro f hf;have t:=H (one formHeightPR f) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨f,hf,rfl⟩))));rw [oneE] at t;exact t
  · intro H g hg
    simp only [List.mem_cons] at hg
    rcases hg with he|he|he|he
    · rw [he];exact (stageLimitRead p limit).mpr H.1
    · rw [he,twoE,positivePR,pairE,Equations.zero];exact (memberBitRead _ _).mpr H.2.1
    · rw [he];exact H.2.2.1
    · obtain ⟨f,hf,rfl⟩:=List.mem_map.mp he;rw [oneE];exact H.2.2.2 f hf

/-- Standard stage values select the intended fixed row; no computation
of arbitrary function code is involved. -/
theorem chooseStageAt (s:PR k)(v:Fin k→M)(n:Nat)(h:eval s v=lit n)(ls:List (Nat×PR k))(other:PR k):
    eval (chooseStage s ls other) v=(if let some r:=ls.find? (fun r=>r.1=n) then eval r.2 v else eval other v):=by
  rw [chooseStageEval]
  have eq:(fun r:Nat×PR k=>decide (eval s v=lit r.1))=(fun r=>decide (r.1=n)):=by
    funext r;rw [h];by_cases H:r.1=n
    · rw [H];simp
    · have ne:(lit n:M)≠lit r.1:=fun e=>H (litInjective _ _ e).symm
      simp [ne,H]
  rw [eq];rfl

theorem stageUnaryAt (p:M)(n:Nat)(h:stage p=lit n)(rows:List (Nat×PR 1))(r:PR 1)
    (hr:rows.find? (fun r=>r.1=n)=some (n,r)):at1 (stageUnary rows) p=at1 r p:=by
  unfold stageUnary at1;rw [chooseStageAt stageP _ n h,hr]

theorem stageBinaryAt (p i:M)(n:Nat)(h:stage p=lit n)(rows:List (Nat×PR 2))(r:PR 2)
    (hr:rows.find? (fun r=>r.1=n)=some (n,r)):at2 (stageBinary rows) p i=at2 r p i:=by
  unfold stageBinary at2
  have hs:eval (one stageP (.proj 0)) (push p (push i Fin.elim0))=lit n:=by rw [oneE,Equations.proj];exact h
  rw [chooseStageAt _ _ n hs,hr]

theorem litSub (a b:Nat):((lit a:M)⊖ₚlit b)=lit (a-b):=by
  induction a generalizing b with
  | zero=>rw [show (lit 0:M)=Z from rfl,Aperture.PRA.Packed.subZero,Nat.zero_sub];rfl
  | succ a ih=>cases b with
    | zero=>rw [show (lit 0:M)=Z from rfl,subZ];rfl
    | succ b=>rw [Nat.add_sub_add_right];change S (lit a)⊖ₚS (lit b)=lit (a-b);rw [subSS,ih]

theorem macroLitLe (a b:Nat)(h:a≤b):(lit a:M)≤ₚlit b:=by
  induction a generalizing b with
  | zero=>exact leZ _
  | succ a ih=>cases b with
    | zero=>omega
    | succ b=>exact leSucc (ih b (Nat.le_of_succ_le_succ h))

theorem macroStageLt (a b:Nat)(h:a<b):(lit a:M)<ₚlit b:=macroLitLe (a+1) b h

theorem macroCountStep (root:M)(n m:Nat)(h:n<m)(hm:m≤6):macroCountM root (lit m)<ₚmacroCountM root (lit n):=by
  unfold macroCountM;rw [litSub,litSub]
  let B:=S (at1 logicalSizePR root⊕ₚat1 logicalSizePR root)
  change S (B⊕ₚlit (6-m))≤ₚB⊕ₚlit (6-n)
  rw [←addS]
  apply leAddLeft
  exact macroLitLe (M:=M) (6-m+1) (6-n) (by omega)

theorem macroCountExit (root child:M)(n:Nat)(hn:n<6)(hs:at1 logicalSizePR child≤ₚat1 logicalSizePR root):
    S (at1 logicalSizePR child⊕ₚat1 logicalSizePR child)<ₚmacroCountM root (lit n):=by
  unfold macroCountM;rw [litSub]
  let R:=at1 logicalSizePR root;let C:=at1 logicalSizePR child
  have hsum:C⊕ₚC≤ₚR⊕ₚR:=leTrans (leAddRight hs C) (leAddLeft R hs)
  have hgap:S (S (R⊕ₚR))≤ₚS (R⊕ₚR)⊕ₚlit (6-n):=by
    have eq:S (S (R⊕ₚR))=S (R⊕ₚR)⊕ₚlit 1:=by change S (S (R⊕ₚR))=S (R⊕ₚR)⊕ₚS Z;rw [addS,addZ]
    rw [eq];apply leAddLeft;exact macroLitLe (M:=M) _ _ (by omega)
  exact leTrans (leSucc (leSucc hsum)) hgap

/-- Shared raw logical size estimates, independent of term lengths. -/
theorem sizeImpLeft (a b:M):at1 logicalSizePR a≤ₚat1 logicalSizePR (pairN (lit 3) (pairN a b)):=by rw [logicalSizeImp];exact leTrans (leParts _ _) (leStep _)
theorem sizeImpRight (a b:M):at1 logicalSizePR b≤ₚat1 logicalSizePR (pairN (lit 3) (pairN a b)):=by rw [logicalSizeImp];exact leTrans (leParts' _ _) (leStep _)
theorem sizeNegBody (a:M):at1 logicalSizePR a≤ₚat1 logicalSizePR (pairN (lit 4) a):=by rw [logicalSizeNeg];exact leStep _
theorem sizeAllBody (x a:M):at1 logicalSizePR a≤ₚat1 logicalSizePR (pairN (lit 5) (pairN x a)):=by rw [logicalSizeAll];exact leStep _
#print axioms validFieldsRead
#print axioms macroCountStep
#print axioms macroCountExit
end PALogic.Spec.PA.Signed.MacroPrefix
