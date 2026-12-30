import StockSponsorPRADelayedMatrixEntry

/-!
**Search terms** · EqSubst | source inference | initial signed occurrences | matrix view
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
namespace StockSponsor.PRA.Delayed.Covariance
open Aperture.Bridge (PR)
open Aperture.PRA
open Aperture.Code (inc)
open Static (Rep Branch)
open Static.Matrix (rules View)
open StockD4BotRender (entryTag)
open Z3Source (Fm SortTy Tm)
open RichGentzen (E Br Tree)
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Model M]
variable {X : Type} {u : X → Nat} {v : X → View} {f : X → Fm} {c : X → Br}

open Static (Task Clause Calc)
open StockNatMatrixCov (Cell)
open Static.Matrix (Slot)
open StockIndexedUnifiedPRRawPaintRows (mapVec)

open Numeric (held)
open StockModelOrderedCat (size)
open StockModelEmptyGuardRoster (binary_m)
variable {s : X → SortTy} {a : X → E} {i : X → Nat}

open Numeric (bindScope guard slot guard_rep bind_eval level_val slot_eval)
open Linked (rightF rightT impF applyT rightF_eval rightT_eval impF_eval)
open Closing (proof)

open Numeric
open StockModelSourceGrammar (Parsed)

open Closing (inside check_deny check_affirm check_split check_offer)
open Linked (pairTerm binaryTerm wordTerm secondTerm atTerm Below Covers)

variable {I : M → Prop}

open Static.Occurrence (target inferAt)
open StockD4SourceRoofFactor (neg_cons pos_cons)
open StockD4NominalSourceLegal (nominalScope)
open StockIndexedSourcePRTermCheck (termHasPR)
open StockIndexedSourcePRWell (wfPR)


variable {l : X → Static.Scope} {k : X → Z3Source.Ctx} {y : X → E} {t : X → Tree}
variable {m n : X → Tm}

open StockTheoryLeafEnvelope (Request Rule)
open StockIndexedUnifiedPRArithmetic (inspectWord inspectNode)
open Static (ruleCode)
open Static.Provider (make0 make1 make2 make4)

noncomputable def viewAt (z : M) : M := by
  let p := Rep.ofInput (fun x : Request × SortTy × Tm × Tm × Fm => (x.1,Rule.eqSubst x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2))
  have a := Rep.extract p.second.out 1 (fun x => x.2.1)
    (by intro x; change inspectWord (ruleCode (.eqSubst x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)) _ = _; rw [ruleCode,inspectNode]; rfl)
  have b := Rep.extract p.second.out 2 (fun x => x.2.2.1)
    (by intro x; change inspectWord (ruleCode (.eqSubst x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)) _ = _; rw [ruleCode,inspectNode]; rfl)
  have c := Rep.extract p.second.out 3 (fun x => x.2.2.2.1)
    (by intro x; change inspectWord (ruleCode (.eqSubst x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)) _ = _; rw [ruleCode,inspectNode]; rfl)
  exact choose p.first.Scope_trace p.first.Request_context a p.first.Request_target
    (p.first.Scope_trace.Scope_term b) (p.first.Scope_trace.Scope_term c) z

theorem make (s a b f c d C : M) :
    let z := pairN (reqM d c C) (rule s a b f)
    let x := term a d
    let y := term b d
    let t := build f (viewAt z) (frame s x y C)
    at1 make4.out.pr z = if s = Z then wrap x y t else t := by
  intro z x y t
  unfold make4
  rw [branch]
  simp only [term_eval,Rep.Request_target,Rep.Scope_trace,Rep_first_M,Rep_second_M,Rep.requestFields,
    Rep_extract_M,Rep_ofInput_M,z,reqM,fstPair,sndPair,rule,fieldM_node4_1,fieldM_node4_2,
    fieldM_node4_3,fieldM_node4_4]
  rfl

theorem starts (s a b f c d C : M) :
    let v := viewAt (pairN (reqM d c C) (rule s a b f))
    lscope v = held s (term a d) d ∧ rscope v = held s (term b d) d := by
  let z := pairN (reqM d c C) (rule s a b f)
  let p := Rep.ofInput (fun x : Request × SortTy × Tm × Tm × Fm => (x.1,Rule.eqSubst x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2))
  let g := Rep.extract p.second.out 1 (fun x => x.2.1)
    (by intro x; change inspectWord (ruleCode (.eqSubst x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)) _ = _; rw [ruleCode,inspectNode]; rfl)
  let h := Rep.extract p.second.out 2 (fun x => x.2.2.1)
    (by intro x; change inspectWord (ruleCode (.eqSubst x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)) _ = _; rw [ruleCode,inspectNode]; rfl)
  let j := Rep.extract p.second.out 3 (fun x => x.2.2.2.1)
    (by intro x; change inspectWord (ruleCode (.eqSubst x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)) _ = _; rw [ruleCode,inspectNode]; rfl)
  have eq := scopes p.first.Scope_trace p.first.Request_context g p.first.Request_target
    (p.first.Scope_trace.Scope_term h) (p.first.Scope_trace.Scope_term j) z
  simpa only [g,h,j,p,term_eval,Rep.Scope_trace,Rep_first_M,Rep_second_M,Rep.requestFields,
    Rep_extract_M,Rep_ofInput_M,z,reqM,fstPair,sndPair,rule,fieldM_node4_1,fieldM_node4_2,
    fieldM_node4_3] using! eq

theorem signed_frame (s x y C a b : M) (h : Signed a b C) : Signed a b (frame s x y C) := by
  unfold frame
  split
  · constructor
    · iterate 4 apply memM_cons_tail
      exact h.1
    · iterate 4 apply memM_cons_tail
      exact h.2
  exact h

def Seed (I : M → Prop) := ∀ s a b f c d : M, Parsed .term a → Parsed .term b →
  Parsed .formula f → Source 27 (rule s a b f) c d → at2 wfPR f (context c s) = O →
  I (job f (viewAt (requestAt (rule s a b f) c d))
    (frame s (term a d) (term b d) (initial s a b f c d)))

theorem substitution (laws : Laws I) (seed : Seed I) : TreeSound (M:=M) 27 make4.out.pr := by
  intro p c d src
  obtain ⟨s,a,b,f,rfl,pa,pb,pf⟩ := payload p src.1 src.2.1
  let C := initial s a b f c d
  let v := viewAt (requestAt (rule s a b f) c d)
  let D := frame s (term a d) (term b d) C
  obtain ⟨wf,mem,own⟩ := owns s a b f c d pa pb pf src
  have ok := laws.checked f v D pf (seed _ _ _ _ _ _ pa pb pf src wf)
  have L : lscope v = held s (term a d) d := (starts s a b f c d C).1
  have R : rscope v = held s (term b d) d := (starts s a b f c d C).2
  unfold Own at ok
  rw [L,R] at ok
  have tree := ok (signed_frame _ _ _ _ _ _ own)
  change treeCheckM (at1 make4.out.pr (pairN (reqM d c C) (rule s a b f))) C = O
  rw [make]
  split
  · subst s
    apply wrap_ok _ _ _ _ mem
    have e : D = unpack (term a d) (term b d) C := by simp only [D,frame,ite_true]
    rw [← e]
    exact tree
  · rename_i nz
    have e : D = C := by simp only [D,frame,ite_eq_right nz]
    exact (congrArg (treeCheckM (build f v D)) e.symm).trans tree

open Aperture.PRA.Object (Derives plain)

structure Remaining (N : Type) [Ops N] [Model N] : Prop where
  comp : TreeSound (M:=N) 23 make0.out.pr
  ext : TreeSound (M:=N) 24 make1.out.pr
  ind : TreeSound (M:=N) 25 make2.out.pr
  matrix : ∃ P : N → Prop, Laws P ∧ Seed P

theorem afterMatrix (theory : ∀ (N : Type) [Ops N] [Model N], Remaining N) :
    Derives plain [] StockSponsor.PRA.Object.targetMatrix ∧
    Derives plain [] StockSponsor.PRA.Object.orderEmbedMatrix := by
  apply Linked.afterRefl
  intro N _ _
  obtain ⟨c,e,i,_,h,r⟩ := theory N
  exact ⟨c,e,i,substitution h r⟩

#print axioms make
#print axioms starts
#print axioms substitution
#print axioms afterMatrix
end StockSponsor.PRA.Delayed.Covariance
