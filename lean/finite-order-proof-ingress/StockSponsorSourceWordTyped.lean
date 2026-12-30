import StockSponsorSourceWordGrammar

/-! Canonical-word recognition on arbitrary naturals, not just adequacy
on already typed Pf. The constructor table below is the original source
grammar: no evaluators, annotations, cursor trace or guessed proof. -/
set_option autoImplicit false
set_option warningAsError true
namespace StockSponsorSourceWordTyped
open StockSponsorSourceWordCheck
open StockSponsorSourceWordGrammar
open Aperture.Bridge (PR)
open Aperture.Code (unary)
open Aperture.Batch (encode decode decoded)
open Aperture.KB (pack)
open Aperture.Tier.RigidLazyCompiler.SourceCodes (node proof proofPositive number term form seq ax)
open StockIndexedSourcePREquality (nodeEq)
open StockIndexedUnifiedPRScaffold (vec)
open StockIndexedUnifiedPRSourceArena (vecInjective)
open StockIndexedSourcePRBounds (packVec)
open Z3Source (NumTm Tm Fm Seq Pf PAAxiom SortTy)

def Image : Kind → Nat → Prop
  | .numeral,w => ∃ n : NumTm, number n = w
  | .term,w => ∃ a : Tm, term a = w
  | .formula,w => ∃ a : Fm, form a = w
  | .forms,w => ∃ as : List Fm, pack (as.map form) = w
  | .sequent,w => ∃ q : Seq, seq q = w
  | .proof,w => ∃ p : Pf, proof p = w

theorem pick_mem {tag : Nat} {ss : List Slot} {r : List Rule} :
    pick tag r = some ss → (tag,ss) ∈ r := by
  induction r with
  | nil => simp [pick]
  | cons m r ih =>
    rcases m with ⟨a,rs⟩
    by_cases e : tag = a
    · subst a
      simp only [pick,ite_true,Option.some.injEq]
      intro x
      subst rs
      exact List.mem_cons_self ..
    · simp only [pick,ite_eq_right e]
      exact fun h => List.mem_cons_of_mem _ (ih h)

theorem ax_inv {n : Nat} (h : n < 6) : ∃ a : PAAxiom, ax a = n := by
  have e : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨.succNeZero,rfl⟩
  · exact ⟨.succInj,rfl⟩
  · exact ⟨.addZero,rfl⟩
  · exact ⟨.addSucc,rfl⟩
  · exact ⟨.mulZero,rfl⟩
  · exact ⟨.mulSucc,rfl⟩

theorem empty_args {ks : List Nat} (h : Fits Image [] ks) : ks=[] := by
  cases h
  rfl

theorem args1 {s0 : Slot} {xs : List Nat} (h : Fits Image [s0] xs) :
    ∃ a0, xs = [a0] ∧ SlotFits Image s0 a0 := by
  cases h with
  | cons h t =>
    cases t
    exact ⟨_,rfl,h⟩

theorem args2 {s0 s1 : Slot} {xs : List Nat} (h : Fits Image [s0,s1] xs) :
    ∃ a0 a1, xs = [a0,a1] ∧ SlotFits Image s0 a0 ∧ SlotFits Image s1 a1 := by
  cases h with
  | cons h t =>
    rcases args1 t with ⟨a1,rfl,H1⟩
    exact ⟨_,a1,rfl,h,H1⟩

theorem args3 {s0 s1 s2 : Slot} {xs : List Nat} (h : Fits Image [s0,s1,s2] xs) :
    ∃ a0 a1 a2, xs = [a0,a1,a2] ∧ SlotFits Image s0 a0 ∧ SlotFits Image s1 a1 ∧ SlotFits Image s2 a2 := by
  cases h with
  | cons h t =>
    rcases args2 t with ⟨a1,a2,rfl,H1,H2⟩
    exact ⟨_,a1,a2,rfl,h,H1,H2⟩

theorem args4 {s0 s1 s2 s3 : Slot} {xs : List Nat} (h : Fits Image [s0,s1,s2,s3] xs) :
    ∃ a0 a1 a2 a3, xs = [a0,a1,a2,a3] ∧ SlotFits Image s0 a0 ∧ SlotFits Image s1 a1 ∧ SlotFits Image s2 a2 ∧ SlotFits Image s3 a3 := by
  cases h with
  | cons h t =>
    rcases args3 t with ⟨a1,a2,a3,rfl,H1,H2,H3⟩
    exact ⟨_,a1,a2,a3,rfl,h,H1,H2,H3⟩

theorem numeral_node (tag : Nat) (xs : List Nat) :
    Image .numeral (node tag xs) ↔ ∃ ss, pick tag (clauses .numeral) = some ss ∧ Fits Image ss xs := by
  constructor
  · rintro ⟨(p : NumTm),h⟩
    cases p
    case var a0 =>
      simp only [number,nodeEq] at h
      rcases h with ⟨rfl,rfl⟩
      exact ⟨[.scalar],rfl,.cons trivial (.nil)⟩
    case zero =>
      simp only [number,nodeEq] at h
      rcases h with ⟨rfl,rfl⟩
      exact ⟨[],rfl,.nil⟩
    case succ a0 =>
      simp only [number,nodeEq] at h
      rcases h with ⟨rfl,rfl⟩
      exact ⟨[.child .numeral],rfl,.cons ⟨a0,rfl⟩ (.nil)⟩
    case add a0 a1 =>
      simp only [number,nodeEq] at h
      rcases h with ⟨rfl,rfl⟩
      exact ⟨[.child .numeral,.child .numeral],rfl,.cons ⟨a0,rfl⟩ (.cons ⟨a1,rfl⟩ (.nil))⟩
    case mul a0 a1 =>
      simp only [number,nodeEq] at h
      rcases h with ⟨rfl,rfl⟩
      exact ⟨[.child .numeral,.child .numeral],rfl,.cons ⟨a0,rfl⟩ (.cons ⟨a1,rfl⟩ (.nil))⟩
  · rintro ⟨ss,select,fit⟩
    have h := pick_mem select
    clear select
    simp only [clauses,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
    rcases h with h|h|h|h|h
    · rcases h with ⟨rfl,rfl⟩
      rcases args1 fit with ⟨a0,rfl,H0⟩
      clear H0
      exact ⟨.var a0,rfl⟩
    · rcases h with ⟨rfl,rfl⟩
      have h := empty_args fit
      subst xs
      exact ⟨.zero,rfl⟩
    · rcases h with ⟨rfl,rfl⟩
      rcases args1 fit with ⟨a0,rfl,H0⟩
      rcases H0 with ⟨b0,rfl⟩
      exact ⟨.succ b0,rfl⟩
    · rcases h with ⟨rfl,rfl⟩
      rcases args2 fit with ⟨a0,a1,rfl,H0,H1⟩
      rcases H0 with ⟨b0,rfl⟩
      rcases H1 with ⟨b1,rfl⟩
      exact ⟨.add b0 b1,rfl⟩
    · rcases h with ⟨rfl,rfl⟩
      rcases args2 fit with ⟨a0,a1,rfl,H0,H1⟩
      rcases H0 with ⟨b0,rfl⟩
      rcases H1 with ⟨b1,rfl⟩
      exact ⟨.mul b0 b1,rfl⟩

theorem term_node (tag : Nat) (xs : List Nat) :
    Image .term (node tag xs) ↔ ∃ ss, pick tag (clauses .term) = some ss ∧ Fits Image ss xs := by
  constructor
  · rintro ⟨(p : Tm),h⟩
    cases p
    case num a0 =>
      simp only [term,nodeEq] at h
      rcases h with ⟨rfl,rfl⟩
      exact ⟨[.child .numeral],rfl,.cons ⟨a0,rfl⟩ (.nil)⟩
    case setVar a0 a1 =>
      simp only [term,nodeEq] at h
      rcases h with ⟨rfl,rfl⟩
      exact ⟨[.scalar,.scalar],rfl,.cons trivial (.cons trivial (.nil))⟩
  · rintro ⟨ss,select,fit⟩
    have h := pick_mem select
    clear select
    simp only [clauses,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
    rcases h with h|h
    · rcases h with ⟨rfl,rfl⟩
      rcases args1 fit with ⟨a0,rfl,H0⟩
      rcases H0 with ⟨b0,rfl⟩
      exact ⟨.num b0,rfl⟩
    · rcases h with ⟨rfl,rfl⟩
      rcases args2 fit with ⟨a0,a1,rfl,H0,H1⟩
      clear H0
      clear H1
      exact ⟨.setVar (SortTy.ofLevel a0) a1,by simp only [term,SortTy.level_ofLevel]⟩

theorem formula_node (tag : Nat) (xs : List Nat) :
    Image .formula (node tag xs) ↔ ∃ ss, pick tag (clauses .formula) = some ss ∧ Fits Image ss xs := by
  constructor
  · rintro ⟨(p : Fm),h⟩
    cases p
    case bot =>
      simp only [form,nodeEq] at h
      rcases h with ⟨rfl,rfl⟩
      exact ⟨[],rfl,.nil⟩
    case eq a0 a1 a2 =>
      simp only [form,nodeEq] at h
      rcases h with ⟨rfl,rfl⟩
      exact ⟨[.scalar,.child .term,.child .term],rfl,.cons trivial (.cons ⟨a1,rfl⟩ (.cons ⟨a2,rfl⟩ (.nil)))⟩
    case mem a0 a1 a2 =>
      simp only [form,nodeEq] at h
      rcases h with ⟨rfl,rfl⟩
      exact ⟨[.scalar,.child .term,.child .term],rfl,.cons trivial (.cons ⟨a1,rfl⟩ (.cons ⟨a2,rfl⟩ (.nil)))⟩
    case neg a0 =>
      simp only [form,nodeEq] at h
      rcases h with ⟨rfl,rfl⟩
      exact ⟨[.child .formula],rfl,.cons ⟨a0,rfl⟩ (.nil)⟩
    case imp a0 a1 =>
      simp only [form,nodeEq] at h
      rcases h with ⟨rfl,rfl⟩
      exact ⟨[.child .formula,.child .formula],rfl,.cons ⟨a0,rfl⟩ (.cons ⟨a1,rfl⟩ (.nil))⟩
    case and a0 a1 =>
      simp only [form,nodeEq] at h
      rcases h with ⟨rfl,rfl⟩
      exact ⟨[.child .formula,.child .formula],rfl,.cons ⟨a0,rfl⟩ (.cons ⟨a1,rfl⟩ (.nil))⟩
    case or a0 a1 =>
      simp only [form,nodeEq] at h
      rcases h with ⟨rfl,rfl⟩
      exact ⟨[.child .formula,.child .formula],rfl,.cons ⟨a0,rfl⟩ (.cons ⟨a1,rfl⟩ (.nil))⟩
    case all a0 a1 =>
      simp only [form,nodeEq] at h
      rcases h with ⟨rfl,rfl⟩
      exact ⟨[.scalar,.child .formula],rfl,.cons trivial (.cons ⟨a1,rfl⟩ (.nil))⟩
    case ex a0 a1 =>
      simp only [form,nodeEq] at h
      rcases h with ⟨rfl,rfl⟩
      exact ⟨[.scalar,.child .formula],rfl,.cons trivial (.cons ⟨a1,rfl⟩ (.nil))⟩
  · rintro ⟨ss,select,fit⟩
    have h := pick_mem select
    clear select
    simp only [clauses,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
    rcases h with h|h|h|h|h|h|h|h|h
    · rcases h with ⟨rfl,rfl⟩
      have h := empty_args fit
      subst xs
      exact ⟨.bot,rfl⟩
    · rcases h with ⟨rfl,rfl⟩
      rcases args3 fit with ⟨a0,a1,a2,rfl,H0,H1,H2⟩
      clear H0
      rcases H1 with ⟨b1,rfl⟩
      rcases H2 with ⟨b2,rfl⟩
      exact ⟨.eq (SortTy.ofLevel a0) b1 b2,by simp only [form,SortTy.level_ofLevel]⟩
    · rcases h with ⟨rfl,rfl⟩
      rcases args3 fit with ⟨a0,a1,a2,rfl,H0,H1,H2⟩
      clear H0
      rcases H1 with ⟨b1,rfl⟩
      rcases H2 with ⟨b2,rfl⟩
      exact ⟨.mem (SortTy.ofLevel a0) b1 b2,by simp only [form,SortTy.level_ofLevel]⟩
    · rcases h with ⟨rfl,rfl⟩
      rcases args1 fit with ⟨a0,rfl,H0⟩
      rcases H0 with ⟨b0,rfl⟩
      exact ⟨.neg b0,rfl⟩
    · rcases h with ⟨rfl,rfl⟩
      rcases args2 fit with ⟨a0,a1,rfl,H0,H1⟩
      rcases H0 with ⟨b0,rfl⟩
      rcases H1 with ⟨b1,rfl⟩
      exact ⟨.imp b0 b1,rfl⟩
    · rcases h with ⟨rfl,rfl⟩
      rcases args2 fit with ⟨a0,a1,rfl,H0,H1⟩
      rcases H0 with ⟨b0,rfl⟩
      rcases H1 with ⟨b1,rfl⟩
      exact ⟨.and b0 b1,rfl⟩
    · rcases h with ⟨rfl,rfl⟩
      rcases args2 fit with ⟨a0,a1,rfl,H0,H1⟩
      rcases H0 with ⟨b0,rfl⟩
      rcases H1 with ⟨b1,rfl⟩
      exact ⟨.or b0 b1,rfl⟩
    · rcases h with ⟨rfl,rfl⟩
      rcases args2 fit with ⟨a0,a1,rfl,H0,H1⟩
      clear H0
      rcases H1 with ⟨b1,rfl⟩
      exact ⟨.all (SortTy.ofLevel a0) b1,by simp only [form,SortTy.level_ofLevel]⟩
    · rcases h with ⟨rfl,rfl⟩
      rcases args2 fit with ⟨a0,a1,rfl,H0,H1⟩
      clear H0
      rcases H1 with ⟨b1,rfl⟩
      exact ⟨.ex (SortTy.ofLevel a0) b1,by simp only [form,SortTy.level_ofLevel]⟩

theorem proof_node (tag : Nat) (xs : List Nat) :
    Image .proof (node tag xs) ↔ ∃ ss, pick tag (clauses .proof) = some ss ∧ Fits Image ss xs := by
  constructor
  · rintro ⟨(p : Pf),h⟩
    cases p
    case id a0 =>
      simp only [proof,nodeEq] at h
      rcases h with ⟨rfl,rfl⟩
      exact ⟨[.child .formula],rfl,.cons ⟨a0,rfl⟩ (.nil)⟩
    case botL =>
      simp only [proof,nodeEq] at h
      rcases h with ⟨rfl,rfl⟩
      exact ⟨[],rfl,.nil⟩
    case wkL a0 a1 =>
      simp only [proof,nodeEq] at h
      rcases h with ⟨rfl,rfl⟩
      exact ⟨[.child .formula,.child .proof],rfl,.cons ⟨a0,rfl⟩ (.cons ⟨a1,rfl⟩ (.nil))⟩
    case wkR a0 a1 =>
      simp only [proof,nodeEq] at h
      rcases h with ⟨rfl,rfl⟩
      exact ⟨[.child .formula,.child .proof],rfl,.cons ⟨a0,rfl⟩ (.cons ⟨a1,rfl⟩ (.nil))⟩
    case ctrL a0 =>
      simp only [proof,nodeEq] at h
      rcases h with ⟨rfl,rfl⟩
      exact ⟨[.child .proof],rfl,.cons ⟨a0,rfl⟩ (.nil)⟩
    case ctrR a0 =>
      simp only [proof,nodeEq] at h
      rcases h with ⟨rfl,rfl⟩
      exact ⟨[.child .proof],rfl,.cons ⟨a0,rfl⟩ (.nil)⟩
    case unfocusL a0 a1 =>
      simp only [proof,nodeEq] at h
      rcases h with ⟨rfl,rfl⟩
      exact ⟨[.scalar,.child .proof],rfl,.cons trivial (.cons ⟨a1,rfl⟩ (.nil))⟩
    case unfocusR a0 a1 =>
      simp only [proof,nodeEq] at h
      rcases h with ⟨rfl,rfl⟩
      exact ⟨[.scalar,.child .proof],rfl,.cons trivial (.cons ⟨a1,rfl⟩ (.nil))⟩
    case cut a0 a1 a2 =>
      simp only [proof,nodeEq] at h
      rcases h with ⟨rfl,rfl⟩
      exact ⟨[.child .formula,.child .proof,.child .proof],rfl,.cons ⟨a0,rfl⟩ (.cons ⟨a1,rfl⟩ (.cons ⟨a2,rfl⟩ (.nil)))⟩
    case negL a0 =>
      simp only [proof,nodeEq] at h
      rcases h with ⟨rfl,rfl⟩
      exact ⟨[.child .proof],rfl,.cons ⟨a0,rfl⟩ (.nil)⟩
    case negR a0 =>
      simp only [proof,nodeEq] at h
      rcases h with ⟨rfl,rfl⟩
      exact ⟨[.child .proof],rfl,.cons ⟨a0,rfl⟩ (.nil)⟩
    case impL a0 a1 =>
      simp only [proof,nodeEq] at h
      rcases h with ⟨rfl,rfl⟩
      exact ⟨[.child .proof,.child .proof],rfl,.cons ⟨a0,rfl⟩ (.cons ⟨a1,rfl⟩ (.nil))⟩
    case impR a0 =>
      simp only [proof,nodeEq] at h
      rcases h with ⟨rfl,rfl⟩
      exact ⟨[.child .proof],rfl,.cons ⟨a0,rfl⟩ (.nil)⟩
    case andL1 a0 a1 =>
      simp only [proof,nodeEq] at h
      rcases h with ⟨rfl,rfl⟩
      exact ⟨[.child .formula,.child .proof],rfl,.cons ⟨a0,rfl⟩ (.cons ⟨a1,rfl⟩ (.nil))⟩
    case andL2 a0 a1 =>
      simp only [proof,nodeEq] at h
      rcases h with ⟨rfl,rfl⟩
      exact ⟨[.child .formula,.child .proof],rfl,.cons ⟨a0,rfl⟩ (.cons ⟨a1,rfl⟩ (.nil))⟩
    case andR a0 a1 =>
      simp only [proof,nodeEq] at h
      rcases h with ⟨rfl,rfl⟩
      exact ⟨[.child .proof,.child .proof],rfl,.cons ⟨a0,rfl⟩ (.cons ⟨a1,rfl⟩ (.nil))⟩
    case orL a0 a1 =>
      simp only [proof,nodeEq] at h
      rcases h with ⟨rfl,rfl⟩
      exact ⟨[.child .proof,.child .proof],rfl,.cons ⟨a0,rfl⟩ (.cons ⟨a1,rfl⟩ (.nil))⟩
    case orR1 a0 a1 =>
      simp only [proof,nodeEq] at h
      rcases h with ⟨rfl,rfl⟩
      exact ⟨[.child .formula,.child .proof],rfl,.cons ⟨a0,rfl⟩ (.cons ⟨a1,rfl⟩ (.nil))⟩
    case orR2 a0 a1 =>
      simp only [proof,nodeEq] at h
      rcases h with ⟨rfl,rfl⟩
      exact ⟨[.child .formula,.child .proof],rfl,.cons ⟨a0,rfl⟩ (.cons ⟨a1,rfl⟩ (.nil))⟩
    case allL a0 a1 a2 a3 =>
      simp only [proof,nodeEq] at h
      rcases h with ⟨rfl,rfl⟩
      exact ⟨[.scalar,.child .formula,.child .term,.child .proof],rfl,.cons trivial (.cons ⟨a1,rfl⟩ (.cons ⟨a2,rfl⟩ (.cons ⟨a3,rfl⟩ (.nil))))⟩
    case allR a0 a1 a2 a3 =>
      simp only [proof,nodeEq] at h
      rcases h with ⟨rfl,rfl⟩
      exact ⟨[.scalar,.child .formula,.child .sequent,.child .proof],rfl,.cons trivial (.cons ⟨a1,rfl⟩ (.cons ⟨a2,rfl⟩ (.cons ⟨a3,rfl⟩ (.nil))))⟩
    case exR a0 a1 a2 a3 =>
      simp only [proof,nodeEq] at h
      rcases h with ⟨rfl,rfl⟩
      exact ⟨[.scalar,.child .formula,.child .term,.child .proof],rfl,.cons trivial (.cons ⟨a1,rfl⟩ (.cons ⟨a2,rfl⟩ (.cons ⟨a3,rfl⟩ (.nil))))⟩
    case exL a0 a1 a2 a3 =>
      simp only [proof,nodeEq] at h
      rcases h with ⟨rfl,rfl⟩
      exact ⟨[.scalar,.child .formula,.child .sequent,.child .proof],rfl,.cons trivial (.cons ⟨a1,rfl⟩ (.cons ⟨a2,rfl⟩ (.cons ⟨a3,rfl⟩ (.nil))))⟩
    case comp a0 a1 =>
      simp only [proof,nodeEq] at h
      rcases h with ⟨rfl,rfl⟩
      exact ⟨[.scalar,.child .formula],rfl,.cons trivial (.cons ⟨a1,rfl⟩ (.nil))⟩
    case ext a0 =>
      simp only [proof,nodeEq] at h
      rcases h with ⟨rfl,rfl⟩
      exact ⟨[.scalar],rfl,.cons trivial (.nil)⟩
    case ind a0 =>
      simp only [proof,nodeEq] at h
      rcases h with ⟨rfl,rfl⟩
      exact ⟨[.child .formula],rfl,.cons ⟨a0,rfl⟩ (.nil)⟩
    case eqRefl a0 a1 =>
      simp only [proof,nodeEq] at h
      rcases h with ⟨rfl,rfl⟩
      exact ⟨[.scalar,.child .term],rfl,.cons trivial (.cons ⟨a1,rfl⟩ (.nil))⟩
    case eqSubst a0 a1 a2 a3 =>
      simp only [proof,nodeEq] at h
      rcases h with ⟨rfl,rfl⟩
      exact ⟨[.scalar,.child .term,.child .term,.child .formula],rfl,.cons trivial (.cons ⟨a1,rfl⟩ (.cons ⟨a2,rfl⟩ (.cons ⟨a3,rfl⟩ (.nil))))⟩
    case pa a0 =>
      simp only [proof,nodeEq] at h
      rcases h with ⟨rfl,rfl⟩
      exact ⟨[.paCode],rfl,.cons (by change ax a0 < 6; cases a0 <;> decide) (.nil)⟩
  · rintro ⟨ss,select,fit⟩
    have h := pick_mem select
    clear select
    simp only [clauses,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
    rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
    · rcases h with ⟨rfl,rfl⟩
      rcases args1 fit with ⟨a0,rfl,H0⟩
      rcases H0 with ⟨b0,rfl⟩
      exact ⟨.id b0,rfl⟩
    · rcases h with ⟨rfl,rfl⟩
      have h := empty_args fit
      subst xs
      exact ⟨.botL,rfl⟩
    · rcases h with ⟨rfl,rfl⟩
      rcases args2 fit with ⟨a0,a1,rfl,H0,H1⟩
      rcases H0 with ⟨b0,rfl⟩
      rcases H1 with ⟨b1,rfl⟩
      exact ⟨.wkL b0 b1,rfl⟩
    · rcases h with ⟨rfl,rfl⟩
      rcases args2 fit with ⟨a0,a1,rfl,H0,H1⟩
      rcases H0 with ⟨b0,rfl⟩
      rcases H1 with ⟨b1,rfl⟩
      exact ⟨.wkR b0 b1,rfl⟩
    · rcases h with ⟨rfl,rfl⟩
      rcases args1 fit with ⟨a0,rfl,H0⟩
      rcases H0 with ⟨b0,rfl⟩
      exact ⟨.ctrL b0,rfl⟩
    · rcases h with ⟨rfl,rfl⟩
      rcases args1 fit with ⟨a0,rfl,H0⟩
      rcases H0 with ⟨b0,rfl⟩
      exact ⟨.ctrR b0,rfl⟩
    · rcases h with ⟨rfl,rfl⟩
      rcases args2 fit with ⟨a0,a1,rfl,H0,H1⟩
      clear H0
      rcases H1 with ⟨b1,rfl⟩
      exact ⟨.unfocusL a0 b1,rfl⟩
    · rcases h with ⟨rfl,rfl⟩
      rcases args2 fit with ⟨a0,a1,rfl,H0,H1⟩
      clear H0
      rcases H1 with ⟨b1,rfl⟩
      exact ⟨.unfocusR a0 b1,rfl⟩
    · rcases h with ⟨rfl,rfl⟩
      rcases args3 fit with ⟨a0,a1,a2,rfl,H0,H1,H2⟩
      rcases H0 with ⟨b0,rfl⟩
      rcases H1 with ⟨b1,rfl⟩
      rcases H2 with ⟨b2,rfl⟩
      exact ⟨.cut b0 b1 b2,rfl⟩
    · rcases h with ⟨rfl,rfl⟩
      rcases args1 fit with ⟨a0,rfl,H0⟩
      rcases H0 with ⟨b0,rfl⟩
      exact ⟨.negL b0,rfl⟩
    · rcases h with ⟨rfl,rfl⟩
      rcases args1 fit with ⟨a0,rfl,H0⟩
      rcases H0 with ⟨b0,rfl⟩
      exact ⟨.negR b0,rfl⟩
    · rcases h with ⟨rfl,rfl⟩
      rcases args2 fit with ⟨a0,a1,rfl,H0,H1⟩
      rcases H0 with ⟨b0,rfl⟩
      rcases H1 with ⟨b1,rfl⟩
      exact ⟨.impL b0 b1,rfl⟩
    · rcases h with ⟨rfl,rfl⟩
      rcases args1 fit with ⟨a0,rfl,H0⟩
      rcases H0 with ⟨b0,rfl⟩
      exact ⟨.impR b0,rfl⟩
    · rcases h with ⟨rfl,rfl⟩
      rcases args2 fit with ⟨a0,a1,rfl,H0,H1⟩
      rcases H0 with ⟨b0,rfl⟩
      rcases H1 with ⟨b1,rfl⟩
      exact ⟨.andL1 b0 b1,rfl⟩
    · rcases h with ⟨rfl,rfl⟩
      rcases args2 fit with ⟨a0,a1,rfl,H0,H1⟩
      rcases H0 with ⟨b0,rfl⟩
      rcases H1 with ⟨b1,rfl⟩
      exact ⟨.andL2 b0 b1,rfl⟩
    · rcases h with ⟨rfl,rfl⟩
      rcases args2 fit with ⟨a0,a1,rfl,H0,H1⟩
      rcases H0 with ⟨b0,rfl⟩
      rcases H1 with ⟨b1,rfl⟩
      exact ⟨.andR b0 b1,rfl⟩
    · rcases h with ⟨rfl,rfl⟩
      rcases args2 fit with ⟨a0,a1,rfl,H0,H1⟩
      rcases H0 with ⟨b0,rfl⟩
      rcases H1 with ⟨b1,rfl⟩
      exact ⟨.orL b0 b1,rfl⟩
    · rcases h with ⟨rfl,rfl⟩
      rcases args2 fit with ⟨a0,a1,rfl,H0,H1⟩
      rcases H0 with ⟨b0,rfl⟩
      rcases H1 with ⟨b1,rfl⟩
      exact ⟨.orR1 b0 b1,rfl⟩
    · rcases h with ⟨rfl,rfl⟩
      rcases args2 fit with ⟨a0,a1,rfl,H0,H1⟩
      rcases H0 with ⟨b0,rfl⟩
      rcases H1 with ⟨b1,rfl⟩
      exact ⟨.orR2 b0 b1,rfl⟩
    · rcases h with ⟨rfl,rfl⟩
      rcases args4 fit with ⟨a0,a1,a2,a3,rfl,H0,H1,H2,H3⟩
      clear H0
      rcases H1 with ⟨b1,rfl⟩
      rcases H2 with ⟨b2,rfl⟩
      rcases H3 with ⟨b3,rfl⟩
      exact ⟨.allL (SortTy.ofLevel a0) b1 b2 b3,by simp only [proof,SortTy.level_ofLevel]⟩
    · rcases h with ⟨rfl,rfl⟩
      rcases args4 fit with ⟨a0,a1,a2,a3,rfl,H0,H1,H2,H3⟩
      clear H0
      rcases H1 with ⟨b1,rfl⟩
      rcases H2 with ⟨b2,rfl⟩
      rcases H3 with ⟨b3,rfl⟩
      exact ⟨.allR (SortTy.ofLevel a0) b1 b2 b3,by simp only [proof,SortTy.level_ofLevel]⟩
    · rcases h with ⟨rfl,rfl⟩
      rcases args4 fit with ⟨a0,a1,a2,a3,rfl,H0,H1,H2,H3⟩
      clear H0
      rcases H1 with ⟨b1,rfl⟩
      rcases H2 with ⟨b2,rfl⟩
      rcases H3 with ⟨b3,rfl⟩
      exact ⟨.exR (SortTy.ofLevel a0) b1 b2 b3,by simp only [proof,SortTy.level_ofLevel]⟩
    · rcases h with ⟨rfl,rfl⟩
      rcases args4 fit with ⟨a0,a1,a2,a3,rfl,H0,H1,H2,H3⟩
      clear H0
      rcases H1 with ⟨b1,rfl⟩
      rcases H2 with ⟨b2,rfl⟩
      rcases H3 with ⟨b3,rfl⟩
      exact ⟨.exL (SortTy.ofLevel a0) b1 b2 b3,by simp only [proof,SortTy.level_ofLevel]⟩
    · rcases h with ⟨rfl,rfl⟩
      rcases args2 fit with ⟨a0,a1,rfl,H0,H1⟩
      clear H0
      rcases H1 with ⟨b1,rfl⟩
      exact ⟨.comp (SortTy.ofLevel a0) b1,by simp only [proof,SortTy.level_ofLevel]⟩
    · rcases h with ⟨rfl,rfl⟩
      rcases args1 fit with ⟨a0,rfl,H0⟩
      clear H0
      exact ⟨.ext (SortTy.ofLevel a0),by simp only [proof,SortTy.level_ofLevel]⟩
    · rcases h with ⟨rfl,rfl⟩
      rcases args1 fit with ⟨a0,rfl,H0⟩
      rcases H0 with ⟨b0,rfl⟩
      exact ⟨.ind b0,rfl⟩
    · rcases h with ⟨rfl,rfl⟩
      rcases args2 fit with ⟨a0,a1,rfl,H0,H1⟩
      clear H0
      rcases H1 with ⟨b1,rfl⟩
      exact ⟨.eqRefl (SortTy.ofLevel a0) b1,by simp only [proof,SortTy.level_ofLevel]⟩
    · rcases h with ⟨rfl,rfl⟩
      rcases args4 fit with ⟨a0,a1,a2,a3,rfl,H0,H1,H2,H3⟩
      clear H0
      rcases H1 with ⟨b1,rfl⟩
      rcases H2 with ⟨b2,rfl⟩
      rcases H3 with ⟨b3,rfl⟩
      exact ⟨.eqSubst (SortTy.ofLevel a0) b1 b2 b3,by simp only [proof,SortTy.level_ofLevel]⟩
    · rcases h with ⟨rfl,rfl⟩
      rcases args1 fit with ⟨a0,rfl,H0⟩
      rcases ax_inv H0 with ⟨b0,rfl⟩
      exact ⟨.pa b0,rfl⟩

theorem forms_zero : Image .forms 0 := ⟨[],rfl⟩

theorem forms_cons (a b : Nat) :
    Image .forms (encode a b+1) ↔ Image .formula a ∧ Image .forms b := by
  constructor
  · rintro ⟨xs,h⟩
    cases xs with
    | nil =>
      have h' : 0=encode a b+1 := h
      exact False.elim (Nat.succ_ne_zero _ h'.symm)
    | cons f fs =>
      change encode (form f) (pack (fs.map form))+1 = encode a b+1 at h
      have e := congrArg decode (Nat.add_right_cancel h)
      rw [decoded,decoded] at e
      exact ⟨⟨f,congrArg Prod.fst e⟩,⟨fs,congrArg Prod.snd e⟩⟩
  · rintro ⟨⟨f,rfl⟩,⟨fs,rfl⟩⟩
    exact ⟨f::fs,rfl⟩

theorem sequent_exact (xs : List Nat) :
    Image .sequent (vec xs) ↔ Fits Image [.child .forms,.child .forms] xs := by
  constructor
  · rintro ⟨⟨l,r⟩,h⟩
    unfold seq at h
    rw [packVec] at h
    have e := vecInjective h
    subst xs
    exact .cons ⟨l,rfl⟩ (.cons ⟨r,rfl⟩ .nil)
  · intro h
    rcases args2 h with ⟨a,b,rfl,⟨l,rfl⟩,⟨r,rfl⟩⟩
    exact ⟨⟨l,r⟩,by rw [seq,packVec]⟩

theorem nominal_zero (k : Kind) (h : Ast k) : ¬ Image k 0 := by
  cases k
  case numeral =>
    rintro ⟨a,e⟩
    cases a <;> exact Nat.succ_ne_zero _ e
  case term =>
    rintro ⟨a,e⟩
    cases a <;> exact Nat.succ_ne_zero _ e
  case formula =>
    rintro ⟨a,e⟩
    cases a <;> exact Nat.succ_ne_zero _ e
  case proof =>
    rintro ⟨p,e⟩
    exact (Nat.ne_of_gt (proofPositive p)) e
  case forms => exact False.elim h
  case sequent => exact False.elim h

theorem certified : Grammar Image where
  zero := nominal_zero
  node k tag xs a := by
    cases k
    case numeral => exact numeral_node tag xs
    case term => exact term_node tag xs
    case formula => exact formula_node tag xs
    case proof => exact proof_node tag xs
    case forms => exact False.elim a
    case sequent => exact False.elim a
  formZero := forms_zero
  formCons := forms_cons
  seq := sequent_exact

theorem acceptProof (w : Nat) :
    unary (parsePR .proof) w = 1 ↔ ∃ p : Pf, proof p = w :=
  reflected certified .proof w

#print axioms acceptProof
end StockSponsorSourceWordTyped
