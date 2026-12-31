import ParameterFreeReadersCoding.OraclePrefixGrow
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ParameterFreeReaders.Buchholz.ID.ND
open Aperture.Bridge
open PRSource (graphAtom)
open ParameterFreeReaders.PackedWords (lengthPR)
open Candidates (shiftAssignment useSequent)
open Candidates.ND (Derives hyp andIntro andLeft andRight existsElim existsIntro)
variable {B : Bank} {truth : Nat→List Nat→Bool}

/-- The actual relative-tree edge appends one entry and checks the
new table against a fixed closed unary arithmetic predicate. -/
def oracleTableRel (Good : Formula) : Formula :=
  .conj (appendRel (.var 1) (.var 0)) (Good.at (.var 0))

theorem oracleTableRelAt (Good : Formula) (hGood : ∀ n∈Good.free,n=0) (u v : NTerm) :
    relAt (oracleTableRel Good) v u=.conj (appendRel u v) (Good.at v) := by
  unfold relAt oracleTableRel
  simp only [Formula.subst,appendRelSubst]
  unfold Formula.at
  rw [Formula.subst_comp]
  congr 1
  apply Formula.subst_congr
  intro n hn; have he:=hGood n hn; subst n; rfl

theorem oracleTableRelLower (Good : Formula) (i : Nat) (h : Good.lower i) :
    (oracleTableRel Good).lower i := by
  exact ⟨by simp [appendRel,graphAtom,Formula.lower],(Formula.lower_subst _ _ _).mpr h⟩

theorem oracleTableRelScope (Good : Formula) (hGood : ∀ n∈Good.free,n=0) :
    ∀ n∈(oracleTableRel Good).free,n<2 := by
  apply formulaBoundBySubst
  -- Formula replacement of numbers outside the two slots is
  -- vacuous on the append relation and on the unary Good predicate.
  unfold oracleTableRel
  simp only [Formula.subst,appendRelSubst]
  congr 1
  unfold Formula.at
  rw [Formula.subst_comp]
  apply Formula.subst_congr
  intro n hn; have he:=hGood n hn; subst n; rfl

def oracleTableEdgeAppend (Good : Formula) (hGood : ∀ n∈Good.free,n=0) (u v : NTerm) :
    Derives B truth [relAt (oracleTableRel Good) v u] (appendRel u v) := by
  rw [oracleTableRelAt _ hGood]
  exact andLeft (hyp List.mem_cons_self)

def oracleTableEdgeGood (Good : Formula) (hGood : ∀ n∈Good.free,n=0) (u v : NTerm) :
    Derives B truth [relAt (oracleTableRel Good) v u] (Good.at v) := by
  rw [oracleTableRelAt _ hGood]
  exact andRight (hyp List.mem_cons_self)

def oracleBadTemplate (lt : Nat) (Q H : Formula) (root : NTerm) (ρ : Nat→NTerm) : Formula :=
  .conj (H.rename Nat.succ) (oraclePrefix lt Q (root.rename Nat.succ) (.var 0) (shiftAssignment ρ))

theorem oracleBadAt (lt : Nat) (Q H : Formula) (root u : NTerm) (ρ : Nat→NTerm) :
    (oracleBadTemplate lt Q H root ρ).at u=.conj H (oraclePrefix lt Q root u ρ) := by
  unfold oracleBadTemplate Formula.at
  simp only [Formula.subst,oraclePrefixSubst,shiftCancel,shiftAssignment]
  rw [Formula.rename_as_subst,Formula.subst_comp]
  have e : (fun n=>(NTerm.var (n+1)).subst (argSub u))=NTerm.var := by funext n; rfl
  have eH := (congrArg (fun σ=>H.subst σ) e).trans (Formula.subst_var H)
  change Formula.conj (H.subst (fun n=>(NTerm.var (n+1)).subst (argSub u))) (oraclePrefix lt Q root u ρ)=_
  rw [eH]

/-- A prefix correctness predicate is source-definably persistent
when entry choices are total and its correctness implies the fixed
Good predicate. The witness condition H is retained literally. -/
def oraclePrefixPersistent (parity : PRSource.GraphParity truth) (lt eq : Nat)
    (Good Q H : Formula) (hGood : ∀ n∈Good.free,n=0)
    (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (entryTotal : ∀ k ρ, StandardProof B truth [oracleEntryTotal Q k ρ])
    (root : NTerm) (ρ : Nat→NTerm)
    (goodProof : ∀ σ u, Derives B truth [H.subst σ, oraclePrefix lt Q (root.subst σ) u (fun i=>(ρ i).subst σ)]
      (Good.at u)) :
    StandardProof B truth [relationPersistent (oracleTableRel Good) (oracleBadTemplate lt Q H root ρ)] := by
  let Bad:=oracleBadTemplate lt Q H root ρ
  let R:=oracleTableRel Good
  unfold relationPersistent
  apply StandardProof.all
  -- The one-premise sequent below is literally the required
  -- implication, reordered by structural weakening and disjunction.
  apply _root_.ParameterFreeReaders.Buchholz.ID.ND.mergeDisj
  apply StandardProof.weaken (Γ:=[.ex (.conj R Bad.shiftParams),Bad.neg]) (by intro z hz; simp only [List.mem_cons,List.not_mem_nil,or_false,List.map_nil] at hz ⊢; exact hz.symm)
  change Derives B truth [Bad] (.ex (.conj R Bad.shiftParams))
  let Γ:=[Bad]
  let root₁:=root.rename Nat.succ
  let ρ₁:=shiftAssignment ρ
  let H₁:=H.rename Nat.succ
  let P₁:=oraclePrefix lt Q root₁ (.var 0) ρ₁
  have hB : Derives B truth Γ (Formula.conj H₁ P₁) := hyp List.mem_cons_self
  have hChild : Derives B truth Γ (oraclePrefixChild lt Q root₁ (.var 0) ρ₁) := by
    apply useSequent [P₁] (oraclePrefixGrow parity lt eq Q hLt hEq entryTotal root₁ (.var 0) ρ₁)
    intro z hz; have e:=List.mem_singleton.mp hz; subst z; exact andRight hB
  apply existsElim hChild
  let root₂:=root₁.rename Nat.succ
  let ρ₂:=shiftAssignment ρ₁
  let H₂:=H₁.rename Nat.succ
  let a : NTerm:=.var 0
  let u : NTerm:=.var 1
  let E:=appendRel u a
  let P₂:=oraclePrefix lt Q root₂ a ρ₂
  let Δ:=Formula.conj E P₂::Γ.map (Formula.rename Nat.succ)
  change Derives B truth Δ ((Formula.ex (.conj R Bad.shiftParams)).rename Nat.succ)
  have hEP : Derives B truth Δ (.conj E P₂) := hyp List.mem_cons_self
  have hH : Derives B truth Δ H₂ := by
    have e : Bad.rename Nat.succ=.conj H₂ (oraclePrefix lt Q root₂ u ρ₂) := by
      unfold Bad oracleBadTemplate
      rw [Formula.rename,oraclePrefixRename]; rfl
    apply andLeft (q:=oraclePrefix lt Q root₂ u ρ₂)
    rw [←e]
    exact hyp (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨Bad,List.mem_cons_self,rfl⟩))
  have hG : Derives B truth Δ (Good.at a) := by
    have d := goodProof (NTerm.var ∘ fun i=>i+2) a
    have eH : H.subst (NTerm.var ∘ fun i=>i+2)=H₂ := by
      unfold H₂ H₁; rw [Formula.rename_comp,Formula.rename_as_subst]; rfl
    have er : root.subst (NTerm.var ∘ fun i=>i+2)=root₂ := by
      unfold root₂ root₁; rw [NTerm.rename_comp,NTerm.rename_as_subst]; rfl
    have eρ : (fun i=>(ρ i).subst (NTerm.var ∘ fun i=>i+2))=ρ₂ := by
      funext i; unfold ρ₂ ρ₁ shiftAssignment
      rw [NTerm.rename_comp,NTerm.rename_as_subst]; rfl
    rw [eH,er,eρ] at d
    apply useSequent [H₂,P₂] d
    intro z hz; simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    by_cases e:z=H₂
    · subst z; exact hH
    · have h:=hz.resolve_left e; subst z; exact andRight hEP
  apply existsIntro a
  -- The renamed body at a is exactly the relative edge from u to a,
  -- with the bad template's ambient parameters shifted twice.
  have eR : (R.rename (renLift Nat.succ)).at a=relAt R a u := by
    unfold Formula.at relAt
    rw [Formula.rename_as_subst,Formula.subst_comp]
    apply Formula.subst_congr
    intro n hn
    have h:=oracleTableRelScope Good hGood n hn
    have he:n=0 ∨ n=1:=by omega
    rcases he with rfl|rfl <;> rfl
  have eB : ((Bad.shiftParams).rename (renLift Nat.succ)).at a=
      .conj H₂ P₂ := by
    rw [Formula.shiftParams,Formula.rename_comp,Formula.at,Formula.rename_as_subst,Formula.subst_comp]
    have f : (fun n=>(NTerm.var ((renLift Nat.succ ∘ renLift Nat.succ) n)).subst (argSub a))=
        (fun | 0=>a | j+1=>.var (j+2)) := by
      funext n; cases n <;> rfl
    change Bad.subst (fun n=>(NTerm.var ((renLift Nat.succ ∘ renLift Nat.succ) n)).subst (argSub a))=_
    rw [f]
    unfold Bad oracleBadTemplate
    simp only [Formula.subst,oraclePrefixSubst]
    rw [Formula.rename_as_subst,Formula.subst_comp]
    change Formula.conj _ _=_
    congr 1 <;> try rfl
    · unfold H₂ H₁
      rw [Formula.rename_comp,Formula.rename_as_subst]
      congr 1
    · unfold P₂ root₂ root₁ ρ₂ ρ₁ shiftAssignment
      rw [NTerm.rename_subst,NTerm.rename_comp,NTerm.rename_as_subst]
      congr 1
      funext i
      rw [NTerm.rename_subst,NTerm.rename_comp,NTerm.rename_as_subst]
      rfl
  change Derives B truth Δ (.conj ((R.rename (renLift Nat.succ)).at a)
    ((Bad.shiftParams).rename (renLift Nat.succ) |>.at a))
  rw [eR,eB,oracleTableRelAt _ hGood]
  exact andIntro (andIntro (andLeft hEP) hG) (andIntro hH (andRight hEP))

#print axioms oraclePrefixPersistent
end ParameterFreeReaders.Buchholz.ID.ND
