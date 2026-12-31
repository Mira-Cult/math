import ParameterFreeReadersCoding.GroupedEdgeBank
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open PRSource (GraphParity)
open _root_.ParameterFreeReaders.Buchholz.ID.ND (relAt)
open _root_.ParameterFreeReaders.Buchholz.ID.Candidates.ND
  (Derives hyp weaken allIntro impIntro allElim impElim)
variable {B : Bank} {truth : Nat→List Nat→Bool}

def relAtParentTransport (eq : Nat) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    {Γ : Sequent} (R : Formula) (hR : ∀ n∈R.free,n<2) (y x u : NTerm)
    (d : Derives B truth Γ (relAt R y x)) (e : Derives B truth Γ (.arith eq [x,u] true)) :
    Derives B truth Γ (relAt R y u) := by
  let F:=relAt R (y.rename Nat.succ) (.var 0)
  have hAt (v : NTerm) : F.at v=relAt R y v := by
    unfold F Formula.at
    rw [relAtSubst _ hR]
    have h : (y.rename Nat.succ).subst (argSub v)=y := by rw [NTerm.rename_subst]; exact NTerm.subst_var _
    rw [h]
    rfl
  have h:=StandardProof.equalityTransport (B:=B) (truth:=truth) eq hEq F x u
  rw [hAt x,hAt u] at h
  apply useSequent [relAt R y x,.arith eq [x,u] true]
    (h.weaken (by simp [Sequent.Sub,Formula.neg]))
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  by_cases he:f=relAt R y x
  · subst f; exact d
  · have h':=hf.resolve_left he
    subst f; exact e

def groupedClosureCase (parity : GraphParity truth) (eq : Nat)
    (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (level i j : Nat) (R Q : Formula) (hR : ∀ n∈R.free,n<2)
    (hSame : j=i→Q=R) {Γ : Sequent} (w z u y x : NTerm)
    (h1 : Derives B truth Γ (tagGraph j y w)) (h2 : Derives B truth Γ (tagGraph j x z))
    (h3 : Derives B truth Γ (relAt Q y x)) (h4 : Derives B truth Γ (tagGraph i u z))
    (h5 : Derives B truth Γ (componentProgress level i R u)) :
    Derives B truth Γ (.row level w true) := by
  by_cases he:j=i
  · have hQ:=hSame he
    subst j
    subst Q
    have hE : Derives B truth Γ (.arith eq [x,u] true) := by
      apply useSequent [tagGraph i x z,tagGraph i u z] (tagCollision parity eq hEq i i x u z)
      intro f hf
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
      by_cases he:f=tagGraph i x z
      · subst f; exact h2
      · have e:=hf.resolve_left he; subst f; exact h4
    have hR' := relAtParentTransport eq hEq R hR y x u h3 hE
    exact taggedMemberRead level i y w (componentProgressRead level i R hR u y h5 hR') h1
  · apply useSequent [tagGraph j x z,tagGraph i u z]
      (.weaken (by simp [Sequent.Sub]) (tagDisjoint parity j i he x u z))
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    by_cases he:f=tagGraph j x z
    · subst f; exact h2
    · have e:=hf.resolve_left he; subst f; exact h4

/-- Literal grouped row closure: the old component's predecessor
condition is sufficient for grouped accessibility of its tagged value. -/
noncomputable def groupedClosure (parity : GraphParity truth) (eq : Nat)
    (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (level i : Nat) (cs : List (Nat×Formula)) (hS : EdgeScope cs)
    (R : Formula) (hR : ∀ n∈R.free,n<2)
    (hSame : ∀ Q,(i,Q)∈cs→Q=R)
    (hB : B.operator level=groupOperator eq level cs) (hi : level<B.operators.length)
    (u : NTerm) :
    Derives B truth [componentProgress level i R u] (taggedMember level i u) := by
  unfold taggedMember
  apply allIntro
  apply impIntro
  let U:=u.rename Nat.succ
  let G:=tagGraph i U (.var 0)
  let P:=componentProgress level i R U
  rw [List.map_cons,List.map_nil,componentProgressRename _ _ _ hR]
  change Derives B truth [G,P] (.row level (.var 0) true)
  apply StandardProof.closure _ level (.var 0) hi
  rw [hB,groupOperatorAt _ _ _ hS]
  change Derives B truth [G,P] (.all (ND.imp (groupEdge eq cs (.var 0) (.var 1)) (.row level (.var 0) true)))
  apply allIntro
  apply impIntro
  let U':=U.rename Nat.succ
  let E:=groupEdge eq cs (.var 0) (.var 1)
  let GP:=tagGraph i U' (.var 1)
  let PP:=componentProgress level i R U'
  rw [List.map_cons,List.map_cons,List.map_nil,tagGraphRename,componentProgressRename _ _ _ hR]
  change Derives B truth [E,GP,PP] (.row level (.var 0) true)
  let Γ:=[E,GP,PP]
  have d : Derives B truth Γ E:=hyp List.mem_cons_self
  unfold E groupEdge at d
  apply finiteDisjElim eq hEq _ d
  intro F hF
  let c:=Classical.choose (List.mem_map.mp hF)
  have hc:=Classical.choose_spec (List.mem_map.mp hF)
  have he:tagEdge c.1 c.2 (.var 0) (.var 1)=F:=hc.2
  rw [←he]
  let Δ:=tagEdge c.1 c.2 (.var 0) (.var 1)::Γ
  have hv : Derives B truth Δ (tagEdge c.1 c.2 (.var 0) (.var 1)):=hyp List.mem_cons_self
  apply tagEdgeElim c.1 c.2 _ _ hv
  -- The new witness variables 0,1 are the child's and parent's
  -- original component values; codes and old parent are shifted twice.
  let U'' := (U'.rename Nat.succ).rename Nat.succ
  let G1:=tagGraph c.1 (.var 0) (.var 2)
  let G2:=tagGraph c.1 (.var 1) (.var 3)
  let Γ' := G1::G2::c.2::(Δ.map (Formula.rename Nat.succ)).map (Formula.rename Nat.succ)
  change Derives B truth Γ' (.row level (.var 2) true)
  have hG : tagGraph i U'' (.var 3)∈Γ' := by
    simp only [Γ',Δ,Γ,List.map_cons,List.map_nil,tagGraphRename,GP,NTerm.rename]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  have hP : componentProgress level i R U''∈Γ' := by
    simp only [Γ',Δ,Γ,List.map_cons,List.map_nil,componentProgressRename _ _ _ hR,PP]
    grind
  have hRel : relAt c.2 (.var 0) (.var 1)=c.2 := by
    unfold relAt
    calc
      _=c.2.subst NTerm.var := by
        apply Formula.subst_congr
        intro n hn
        have hl:=hS c hc.1 n hn
        have h:n=0 ∨ n=1:=by omega
        rcases h with rfl|rfl <;> rfl
      _=c.2:=Formula.subst_var c.2
  apply groupedClosureCase parity eq hEq level i c.1 R c.2 hR
    (fun he=>hSame c.2 (by rw [←he]; exact hc.1)) (.var 2) (.var 3) U'' (.var 0) (.var 1)
  · exact hyp List.mem_cons_self
  · exact hyp (by simp [Γ',G1,G2])
  · rw [hRel]
    exact hyp (by simp [Γ',G1,G2])
  · exact hyp hG
  · exact hyp hP

#print axioms groupedClosure
end ParameterFreeReaders.Buchholz.ID.Candidates
