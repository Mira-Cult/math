import NativeStaircaseLift
import NativeRankFaithfulProductMap
namespace NativeFiniteActorLD
open NativeLazyReceipt NativeLazyReceipt.Semantic
noncomputable section
open Classical
set_option maxHeartbeats 600000
set_option maxRecDepth 100000

def AlgebraTreeCovers (M : Carrier) (q : Actor) : Aperture.Tree Nat→Prop
  | .leaf=>True
  | .node f=>∀ j,∃ p,Step M p q∧AlgebraTreeCovers M p (f j)

def chain : Nat→Aperture.Tree Nat
  | 0=>.leaf
  | n+1=>.node (fun _=>chain n)

theorem chainMono {m n : Nat} (h : m≤n) : Aperture.Tree.Below (chain m) (chain n) := by
  induction m generalizing n with
  | zero=>exact True.intro
  | succ m ih=>
    cases n with
    | zero=>omega
    | succ n=>intro _;exact ⟨0,ih (by omega)⟩

def omegaPair : Paired OmegaMember :=
  specialPair unionGood omegaSpare omegaSpare_inactive omegaSpare_mem

def omegaClass : ActorQuotient OmegaMember := Quotient.mk _ omegaPair

theorem mkTopIff {M : Carrier} (G : Good M) (q : Paired M) :
    Quotient.mk (actorSetoid M) q=top G ↔ ¬active q := by
  change Quotient.mk _ q=Quotient.mk _ (Classical.choose (inactiveExists G))↔_
  constructor
  · intro e
    rcases Quotient.exact e with eq|h
    · rw [eq]
      exact Classical.choose_spec (inactiveExists G)
    · exact h.1
  · exact fun h=>Quotient.sound (Or.inr ⟨h,Classical.choose_spec (inactiveExists G)⟩)

theorem omegaClassActive : omegaClass≠top omegaGood := by
  intro e
  exact (mkTopIff omegaGood omegaPair).mp e
    (special_member (reserve:=omegaSpare) unionGood.leaf)

theorem omegaClassSquare : mul omegaGood omegaClass omegaClass=top omegaGood := by
  change Quotient.mk _ (act omegaGood omegaPair omegaPair)=top omegaGood
  apply (mkTopIff omegaGood _).mpr
  have qact : active omegaPair := special_member unionGood.leaf
  have reg:=outputRegular unionGood omegaSpare omegaSpare_inactive omegaSpare_mem omegaPair omegaPair qact
  apply (not_congr (activeRegular omegaSpare _ reg)).mpr
  have e := projAct unionGood omegaSpare omegaSpare_inactive omegaSpare_mem omegaPair omegaPair
  change ¬active (projPair omegaSpare (act (unionGood.lift (reserve:=omegaSpare) omegaSpare_inactive omegaSpare_mem) omegaPair omegaPair))
  rw [e]
  have ina := projSpecialInactive unionGood omegaSpare omegaSpare_inactive omegaSpare_mem omegaPair rfl
  rwa [inactiveAct unionGood _ _ ina]

theorem quotientCovers {M : Carrier} (G : Good M) (T : Aperture.Tree Nat) :
    ∀ q : Paired M, AlgebraTreeCovers M q.val T ↔
      NativeRankFaithfulProductMap.Covers (mul G) (top G) (Quotient.mk _ q) T := by
  induction T with
  | leaf=>intro q;exact Iff.rfl
  | node f ih=>
    intro q
    constructor
    · intro c i
      obtain ⟨p,st,child⟩:=c i
      obtain ⟨ha,x,y,hx,hy,fx,fy⟩:=st
      let P : Paired M := ⟨p,fx.member hx,fy.member hy⟩
      have st' : Step M P.val q.val:=⟨ha,x,y,hx,hy,fx,fy⟩
      obtain ⟨activeQ,s,eq⟩:=(stepIffAct G q P).mp st'
      refine ⟨Quotient.mk _ P,⟨fun e=>(mkTopIff G q).mp e activeQ,Quotient.mk _ s,?_⟩,(ih i P).mp child⟩
      exact congrArg (Quotient.mk (actorSetoid M)) eq.symm
    · intro c i
      obtain ⟨d,⟨activeQ,a,eq⟩,child⟩:=c i
      obtain ⟨s,rfl⟩:=Quotient.exists_rep a
      let p:=act G q s
      have st : Step M p.val q.val:=(stepIffAct G q p).mpr ⟨Classical.byContradiction (fun hn=>activeQ ((mkTopIff G q).mpr hn)),s,rfl⟩
      have eq' : Quotient.mk _ p=d:=eq
      exact ⟨p.val,st,(ih i p).mpr (eq'.symm ▸ child)⟩

theorem omegaChainExact (k : Nat) : ∀ q n,omegaRank q=some n →
    (AlgebraTreeCovers OmegaMember q (chain k) ↔ k≤n) := by
  induction k with
  | zero=>intro q n hn;exact ⟨fun _=>Nat.zero_le _,fun _=>True.intro⟩
  | succ k ih=>
    intro q n hn
    constructor
    · intro h
      obtain ⟨p,st,c⟩:=h 0
      have lt:=omegaRank_strict st
      rw [hn] at lt
      cases hp:omegaRank p with
      | none=>rw [hp] at lt;cases lt
      | some j=>
        rw [hp] at lt
        have le: k≤j:=(ih p j hp).mp c
        have lj:j<n:=lt
        omega
    · intro le i
      obtain ⟨p,st,hp⟩:=omegaRank_allLowerRegular q n k hn (by omega)
      exact ⟨p,st,(ih p k hp).mpr (Nat.le_refl _)⟩

def omegaTree : Aperture.Tree Nat := .node chain

theorem omegaTreeCovered : AlgebraTreeCovers OmegaMember omegaActor omegaTree := by
  intro n
  obtain ⟨p,st,hp⟩:=omegaRank_allLowerTop n
  exact ⟨p,st,(omegaChainExact n p n hp).mpr (Nat.le_refl _)⟩

theorem omegaFiniteUpper (T : Aperture.Tree Nat) : ∀ q n,omegaRank q=some n →
    AlgebraTreeCovers OmegaMember q T → Aperture.Tree.Below T (chain n) := by
  induction T with
  | leaf=>intro q n hn h;exact True.intro
  | node f ih=>
    intro q n hn h
    cases n with
    | zero=>
      obtain ⟨p,st,_⟩:=h 0
      have lt:=omegaRank_strict st
      rw [hn] at lt
      cases ep:omegaRank p <;> rw [ep] at lt <;> exact False.elim (by cases lt)
    | succ n=>
      intro i
      obtain ⟨p,st,c⟩:=h i
      have lt:=omegaRank_strict st
      rw [hn] at lt
      cases ep:omegaRank p with
      | none=>rw [ep] at lt;cases lt
      | some j=>
        rw [ep] at lt
        have lj:j<n+1:=lt
        exact ⟨0,Aperture.Tree.trans (ih i p j ep c) (chainMono (by omega))⟩

theorem omegaTreeUpper (T : Aperture.Tree Nat) (h : AlgebraTreeCovers OmegaMember omegaActor T) : Aperture.Tree.Below T omegaTree := by
  cases T with
  | leaf=>exact True.intro
  | node f=>
    intro i
    obtain ⟨p,st,c⟩:=h i
    have lt:=omegaRank_strict st
    rw [omegaRank_top] at lt
    cases ep:omegaRank p with
    | none=>rw [ep] at lt;cases lt
    | some j=>exact ⟨j,omegaFiniteUpper (f i) p j ep c⟩

#print axioms omegaClassSquare
#print axioms quotientCovers
#print axioms omegaChainExact
#print axioms omegaTreeCovered
#print axioms omegaTreeUpper
end
end NativeFiniteActorLD
