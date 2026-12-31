import OrdinalAnalysisAdaptersBuchholzPi11436.TaggedLeaves

/-! Literal predicate equality transport for arbitrary source unary
templates, including quantified arithmetic and accessibility rows. -/
set_option autoImplicit false
namespace ParameterFreeReaders.ObjectID.Named
open L2Logic.L2 L2Logic.ACA0.Context
open Aperture.Bridge

private theorem canonicalTr (A : AtomFamily) (e : E) (avoid : List Nat) (p : Formula) :
    Tr A e p (canonical A e avoid p) := by
  induction p generalizing e with
  | atom => exact .atom
  | bot => exact .bot
  | imp p q ih jh => exact .imp (ih e) (jh e)
  | all p ih =>
    obtain ⟨he,hf⟩:=freshName_spec (avoid++names e)
    exact .all he (fun h=>hf (List.mem_append_right _ h)) (ih _)

private theorem canonicalBoundAvoid (A : AtomFamily) (e : E) (avoid : List Nat) (p : Formula)
    (v : Nat) (hv : v%2=0) (hm : v∈avoid) : v∉boundNames (canonical A e avoid p) := by
  induction p generalizing e with
  | atom => exact A.oddBinders _ _ v hv
  | bot => simp [canonical,boundNames]
  | imp p q ih jh => simp [canonical,boundNames,ih e,jh e]
  | all p ih =>
    let y:=freshName (avoid++names e)
    have hf := (freshName_spec (avoid++names e)).2
    change v∉boundNames (.all0 y (canonical A (.var y::e) avoid p))
    simp only [boundNames,List.mem_cons,not_or]
    exact ⟨fun h=>hf (List.mem_append_left _ (show y∈avoid from h ▸ hm)),ih _⟩

private theorem namesDrop (e : E) (k : Nat) : ∀ v∈names (e.drop k),v∈names e := by
  intro v hv
  obtain ⟨t,ht,hv⟩:=List.mem_flatMap.mp hv
  exact List.mem_flatMap.mpr ⟨t,List.mem_of_mem_drop ht,hv⟩

private theorem goodDrop {e : E} (h : good e) (k : Nat) : good (e.drop k) :=
  fun t ht=>h t (List.mem_of_mem_drop ht)

private theorem unaryRenEnv (e : E) (k v : Nat) :
    RenEnv (unaryMap k v) (atArg (.var v) e::e.drop k) e := by
  intro i
  cases i with
  | zero => rfl
  | succ i =>
    change atArg (.var (i+k)) e=atArg (.var i) (e.drop k)
    simp [atArg,List.getElem?_drop,Nat.add_comm]

private theorem termNames (e : E) (i : Nat) : ∀ v∈(atArg (.var i) e).vars,v∈names e := by
  intro v hv
  unfold atArg at hv
  cases h:e[i]? with
  | none => simp [h,PALogic.Spec.PA.Term.vars] at hv
  | some t => exact List.mem_flatMap.mpr ⟨t,List.mem_of_getElem? h,by simpa [h] using hv⟩

private theorem evenNames {e : E} (ge : good e) : ∀ v∈names e,v%2=0 := by
  intro v hv
  obtain ⟨t,ht,hv⟩:=List.mem_flatMap.mp hv
  exact ge t ht v hv

private theorem boundNamesSubst (p : F) (x : Nat) (s : NTerm) :
    boundNames (p.subst0 x s)=boundNames p := by
  induction p <;> simp_all [Form.subst0,boundNames]
  split <;> simp_all [boundNames]

private theorem predicateAt {A : AtomFamily} (p : Formula) (e : E) (k v x : Nat)
    (ge : good e) (ex : x%2=0) (fx : x∉names e) :
    let P:=canonical A (.var x::e.drop k) (names e) p
    SafeSubst0 x (atArg (.var v) e) P ∧
      Tr A e (unaryAt p k v) (P.subst0 x (atArg (.var v) e)) := by
  let P:=canonical A (.var x::e.drop k) (names e) p
  have hP := canonicalTr A (.var x::e.drop k) (names e) p
  let t:=atArg (.var v) e
  have gt : EvenTerm t := atArgGood e ge _
  have gP : good (.var x::e.drop k) := goodConsVar (goodDrop ge k) ex
  have hFresh : ∀ z∈t.vars,z∈allNames P→z∈names (.var x::e.drop k) := by
    intro z hz ha
    rcases allInFreeOrBound _ _ ha with hf|hb
    · exact hP.scope z hf
    · exact False.elim (canonicalBoundAvoid A _ _ _ z (gt z hz) (termNames e v z hz) hb)
  obtain ⟨safe,ht⟩:=hP.substNum x t gP ex gt (by simp [namesCons]) hFresh
  rw [envSubHead _ _ _ (fun h=>fx (namesDrop e k x h))] at ht
  refine ⟨safe,?_⟩
  apply ht.rename (unaryMap k v) e (unaryRenEnv e k v)
  intro z ha hz
  rcases allInFreeOrBound _ _ ha with hf|hb
  · exact ht.scope z hf
  · rw [boundNamesSubst] at hb
    exact False.elim (canonicalBoundAvoid A _ _ _ z (evenNames ge z hz) hz hb)

/-- The exact source equality-transport leaf. The tagged atom implies
actual PA equality, and the arbitrary arithmetic predicate is
substituted at the two source numerical argument positions. -/
theorem eqTransportBase (other : PR 2) (T : F→Prop) (Q : Formula) (k i j v w : Nat)
    (orient : (i=v ∧ j=w) ∨ (i=w ∧ j=v)) {e R}
    (ge : good e) (h : Tr (buchholzAtoms other) e (eqTransportFormula 0 Q k i j v w) R) :
    L2Logic.ACA0.Derives T R := by
  cases h with
  | imp hEq h =>
    cases h with
    | imp hV hW =>
      cases hEq
      rename_i P1 P2
      let a:=atArg (.var v) e
      let b:=atArg (.var w) e
      let E := atomFormula other 0 [.zero,atArg (.var i) e,atArg (.var j) e]
      let Γ := [E,P1]
      have eij : D T Γ (.eq (atArg (.var i) e) (atArg (.var j) e)) :=
        mp (eqTagForward other _ _) (hyp (by simp [Γ,E]))
      have eAB : D T Γ (.eq a b) := by
        rcases orient with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact eij
        · exact eqSymm eij
      obtain ⟨x,ex,fx⟩:=freshEven (names e)
      let P := canonical (buchholzAtoms other) (.var x::e.drop k) (names e) Q
      obtain ⟨sa,ta⟩:=predicateAt (A:=buchholzAtoms other) Q e k v x ge ex fx
      obtain ⟨sb,tb⟩:=predicateAt (A:=buchholzAtoms other) Q e k w x ge ex fx
      have v0 : D T Γ (P.subst0 x a) := mp (lift (hV.implies ge ta T)) (hyp (by simp [Γ]))
      have w0 : D T Γ (P.subst0 x b) := mp (mp (lift (.ax (.eqSubst x a b P sa sb))) eAB) v0
      have res : D T Γ P2 := mp (lift (tb.implies ge hW T)) w0
      exact introImp (Γ:=[]) (introImp (Γ:=[E]) res)

theorem eqTransportLeaf (other : PR 2) (T : F→Prop) (n : Nat) (Q : Formula) (k i j v w : Nat)
    (orient : (i=v ∧ j=w) ∨ (i=w ∧ j=v)) {e R}
    (ge : good e) (h : Tr (buchholzAtoms other) e (allClose n (eqTransportFormula 0 Q k i j v w)) R) :
    L2Logic.ACA0.Derives T R :=
  allCloseDerives T n _ (fun _ ge _ h=>eqTransportBase other T Q k i j v w orient ge h) ge h

theorem equalityLeaf (other : PR 2) (T : F→Prop) (Q : Formula) {e R}
    (ge : good e) (h : Tr (buchholzAtoms other) e (equalityStatement 0 0 Q) R) :
    L2Logic.ACA0.Derives T R := by
  have eq1 : Q.shift=unaryAt Q 2 1 := by
    unfold Formula.shift unaryAt
    congr 1
    funext i
    cases i <;> rfl
  have eq2 : underY Q=unaryAt Q 2 0 := by
    unfold underY unaryAt
    congr 1
  change Tr (buchholzAtoms other) e (.all (.all (.imp (eqGraph 0 0 (.var 1) (.var 0))
    (.imp Q.shift (underY Q))))) R at h
  rw [eq1,eq2] at h
  exact eqTransportLeaf other T 2 Q 2 1 0 1 0 (.inl ⟨rfl,rfl⟩) ge h

#print axioms eqTransportLeaf
#print axioms equalityLeaf
end ParameterFreeReaders.ObjectID.Named
