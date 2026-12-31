import OrdinalAnalysisAdaptersAggregate436.ActualDictionary
set_option autoImplicit false
namespace NativeLongAsk.OrderSemantic
open NativeLongAsk OrdinalAnalysis OrderPotential

/-- Semantic relation only. An implementation of its join is a
separate actual erased dictionary value. -/
structure Species where
  sourceOK : Value → Prop
  targetOK : Value → Prop
  rel : Value → Value → Prop

theorem Species.ext {A B : Species}
    (h₁ : A.sourceOK=B.sourceOK) (h₂ : A.targetOK=B.targetOK) (h₃ : A.rel=B.rel) : A=B := by
  cases A; cases B; simp_all

def ProperDatum.species (A : ProperDatum) : Species :=
  ⟨A.sourceOK,A.targetOK,A.rel⟩

def Species.Implements (S : Species) (d : Value) : Prop :=
  ∃ A : ProperDatum, A.species = S ∧ A.dict = d ∧ Stable A

noncomputable def Species.datum {S : Species} {d : Value} (h : S.Implements d) : ProperDatum :=
  Classical.choose h

theorem Species.datumSpec {S : Species} {d : Value} (h : S.Implements d) : (Species.datum h).species = S :=
  (Classical.choose_spec h).1

theorem Species.datumDict {S : Species} {d : Value} (h : S.Implements d) : (Species.datum h).dict = d :=
  (Classical.choose_spec h).2.1

theorem Species.datumStable {S : Species} {d : Value} (h : S.Implements d) : Stable (Species.datum h) :=
  (Classical.choose_spec h).2.2

def Species.arrow (A B : Species) : Species where
  sourceOK f := ∀ x, A.sourceOK x → ∃ y, Apply f x y ∧ B.sourceOK y
  targetOK f := ∀ x, A.targetOK x → ∃ y, Apply f x y ∧ B.targetOK y
  rel f p := (∀ x, A.sourceOK x → ∃ y, Apply f x y ∧ B.sourceOK y) ∧
    (∀ x, A.targetOK x → ∃ y, Apply p x y ∧ B.targetOK y) ∧
    ∀ x y, A.rel x y → ∃ a b, Apply f x a ∧ Apply p y b ∧ B.rel a b

theorem arrowSpecies (A B : ProperDatum) :
    (arrow A B).species = A.species.arrow B.species := rfl

theorem actualArrowSpecies (A B : ProperDatum) (s : Stable B) (a b : Ty) (e : List Value)
    (h : Eval (joinTerm b) e B.dict) :
    (actualArrow A B s a b e h).species = A.species.arrow B.species := rfl

def SpeciesAt : Kind → Type
  | .star => Species
  | .arr k l => SpeciesAt k → SpeciesAt l

def Realizes : (k : Kind) → SpeciesAt k → Value → Prop
  | .star, S, d => S.Implements d
  | .arr k l, F, j => ∀ S d, Realizes k S d →
      ∃ p q, Specialize j p ∧ Apply p d q ∧ Realizes l (F S) q

abbrev Admitted (k : Kind) := {x : SpeciesAt k × Value // Realizes k x.1 x.2}

def Species.universal (k : Kind) (B : SpeciesAt k → Species) : Species where
  sourceOK f := ∀ x : Admitted k, ∃ a, Specialize f a ∧ (B x.val.1).sourceOK a
  targetOK p := ∀ x : Admitted k, ∃ a b, Specialize p a ∧ Apply a x.val.2 b ∧ (B x.val.1).targetOK b
  rel f p :=
    (∀ x : Admitted k, ∃ a, Specialize f a ∧ (B x.val.1).sourceOK a) ∧
    (∀ x : Admitted k, ∃ a b, Specialize p a ∧ Apply a x.val.2 b ∧ (B x.val.1).targetOK b) ∧
    ∀ x : Admitted k, ∃ a b c, Specialize f a ∧ Specialize p b ∧ Apply b x.val.2 c ∧ (B x.val.1).rel a c

theorem actualUniversalSpecies (k : Kind) (B : SpeciesAt k → Species) (b : Ty) (e : List Value)
    (P : Admitted k → ProperDatum) (hP : ∀ x, (P x).species = B x.val.1)
    (s : ∀ x, True → Stable (P x))
    (hd : ActualProducer (fun _ : Admitted k => True) (fun x=>x.val.2) P b e) :
    (actualUniversal (fun _ : Admitted k => True) (fun x=>x.val.2) P s k b e hd).species =
      Species.universal k B := by
  have hsource : ∀ x, (P x).sourceOK = (B x.val.1).sourceOK := fun x => congrArg Species.sourceOK (hP x)
  have htarget : ∀ x, (P x).targetOK = (B x.val.1).targetOK := fun x => congrArg Species.targetOK (hP x)
  have hrel : ∀ x, (P x).rel = (B x.val.1).rel := fun x => congrArg Species.rel (hP x)
  apply Species.ext
  · funext f
    change universalSource (fun _ : Admitted k => True) P f = _
    simp [universalSource,Species.universal,hsource]
  · funext f
    change universalTarget (fun _ : Admitted k => True) (fun x=>x.val.2) P f = _
    simp [universalTarget,Species.universal,htarget]
  · funext f p
    change universalRel (fun _ : Admitted k => True) (fun x=>x.val.2) P f p = _
    simp [universalRel,universalSource,universalTarget,Species.universal,hsource,htarget,hrel]
abbrev AnySpecies := (k : Kind) × SpeciesAt k

/-- The denotation relation is defined entirely on semantic species;
no operational dictionary is involved in type abstraction/application. -/
inductive Denote : List AnySpecies → Ty → AnySpecies → Prop where
  | var {e : List AnySpecies} {i : Nat} {x : AnySpecies} :
      e[i]? = some x → Denote e (.var i) x
  | arr {e : List AnySpecies} {a b : Ty} {A B : Species} :
      Denote e a ⟨.star,A⟩ → Denote e b ⟨.star,B⟩ →
      Denote e (.arr a b) ⟨.star,A.arrow B⟩
  | all {e : List AnySpecies} {k : Kind} {b : Ty} {F : SpeciesAt k → Species} :
      (∀ X, Denote (⟨k,X⟩::e) b ⟨.star,F X⟩) →
      Denote e (.all k b) ⟨.star,Species.universal k F⟩
  | lam {e : List AnySpecies} {k l : Kind} {b : Ty} {F : SpeciesAt k → SpeciesAt l} :
      (∀ X, Denote (⟨k,X⟩::e) b ⟨l,F X⟩) →
      Denote e (.lam k b) ⟨.arr k l,F⟩
  | app {e : List AnySpecies} {f a : Ty} {k l : Kind} {F : SpeciesAt k → SpeciesAt l}
      {S : SpeciesAt k} :
      Denote e f ⟨.arr k l,F⟩ → Denote e a ⟨k,S⟩ →
      Denote e (.app f a) ⟨l,F S⟩

def kindEnv (e : List AnySpecies) : List Kind := e.map Sigma.fst

def dummy : (k : Kind) → SpeciesAt k
  | .star => ground.species
  | .arr _ l => fun _ => dummy l

theorem Denote.kinded {e : List AnySpecies} {t : Ty} {S : AnySpecies}
    (h : Denote e t S) : Kinded (kindEnv e) t S.1 := by
  induction h with
  | var h => exact .var (by simp [kindEnv,h])
  | arr _ _ ia ib => exact .arr ia ib
  | all h ih => exact .all (ih (dummy _))
  | lam h ih => exact .lam (ih (dummy _))
  | app _ _ iff ia => exact .app iff ia

theorem Denote.unique {e : List AnySpecies} {t : Ty} {S T : AnySpecies}
    (h : Denote e t S) (h' : Denote e t T) : S=T := by
  induction h generalizing T with
  | var h =>
    cases h' with
    | var h' => exact Option.some.inj (h.symm.trans h')
  | arr _ _ ia ib =>
    cases h' with
    | arr ha hb =>
      have ea := ia ha
      have eb := ib hb
      cases ea
      cases eb
      rfl
  | all _ ih =>
    cases h' with
    | all h' =>
      have eq := funext (fun x => by
        have e := ih x (h' x)
        exact eq_of_heq (Sigma.mk.inj e).2)
      cases eq
      rfl
  | lam _ ih =>
    cases h' with
    | lam h' =>
      have ek := congrArg Sigma.fst (ih (dummy _) (h' (dummy _)))
      cases ek
      have eq := funext (fun x => by
        have e := ih x (h' x)
        exact eq_of_heq (Sigma.mk.inj e).2)
      cases eq
      rfl
  | app _ _ iff ia =>
    cases h' with
    | app hf ha =>
      have ef := iff hf
      have ea := ia ha
      cases ef
      cases ea
      rfl

theorem kindEnvCons (e : List AnySpecies) (k : Kind) (S : SpeciesAt k) :
    kindEnv (⟨k,S⟩::e) = k::kindEnv e := rfl

theorem lookupSpecies {e : List AnySpecies} {i : Nat} {k : Kind}
    (h : (kindEnv e)[i]?=some k) : ∃ S : SpeciesAt k, e[i]?=some ⟨k,S⟩ := by
  cases he : e[i]? with
  | none => simp [kindEnv,he] at h
  | some x =>
    have ek : x.1=k := by simpa [kindEnv,he] using h
    cases x with
    | mk l S =>
      simp at ek
      subst l
      exact ⟨S,rfl⟩

theorem Denote.total {Δ : List Kind} {t : Ty} {k : Kind}
    (h : Kinded Δ t k) {e : List AnySpecies} (he : kindEnv e=Δ) :
    ∃ S : SpeciesAt k, Denote e t ⟨k,S⟩ := by
  induction h generalizing e with
  | var h =>
    obtain ⟨S,hs⟩ := lookupSpecies (he.symm ▸ h)
    exact ⟨S,.var hs⟩
  | arr _ _ ia ib =>
    obtain ⟨A,ha⟩ := ia he
    obtain ⟨B,hb⟩ := ib he
    exact ⟨_,.arr ha hb⟩
  | all h ih =>
    rename_i Δ k b
    have hB := fun X : SpeciesAt k => ih (e:=⟨k,X⟩::e) (by rw [kindEnvCons,he])
    exact ⟨_,.all (fun X=>Classical.choose_spec (hB X))⟩
  | lam h ih =>
    rename_i Δ k b l
    have hB := fun X : SpeciesAt k => ih (e:=⟨k,X⟩::e) (by rw [kindEnvCons,he])
    exact ⟨_,.lam (fun X=>Classical.choose_spec (hB X))⟩
  | app _ _ iff ia =>
    obtain ⟨F,hf⟩ := iff he
    obtain ⟨S,hs⟩ := ia he
    exact ⟨_,.app hf hs⟩
/-- Concrete code environment exactly realizes every semantic species
entry. Extra closure fields are not used by this dictionary interpreter. -/
def RealizingEnv (e : List AnySpecies) (v : List Value) : Prop :=
  ∀ (i : Nat) (S : AnySpecies), e[i]?=some S → ∃ d, v[i]?=some d ∧ Realizes S.1 S.2 d

theorem RealizingEnv.cons {e : List AnySpecies} {v : List Value} (he : RealizingEnv e v)
    {k : Kind} {S : SpeciesAt k} {d : Value} (hd : Realizes k S d) :
    RealizingEnv (⟨k,S⟩::e) (d::v) := by
  intro i x hx
  cases i with
  | zero =>
    simp at hx
    subst x
    exact ⟨d,rfl,hd⟩
  | succ i => exact he i x hx

theorem Denote.dictionary {e : List AnySpecies} {t : Ty} {S : AnySpecies}
    (h : Denote e t S) {v : List Value} (he : RealizingEnv e v) :
    ∃ d, Eval (joinTerm t) v d ∧ Realizes S.1 S.2 d := by
  induction h generalizing v with
  | var h =>
    obtain ⟨d,hd,hr⟩ := he _ _ h
    exact ⟨d,.var hd,hr⟩
  | @arr e a b A B hA hB ia ib =>
    obtain ⟨da,hda,ra⟩ := ia he
    obtain ⟨db,hdb,rb⟩ := ib he
    change A.Implements da at ra
    change B.Implements db at rb
    let PA := Species.datum ra
    let PB := Species.datum rb
    have hb : Eval (joinTerm b) v PB.dict := (Species.datumDict rb).symm ▸ hdb
    let P := actualArrow PA PB (Species.datumStable rb) a b v hb
    refine ⟨P.dict,actualArrowEval _ _ _,⟨P,?_,rfl,actualArrowStable _ _ _ _ _ _ _⟩⟩
    rw [actualArrowSpecies, Species.datumSpec ra, Species.datumSpec rb]
  | @all e k b F h ih =>
    have hx := fun x : Admitted k => ih x.val.1 (he.cons x.property)
    let ds : Admitted k → Value := fun x => Classical.choose (hx x)
    have hd : ∀ x, Eval (joinTerm b) (x.val.2::v) (ds x) :=
      fun x => (Classical.choose_spec (hx x)).1
    have hr : ∀ x, (F x.val.1).Implements (ds x) :=
      fun x => (Classical.choose_spec (hx x)).2
    let P : Admitted k → ProperDatum := fun x => Species.datum (hr x)
    have hP : ∀ x, (P x).species=F x.val.1 := fun x=>Species.datumSpec (hr x)
    have st : ∀ x, True → Stable (P x) := fun x _=>Species.datumStable (hr x)
    have prod : ActualProducer (fun _ : Admitted k=>True) (fun x=>x.val.2) P b v :=
      fun x _ => (Species.datumDict (hr x)).symm ▸ hd x
    let Q := actualUniversal (fun _ : Admitted k=>True) (fun x=>x.val.2) P st k b v prod
    exact ⟨Q.dict,actualUniversalEval _ _ _,⟨Q,actualUniversalSpecies k F b v P hP st prod,
      rfl,actualUniversalStable _ _ _ _ _ _ _ _⟩⟩
  | @lam e k l b F h ih =>
    refine ⟨.poly (.lam (dict k (.var 0)) (joinTerm b)) v, .gen _ _ _,?_⟩
    intro S d hd
    obtain ⟨r,hr,rr⟩ := ih S (he.cons hd)
    exact ⟨.closure (joinTerm b) v,r,.poly (.lam _ _ _),.closure hr,rr⟩
  | app _ _ iff ia =>
    obtain ⟨df,hf,rf⟩ := iff he
    obtain ⟨da,ha,ra⟩ := ia he
    obtain ⟨p,q,hp,hq,rq⟩ := rf _ da ra
    exact ⟨q,.app (.spec hf hp) ha hq,rq⟩

#print axioms Denote.dictionary
#print axioms Denote.total
#print axioms Denote.unique
#print axioms Realizes
end NativeLongAsk.OrderSemantic