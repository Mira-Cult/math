import AggregateCalibration
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
namespace NativeLongAsk.OrderSemantic.AggregateCalibration
open NativeLongAsk OrderFormation OrdinalAnalysis
open NativeLongAsk.HistoricalQuietGraph NativeQuery.TreeOrdinalInterpretation
open Aperture Aperture.Bridge Aperture.Code Aperture.Batch Aperture.Levels Ordinal
open FiniteOrderAnalysis.TaggedPresentations
noncomputable section

theorem pLexIff {ι : Type} {α : ι→Type} {r : ι→ι→Prop} {s : ∀ i, α i→α i→Prop}
    {a b : PSigma α} : PSigma.Lex r s a b ↔ r a.1 b.1 ∨ ∃ h : a.1=b.1, s b.1 (h.rec a.2) b.2 := by
  constructor
  · rintro (⟨a,b,h⟩|⟨i,h⟩)
    · exact .inl h
    · exact .inr ⟨rfl,h⟩
  · obtain ⟨i,a⟩ := a
    dsimp only
    rintro (h|⟨rfl,h⟩)
    · exact PSigma.Lex.left _ _ h
    · exact PSigma.Lex.right _ h

abbrev StageOrder (g b : Nat) :=
  Aggregate.stageOrder (semanticAlgebra g) OrderFormation.root potentialOrder b

structure OrderCert (g : Nat) (A : RelationalOrder.{0}) where
  present : Present (g+2)
  guard : PR 1
  embed : RelEmbedding A.lt (presentRelation present)
  rangeExact : ∀ r, unary guard r=1 ↔ ∃ a,embed a=r

abbrev StageCert (g b : Nat) := OrderCert g (StageOrder g b)

theorem certifyStageExact (g b : Nat) : Nonempty (StageCert g b) := by
  unfold StageCert StageOrder Aggregate.stageOrder
  cases h : (semanticAlgebra g).synth b b OrderFormation.root with
  | none =>
    let e : RelEmbedding (RelationalOrder.finite 0).lt
        (presentRelation (numericPresent (g+2) (by omega))) :=
      ⟨⟨fun x=>Fin.elim0 x.down,fun {a}=>Fin.elim0 a.down⟩,fun {a}=>Fin.elim0 a.down⟩
    refine ⟨⟨numericPresent (g+2) (by omega),.zero,e,?_⟩⟩
    intro r
    constructor
    · intro hx
      change (0:Nat)=1 at hx
      contradiction
    · rintro ⟨x,_⟩
      exact Fin.elim0 x.down
  | some p =>
    obtain ⟨P,q,e,he⟩ := stageCertificateExact ⟨b,⟨p,h⟩⟩
    exact ⟨⟨P,q,e,he⟩⟩
theorem certifyStage (g b : Nat) : ∃ P : Present (g+2),
    Nonempty (RelEmbedding (StageOrder g b).lt (presentRelation P)) := by
  obtain ⟨C⟩ := certifyStageExact g b
  exact ⟨C.present,⟨C.embed⟩⟩

def stageCert (g b : Nat) : StageCert g b := Classical.choice (certifyStageExact g b)
def stageP (g b : Nat) : Present (g+2) := (stageCert g b).present
def stageE (g b : Nat) : RelEmbedding (StageOrder g b).lt (presentRelation (stageP g b)) :=
  (stageCert g b).embed
def stageGuard (g b : Nat) : PR 1 := (stageCert g b).guard
theorem stageGuardRange (g b r : Nat) : unary (stageGuard g b) r=1 ↔ ∃ a,stageE g b a=r :=
  (stageCert g b).rangeExact r

def tagP (g tag : Nat) : Present (g+2) :=
  if tag%2=0 then stageP g (tag/2) else numericPresent (g+2) (by omega)

theorem tagPEven (g b : Nat) : tagP g (2*b)=stageP g b := by
  unfold tagP
  have h : (2*b)%2=0 := by omega
  have h': (2*b)/2=b := by omega
  rw [ite_eq_left h,h']

theorem tagPOdd (g b : Nat) : tagP g (2*b+1)=numericPresent (g+2) (by omega) := by
  unfold tagP
  have h : (2*b+1)%2≠0 := by omega
  rw [ite_eq_right h]

def prefixEntries (g n : Nat) : List (Nat × Present (g+2)) :=
  (List.range (2*n+2)).map (fun i=>(i,tagP g i))

theorem pickMap {α : Type} (f : Nat→α) (base : α) (ls : List Nat) (i : Nat) (hi : i∈ls) :
    pick base (ls.map (fun j=>(j,f j))) i=f i := by
  induction ls with
  | nil => simp at hi
  | cons a ls ih=>
    by_cases h:i=a
    · simp [FiniteOrderAnalysis.TaggedPresentations.pick,h]
    · simp only [List.map_cons,FiniteOrderAnalysis.TaggedPresentations.pick,ite_eq_right h]
      exact ih ((List.mem_cons.mp hi).resolve_left h)

def prefixPresent (g n : Nat) : Present (g+2) :=
  taggedPresent (by omega) (numericPresent (g+2) (by omega)) (prefixEntries g n)

theorem prefixCmp (g n a b x y : Nat) (hb : b<2*n+2) :
    presentRelation (prefixPresent g n) (encode a x) (encode b y) ↔
      a<b ∨ a=b ∧ presentRelation (tagP g b) x y := by
  unfold prefixPresent presentRelation taggedPresent
  change test (FiniteOrderAnalysis.TaggedPresentations.code _ (prefixEntries g n)) (encode a x) (encode b y)=1 ↔ _
  rw [codeOne]
  simp only [decoded]
  rw [prefixEntries,pickMap _ _ _ _ (List.mem_range.mpr hb)]

def fullTag (g : Nat) (x : (fullOrder g).Carrier) : Nat :=
  2*x.1.down + if x.2.1.down then 1 else 0

def fullLocal (g : Nat) (x : (fullOrder g).Carrier) : Nat := by
  rcases x with ⟨⟨b⟩,⟨⟨c⟩,y⟩⟩
  cases c
  · exact stageE g b y
  · exact 0

def fullCode (g : Nat) (x : (fullOrder g).Carrier) := encode (fullTag g x) (fullLocal g x)

theorem fullCmp (g n : Nat) (a b : (fullOrder g).Carrier) (hb : b.1.down≤n) :
    presentRelation (prefixPresent g n) (fullCode g a) (fullCode g b) ↔ (fullOrder g).lt a b := by
  unfold fullCode
  have hbound : fullTag g b<2*n+2 := by
    unfold fullTag
    split <;> omega
  rw [prefixCmp _ _ _ _ _ _ hbound]
  rcases a with ⟨⟨i⟩,⟨⟨c⟩,x⟩⟩
  rcases b with ⟨⟨j⟩,⟨⟨e⟩,y⟩⟩
  change _ ↔ PSigma.Lex RelationalOrder.natural.lt
    (fun k=> (Aggregate.withSeparator (StageOrder g k.down)).lt) _ _
  rw [pLexIff]
  change _ ↔ i<j ∨ ∃ h : (ULift.up i : ULift Nat)=⟨j⟩, _
  by_cases hij : i=j
  · subst j
    simp only [Nat.lt_irrefl,false_or,exists_const]
    change _ ↔ PSigma.Lex RelationalOrder.two.lt (fun k : ULift Bool => (if k.down then RelationalOrder.singleton else StageOrder g i).lt) ⟨⟨c⟩,x⟩ ⟨⟨e⟩,y⟩
    cases c <;> cases e
    · simp only [fullTag,fullLocal,Bool.false_eq_true,eq_self,ite_false,Nat.add_zero,tagPEven]
      simp only [Nat.lt_irrefl,false_or,true_and]
      constructor
      · intro h
        exact PSigma.Lex.right _ ((stageE g i).map_rel_iff.mp h)
      · intro h
        cases h with
        | left _ _ h => exact False.elim (RelationalOrder.two.irrefl _ h)
        | right _ h => exact (stageE g i).map_rel_iff.mpr h
    · simp only [fullTag,fullLocal,Bool.false_eq_true,eq_self,ite_false,ite_true,Nat.add_zero]
      have e : 2*i<2*i+1 := by omega
      simp only [e,true_or,true_iff]
      exact PSigma.Lex.left _ _ ⟨rfl,rfl⟩
    · simp only [fullTag,fullLocal,Bool.false_eq_true,eq_self,ite_false,ite_true,Nat.add_zero]
      have e1 : ¬2*i+1<2*i := by omega
      have e2 : 2*i+1≠2*i := by omega
      simp only [e1,e2,false_and,false_or,false_iff]
      intro h
      cases h with
      | left _ _ h => exact Bool.noConfusion h.1
    · simp only [fullTag,fullLocal,Bool.false_eq_true,eq_self,ite_true,tagPOdd]
      simp only [Nat.lt_irrefl,false_or,true_and]
      constructor
      · intro h
        exact False.elim ((numericPresent (g+2) (by omega)).irreflexive _ h)
      · intro h
        cases h with
        | left _ _ h => exact False.elim (Bool.noConfusion h.1)
        | right _ h => change False at h; exact h.elim
  · have he : (ULift.up i : ULift Nat)≠⟨j⟩ := fun h=>hij (congrArg ULift.down h)
    constructor
    · rintro (hlt|⟨eq,_⟩)
      · left
        cases c <;> cases e <;> simp [fullTag] at hlt <;> omega
      · exfalso
        cases c <;> cases e <;> simp [fullTag] at eq <;> omega
    · rintro (hlt|⟨eq,_⟩)
      · left
        cases c <;> cases e <;> simp [fullTag] <;> omega
      · exact (he eq).elim

def PrefixCarrier (g n : Nat) := {x : (fullOrder g).Carrier // x.1.down≤n}
def PrefixLT (g n : Nat) (a b : PrefixCarrier g n) := (fullOrder g).lt a.val b.val

def prefixEmbedding (g n : Nat) :
    RelEmbedding (PrefixLT g n) (presentRelation (prefixPresent g n)) :=
  ⟨⟨fun x=>fullCode g x.val,fun {a b} h=>by
      rcases (fullOrder g).total a.val b.val with eq|lt|gt
      · exact Subtype.ext eq
      · have e := (fullCmp g n a.val b.val b.property).mpr lt
        change presentRelation (prefixPresent g n) (fullCode g a.val) (fullCode g b.val) at e
        change fullCode g a.val=fullCode g b.val at h
        rw [h] at e
        exact False.elim ((prefixPresent g n).irreflexive _ e)
      · have e := (fullCmp g n b.val a.val a.property).mpr gt
        change presentRelation (prefixPresent g n) (fullCode g b.val) (fullCode g a.val) at e
        change fullCode g a.val=fullCode g b.val at h
        rw [h] at e
        exact False.elim ((prefixPresent g n).irreflexive _ e)⟩,
    fun {a b}=> fullCmp g n a.val b.val b.property⟩

instance prefixWO (g n : Nat) : IsWellOrder (PrefixCarrier g n) (PrefixLT g n) where
  wf := InvImage.wf Subtype.val (fullWF g)
  trichotomous a b h k := by
    rcases (fullOrder g).total a.val b.val with eq|lt|gt
    · exact Subtype.ext eq
    · exact (h lt).elim
    · exact (k gt).elim

theorem prefixBound (g n : Nat) : Ordinal.type (PrefixLT g n)≤gradeNorm (g+2) :=
  le_trans (prefixEmbedding g n).ordinal_type_le
    (Ordinal.le_iSup (fun i : Present (g+2)=>Ordinal.type (presentRelation i)) _)

theorem fullUpper (g : Nat) : orderType (fullOrder g) (fullWF g)≤gradeNorm (g+2) := by
  letI := orderWO (fullOrder g) (fullWF g)
  change Ordinal.type (fullOrder g).lt≤gradeNorm (g+2)
  by_contra! h
  obtain ⟨a,ha⟩ := Ordinal.typein_surj (fullOrder g).lt h
  let n := a.1.down
  let r : PrefixCarrier g n := ⟨a,by omega⟩
  -- Every predecessor of a belongs to this prefix, by the actual initial-cut theorem.
  have hcut : ∀ x, (fullOrder g).lt x a → x.1.down≤n := by
    intro x hx
    change PSigma.Lex _ _ x a at hx
    cases hx with
    | left _ _ h => exact Nat.le_of_lt h
    | right => exact Nat.le_refl _
  let e : RelIso (fun x y : {x // (fullOrder g).lt x a} => (fullOrder g).lt x.val y.val)
      (fun x y : {x // PrefixLT g n x r} => PrefixLT g n x.val y.val) :=
    ⟨⟨fun x=>⟨⟨x.val,hcut x.val x.property⟩,x.property⟩,
      fun x=>⟨x.val.val,x.property⟩,fun _=>rfl,fun _=>rfl⟩,fun {_ _}=>Iff.rfl⟩
  have hr : Ordinal.typein (fullOrder g).lt a=Ordinal.typein (PrefixLT g n) r := by
    -- typein is the ordinal of the restricted predecessor relation
    rw [Ordinal.typein,Ordinal.typein]
    exact Ordinal.type_eq.mpr ⟨e⟩
  rw [ha] at hr
  exact (not_lt_of_ge (prefixBound g n)) (hr ▸ Ordinal.typein_lt_type (PrefixLT g n) r)

theorem fullLower (g : Nat) : aggregateCeiling g≤orderType (fullOrder g) (fullWF g) := by
  apply Ordinal.iSup_le
  rintro ⟨b,p,hp⟩
  let i : Stage g := ⟨b,⟨p,hp⟩⟩
  let e₀ := Aggregate.stageInclusion (semanticAlgebra g) OrderFormation.root potentialOrder i.1
  have h : StageOrder g b=potentialOrder p := by
    unfold StageOrder Aggregate.stageOrder
    rw [hp]
  let e₁ : RelationalEmbedding (potentialOrder i.2.val) (fullOrder g) := h ▸ e₀
  letI := orderWO (potentialOrder i.2.val) (potentialOrderWF i.2.val)
  letI := orderWO (fullOrder g) (fullWF g)
  let e : RelEmbedding (potentialOrder i.2.val).lt (fullOrder g).lt :=
    ⟨⟨e₁.embed,fun {a b} h=>e₁.injective _ _ h⟩,fun {_ _}=>e₁.exact _ _⟩
  exact e.ordinal_type_le

theorem fullOrderTypeExact (g : Nat) :
    orderType (fullOrder g) (fullWF g)=clockCeiling g := by
  apply le_antisymm
  · rw [←normClockCeiling]; exact fullUpper g
  · rw [←aggregateGradeExact]; exact fullLower g

theorem fullOrderTypeNorm (g : Nat) :
    orderType (fullOrder g) (fullWF g)=gradeNorm (g+2) :=
  (fullOrderTypeExact g).trans (normClockCeiling g).symm

theorem fullUnionExact :
    (⨆ g : Nat,orderType (fullOrder g) (fullWF g))=
      (⨆ g : Nat,⨆ d : Nat,rank (Aperture.Graded.cap g d true)) := by
  simp only [fullOrderTypeExact,clockCeiling]

#print axioms prefixBound
#print axioms fullOrderTypeExact
#print axioms fullUnionExact
end
end NativeLongAsk.OrderSemantic.AggregateCalibration
