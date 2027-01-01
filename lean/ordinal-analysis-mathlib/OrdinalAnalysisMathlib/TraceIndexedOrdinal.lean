import OrdinalAnalysisMathlib.OrdinaryBHOmegaOne
import OrdinalAnalysis.IndexedOrdinal
import Mathlib.Data.Finset.Sort

/-! The literal indexed first-order tree grammar for the ordinary
collapse on a nominated trace alphabet. The code equivalence specifies
canonical numerical labels; no effectiveness of that equivalence is
assumed in this host-semantic module. -/
set_option autoImplicit false
set_option linter.style.haveILetI false
namespace OrdinalAnalysis.OrdinaryBH.TraceIndexed
universe u
open Capability.Operator Ordinal

noncomputable abbrev OrdVal : Type (u+1) := Set.Iio (ω₁ : Ordinal.{u})

variable {F : OrderFunctor.{u+1}} (S : FiniteSupport F)

def finiteInput (k : Nat) : RelationalOrder.{u+1} where
  Carrier := ULift (Fin k)
  lt a b := a.down < b.down
  irrefl _ := lt_irrefl _
  trans _ _ _ := lt_trans
  total a b := (lt_trichotomy a.down b.down).elim (fun h=>Or.inr (Or.inl h))
    (fun h=>h.elim (fun e=>Or.inl (ULift.ext e)) (fun h=>Or.inr (Or.inr h)))

def FullTrace (k : Nat) := {t : (F.obj (finiteInput k)).Carrier // ∀ a, a∈S.support (finiteInput k) t}

abbrev TraceLabel := Σ k : Nat, FullTrace S k

/-- The numerical labels are in exact bijection with full-support traces
on finite ordered arities, not arbitrary semantic operator codes. -/
structure Alphabet where
  signature : IndexedOrdinalSignature
  codec : {r : Nat // signature.admitted r} ≃ TraceLabel S
  arityExact : ∀ r,(codec r).1=signature.arity r.val

namespace Alphabet

variable {S} (L : Alphabet S)

def decode (r : Nat) (h : L.signature.admitted r) : FullTrace S (L.signature.arity r) :=
  cast (congrArg (FullTrace S) (L.arityExact ⟨r,h⟩)) (L.codec ⟨r,h⟩).2

def encode (k : Nat) (t : FullTrace S k) : {r : Nat // L.signature.admitted r} := L.codec.symm ⟨k,t⟩

theorem decodeSigma (r : Nat) (h : L.signature.admitted r) :
    (⟨L.signature.arity r,L.decode r h⟩ : TraceLabel S)=L.codec ⟨r,h⟩ := by
  unfold decode
  apply Sigma.ext (L.arityExact ⟨r,h⟩).symm
  exact cast_heq _ _

theorem encodeDecode (r : Nat) (h : L.signature.admitted r) :
    L.encode (L.signature.arity r) (L.decode r h)=⟨r,h⟩ := by
  unfold encode
  rw [L.decodeSigma]
  exact L.codec.symm_apply_apply _

theorem decodeEncode (k : Nat) (t : FullTrace S k) :
    let r := L.encode k t
    (⟨L.signature.arity r.val,L.decode r.val r.property⟩ : TraceLabel S)=⟨k,t⟩ := by
  dsimp
  rw [L.decodeSigma]
  exact L.codec.apply_symm_apply _

end Alphabet

/-- An increasing tuple is the actual argument embedding of the trace. -/
def tupleEmbed {k : Nat} (v : Fin k → OrdVal.{u}) (hv : StrictMono v) :
    RelationalEmbedding (finiteInput k) omegaOneOrder.{u} where
  embed x:=v x.down
  injective _ _ h:=ULift.ext (hv.injective h)
  exact _ _:=hv.lt_iff_lt

/-- Every actual point on ω₁ is represented by a full-support finite
trace and an increasing tuple whose range is exactly that support. -/
theorem traceRepresentation (a : (F.obj omegaOneOrder.{u}).Carrier) :
    ∃ (k : Nat) (t : FullTrace S k) (v : Fin k → OrdVal.{u}) (hv : StrictMono v),
      (F.map (tupleEmbed v hv)).embed t.val=a ∧
      ∀ i, v i∈S.support omegaOneOrder a := by
  let l : List OrdVal.{u} := S.support omegaOneOrder a
  let s : Finset OrdVal.{u} := l.toFinset
  let v : Fin s.card → OrdVal.{u} := s.orderEmbOfFin rfl
  have hv : StrictMono v := (s.orderEmbOfFin rfl).strictMono
  let e := tupleEmbed v hv
  obtain ⟨t,ht⟩:=(S.range e a).mpr (fun x hx=>by
    have hm : x∈s := (List.mem_toFinset (l:=l)).mpr hx
    have he : x∈Set.range v := by
      change x∈Set.range (s.orderEmbOfFin rfl)
      rw [Finset.range_orderEmbOfFin]
      exact hm 
    obtain ⟨i,hi⟩ := he
    exact ⟨⟨i⟩,hi⟩)
  have hs (i : Fin s.card) : v i∈S.support omegaOneOrder a :=
    (List.mem_toFinset (l:=l)).mp (s.orderEmbOfFin_mem rfl i)
  have full (x : (finiteInput s.card).Carrier) : x∈S.support (finiteInput s.card) t := by
    have h : e.embed x ∈ S.support omegaOneOrder ((F.map e).embed t) := by rw [ht]; exact hs x.down
    obtain ⟨y,hy,eq⟩ := (S.natural e t _).mp h
    exact (e.injective _ _ eq) ▸ hy
  exact ⟨s.card,⟨t,full⟩,v,hv,ht,hs⟩
/-- Every actual member of the relabelled full trace is supported by one
of its selected tuple arguments, and conversely every argument occurs. -/
theorem mappedTraceSupport {k : Nat} (t : FullTrace S k) (v : Fin k → OrdVal.{u})
    (hv : StrictMono v) (x : OrdVal.{u}) :
    x ∈ S.support omegaOneOrder ((F.map (tupleEmbed v hv)).embed t.val) ↔ x∈Set.range v := by
  refine (S.natural (tupleEmbed v hv) t.val x).trans ?_
  constructor
  · rintro ⟨i,_,rfl⟩
    exact ⟨i.down,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨i⟩,t.property ⟨i⟩,rfl⟩

/-- Unique normal trace representation: comparison equality of the
actual relabelled points forces the same tagged full-support trace
and the same increasing argument tuple. -/
theorem traceTupleUnique {k l : Nat} (t : FullTrace S k) (w : FullTrace S l)
    (v : Fin k → OrdVal.{u}) (z : Fin l → OrdVal.{u}) (hv : StrictMono v) (hz : StrictMono z)
    (eq : (F.map (tupleEmbed v hv)).embed t.val=(F.map (tupleEmbed z hz)).embed w.val) :
    (⟨k,t⟩ : TraceLabel S)=⟨l,w⟩ ∧ HEq v z := by
  classical
  have hRange : Set.range v=Set.range z := by
    ext x
    rw [←mappedTraceSupport S t v hv x,eq,mappedTraceSupport S w z hz x]
  have hImage : Finset.univ.image v=Finset.univ.image z := by
    ext x
    simp only [Finset.mem_image,Finset.mem_univ,true_and]
    change x∈Set.range v ↔ x∈Set.range z
    rw [hRange]
  have kl : k=l := by
    have e := congrArg Finset.card hImage
    simpa only [Finset.card_image_of_injective _ hv.injective,Finset.card_image_of_injective _ hz.injective,
      Finset.card_univ,Fintype.card_fin] using e
  subst l
  have vz := (hv.range_inj_of_wellFoundedLT hz).mp hRange
  subst z
  have eq' : t=w := Subtype.ext ((F.map (tupleEmbed v hv)).injective _ _ eq)
  subst w
  exact ⟨rfl,HEq.rfl⟩

variable {S}

/-- The actual independently nominated partial operation receives only
a numerical trace label and the finite tuple of ordinary ordinal values. -/
noncomputable def interpretation (L : Alphabet S) (C : MinimalCollapse S omegaOneOrder.{u}) :
    IndexedOrdinalInterpretation L.signature OrdVal.{u} where
  apply r v:=by
    classical
    exact if h : L.signature.admitted r then
      if hv : StrictMono v then some (C.theta ((F.map (tupleEmbed v hv)).embed (L.decode r h).val))
      else none
    else none

theorem applyExact (L : Alphabet S) (C : MinimalCollapse S omegaOneOrder.{u}) (r : Nat)
    (hr : L.signature.admitted r) (v : Fin (L.signature.arity r) → OrdVal.{u}) (hv : StrictMono v) :
    (interpretation L C).apply r v=some (C.theta ((F.map (tupleEmbed v hv)).embed (L.decode r hr).val)) := by
  classical
  simp only [interpretation,dite_eq_left hr,dite_eq_left hv]
  rfl

theorem applySome (L : Alphabet S) (C : MinimalCollapse S omegaOneOrder.{u}) (r : Nat)
    (hr : L.signature.admitted r) (v : Fin (L.signature.arity r) → OrdVal.{u})
    (x : OrdVal.{u}) (h : (interpretation L C).apply r v=some x) :
    ∃ hv : StrictMono v, C.theta ((F.map (tupleEmbed v hv)).embed (L.decode r hr).val)=x := by
  classical
  by_cases hv : StrictMono v
  · exact ⟨hv,Option.some.inj ((applyExact L C r hr v hv).symm.trans h)⟩
  · simp [interpretation,hr,hv] at h

/-- Structural denotation of the *actual* closed IndexedOrdinalTerm. -/
abbrev Denotes (L : Alphabet S) (C : MinimalCollapse S omegaOneOrder.{u}) :=
  (interpretation L C).Denotes (fun x : Empty=>nomatch x)

def Image (L : Alphabet S) (C : MinimalCollapse S omegaOneOrder.{u}) (x : OrdVal.{u}) : Prop :=
  ∃ t : IndexedOrdinalTerm L.signature, Denotes L C t x

/-- Injective actual ordinary denotation of legal trees. The proof uses
trace normal-form uniqueness and induction on Denotes, not an assumed
syntactic comparator. -/
theorem denotesInjective (L : Alphabet S) (C : MinimalCollapse S omegaOneOrder.{u})
    {t s : IndexedOrdinalTerm L.signature} {x : OrdVal.{u}} (h : Denotes L C t x) (g : Denotes L C s x) : t=s := by
  induction h generalizing s with
  | var x => exact nomatch x
  | app r args values value legal children equation ih =>
    cases g with
    | var x => exact nomatch x
    | app r' args' values' _ legal' children' equation' =>
      obtain ⟨hv,he⟩:=applySome L C r legal values value equation
      obtain ⟨hv',he'⟩:=applySome L C r' legal' values' value equation'
      obtain ⟨hlabel,hvalues⟩:=traceTupleUnique S (L.decode r legal) (L.decode r' legal') values values' hv hv'
        (C.thetaInjective (he.trans he'.symm))
      rw [L.decodeSigma,L.decodeSigma] at hlabel
      have hrr : r=r' := congrArg Subtype.val (L.codec.injective hlabel)
      subst r'
      have eq : values=values' := eq_of_heq hvalues
      subst values'
      have harg : args=args' := funext (fun i=>ih i (children' i))
      rw [harg]

/-- The legal term range is closed under every actual argument point
whose finite support already belongs to it. -/
theorem imageClosed (L : Alphabet S) (C : MinimalCollapse S omegaOneOrder.{u}) :
    Syntax.Closed C.toCollapse (Image L C) := by
  classical
  intro a ha
  obtain ⟨k,t,v,hv,ht,hs⟩ := traceRepresentation S a
  obtain ⟨r,hr,hcode⟩ : ∃ r : Nat, ∃ hr : L.signature.admitted r,
      (⟨L.signature.arity r,L.decode r hr⟩ : TraceLabel S)=⟨k,t⟩ :=
    ⟨(L.encode k t).val,(L.encode k t).property,L.decodeEncode k t⟩
  have he : L.signature.arity r=k := congrArg Sigma.fst hcode
  subst k
  have hd : L.decode r hr=t := eq_of_heq (Sigma.mk.inj hcode).2
  have all (i : Fin (L.signature.arity r)) : ∃ z : IndexedOrdinalTerm L.signature, Denotes L C z (v i) :=
    ha (v i) (hs i)
  let args (i : Fin (L.signature.arity r)) := Classical.choose (all i)
  have subs (i : Fin (L.signature.arity r)) : Denotes L C (args i) (v i) := Classical.choose_spec (all i)
  refine ⟨.app r args,.app r args v (C.theta a) hr subs ?_⟩
  rw [applyExact L C r hr v hv,hd,ht]
  rfl

/-- Given a real denotation not below δ, descend through its finite
argument proof until every proper argument is below δ. This is the
least-tree-size step as structural induction on actual Denotes. -/
theorem crossing (L : Alphabet S) (C : MinimalCollapse S omegaOneOrder.{u})
    {t : IndexedOrdinalTerm L.signature} {x : OrdVal.{u}} (h : Denotes L C t x) (δ : OrdVal.{u}) :
    ¬omegaOneOrder.lt x δ → ∃ a : (F.obj omegaOneOrder.{u}).Carrier,
      (∀ y, y∈S.support omegaOneOrder a → omegaOneOrder.lt y δ) ∧ ¬omegaOneOrder.lt (C.theta a) δ := by
  classical
  induction h with
  | var x => exact nomatch x
  | app r args values value hr children eq ih =>
    intro hn
    by_cases hb : ∀ i, omegaOneOrder.lt (values i) δ
    · obtain ⟨hv,he⟩ := applySome L C r hr values value eq
      let a := (F.map (tupleEmbed values hv)).embed (L.decode r hr).val
      refine ⟨a,?_,he.symm ▸ hn⟩
      intro y hy
      obtain ⟨i,_,rfl⟩ := (S.natural (tupleEmbed values hv) (L.decode r hr).val y).mp hy
      exact hb i.down
    · push Not at hb
      obtain ⟨i,hi⟩ := hb
      exact ih i hi

/-- The ordinary denotation range of the concrete first-order trees is
an initial segment, by the least missing ordinal argument. -/
theorem imageInitial (L : Alphabet S) (C : MinimalCollapse S omegaOneOrder.{u})
    (hFB : WellFounded (F.obj omegaOneOrder.{u}).lt) {x y : OrdVal.{u}} (hx : Image L C x)
    (hy : omegaOneOrder.lt y x) : Image L C y := by
  classical
  by_contra hn
  obtain ⟨δ,hδ,hmin⟩ := existsLeast omegaOneWF (fun x=>¬Image L C x) ⟨y,hn⟩
  have below (v : OrdVal.{u}) (hv : omegaOneOrder.lt v δ) : Image L C v := by
    by_contra h; exact hmin v hv h
  have hd : omegaOneOrder.lt δ x := by
    rcases omegaOneOrder.total δ y with rfl|h|h
    · exact hy
    · exact omegaOneOrder.trans _ _ _ h hy
    · exact False.elim (hmin y h hn)
  obtain ⟨t,ht⟩:=hx
  obtain ⟨a,ha⟩ := crossing L C ht δ (fun h=>omegaOneOrder.irrefl _ (omegaOneOrder.trans _ _ _ h hd))
  obtain ⟨b,hb,hmb⟩ := existsLeast hFB
    (fun b=>(∀ z,z∈S.support omegaOneOrder b → omegaOneOrder.lt z δ) ∧ ¬omegaOneOrder.lt (C.theta b) δ) ⟨a,ha⟩
  have bd : Bound S omegaOneOrder b (fun v _=>C.theta v) δ := by
    refine ⟨hb.1,?_⟩
    intro v hv hs
    by_contra h
    exact hmb v hv ⟨hs,h⟩
  have he : C.theta b=δ := (C.least b δ bd).resolve_right hb.2
  have hgen := imageClosed L C b (fun z hz=>below z (hb.1 z hz))
  exact hδ (he ▸ hgen)

/-- Host comparison on exactly the structurally legal trees. No effective
comparator is claimed here: this uses actual ordinal denotations. -/
def hostOrder (L : Alphabet S) (C : MinimalCollapse S omegaOneOrder.{u}) : Order (IndexedOrdinalTerm L.signature) where
  legal t:=∃ x,Denotes L C t x
  before t s:=∃ x y,Denotes L C t x ∧ Denotes L C s y ∧ omegaOneOrder.lt x y

noncomputable def value (L : Alphabet S) (C : MinimalCollapse S omegaOneOrder.{u}) (t : (hostOrder L C).Carrier) : OrdVal.{u} :=
  Classical.choose t.property

theorem valueDenotes (L : Alphabet S) (C : MinimalCollapse S omegaOneOrder.{u}) (t : (hostOrder L C).Carrier) :
    Denotes L C t.val (value L C t) := Classical.choose_spec t.property

theorem generation (L : Alphabet S) (C : MinimalCollapse S omegaOneOrder.{u}) :
    Capability.Notation.IndexedOrdinalGeneration (interpretation L C) (hostOrder L C) (value L C) where
  domain _:=Iff.rfl
  valueExact:=valueDenotes L C

theorem comparison (L : Alphabet S) (C : MinimalCollapse S omegaOneOrder.{u}) (t s : (hostOrder L C).Carrier) :
    (hostOrder L C).lt t s ↔ omegaOneOrder.lt (value L C t) (value L C s) := by
  constructor
  · rintro ⟨x,y,hx,hy,h⟩
    have ex := (interpretation L C).denotesUnique hx (valueDenotes L C t)
    have ey := (interpretation L C).denotesUnique hy (valueDenotes L C s)
    exact ex ▸ ey ▸ h
  · intro h
    exact ⟨value L C t,value L C s,valueDenotes L C t,valueDenotes L C s,h⟩

theorem valueInjective (L : Alphabet S) (C : MinimalCollapse S omegaOneOrder.{u}) :
    Function.Injective (value L C) := by
  intro a b h
  exact Subtype.ext (denotesInjective L C (valueDenotes L C a) (h.symm ▸ valueDenotes L C b))

theorem hostWF (L : Alphabet S) (C : MinimalCollapse S omegaOneOrder.{u}) : WellFounded (hostOrder L C).lt :=
  Subrelation.wf (fun h=>(comparison L C _ _).mp h) (InvImage.wf (value L C) omegaOneWF)

/-- Finite tree height, independent of denotations or comparison. -/
noncomputable def height (sig : IndexedOrdinalSignature) : IndexedOrdinalTerm sig → Nat
  | .var e=>nomatch e
  | .app _ args=>Finset.univ.sup (fun i=>height sig (args i))+1

theorem height_child (sig : IndexedOrdinalSignature) (r : Nat)
    (args : Fin (sig.arity r) → IndexedOrdinalTerm sig) (i : Fin (sig.arity r)) :
    height sig (args i)<height sig (.app r args) := by
  change height sig (args i)<Finset.univ.sup (fun j=>height sig (args j))+1
  exact Nat.lt_succ_of_le (Finset.le_sup (f := fun j=>height sig (args j)) (Finset.mem_univ i))

def HeightCut (sig : IndexedOrdinalSignature) (n : Nat) := {t : IndexedOrdinalTerm sig // height sig t<n}

/-- A countable numerical label alphabet of finite arities generates only
countably many finite raw trees (including illegal ones). -/
theorem heightCutCountable (sig : IndexedOrdinalSignature) (n : Nat) : Countable (HeightCut sig n) := by
  induction n with
  | zero =>
    apply Function.Injective.countable (f:=fun _ : HeightCut sig 0=>())
    intro a _ _
    exact False.elim (Nat.not_lt_zero _ a.property)
  | succ n ih =>
    letI := ih
    let code (t : HeightCut sig (n+1)) : Σ r : Nat, Fin (sig.arity r) → HeightCut sig n :=
      match t with
      | ⟨.var x,_⟩=>nomatch x
      | ⟨.app r args,h⟩=>⟨r,fun i=>⟨args i,Nat.lt_of_lt_of_le (height_child sig r args i) (Nat.lt_succ_iff.mp h)⟩⟩
    apply Function.Injective.countable (f:=code)
    rintro ⟨t,ht⟩ ⟨s,hs⟩ h
    cases t with
    | var x => exact nomatch x
    | app r args =>
      cases s with
      | var x => exact nomatch x
      | app r' args' =>
        have e : r=r' := congrArg Sigma.fst h
        subst r'
        have he := eq_of_heq (Sigma.mk.inj h).2
        have hargs : args=args' := funext (fun i=>congrArg (fun z : HeightCut sig n=>z.val) (congrFun he i))
        exact Subtype.ext (congrArg (OpenIndexedOrdinalTerm.app r) hargs)

theorem termCountable (sig : IndexedOrdinalSignature) : Countable (IndexedOrdinalTerm sig) := by
  letI (n : Nat) := heightCutCountable sig n
  let f (x : Σ n : Nat,HeightCut sig n) : IndexedOrdinalTerm sig := x.2.val
  apply Function.Surjective.countable (f:=f)
  intro t
  exact ⟨⟨height sig t+1,⟨t,Nat.lt_succ_self _⟩⟩,rfl⟩

/-- Countable ordinary endpoint of the complete legal denotation range. -/
noncomputable def endpoint (L : Alphabet S) (C : MinimalCollapse S omegaOneOrder.{u}) : Ordinal.{u} :=
  ⨆ t : (hostOrder L C).Carrier, (value L C t).val+1

theorem endpoint_lt (L : Alphabet S) (C : MinimalCollapse S omegaOneOrder.{u}) : endpoint L C<ω₁ := by
  letI := termCountable L.signature
  letI : Countable (hostOrder L C).Carrier := Function.Injective.countable (f:=fun t : (hostOrder L C).Carrier=>t.val) Subtype.val_injective
  apply Ordinal.iSup_lt_omega_one
  intro t
  exact (Cardinal.isSuccLimit_omega (1:Ordinal.{u})).add_one_lt (value L C t).property

theorem valueRange (L : Alphabet S) (C : MinimalCollapse S omegaOneOrder.{u})
    (hFB : WellFounded (F.obj omegaOneOrder.{u}).lt) (α : Ordinal.{u}) :
    (∃ t : (hostOrder L C).Carrier, (value L C t).val=α) ↔ α<endpoint L C := by
  letI := termCountable L.signature
  letI : Countable (hostOrder L C).Carrier := Function.Injective.countable (f:=fun t : (hostOrder L C).Carrier=>t.val) Subtype.val_injective
  constructor
  · rintro ⟨t,rfl⟩
    exact Ordinal.lt_iSup_add_one (fun t=>(value L C t).val) t
  · intro h
    have hω := h.trans (endpoint_lt L C)
    obtain ⟨t,ht⟩ := Ordinal.lt_iSup_iff.mp h
    rcases lt_or_eq_of_le (Order.lt_add_one_iff.mp ht) with l|eq
    · obtain ⟨s,hs⟩ := imageInitial L C hFB ⟨t.val,valueDenotes L C t⟩ (y:=⟨α,hω⟩) l
      let st : (hostOrder L C).Carrier := ⟨s,⟨⟨α,hω⟩,hs⟩⟩
      exact ⟨st,congrArg Subtype.val ((interpretation L C).denotesUnique (valueDenotes L C st) hs)⟩
    · exact ⟨t,eq.symm⟩

/-- The actual isomorphism onto the initial segment of ordinary ordinals. -/
noncomputable def canonicalIso (L : Alphabet S) (C : MinimalCollapse S omegaOneOrder.{u})
    (hFB : WellFounded (F.obj omegaOneOrder.{u}).lt) :
    RelIso (hostOrder L C).lt (fun a b : Set.Iio (endpoint L C)=>a.val<b.val) where
  toEquiv := Equiv.ofBijective
    (fun t=>⟨(value L C t).val,(valueRange L C hFB _).mp ⟨t,rfl⟩⟩)
    ⟨fun a b h=>valueInjective L C (Subtype.ext (congrArg (fun z : Set.Iio (endpoint L C)=>z.val) h)),
      fun x=>by
        obtain ⟨t,ht⟩ := (valueRange L C hFB x.val).mpr x.property
        exact ⟨t,Subtype.ext ht⟩⟩
  map_rel_iff' := (comparison L C _ _).symm

/-- Constructor semantics for a supplied decoded trace, with the
actual finite numerical arity transport made explicit. -/
theorem encodedDenotes (L : Alphabet S) (C : MinimalCollapse S omegaOneOrder.{u})
    (r : Nat) (hr : L.signature.admitted r) (k : Nat) (t : FullTrace S k)
    (hcode : (⟨L.signature.arity r,L.decode r hr⟩ : TraceLabel S)=⟨k,t⟩)
    (args : Fin k → IndexedOrdinalTerm L.signature) (v : Fin k → OrdVal.{u}) (hv : StrictMono v)
    (hargs : ∀ i,Denotes L C (args i) (v i)) :
    Denotes L C (.app r (fun i=>args (Fin.cast (congrArg Sigma.fst hcode) i)))
      (C.theta ((F.map (tupleEmbed v hv)).embed t.val)) := by
  have he : L.signature.arity r=k := congrArg Sigma.fst hcode
  subst k
  have hd : L.decode r hr=t := eq_of_heq (Sigma.mk.inj hcode).2
  refine .app r _ v _ hr (fun i=>hargs i) ?_
  rw [applyExact L C r hr v hv,hd]
  rfl

def emptyEmbed : RelationalEmbedding (finiteInput.{u} 0) omegaOneOrder.{u} where
  embed x:=Fin.elim0 x.down
  injective x _ _:=Fin.elim0 x.down
  exact x _:=Fin.elim0 x.down

def zeroTrace (t : (F.obj (finiteInput.{u} 0)).Carrier) : FullTrace S 0 :=
  ⟨t,fun x=>Fin.elim0 x.down⟩

/-- The literal zero-arity constructor uses only the original numerical
trace code. No ordinal semantic data is stored in its syntax. -/
def constantTerm (L : Alphabet S) (t : (F.obj (finiteInput.{u} 0)).Carrier) : IndexedOrdinalTerm L.signature :=
  let r := L.encode 0 (zeroTrace (S:=S) t)
  .app r.val (fun i=>Fin.elim0 (Fin.cast (congrArg Sigma.fst (L.decodeEncode 0 (zeroTrace (S:=S) t))) i))

theorem constantDenotes (L : Alphabet S) (C : MinimalCollapse S omegaOneOrder.{u}) (t : (F.obj (finiteInput.{u} 0)).Carrier) :
    Denotes L C (constantTerm L t) (C.theta ((F.map emptyEmbed.{u}).embed t)) := by
  let v : Fin 0 → OrdVal.{u} := Fin.elim0
  have hv : StrictMono v := fun i=>Fin.elim0 i
  have em : tupleEmbed v hv=emptyEmbed.{u} := RelationalEmbedding.extensional (fun i=>Fin.elim0 i.down)
  rw [←em]
  exact encodedDenotes L C _ _ 0 (zeroTrace (S:=S) t) (L.decodeEncode _ _) Fin.elim0 v hv (fun i=>Fin.elim0 i)

def constantLegal (L : Alphabet S) (C : MinimalCollapse S omegaOneOrder.{u}) (t : (F.obj (finiteInput.{u} 0)).Carrier) :
    (hostOrder L C).Carrier := ⟨constantTerm L t,⟨_,constantDenotes L C t⟩⟩

theorem constantValue (L : Alphabet S) (C : MinimalCollapse S omegaOneOrder.{u}) (t : (F.obj (finiteInput.{u} 0)).Carrier) :
    value L C (constantLegal L C t)=C.theta ((F.map emptyEmbed.{u}).embed t) :=
  (interpretation L C).denotesUnique (valueDenotes L C _) (constantDenotes L C t)

/-- Every point of D(0) has its actual strict position map into the
zero-arity fragment of the indexed ordinary collapsing syntax. -/
def constantEmbedding (L : Alphabet S) (C : MinimalCollapse S omegaOneOrder.{u}) :
    StrictEmbedding (F.obj (finiteInput.{u} 0)).lt (hostOrder L C).lt where
  embed:=constantLegal L C
  injective := by
    intro a b h
    have e := congrArg (value L C) h
    rw [constantValue,constantValue] at e
    exact (F.map emptyEmbed.{u}).injective _ _ (C.thetaInjective e)
  exact := by
    intro a b
    rw [comparison,constantValue,constantValue,C.thetaCompare]
    constructor
    · rintro (⟨h,_⟩|⟨z,hz,_⟩)
      · exact ((F.map emptyEmbed.{u}).exact a b).mp h
      · obtain ⟨x,_,_⟩ := (S.natural emptyEmbed.{u} b z).mp hz
        exact Fin.elim0 x.down
    · intro h
      refine Or.inl ⟨((F.map emptyEmbed.{u}).exact a b).mpr h,?_⟩
      intro z hz
      obtain ⟨x,_,_⟩ := (S.natural emptyEmbed.{u} a z).mp hz
      exact Fin.elim0 x.down

/-- A proposed numerical code injection into Nat yields an exact alphabet
on its actual image, with arity read from the unique decoded trace. -/
noncomputable def alphabetOfInjection (code : TraceLabel S → Nat) (hc : Function.Injective code) : Alphabet S := by
  classical
  let E : {r : Nat // r∈Set.range code} ≃ TraceLabel S := (Equiv.ofInjective code hc).symm
  exact { signature := { admitted := fun r=>r∈Set.range code
                         arity := fun r=>if h : r∈Set.range code then (E ⟨r,h⟩).1 else 0 }
          codec := E
          arityExact := fun r=>by simp }

theorem fullTraceCountable (L : Alphabet S) (k : Nat) : Countable (FullTrace S k) := by
  apply Function.Injective.countable (f := fun t : FullTrace S k=>(L.encode k t).val)
  intro a b h
  have e := L.codec.symm.injective (Subtype.ext h)
  exact eq_of_heq (Sigma.mk.inj e).2

/-- Construct a relational order's ordinary linear-order instance,
with its original strict comparison, solely for finite enumeration. -/
@[instance_reducible] noncomputable def asLinearOrder (A : RelationalOrder.{u+1}) : LinearOrder A.Carrier := by
  classical
  exact { le := fun a b=>a=b ∨ A.lt a b
          lt := A.lt
          le_refl := fun a=>Or.inl rfl
          le_trans := by
            intro a b c h k
            rcases h with rfl|h <;> rcases k with rfl|k
            · exact Or.inl rfl
            · exact Or.inr k
            · exact Or.inr h
            · exact Or.inr (A.trans _ _ _ h k)
          le_antisymm := by
            intro a b h k
            rcases h with h|h
            · exact h
            · rcases k with e|e
              · exact e.symm
              · exact False.elim (A.irrefl _ (A.trans _ _ _ h e))
          lt_iff_le_not_ge := by
            intro a b
            constructor
            · intro h
              exact ⟨Or.inr h,fun k=>by
                rcases k with rfl|k
                · exact A.irrefl _ h
                · exact A.irrefl _ (A.trans _ _ _ h k)⟩
            · rintro ⟨h,k⟩
              rcases h with rfl|h
              · exact False.elim (k (Or.inl rfl))
              · exact h
          le_total := by
            intro a b
            rcases A.total a b with e|e|e
            · exact Or.inl (Or.inl e)
            · exact Or.inl (Or.inr e)
            · exact Or.inr (Or.inr e)
          toDecidableLE := Classical.decRel _ }

/-- The one chosen finite-arity alphabet supplies the trace countability
premise on every finite relational order, by its literal increasing
finite enumeration and the exact support property. -/
theorem arbitraryFiniteTraceCountable (L : Alphabet S) (A : RelationalOrder.{u+1})
    (hA : Finite A.Carrier) : Countable {t : (F.obj A).Carrier //∀ x,x∈S.support A t} := by
  classical
  letI := hA
  letI := Fintype.ofFinite A.Carrier
  letI := asLinearOrder A
  let k:=Fintype.card A.Carrier
  let iso : Fin k ≃o A.Carrier := Fintype.orderIsoFinOfCardEq _ rfl
  let e : RelationalEmbedding A (finiteInput k) :=
    { embed:=fun x=>⟨iso.symm x⟩
      injective:=fun _ _ h=>iso.symm.injective (congrArg ULift.down h)
      exact:=fun _ _=>iso.symm.lt_iff_lt }
  let m (t : {t : (F.obj A).Carrier //∀ x,x∈S.support A t}) : FullTrace S k :=
    ⟨(F.map e).embed t.val,fun x=> (S.natural e t.val x).mpr ⟨iso x.down,t.property _,ULift.ext (iso.symm_apply_apply _)⟩⟩
  letI := fullTraceCountable L k
  exact Function.Injective.countable (f:=m) (fun _ _ h=>Subtype.ext ((F.map e).injective _ _ (congrArg Subtype.val h)))

/-- The actual canonical interpretation from only the given numeric
trace alphabet and genuine countable well-order preservation. -/
noncomputable def collapse (L : Alphabet S)
    (hW : ∀ A : RelationalOrder.{u+1}, Countable A.Carrier → WellFounded A.lt → WellFounded (F.obj A).lt) :
    MinimalCollapse S omegaOneOrder.{u} :=
  omegaOneCollapseFromTraces S (arbitraryFiniteTraceCountable L) hW

end OrdinalAnalysis.OrdinaryBH.TraceIndexed

#print axioms OrdinalAnalysis.OrdinaryBH.TraceIndexed.Alphabet.encodeDecode
#print axioms OrdinalAnalysis.OrdinaryBH.TraceIndexed.Alphabet.decodeEncode
#print axioms OrdinalAnalysis.OrdinaryBH.TraceIndexed.traceRepresentation
#print axioms OrdinalAnalysis.OrdinaryBH.TraceIndexed.traceTupleUnique
#print axioms OrdinalAnalysis.OrdinaryBH.TraceIndexed.interpretation
#print axioms OrdinalAnalysis.OrdinaryBH.TraceIndexed.denotesInjective
#print axioms OrdinalAnalysis.OrdinaryBH.TraceIndexed.imageClosed
#print axioms OrdinalAnalysis.OrdinaryBH.TraceIndexed.imageInitial
#print axioms OrdinalAnalysis.OrdinaryBH.TraceIndexed.generation
#print axioms OrdinalAnalysis.OrdinaryBH.TraceIndexed.hostWF
#print axioms OrdinalAnalysis.OrdinaryBH.TraceIndexed.termCountable
#print axioms OrdinalAnalysis.OrdinaryBH.TraceIndexed.valueRange
#print axioms OrdinalAnalysis.OrdinaryBH.TraceIndexed.canonicalIso
#print axioms OrdinalAnalysis.OrdinaryBH.TraceIndexed.constantEmbedding
#print axioms OrdinalAnalysis.OrdinaryBH.TraceIndexed.arbitraryFiniteTraceCountable
#print axioms OrdinalAnalysis.OrdinaryBH.TraceIndexed.collapse
