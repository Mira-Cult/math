import OrdinalAnalysisAdaptersACA0WOP436.UniformOmegaExponentSentence
import OrdinalAnalysis.Conventional
import OrdinalAnalysis.OperatorArithmetic
import Mathlib.Order.WellFounded
import ArithmeticCoding.PRCode

set_option autoImplicit false
set_option warningAsError true
namespace OrdinalAnalysisAdaptersACA0WOP436
open OrdinalAnalysis L2Logic.L2 L2Logic.Indexed L2Logic.OmegaExponent
open ParameterFreeReaders.PackedWords Aperture.KB

abbrev SetN := Nat→Prop
def membership (X:SetN)(n:Nat):Prop := X n
def environment (D R:SetN):IndexEnv SetN := IndexEnv.update (IndexEnv.update (fun _ _=>False) 1 D) 2 R
abbrev Domain (D:SetN):= {n:Nat // D n}
def OrderRel (R:SetN)(a b:Nat):Prop:=R (Aperture.Batch.encode a b)
def Strict (D R:SetN):Prop:=strictLinear membership (environment D R)
abbrev Input := { p:SetN×SetN // Strict p.1 p.2 }

abbrev inputOrder (p:Input):RelationalOrder.{0} where
  Carrier:=Domain p.val.1
  lt a b:=OrderRel p.val.2 a.val b.val
  irrefl a:=p.property.1 a.val a.property
  trans a b c:=p.property.2.1 a.val b.val c.val a.property b.property c.property
  total a b:=(p.property.2.2 a.val b.val a.property b.property).elim (fun e=>Or.inl (Subtype.ext e)) Or.inr

theorem graphWF (D:SetN)(r:Nat→Nat→Prop):
    (∀ G:SetN,¬graphBad membership G D r) ↔
    WellFounded (fun a b:Domain D=>r a.val b.val):=by
  classical
  rw [wellFounded_iff_isEmpty_descending_chain]
  constructor
  · intro h
    constructor
    rintro ⟨f,hf⟩
    let G:SetN:=fun n=>∃ i,n=Aperture.Batch.encode i (f i).val
    have exactG (i u:Nat):G (Aperture.Batch.encode i u)↔u=(f i).val:=by
      constructor
      · rintro ⟨j,e⟩
        have eq:=Aperture.PRA.Object.encodeInj.mp e
        rw [eq.1];exact eq.2
      · intro e;exact ⟨i,by rw [e]⟩
    apply h G
    exact ⟨fun i=>⟨(f i).val,(exactG _ _).mpr rfl⟩,
      fun i u v hu hv=>((exactG _ _).mp hu).trans ((exactG _ _).mp hv).symm,
      fun i u hu=>(exactG _ _).mp hu ▸ (f i).property,
      fun i u v hu hv=>by rw [(exactG _ _).mp hu,(exactG _ _).mp hv];exact hf i⟩
  · intro h G bad
    let f:Nat→Nat:=fun i=>Classical.choose (bad.1 i)
    have hm i:=Classical.choose_spec (bad.1 i)
    exact h.false ⟨fun n=>⟨f n,bad.2.2.1 n _ (hm n)⟩,fun n=>bad.2.2.2 n _ _ (hm n) (hm (n+1))⟩

-- List lexicographic comparison characterized by the actual first differing index.
def entryAt (xs:List Nat)(i:Nat):Nat:=(xs.drop i).headD 0
def lexTest (r:Nat→Nat→Prop)(xs ys:List Nat):Prop:=
  (xs.length<ys.length ∧ ∀ i,i<xs.length→entryAt xs i=entryAt ys i) ∨
  ∃ j,j<xs.length∧j<ys.length∧r (entryAt xs j) (entryAt ys j)∧∀ i,i<j→entryAt xs i=entryAt ys i

theorem lexTest_iff (r:Nat→Nat→Prop)(xs ys:List Nat):
    lexTest r xs ys ↔ List.Lex r xs ys:=by
  induction xs generalizing ys with
  | nil=>cases ys <;> simp [lexTest,entryAt]
  | cons x xs ih =>
    cases ys with
    | nil=>simp [lexTest,entryAt]
    | cons y ys=>
      constructor
      · intro h
        rcases h with ⟨hlen,hpre⟩|⟨j,hx,hy,hlt,hpre⟩
        · have e:x=y:=by simpa [entryAt] using hpre 0 (by simp)
          subst y
          apply List.Lex.cons
          apply (ih ys).mp
          exact Or.inl ⟨by simpa using hlen,fun i hi=>by simpa [entryAt] using hpre (i+1) (by simp;omega)⟩
        · cases j with
          | zero=>exact List.Lex.rel (by simpa [entryAt] using hlt)
          | succ j=>
            have e:x=y:=by simpa [entryAt] using hpre 0 (by omega)
            subst y
            apply List.Lex.cons
            apply (ih ys).mp
            exact Or.inr ⟨j,by simpa using hx,by simpa using hy,by simpa [entryAt] using hlt,fun i hi=>by simpa [entryAt] using hpre (i+1) (by omega)⟩
      · intro h
        cases h with
        | rel hlt=>exact Or.inr ⟨0,by simp,by simp,by simpa [entryAt] using hlt,by intro i hi;omega⟩
        | cons hlt=>
          rcases (ih ys).mpr hlt with ⟨hlen,hpre⟩|⟨j,hx,hy,hr,hpre⟩
          · apply Or.inl
            refine ⟨by simpa using hlen,?_⟩
            intro i hi
            cases i with
            | zero=>rfl
            | succ i=>simpa [entryAt] using hpre i (by simpa using hi)
          · apply Or.inr
            refine ⟨j+1,by simpa using hx,by simpa using hy,by simpa [entryAt] using hr,?_⟩
            intro i hi
            cases i with
            | zero=>rfl
            | succ i=>simpa [entryAt] using hpre i (by omega)

theorem atGet (xs:List Nat)(i:Nat)(h:i<xs.length):entryAt xs i=xs[i]:=by
  induction xs generalizing i with
  | nil=>simp at h
  | cons x xs ih=>cases i with
    | zero=>rfl
    | succ i=>exact ih i (by simpa using h)

def PowerDom (p:Input):SetN := validMeaning membership (environment p.val.1 p.val.2)
def PowerLess (p:Input):Nat→Nat→Prop := lessMeaning membership (environment p.val.1 p.val.2)

theorem validRaw (p:Input)(w:Nat):
    PowerDom p w ↔ (∀ i,i<(unpack w).length→p.val.1 (entryAt (unpack w) i)) ∧
      ∀ i j,i<j→j<(unpack w).length→
        entryAt (unpack w) j=entryAt (unpack w) i∨OrderRel p.val.2 (entryAt (unpack w) j) (entryAt (unpack w) i):=Iff.rfl

theorem lessRaw (p:Input)(u v:Nat):
    PowerLess p u v ↔ List.Lex (OrderRel p.val.2) (unpack u) (unpack v):=
  lexTest_iff (OrderRel p.val.2) (unpack u) (unpack v)

def toWord (p:Input)(w:Domain (PowerDom p)):(inputOrder p).ExponentWord := by
  let xs:=unpack w.val
  let v:Fin xs.length→Domain p.val.1:=fun i=>⟨entryAt xs i,((validRaw p w.val).mp w.property).1 i i.isLt⟩
  refine ⟨List.ofFn v,?_⟩
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [List.getElem_ofFn]
  have d:=((validRaw p w.val).mp w.property).2 i j hij (by simpa using hj)
  rcases d with eq|lt
  · intro h
    exact (inputOrder p).irrefl (v ⟨i,by simpa using hi⟩) (by
      change OrderRel p.val.2 (entryAt xs i) (entryAt xs i)
      change OrderRel p.val.2 (entryAt xs i) (entryAt xs j) at h
      rwa [eq] at h)
  · intro h
    exact (inputOrder p).irrefl (v ⟨i,by simpa using hi⟩) ((inputOrder p).trans _ _ _ h lt)

theorem toWordVal (p:Input)(w:Domain (PowerDom p)):
    (toWord p w).val.map Subtype.val=unpack w.val:=by
  apply List.ext_getElem
  · simp [toWord]
  · intro i hi hj
    simp only [List.getElem_map,toWord,List.getElem_ofFn]
    exact atGet _ _ hj

theorem fromWordValid (p:Input)(x:(inputOrder p).ExponentWord):
    PowerDom p (pack (x.val.map Subtype.val)):=by
  apply (validRaw p _).mpr
  rw [unpack_pack]
  constructor
  · intro i hi
    rw [atGet _ _ hi,List.getElem_map]
    exact (x.val[i]'(by simpa using hi)).property
  · intro i j hij hj
    have hi:i<(x.val.map Subtype.val).length:=by omega
    rw [atGet _ _ hi,atGet _ _ hj,List.getElem_map,List.getElem_map]
    let a:=x.val[i]'(by simpa using hi)
    let b:=x.val[j]'(by simpa using hj)
    have nb:¬(inputOrder p).lt a b:=(List.pairwise_iff_getElem.mp x.property) i j (by simpa using hi) (by simpa using hj) hij
    rcases (inputOrder p).total a b with eq|lt|lt
    · exact Or.inl (congrArg Subtype.val eq).symm
    · exact False.elim (nb lt)
    · exact Or.inr lt

def fromWord (p:Input)(x:(inputOrder p).ExponentWord):Domain (PowerDom p):=
  ⟨pack (x.val.map Subtype.val),fromWordValid p x⟩

theorem wordLexMap (p:Input)(xs ys:List (inputOrder p).Carrier):
  List.Lex (inputOrder p).lt xs ys ↔ List.Lex (OrderRel p.val.2) (xs.map Subtype.val) (ys.map Subtype.val):=by
  induction xs generalizing ys with
  | nil=> cases ys <;> simp
  | cons a as ih=>
    cases ys with
    | nil=>simp
    | cons b bs=>
      constructor
      · intro h
        cases h with
        | rel h=>exact .rel h
        | cons h=>exact .cons ((ih bs).mp h)
      · intro h
        change List.Lex (OrderRel p.val.2) (a.val::as.map Subtype.val) (b.val::bs.map Subtype.val) at h
        rcases List.cons_lex_cons_iff.mp h with hr|⟨e,ht⟩
        · exact .rel hr
        · have e':a=b:=Subtype.ext e
          subst b
          exact .cons ((ih bs).mpr ht)


theorem packedWF (p:Input):
    WellFounded (fun a b:Domain (PowerDom p)=>PowerLess p a.val b.val) ↔ WellFounded (OrderFunctor.exponentWords.obj (inputOrder p)).lt := by
  constructor
  · intro h
    apply Subrelation.wf ?_ (InvImage.wf (fromWord p) h)
    intro a b hab
    apply (lessRaw p _ _).mpr
    change List.Lex (OrderRel p.val.2) (unpack (pack (a.val.map Subtype.val))) (unpack (pack (b.val.map Subtype.val)))
    rw [unpack_pack,unpack_pack]
    exact (wordLexMap p _ _).mp hab
  · intro h
    apply Subrelation.wf ?_ (InvImage.wf (toWord p) h)
    intro a b hab
    apply (wordLexMap p _ _).mpr
    rw [toWordVal,toWordVal]
    exact (lessRaw p _ _).mp hab

def truth (f:L2Logic.L2.Form):Prop := f.holdsIndexed membership (fun _=>0) (fun _ _=>False)

theorem preservationExact :
    truth preservationFormula ↔
      ∀ p:Input,WellFounded (inputOrder p).lt→WellFounded (OrderFunctor.exponentWords.obj (inputOrder p)).lt := by
  unfold truth
  rw [preservationMeaning]
  constructor
  · intro h p wf
    have g:∀ G:SetN,¬graphBad membership G p.val.1 (OrderRel p.val.2):=(graphWF _ _).mpr wf
    have d:=h p.val.1 p.val.2 p.property g
    exact (packedWF p).mp ((graphWF (PowerDom p) (PowerLess p)).mp d)
  · intro h D R lin wf
    let p:Input:=⟨(D,R),lin⟩
    have w:WellFounded (inputOrder p).lt:=(graphWF D (OrderRel R)).mp wf
    exact (graphWF (PowerDom p) (PowerLess p)).mpr ((packedWF p).mpr (h p w))

#print axioms graphWF
#print axioms packedWF
#print axioms preservationExact
end OrdinalAnalysisAdaptersACA0WOP436
