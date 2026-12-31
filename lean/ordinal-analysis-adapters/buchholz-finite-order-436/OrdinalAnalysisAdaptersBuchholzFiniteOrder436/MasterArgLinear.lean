import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.RawAtomTransport
import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.FullMasterSupportBound
import OrdinalAnalysis.OperatorHistories
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 300000
namespace FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host
open OrdinalAnalysis Aperture.Bridge Aperture.Batch Aperture.PRA Aperture.KB
open ClassicalBuchholz.RelativeWordHost
open ParameterFreeReaders.Buchholz.Relative FiniteOrderAnalysis.HenkinRelativeWordOrder.Literal
open ClassicalBuchholz.DecoratedWordNumeric.Host
open FiniteOrderAnalysis.HenkinDecoratedWords

/-- Strict linearity restricted to a numerical admissible domain. -/
structure LabelLinear (P : Nat→Prop) (R : Nat→Nat→Prop) : Prop where
  irrefl : ∀ a,P a→¬R a a
  trans : ∀ a b c,P a→P b→P c→R a b→R b c→R a c
  total : ∀ a b,P a→P b→R a b∨a=b∨R b a

theorem LabelLinear.restrict {P Q : Nat→Prop} {R : Nat→Nat→Prop}
    (L : LabelLinear P R) (incl : ∀ a,Q a→P a) : LabelLinear Q R where
  irrefl a ha := L.irrefl a (incl a ha)
  trans a b c ha hb hc ab bc := L.trans a b c (incl a ha) (incl b hb) (incl c hc) ab bc
  total a b ha hb := L.total a b (incl a ha) (incl b hb)

/-- A code relation inherits linearity from any actual faithful interpretation. -/
theorem LabelLinear.ofInterpretation {P : Nat→Prop} {R : Nat→Nat→Prop}
    (A : RelationalOrder.{0}) (f : ∀ n,P n→A.Carrier)
    (inj : ∀ a b ha hb,f a ha=f b hb→a=b)
    (exactly : ∀ a b ha hb,R a b↔A.lt (f a ha) (f b hb)) :
    LabelLinear P R where
  irrefl a ha h := A.irrefl _ ((exactly a a ha ha).mp h)
  trans a b c ha hb hc ab bc := (exactly a c ha hc).mpr
    (A.trans _ _ _ ((exactly a b ha hb).mp ab) ((exactly b c hb hc).mp bc))
  total a b ha hb := by
    rcases A.total (f a ha) (f b hb) with eq|lt|lt
    · exact .inr (.inl (inj a b ha hb eq))
    · exact .inl ((exactly a b ha hb).mpr lt)
    · exact .inr (.inr ((exactly b a hb ha).mpr lt))

def prOrder (r : PR 3) (p : Nat) (L : BaseLT r p)
    (tot : ∀ a b,a=b∨at3 r p a b=1∨at3 r p b a=1) : RelationalOrder.{0} where
  Carrier:=Nat
  lt:=fun a b=>at3 r p a b=1
  irrefl:=L.irrefl
  trans:=L.trans
  total:=tot

theorem labelBeforeRaw {A : RelationalOrder.{0}} (a b : Label A.lt) :
    a.before b ↔ a.n<b.n ∨ a.n=b.n ∧
      ((∃ w,a.data=some w ∧ b.data=none) ∨
      ∃ u v,a.data=some u ∧ b.data=some v ∧ Before A.lt u v) := by
  rcases a with ⟨i,hi,x,hx⟩
  rcases b with ⟨j,hj,y,hy⟩
  cases x <;> cases y <;> simp [Label.before,Label.tag] <;> omega

theorem uRawLinear (r : PR 3) (p : Nat) (L : BaseLT r p)
    (tot : ∀ a b,a=b∨at3 r p a b=1∨at3 r p b a=1) :
    LabelLinear (fun a=>at2 (Codes.U.valid r) p a=1)
      (fun a b=>at3 (Codes.U.before r) p a b=1) := by
  let A := prOrder r p L tot
  let f (n : Nat) (hn : at2 (Codes.U.valid r) p n=1) : Label A.lt := by
    let d := decodeLabel n
    have e := codeLabelDecode n
    have hp := decodeLabelPositive n
    have hv : at2 (Codes.U.valid r) p (labelCode d.1 d.2)=1 := e ▸ hn
    refine ⟨d.1,?_,d.2,?_⟩
    · cases h:d.2 with
      | none=>exact (validLabelNone r p d.1).mp (h ▸ hv)
      | some a=>exact ((validLabelSome r p d.1 a (hp a h) L.irrefl).mp (h ▸ hv)).1
    · intro w hw
      exact ((validLabelSome r p d.1 w (hp w hw) L.irrefl).mp (hw ▸ hv)).2
  apply LabelLinear.ofInterpretation (OrdinalAnalysis.BuchholzTail.uOrder A) f
  · intro a b ha hb h
    have e := congrArg (fun l : Label A.lt=>labelCode l.n l.data) h
    exact (codeLabelDecode a).symm.trans (e.trans (codeLabelDecode b))
  · intro a b ha hb
    change at3 (labelBeforePR r) p a b=1 ↔ (f a ha).before (f b hb)
    have h := labelCompare r p (decodeLabel a).1 (decodeLabel b).1 (decodeLabel a).2 (decodeLabel b).2
      (decodeLabelPositive a) (decodeLabelPositive b) L.irrefl
    rw [codeLabelDecode,codeLabelDecode] at h
    rw [labelBeforeRaw]
    exact h

theorem alphaRawLinear (r : PR 3) (p : Nat) (L : BaseLT r p)
    (tot : ∀ a b,a=b∨at3 r p a b=1∨at3 r p b a=1) :
    LabelLinear (fun _=>True) (fun a b=>at3 (alphaPR r) p a b=1) := by
  apply LabelLinear.ofInterpretation ((prOrder r p L tot).lengthLex) (fun a _=>unpack a)
  · intro a b _ _ h
    exact (pack_unpack a).symm.trans ((congrArg pack h).trans (pack_unpack b))
  · intro a b _ _
    have h:=alphaPack r p L.irrefl (unpack a) (unpack b)
    rw [pack_unpack,pack_unpack] at h
    exact h

def alphaOrder (r : PR 3) (p : Nat) (L : BaseLT r p)
    (tot : ∀ a b,a=b∨at3 r p a b=1∨at3 r p b a=1) : RelationalOrder.{0} where
  Carrier:=Nat
  lt:=fun a b=>at3 (alphaPR r) p a b=1
  irrefl:=fun a=>(alphaRawLinear r p L tot).irrefl a trivial
  trans:=fun a b c ab bc=>(alphaRawLinear r p L tot).trans a b c trivial trivial trivial ab bc
  total:=by
    intro a b
    rcases (alphaRawLinear r p L tot).total a b trivial trivial with lt|eq|lt
    · exact .inr (.inl lt)
    · exact .inl eq
    · exact .inr (.inr lt)

theorem extLexAlpha (r : PR 3) (p : Nat) (L : BaseLT r p)
    (tot : ∀ a b,a=b∨at3 r p a b=1∨at3 r p b a=1) (a b : List Nat) :
    extLex (fun x y=>at3 (alphaPR r) p x y=1) a b ↔
      RelationalOrder.extensionLex (alphaOrder r p L tot) a b := by
  induction a generalizing b with
  | nil=>cases b <;> rfl
  | cons x a ih=>
    cases b with
    | nil=>rfl
    | cons y b=>
      change (_∨x=y∧extLex _ a b)↔(_∨x=y∧RelationalOrder.extensionLex (alphaOrder r p L tot) a b)
      rw [ih]
      rfl

theorem historyRawLinear (r : PR 3) (p : Nat) (L : BaseLT r p)
    (tot : ∀ a b,a=b∨at3 r p a b=1∨at3 r p b a=1) :
    LabelLinear (fun _=>True) (fun a b=>at3 (historyPR r) p a b=1) := by
  apply LabelLinear.ofInterpretation ((alphaOrder r p L tot).historyLex) (fun a _=>unpack a)
  · intro a b _ _ h
    exact (pack_unpack a).symm.trans ((congrArg pack h).trans (pack_unpack b))
  · intro a b _ _
    have h:=lexTop (alphaPR r) p (alphaIrr r p L.irrefl) (unpack a) (unpack b)
    rw [pack_unpack,pack_unpack] at h
    exact h.trans (extLexAlpha r p L tot _ _)

/-- Indexed sums of arbitrary numerical label grammars. -/
def indexedDomain (P : Nat→Nat→Prop) (a : Nat) : Prop :=
  P (decode a).1 (decode a).2

def indexedRelation (R : Nat→Nat→Nat→Prop) (a b : Nat) : Prop :=
  (decode a).1 < (decode b).1 ∨ (decode a).1=(decode b).1 ∧ R (decode a).1 (decode a).2 (decode b).2

theorem indexedLinear (P : Nat→Nat→Prop) (R : Nat→Nat→Nat→Prop)
    (h : ∀ i,LabelLinear (P i) (R i)) :
    LabelLinear (indexedDomain P) (indexedRelation R) where
  irrefl a ha := by
    rintro (lt|⟨_,lt⟩)
    · exact Nat.lt_irrefl _ lt
    · exact (h _).irrefl _ ha lt
  trans a b c ha hb hc ab bc := by
    change P (decode a).1 (decode a).2 at ha
    change P (decode b).1 (decode b).2 at hb
    change P (decode c).1 (decode c).2 at hc
    rcases ab with ab|⟨e,ab⟩ <;> rcases bc with bc|⟨f,bc⟩
    · exact .inl (Nat.lt_trans ab bc)
    · exact .inl (ab.trans_le (Nat.le_of_eq f))
    · exact .inl ((Nat.le_of_eq e).trans_lt bc)
    · refine .inr ⟨e.trans f,?_⟩
      exact (h (decode a).1).trans _ _ _ ha (e.symm ▸ hb) ((e.trans f).symm ▸ hc) ab (e.symm ▸ bc)
  total a b ha hb := by
    change P (decode a).1 (decode a).2 at ha
    change P (decode b).1 (decode b).2 at hb
    rcases Nat.lt_trichotomy (decode a).1 (decode b).1 with lt|eq|lt
    · exact .inl (.inl lt)
    · rcases (h (decode a).1).total _ _ ha (eq.symm ▸ hb) with lt|same|lt
      · exact .inl (.inr ⟨eq,lt⟩)
      · have he : decode a=decode b := Prod.ext eq same
        have he':encode (decode a).1 (decode a).2=encode (decode b).1 (decode b).2 := by rw [he]
        rw [encoded,encoded] at he'
        exact .inr (.inl he')
      · exact .inr (.inr (.inr ⟨eq.symm,eq ▸ lt⟩))
    · exact .inr (.inr (.inl lt))

theorem LabelLinear.congr {P Q : Nat→Prop} {R S : Nat→Nat→Prop}
    (h : LabelLinear P R) (dom : ∀ a,Q a→P a)
    (same : ∀ a b,Q a→Q b→(S a b↔R a b)) : LabelLinear Q S where
  irrefl a ha h' := h.irrefl _ (dom _ ha) ((same a a ha ha).mp h')
  trans a b c ha hb hc ab bc := (same a c ha hc).mpr
    (h.trans _ _ _ (dom _ ha) (dom _ hb) (dom _ hc) ((same a b ha hb).mp ab) ((same b c hb hc).mp bc))
  total a b ha hb := by
    rcases h.total a b (dom a ha) (dom b hb) with lt|eq|lt
    · exact .inl ((same a b ha hb).mpr lt)
    · exact .inr (.inl eq)
    · exact .inr (.inr ((same b a hb ha).mpr lt))


def sumDomain (P Q : Nat→Prop) (i w : Nat) : Prop :=
  (i=0∧P w)∨(i=1∧w=0)∨(i=2∧Q w)
def sumRelation (R S : Nat→Nat→Prop) (i w v : Nat) : Prop :=
  (i=0∧R w v)∨(i=2∧S w v)

theorem sumFiberLinear {P Q R S} (U : LabelLinear P R) (V : LabelLinear Q S)
    (i : Nat) : LabelLinear (sumDomain P Q i) (sumRelation R S i) := by
  by_cases h0:i=0
  · subst i
    have ep : sumDomain P Q 0=P := funext (fun a=>propext (by simp [sumDomain]))
    have er : sumRelation R S 0=R := funext (fun a=>funext (fun b=>propext (by simp [sumRelation])))
    rw [ep,er];exact U
  · by_cases h1:i=1
    · subst i
      constructor
      · simp [sumDomain,sumRelation]
      · simp [sumDomain,sumRelation]
      · intro a b
        simp [sumDomain,sumRelation]
        intro a0 b0
        exact a0.trans b0.symm
    · by_cases h2:i=2
      · subst i
        have ep : sumDomain P Q 2=Q := funext (fun a=>propext (by simp [sumDomain]))
        have er : sumRelation R S 2=S := funext (fun a=>funext (fun b=>propext (by simp [sumRelation])))
        rw [ep,er];exact V
      · constructor <;> simp [sumDomain,sumRelation,h0,h1,h2]

theorem prefRawCompare (A C : Codes) (r : PR 3) (p a b : Nat) :
    at3 ((Codes.prefixed A C).before r) p a b=1↔
      indexedRelation (sumRelation (fun x y=>at3 (A.before r) p x y=1)
        (fun x y=>at3 (C.before r) p x y=1)) a b := by
  rw [←encoded a,←encoded b,prefBeforeEval]
  simp only [indexedRelation,decoded]
  by_cases h:(decode a).1 < (decode b).1
  · simp [h]
  · by_cases e:(decode a).1=(decode b).1
    · rw [ite_eq_right h,ite_eq_left e]
      simp only [e.symm]
      by_cases h0:(decode a).1=0
      · simp [h0,sumRelation]
      · by_cases h2:(decode a).1=2 <;> simp [h0,h2,sumRelation]
    · simp [h,e]

theorem prefRawValid (A C : Codes) (r : PR 3) (p a : Nat) :
    at2 ((Codes.prefixed A C).valid r) p a=1↔
      indexedDomain (sumDomain (fun x=>at2 (A.valid r) p x=1)
        (fun x=>at2 (C.valid r) p x=1)) a := by
  rw [←encoded a,prefValidEval]
  simp only [indexedDomain,decoded]
  by_cases h0:(decode a).1=0
  · simp [h0,sumDomain]
  · by_cases h1:(decode a).1=1
    · by_cases w:(decode a).2=0 <;> simp [h0,h1,w,sumDomain]
    · by_cases h2:(decode a).1=2 <;> simp [h0,h1,h2,sumDomain]

theorem prefRawLinear (A C : Codes) (r : PR 3) (p : Nat)
    {P Q : Nat→Prop}
    (U : LabelLinear P (fun a b=>at3 (A.before r) p a b=1))
    (V : LabelLinear Q (fun a b=>at3 (C.before r) p a b=1)) :
    LabelLinear (indexedDomain (sumDomain P Q))
      (fun a b=>at3 ((Codes.prefixed A C).before r) p a b=1) :=
  (indexedLinear _ _ (sumFiberLinear U V)).congr (fun _ h=>h)
    (fun a b _ _=>prefRawCompare A C r p a b)

theorem indexRawCompare (c : PR 3) (p a b : Nat) :
    at3 (indexBefore c) p a b=1↔
      indexedRelation (fun _ x y=>at3 c p x y=1) a b := by
  have h:=indexBeforeIff c p (decode a).1 (decode b).1 (decode a).2 (decode b).2
  rw [encoded,encoded] at h
  exact h

theorem indexRawLinear (c : PR 3) (p : Nat) (P : Nat→Prop)
    (L : LabelLinear P (fun a b=>at3 c p a b=1)) :
    LabelLinear (indexedDomain (fun _=>P)) (fun a b=>at3 (indexBefore c) p a b=1) :=
  (indexedLinear _ _ (fun _=>L)).congr (fun _ h=>h) (fun a b _ _=>indexRawCompare c p a b)

def payloadDomain : Nat→Prop := indexedDomain (sumDomain (fun _=>True) (fun _=>False))

theorem payloadValidDomain (g d : Nat) (r : PR 3) (p a : Nat)
    (ha : at2 ((block g d).valid r) p a=1) : payloadDomain a := by
  have h:=(prefRawValid (Codes.history g d) Codes.empty r p a).mp ha
  unfold payloadDomain
  unfold indexedDomain sumDomain at h ⊢
  rcases h with h|h|⟨i,v⟩
  · exact .inl ⟨h.1,trivial⟩
  · exact .inr (.inl h)
  · have e : (0:Nat)=1 := v
    contradiction

theorem payloadLinear (r : PR 3) (p : Nat) (L : BaseLT r p)
    (tot : ∀ a b,a=b∨at3 r p a b=1∨at3 r p b a=1) :
    LabelLinear payloadDomain (fun a b=>at3 (Codes.flatPayload.before r) p a b=1) := by
  apply prefRawLinear (Codes.history 0 0) Codes.empty r p
  · exact historyRawLinear r p L tot
  · constructor <;> simp

def masterBlockDomain : Nat→Prop := indexedDomain (fun _=>indexedDomain (fun _=>payloadDomain))

theorem masterBlockLinear (r : PR 3) (p : Nat) (L : BaseLT r p)
    (tot : ∀ a b,a=b∨at3 r p a b=1∨at3 r p b a=1) :
    LabelLinear masterBlockDomain (fun a b=>at3 (Codes.flatMasterBlocks.before r) p a b=1) := by
  exact indexRawLinear _ p _ (indexRawLinear _ p _ (payloadLinear r p L tot))

theorem masterBlockValid (r : PR 3) (p a : Nat)
    (ha : at2 (Codes.flatMasterBlocks.valid r) p a=1) : masterBlockDomain a := by
  let d := (decode a).1
  let z := (decode a).2
  let g := (decode z).1
  let w := (decode z).2
  have he : encode d (encode g w)=a :=
    (congrArg (encode d) (encoded z)).trans (encoded a)
  have h : at2 (masterValid r) p (encode d (encode g w))=1 := he.symm ▸ ha
  rw [masterValidNat] at h
  by_cases lt:d<g
  · simp [lt] at h
  · rw [ite_eq_right lt] at h
    exact payloadValidDomain g (d-g) r p w h

def masterDomain : Nat→Prop := indexedDomain (sumDomain (fun _=>True) masterBlockDomain)

theorem omegaRawLinear (r : PR 3) (p : Nat) :
    LabelLinear (fun _=>True) (fun a b=>at3 (Codes.omega.before r) p a b=1) := by
  apply LabelLinear.ofInterpretation (RelationalOrder.mk Nat Nat.lt Nat.lt_irrefl (fun _ _ _ h k=>Nat.lt_trans h k) (fun a b=>by
    rcases Nat.lt_trichotomy a b with h|h|h
    · exact .inr (.inl h)
    · exact .inl h
    · exact .inr (.inr h)))
    (fun a _=>a)
  · intro a b _ _ eq
    exact eq
  · intro a b _ _
    exact omegaBefore r p a b

theorem masterRawLinear (r : PR 3) (p : Nat) (L : BaseLT r p)
    (tot : ∀ a b,a=b∨at3 r p a b=1∨at3 r p b a=1) :
    LabelLinear masterDomain (fun a b=>at3 (Codes.flatMaster.before r) p a b=1) :=
  prefRawLinear Codes.omega Codes.flatMasterBlocks r p (omegaRawLinear r p) (masterBlockLinear r p L tot)

theorem masterValidDomain (r : PR 3) (p a : Nat)
    (ha : at2 (Codes.flatMaster.valid r) p a=1) : masterDomain a := by
  let i := (decode a).1
  let w := (decode a).2
  have h : at2 (Codes.flatMaster.valid r) p (encode i w)=1 := encoded a ▸ ha
  rw [flatMasterValidEval] at h
  change sumDomain (fun _=>True) masterBlockDomain i w
  by_cases h0:i=0
  · exact .inl ⟨h0,trivial⟩
  · rw [ite_eq_right h0] at h
    by_cases h2:i=2
    · rw [ite_eq_left h2] at h
      exact .inr (.inr ⟨h2,masterBlockValid r p w h⟩)
    · rw [ite_eq_right h2] at h
      contradiction

theorem fullMasterRawLinear (r : PR 3) (p : Nat) (L : BaseLT r p)
    (tot : ∀ a b,a=b∨at3 r p a b=1∨at3 r p b a=1) :
    LabelLinear (fun a=>at2 (combinedFullMaster.valid r) p a=1)
      (fun a b=>at3 (combinedFullMaster.before r) p a b=1) := by
  change LabelLinear (fun a=>at2 ((Codes.prefixed Codes.U Codes.flatMaster).valid r) p a=1)
    (fun a b=>at3 ((Codes.prefixed Codes.U Codes.flatMaster).before r) p a b=1)
  apply (prefRawLinear Codes.U Codes.flatMaster r p
    (uRawLinear r p L tot) (masterRawLinear r p L tot)).restrict
  intro a ha
  have hx:=(prefRawValid Codes.U Codes.flatMaster r p a).mp ha
  change sumDomain _ _ _ _ at hx ⊢
  rcases hx with hx|hx|⟨i,hx⟩
  · exact .inl hx
  · exact .inr (.inl hx)
  · exact .inr (.inr ⟨i,masterValidDomain r p _ hx⟩)

#print axioms fullMasterRawLinear
#print axioms uRawLinear
#print axioms historyRawLinear
#print axioms indexedLinear

end FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host
