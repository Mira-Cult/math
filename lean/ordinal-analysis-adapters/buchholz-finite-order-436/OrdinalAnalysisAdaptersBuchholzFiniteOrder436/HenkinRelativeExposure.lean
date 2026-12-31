import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinRelativeLegal
set_option autoImplicit false
open scoped Classical
namespace FiniteOrderAnalysis.HenkinRelativeWordOrder
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinOrderClosure FiniteOrderAnalysis.HenkinNumericRecursion
open FiniteOrderAnalysis.HenkinOrderProduct FiniteOrderAnalysis.HenkinDefinableOrders
open FiniteOrderAnalysis.HenkinSetRecursion FiniteOrderAnalysis.HenkinPRAModel
open ClassicalBuchholz.FullNumeric.ModelSyntax
open ClassicalBuchholz.FullObject.Compare (packedLT packedLE strongInduction)
open scoped Aperture.PRA.Packed
noncomputable section
variable {B : Base}

structure ExposureTables (B : Base) where
  childTable : (childrenSpec B).Scan
  exposeTable : (exposureSpec B).Scan
  genTable : (generatorSpec B).Scan

namespace ExposureTables
variable (T : ExposureTables B)
def child (w p : Q B) := T.childTable.contains 0 w p
def exp (i w p : Q B) := T.exposeTable.contains i w p
def gen (i w q : Q B) := T.genTable.contains i w q

theorem childSeen : BinaryVisible B T.child := fun h w p=>T.childTable.visible h (Term.fixed h 0) w p
theorem expSeen : TernaryVisible B T.exp := T.exposeTable.visible
theorem genSeen : TernaryVisible B T.gen := T.genTable.visible

theorem childZero (p : Q B) : ¬ T.child 0 p := T.childTable.zero _ _
theorem expZero (i p : Q B) : ¬ T.exp i 0 p := T.exposeTable.zero _ _
theorem genZero (i p : Q B) : ¬ T.gen i 0 p := T.genTable.zero _ _

theorem childNode (j a t p : Q B) : T.child (node j a t) p↔
    T.child t p∨(j≠0∧join j a=p) := by
  unfold child
  rw [ScanSpec.Scan.onNode]
  simp [childrenSpec]
theorem expNode (i j a t p : Q B) : T.exp i (node j a t) p↔
    T.exp i t p∨(j≠0 ∧ j ≤ i∧join j a=p)∨(i<j∧T.exp i a p) := by
  unfold exp
  rw [ScanSpec.Scan.onNode]
  simp [exposureSpec,and_assoc]
theorem genNode (i j a t q : Q B) : T.gen i (node j a t) q↔
    T.gen i t q∨(j≠0 ∧ i ≤ j∧a=q)∨(j≠0 ∧ i ≤ j∧T.gen i a q) := by
  unfold gen
  rw [ScanSpec.Scan.onNode]
  simp [generatorSpec,and_assoc]

def Earg (i p t : Q B) := T.exp i (right t) p
def E (i p t : Q B) := if left t ≤ i then p=t else T.Earg i p t
def support (p t : Q B) := T.child (right t) p

theorem eargVis : TernaryVisible B T.Earg := fun h i p t=>T.expSeen h i (rightVisible h t) p
theorem supportVis : BinaryVisible B T.support := fun h p t=>T.childSeen h (rightVisible h t) p
theorem eVis : TernaryVisible B T.E := by
  intro Y a i p t h it pt tt
  let z:=seenLe (leftVisible h tt) it
  exact (Form.disj (Form.conj z (same pt tt)) (Form.conj z.neg (T.eargVis h it pt tt))).iffOf
    (fun y=>by change _ ↔ (if left (t y) ≤ i y then p y=t y else T.Earg (i y) (p y) (t y)); split <;> simp_all)

theorem pairBound (j a t : Q B) : join j a<node j a t := by
  apply (packedLT _ _).mp
  unfold join node
  apply Aperture.PRA.Packed.leSucc
  unfold Aperture.PRA.Packed.pairN
  exact Aperture.PRA.Packed.leTrans
    (Aperture.PRA.Packed.leAddRight (Aperture.PRA.Packed.triMono (Aperture.PRA.Packed.leAddLeft j (Aperture.PRA.Packed.fstSmall a t))) a)
    (Aperture.PRA.Packed.leAddLeft _ (Aperture.PRA.Packed.fstSmall a t))

theorem rightLe (t : Q B) : right t≤t := by
  apply (packedLE _ _).mp
  conv_rhs => rw [←Aperture.PRA.Packed.decodePair t]
  exact Aperture.PRA.Packed.sndSmall _ _
theorem leftLe (t : Q B) : left t≤t := by
  apply (packedLE _ _).mp
  conv_rhs => rw [←Aperture.PRA.Packed.decodePair t]
  exact Aperture.PRA.Packed.fstSmall _ _

theorem childBound : ∀ w p,T.child w p→p<w := by
  apply strongInduction (P:=fun w=>∀ p,T.child w p→p<w)
  · apply allQ
    let w:=(Term.here B base).old (s:=.nat)
    let p:=Term.here B (ext .nat base)
    let h := (root.next .nat).next .nat
    exact Form.arr (T.childSeen h w p) (seenLt p w)
  · intro w ih p h
    rcases rawCases w with e|⟨j,a,t,e⟩
    · rw [e,zeroExact] at h
      exact (T.childZero _ h).elim
    · subst w
      rcases (T.childNode _ _ _ _).mp h with h|⟨_,e⟩
      · have lt := (packedLT _ _).mp (nodeTail j a t)
        exact Numerics.lt_trans (ih t lt p h) lt
      · exact e ▸ pairBound j a t

theorem expBound : ∀ w i p,T.exp i w p→p<w := by
  apply strongInduction (P:=fun w=>∀ i p,T.exp i w p→p<w)
  · apply allQ;apply allQ
    let w:=(Term.here B base).old (s:=.nat) |>.old (s:=.nat)
    let i:=(Term.here B (ext .nat base)).old (s:=.nat)
    let p:=Term.here B (ext .nat (ext .nat base))
    let h := ((root.next .nat).next .nat).next .nat
    exact Form.arr (T.expSeen h i w p) (seenLt p w)
  · intro w ih i p h
    rcases rawCases w with e|⟨j,a,t,e⟩
    · rw [e,zeroExact] at h
      exact (T.expZero _ _ h).elim
    · subst w
      rcases (T.expNode _ _ _ _ _).mp h with h|⟨_,_,e⟩|⟨_,h⟩
      · have lt := (packedLT _ _).mp (nodeTail j a t)
        exact Numerics.lt_trans (ih t lt i p h) lt
      · exact e ▸ pairBound j a t
      · have lt := (packedLT _ _).mp (nodeArg j a t)
        exact Numerics.lt_trans (ih a lt i p h) lt

theorem decomposition : ∀ w i p,T.exp i w p↔∃ q,T.child w q∧T.E i p q := by
  apply strongInduction (P:=fun w=>∀ i p,T.exp i w p↔∃ q,T.child w q∧T.E i p q)
  · apply allQ;apply allQ
    let w:=(Term.here B base).old (s:=.nat) |>.old (s:=.nat)
    let i:=(Term.here B (ext .nat base)).old (s:=.nat)
    let p:=Term.here B (ext .nat (ext .nat base))
    let h := ((root.next .nat).next .nat).next .nat
    have l := T.expSeen h i w p
    have rr : Form B.table (ext .nat (ext .nat (ext .nat base)))
        (fun y=>∃ q,T.child (lit B y.2.2.1) q∧T.E (lit B y.2.1) (lit B y.1) q) := by
      apply someQ
      let q := Term.here B (ext .nat (ext .nat (ext .nat base)))
      exact Form.conj (T.childSeen (h.next .nat) w.old q) (T.eVis (h.next .nat) i.old p.old q)
    exact (Form.conj (Form.arr l rr) (Form.arr rr l)).iffOf fun _=>⟨fun h=>⟨h.1,h.2⟩,fun h=>⟨h.mp,h.mpr⟩⟩
  · intro w ih i p
    rcases rawCases w with e|⟨j,a,t,e⟩
    · rw [e,zeroExact]
      exact ⟨fun h=>(T.expZero _ _ h).elim,fun ⟨q,h,_⟩=>(T.childZero _ h).elim⟩
    · subst w
      have recur := ih t ((packedLT _ _).mp (nodeTail j a t)) i p
      rw [T.expNode]
      constructor
      · rintro (h|⟨nz,le,e⟩|⟨lt,h⟩)
        · obtain ⟨q,hq,eq⟩:=recur.mp h
          exact ⟨q,(T.childNode _ _ _ _).mpr (.inl hq),eq⟩
        · exact ⟨join j a,(T.childNode _ _ _ _).mpr (.inr ⟨nz,rfl⟩),by simp [E,leftJoin,le,e.symm]⟩
        · have nz : j≠0 := fun e=>no_lt_zero i (e ▸ lt)
          exact ⟨join j a,(T.childNode _ _ _ _).mpr (.inr ⟨nz,rfl⟩),by
            have nle : ¬ (j ≤ i) := fun le=>Numerics.not_lt le lt
            simpa [E,nle,Earg] using h⟩
      · rintro ⟨q,hq,eq⟩
        rcases (T.childNode _ _ _ _).mp hq with hq|⟨nz,e⟩
        · exact .inl (recur.mpr ⟨q,hq,eq⟩)
        · subst q
          by_cases le:j ≤ i
          · exact .inr (.inl ⟨nz,le,by have ee : p=join j a := by simpa [E,le] using eq
                                       exact ee.symm⟩)
          · have lt : i<j := by
              rcases Numerics.trichotomy i j with h|h|h
              · exact h
              · exact (le (h ▸ Numerics.le_refl _)).elim
              · exact (le (lt_le h)).elim
            exact .inr (.inr ⟨lt,by simpa [E,le,Earg] using eq⟩)

theorem expCompose : ∀ w i j p z,i ≤ j→T.exp j w p→T.E i z p→T.exp i w z := by
  apply strongInduction (P:=fun w=>∀ i j p z,i ≤ j→T.exp j w p→T.E i z p→T.exp i w z)
  · apply allQ;apply allQ;apply allQ;apply allQ
    let w:=(Term.here B base).old (s:=.nat) |>.old (s:=.nat) |>.old (s:=.nat) |>.old (s:=.nat)
    let i:=(Term.here B (ext .nat base)).old (s:=.nat) |>.old (s:=.nat) |>.old (s:=.nat)
    let j:=(Term.here B (ext .nat (ext .nat base))).old (s:=.nat) |>.old (s:=.nat)
    let p:=(Term.here B (ext .nat (ext .nat (ext .nat base)))).old (s:=.nat)
    let z:=Term.here B (ext .nat (ext .nat (ext .nat (ext .nat base))))
    let h := ((((root.next .nat).next .nat).next .nat).next .nat).next .nat
    exact Form.arr (seenLe i j) (Form.arr (T.expSeen h j w p) (Form.arr (T.eVis h i z p) (T.expSeen h i w z)))
  · intro w ih i j p z ij h hz
    rcases rawCases w with e|⟨k,a,t,e⟩
    · rw [e,zeroExact] at h
      exact (T.expZero _ _ h).elim
    · subst w
      rcases (T.expNode _ _ _ _ _).mp h with h|⟨nz,kj,e⟩|⟨jk,h⟩
      · exact (T.expNode _ _ _ _ _).mpr (.inl (ih t ((packedLT _ _).mp (nodeTail k a t)) i j p z ij h hz))
      · subst p
        by_cases ki:k ≤ i
        · have e : z=join k a := by simpa [E,ki] using hz
          exact (T.expNode _ _ _ _ _).mpr (.inr (.inl ⟨nz,ki,e.symm⟩))
        · have ik : i<k := by
            rcases Numerics.trichotomy i k with h|h|h
            · exact h
            · exact (ki (h ▸ Numerics.le_refl _)).elim
            · exact (ki (lt_le h)).elim
          exact (T.expNode _ _ _ _ _).mpr (.inr (.inr ⟨ik,by simpa [E,ki,Earg] using hz⟩))
      · have ik := le_lt_trans ij jk
        exact (T.expNode _ _ _ _ _).mpr (.inr (.inr ⟨ik,ih a ((packedLT _ _).mp (nodeArg k a t)) i j p z ij h hz⟩))

theorem expGen : ∀ w i p,T.exp i w p→left p=i→T.gen i w (right p) := by
  apply strongInduction (P:=fun w=>∀ i p,T.exp i w p→left p=i→T.gen i w (right p))
  · apply allQ;apply allQ
    let w:=(Term.here B base).old (s:=.nat) |>.old (s:=.nat)
    let i:=(Term.here B (ext .nat base)).old (s:=.nat)
    let p:=Term.here B (ext .nat (ext .nat base))
    let h := ((root.next .nat).next .nat).next .nat
    exact Form.arr (T.expSeen h i w p) (Form.arr (same (leftVisible h p) i) (T.genSeen h i w (rightVisible h p)))
  · intro w ih i p h eq
    rcases rawCases w with e|⟨k,a,t,e⟩
    · rw [e,zeroExact] at h
      exact (T.expZero _ _ h).elim
    · subst w
      rcases (T.expNode _ _ _ _ _).mp h with h|⟨nz,ki,e⟩|⟨ik,h⟩
      · exact (T.genNode _ _ _ _ _).mpr (.inl (ih t ((packedLT _ _).mp (nodeTail k a t)) _ _ h eq))
      · subst p
        rw [leftJoin] at eq
        subst i
        exact (T.genNode _ _ _ _ _).mpr (.inr (.inl ⟨nz,Numerics.le_refl _,(rightJoin _ _).symm⟩))
      · have nz : k≠0 := fun e=>no_lt_zero i (e ▸ ik)
        exact (T.genNode _ _ _ _ _).mpr (.inr (.inr ⟨nz,lt_le ik,
          ih a ((packedLT _ _).mp (nodeArg k a t)) _ _ h eq⟩))

theorem genMono : ∀ w i j p,i ≤ j→T.gen j w p→T.gen i w p := by
  apply strongInduction (P:=fun w=>∀ i j p,i ≤ j→T.gen j w p→T.gen i w p)
  · apply allQ;apply allQ;apply allQ
    let w:=(Term.here B base).old (s:=.nat) |>.old (s:=.nat) |>.old (s:=.nat)
    let i:=(Term.here B (ext .nat base)).old (s:=.nat) |>.old (s:=.nat)
    let j:=(Term.here B (ext .nat (ext .nat base))).old (s:=.nat)
    let p:=Term.here B (ext .nat (ext .nat (ext .nat base)))
    let h := (((root.next .nat).next .nat).next .nat).next .nat
    exact Form.arr (seenLe i j) (Form.arr (T.genSeen h j w p) (T.genSeen h i w p))
  · intro w ih i j p ij h
    rcases rawCases w with e|⟨k,a,t,e⟩
    · rw [e,zeroExact] at h
      exact (T.genZero _ _ h).elim
    · subst w
      rcases (T.genNode _ _ _ _ _).mp h with h|⟨nz,jk,e⟩|⟨nz,jk,h⟩
      · exact (T.genNode _ _ _ _ _).mpr (.inl (ih t ((packedLT _ _).mp (nodeTail k a t)) _ _ _ ij h))
      · exact (T.genNode _ _ _ _ _).mpr (.inr (.inl ⟨nz,Numerics.le_trans ij jk,e⟩))
      · exact (T.genNode _ _ _ _ _).mpr (.inr (.inr ⟨nz,Numerics.le_trans ij jk,
          ih a ((packedLT _ _).mp (nodeArg k a t)) _ _ _ ij h⟩))

variable {r : Q B→Q B→Prop} {C : RelativeCompare B r} (L : LegalTable C T.genTable)

theorem expLegal : ∀ w i p,L.legal w→T.exp i w p→L.PLegal p ∧ left p ≤ i := by
  apply strongInduction (P:=fun w=>∀ i p,L.legal w→T.exp i w p→L.PLegal p ∧ left p ≤ i)
  · apply allQ;apply allQ
    let w:=(Term.here B base).old (s:=.nat) |>.old (s:=.nat)
    let i:=(Term.here B (ext .nat base)).old (s:=.nat)
    let p:=Term.here B (ext .nat (ext .nat base))
    let h := ((root.next .nat).next .nat).next .nat
    exact Form.arr (L.visible h w) (Form.arr (T.expSeen h i w p)
      (Form.conj (L.pVisible h p) (seenLe (leftVisible h p) i)))
  · intro w ih i p hl h
    rcases rawCases w with e|⟨k,a,t,e⟩
    · rw [e,zeroExact] at h
      exact (T.expZero _ _ h).elim
    · subst w
      have ht := (L.nodeIff _ _ _).mp hl
      rcases (T.expNode _ _ _ _ _).mp h with h|⟨nz,le,e⟩|⟨lt,h⟩
      · exact ih t ((packedLT _ _).mp (nodeTail k a t)) _ _ ht.1 h
      · subst p
        exact ⟨L.positiveNode hl nz,by rwa [leftJoin]⟩
      · have nz : k≠0 := fun e=>no_lt_zero i (e ▸ lt)
        have ha := L.positiveNode hl nz
        exact ih a ((packedLT _ _).mp (nodeArg k a t)) _ _ (by simpa only [rightJoin] using ha.2.1) h

theorem childLegal : ∀ w p,L.legal w→T.child w p→L.PLegal p := by
  apply strongInduction (P:=fun w=>∀ p,L.legal w→T.child w p→L.PLegal p)
  · apply allQ
    let w:=(Term.here B base).old (s:=.nat)
    let p:=Term.here B (ext .nat base)
    let h := (root.next .nat).next .nat
    exact Form.arr (L.visible h w) (Form.arr (T.childSeen h w p) (L.pVisible h p))
  · intro w ih p hl h
    rcases rawCases w with e|⟨k,a,t,e⟩
    · rw [e,zeroExact] at h
      exact (T.childZero _ h).elim
    · subst w
      rcases (T.childNode _ _ _ _).mp h with h|⟨nz,e⟩
      · exact ih t ((packedLT _ _).mp (nodeTail k a t)) _ ((L.nodeIff _ _ _).mp hl).1 h
      · exact e ▸ L.positiveNode hl nz

theorem eLegal (i p t : Q B) (ht : L.PLegal t) (h : T.E i p t) : L.PLegal p∧left p ≤ i := by
  by_cases ti:left t ≤ i
  · have e : p=t := by simpa [E,ti] using h
    exact e.symm ▸ ⟨ht,ti⟩
  · exact T.expLegal L _ _ _ ht.2.1 (by simpa [E,ti,Earg] using h)

def pBefore (p q : Q B) := left p < left q ∨ (left p=left q ∧ C.lt (right p) (right q))

theorem pBeforeVis : BinaryVisible B (pBefore (C:=C)) := fun h p q=>
  Form.disj (seenLt (leftVisible h p) (leftVisible h q))
    (Form.conj (same (leftVisible h p) (leftVisible h q)) (C.visible h (rightVisible h p) (rightVisible h q)))
theorem eBefore (p t : Q B) (ht : L.PLegal t) (h : T.Earg (left t) p t) : pBefore (C:=C) p t := by
  have e := T.expLegal L _ _ _ ht.2.1 h
  rcases Numerics.trichotomy (left p) (left t) with lt|eq|gt
  · exact .inl lt
  · exact .inr ⟨eq,ht.2.2 _ (T.expGen _ _ _ h eq)⟩
  · exact (Numerics.not_lt e.2 gt).elim

theorem retag (t i : Q B) (ht : L.PLegal t) (hi : i≠0) (le : left t ≤ i) :
    ∃ u,L.PLegal u ∧ left u=i ∧
      (∀ x,C.lt (right x) (right t)↔C.lt (right x) (right u)) ∧
      (∀ x,C.lt (right t) (right x)↔C.lt (right u) (right x)) ∧
      (∀ j p,T.Earg j p t↔T.Earg j p u) := by
  refine ⟨join i (right t),?_,leftJoin _ _,?_,?_,?_⟩
  · simp only [LegalTable.PLegal,leftJoin,rightJoin]
    exact ⟨hi,ht.2.1,fun q h=>ht.2.2 _ (T.genMono _ _ _ _ le h)⟩
  · intro x;rw [rightJoin]
  · intro x;rw [rightJoin]
  · intro j p;simp only [Earg,rightJoin]

#print axioms expLegal
#print axioms retag
#print axioms expCompose
#print axioms expGen
#print axioms genMono
#print axioms decomposition
end ExposureTables
end
end FiniteOrderAnalysis.HenkinRelativeWordOrder

