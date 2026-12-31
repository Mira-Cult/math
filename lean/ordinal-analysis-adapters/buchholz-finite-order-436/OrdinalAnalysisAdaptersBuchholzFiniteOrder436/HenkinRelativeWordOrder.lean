import FiniteOrderAnalysis.HenkinNuCollapse
import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinPRAModel
import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.FullHenkinCompare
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
open scoped Aperture.PRA.Packed
noncomputable section
variable {B : Base}
open Aperture.Code

def tag (a : (Aperture.Names.Mixed.Numerics.Q B)) : (Aperture.Names.Mixed.Numerics.Q B) := Aperture.PRA.Packed.F (Aperture.PRA.P a)
def arg (a : (Aperture.Names.Mixed.Numerics.Q B)) : (Aperture.Names.Mixed.Numerics.Q B) := Aperture.PRA.Packed.F (Aperture.PRA.Packed.G (Aperture.PRA.P a))
def tail (a : (Aperture.Names.Mixed.Numerics.Q B)) : (Aperture.Names.Mixed.Numerics.Q B) := Aperture.PRA.Packed.G (Aperture.PRA.Packed.G (Aperture.PRA.P a))

theorem tagVisible : VisibleMap B tag := fun _ t=>Term.one first (Term.one pred t)
theorem argVisible : VisibleMap B arg := fun _ t=>Term.one first (Term.one second (Term.one pred t))
theorem tailVisible : VisibleMap B tail := fun _ t=>Term.one second (Term.one second (Term.one pred t))
@[simp] theorem tagNode (i a t : (Aperture.Names.Mixed.Numerics.Q B)) : tag (node i a t)=i := by
  unfold tag node
  rw [Aperture.PRA.predS,Aperture.PRA.Packed.fstPair]
@[simp] theorem argNode (i a t : (Aperture.Names.Mixed.Numerics.Q B)) : arg (node i a t)=a := by
  unfold arg node
  rw [Aperture.PRA.predS,Aperture.PRA.Packed.sndPair,Aperture.PRA.Packed.fstPair]
@[simp] theorem tailNode (i a t : (Aperture.Names.Mixed.Numerics.Q B)) : tail (node i a t)=t := by
  unfold tail node
  rw [Aperture.PRA.predS,Aperture.PRA.Packed.sndPair,Aperture.PRA.Packed.sndPair]

theorem nodeRestore (a : (Aperture.Names.Mixed.Numerics.Q B)) (h : a≠0) : a=node (tag a) (arg a) (tail a) := by
  rcases rawCases a with e|⟨i,b,t,e⟩
  · exact (h (e.trans (zeroExact B))).elim
  · subst a
    simp only [tagNode,argNode,tailNode]

theorem argLess (a : (Aperture.Names.Mixed.Numerics.Q B)) (h : a≠0) : arg a<a := by
  have e:=nodeRestore a h
  rw [e]
  simp only [argNode]
  exact (ClassicalBuchholz.FullObject.Compare.packedLT _ _).mp (nodeArg _ _ _)

theorem tailLess (a : (Aperture.Names.Mixed.Numerics.Q B)) (h : a≠0) : tail a<a := by
  have e:=nodeRestore a h
  rw [e]
  simp only [tailNode]
  exact (ClassicalBuchholz.FullObject.Compare.packedLT _ _).mp (nodeTail _ _ _)

/-- Relative words use a zero-tag external atom (whose payload is an
arbitrary element of the base order) and positive-tag recursive
principal terms. The comparator is built by internal numerical set
recursion; the base comparison may be any fixed source-visible formula. -/
def rule (r : (Aperture.Names.Mixed.Numerics.Q B)→(Aperture.Names.Mixed.Numerics.Q B)→Prop) (G : Nat) (a b : (Aperture.Names.Mixed.Numerics.Q B)) : Prop :=
  b≠0 ∧ (a=0 ∨ (a≠0 ∧
    (tag a<tag b ∨ (tag a=tag b ∧
      ((tag a=0 ∧ r (arg a) (arg b)) ∨
       (tag a≠0 ∧ arg a≠arg b ∧ VGraph B G (arg a) (arg b)) ∨
       (arg a=arg b ∧ VGraph B G (tail a) (tail b)))))))

theorem ruleVis {r : (Aperture.Names.Mixed.Numerics.Q B)→(Aperture.Names.Mixed.Numerics.Q B)→Prop} (v : BinaryVisible B r) : RowVisible B (rule r) := by
  intro Y a G x y h g xt yt
  let z := Term.fixed h (0 : (Aperture.Names.Mixed.Numerics.Q B))
  let i := tagVisible h xt
  let j := tagVisible h yt
  let u := argVisible h xt
  let w := argVisible h yt
  let p := tailVisible h xt
  let q := tailVisible h yt
  exact Form.conj (same yt z).neg
    (Form.disj (same xt z) (Form.conj (same xt z).neg
      (Form.disj (seenLt i j) (Form.conj (same i j)
        (Form.disj (Form.conj (same i z) (v h u w))
          (Form.disj (Form.conj (same i z).neg (Form.conj (same u w).neg (graphSeen g u w)))
            (Form.conj (same u w) (graphSeen g p q))))))))

theorem ruleLocal (r : (Aperture.Names.Mixed.Numerics.Q B)→(Aperture.Names.Mixed.Numerics.Q B)→Prop) : Local B (rule r) := by
  intro G H x h y
  by_cases hx:x=0
  · simp [rule,hx]
  · unfold rule
    rw [h (arg x) (argLess x hx) (arg y),h (tail x) (tailLess x hx) (tail y)]

structure RelativeCompare (B : Base) (r : Aperture.Names.Mixed.Numerics.Q B→Aperture.Names.Mixed.Numerics.Q B→Prop) where
  G : Nat
  spec : ∀ a b,VGraph B G a b↔rule r G a b

theorem existsCompare {r : (Aperture.Names.Mixed.Numerics.Q B)→(Aperture.Names.Mixed.Numerics.Q B)→Prop} (v : BinaryVisible B r) : Nonempty (RelativeCompare B r) := by
  obtain ⟨G,hG⟩:=setRecursion (ruleVis v) (ruleLocal r)
  exact ⟨⟨G,hG⟩⟩

namespace RelativeCompare
variable {r : (Aperture.Names.Mixed.Numerics.Q B)→(Aperture.Names.Mixed.Numerics.Q B)→Prop} (C : RelativeCompare B r)
def lt (a b : (Aperture.Names.Mixed.Numerics.Q B)) := VGraph B C.G a b
theorem visible : BinaryVisible B C.lt := fun h t u=>graphSeen (h .real C.G) t u
theorem zeroRight (a : (Aperture.Names.Mixed.Numerics.Q B)) : ¬ C.lt a 0 := by rw [lt,C.spec];simp [rule]
theorem zeroLeft (b : (Aperture.Names.Mixed.Numerics.Q B)) : C.lt 0 b ↔ b≠0 := by rw [lt,C.spec];simp [rule]
theorem nodeRule (i a t j b u : (Aperture.Names.Mixed.Numerics.Q B)) :
    C.lt (node i a t) (node j b u) ↔
      i<j ∨ (i=j∧((i=0∧r a b)∨(i≠0∧a≠b∧C.lt a b)∨(a=b∧C.lt t u))) := by
  rw [lt,C.spec]
  have hn (i a t : (Aperture.Names.Mixed.Numerics.Q B)) : node i a t≠0 := by
    intro e
    exact nodeNonzero i a t (e.trans (zeroExact B).symm)
  simp [rule,hn,lt]
structure LinearBase (r : Q B→Q B→Prop) where
  trans : ∀ a b c,r a b → r b c → r a c
  irrefl : ∀ a,¬r a a
  total : ∀ a b,r a b ∨ a=b ∨ r b a

def Tri (a b : Q B) := (a=b ∧ ¬C.lt a b ∧ ¬C.lt b a) ∨
  (C.lt a b ∧ ¬C.lt b a) ∨ (¬C.lt a b ∧ C.lt b a)

theorem triVisible : BinaryVisible B C.Tri := fun h a b=>
  Form.disj (Form.conj (same a b) (Form.conj (C.visible h a b).neg (C.visible h b a).neg))
    (Form.disj (Form.conj (C.visible h a b) (C.visible h b a).neg)
      (Form.conj (C.visible h a b).neg (C.visible h b a)))

theorem baseTri (L : LinearBase r) (a b : Q B) :
    (a=b∧¬r a b∧¬r b a)∨(r a b∧¬r b a)∨(¬r a b∧r b a) := by
  rcases L.total a b with h|rfl|h
  · exact .inr (.inl ⟨h,fun no=>L.irrefl _ (L.trans _ _ _ h no)⟩)
  · exact .inl ⟨rfl,L.irrefl _,L.irrefl _⟩
  · exact .inr (.inr ⟨fun no=>L.irrefl _ (L.trans _ _ _ h no),h⟩)

theorem nodeNZ (i a t : Q B) : node i a t≠0 :=
  fun h=>nodeNonzero i a t (h.trans (zeroExact B).symm)

theorem triAll (L : LinearBase r) : ∀ a b,C.Tri a b := by
  apply ClassicalBuchholz.FullObject.Compare.strongInduction (P:=fun a=>∀ b,C.Tri a b)
  · apply allQ
    exact C.triVisible ((root.next .nat).next .nat) (Term.here B base).old (Term.here B _)
  · intro a ih b
    rcases rawCases a with ea|⟨i,c,t,ea⟩
    · have e : a=0 := ea.trans (zeroExact B)
      rw [e]
      by_cases e : b=0
      · subst b;exact .inl ⟨rfl,C.zeroRight _,C.zeroRight _⟩
      · exact .inr (.inl ⟨(C.zeroLeft _).mpr e,C.zeroRight _⟩)
    · subst a
      rcases rawCases b with eb|⟨j,d,u,eb⟩
      · have e : b=0 := eb.trans (zeroExact B)
        rw [e]
        exact .inr (.inr ⟨C.zeroRight _,(C.zeroLeft _).mpr (nodeNZ _ _ _)⟩)
      · subst b
        have tailTri := ih t ((ClassicalBuchholz.FullObject.Compare.packedLT _ _).mp (nodeTail i c t)) u
        have argTri := ih c ((ClassicalBuchholz.FullObject.Compare.packedLT _ _).mp (nodeArg i c t)) d
        unfold Tri
        rw [C.nodeRule,C.nodeRule]
        rcases Numerics.trichotomy i j with h|e|h
        · exact .inr (.inl ⟨.inl h,by
            rintro (h'|⟨e,_⟩)
            · exact Numerics.not_lt (lt_le h) h'
            · exact Numerics.not_lt (Numerics.le_refl _) (e ▸ h)⟩)
        · subst j
          have no : ¬ (i < i) := Numerics.not_lt (Numerics.le_refl _)
          simp only [no,false_or,true_and]
          by_cases iz:i=0
          · subst i
            have base := baseTri L c d
            rcases base with ⟨e,nb,nb'⟩|⟨h,hn⟩|⟨hn,h⟩
            · subst d
              rcases tailTri with ⟨e,nt,nt'⟩|⟨h,hn⟩|⟨hn,h⟩
              · subst u; exact .inl ⟨rfl,by simp [nb,nt],by simp [nb',nt']⟩
              · exact .inr (.inl ⟨by simp [h],by simp [nb',hn]⟩)
              · exact .inr (.inr ⟨by simp [nb,hn],by simp [h]⟩)
            · have ne : c≠d := fun e=>L.irrefl c (e.symm ▸ h)
              exact .inr (.inl ⟨by simp [h],by simp [hn,Ne.symm ne]⟩)
            · have ne : c≠d := fun e=>L.irrefl c (e.symm ▸ h)
              exact .inr (.inr ⟨by simp [hn,ne],by simp [h]⟩)
          · rcases argTri with ⟨e,na,na'⟩|⟨h,hn⟩|⟨hn,h⟩
            · subst d
              rcases tailTri with ⟨e,nt,nt'⟩|⟨h,hn⟩|⟨hn,h⟩
              · subst u; exact .inl ⟨rfl,by simp [iz,nt],by simp [iz,nt']⟩
              · exact .inr (.inl ⟨by simp [iz,h],by simp [iz,hn]⟩)
              · exact .inr (.inr ⟨by simp [iz,hn],by simp [iz,h]⟩)
            · have ne : c≠d := by
                intro e; subst d;exact hn h
              exact .inr (.inl ⟨by simp [iz,ne,h],by simp [iz,Ne.symm ne,hn]⟩)
            · have ne : c≠d := by
                intro e; subst d;exact hn h
              exact .inr (.inr ⟨by simp [iz,ne,hn],by simp [iz,Ne.symm ne,h]⟩)
        · exact .inr (.inr ⟨by
            rintro (h'|⟨e,_⟩)
            · exact Numerics.not_lt (lt_le h) h'
            · exact Numerics.not_lt (Numerics.le_refl _) (e ▸ h),.inl h⟩)

theorem irrefl (L : LinearBase r) (a : Q B) : ¬C.lt a a := by
  rcases C.triAll L a a with h|h|h
  · exact h.2.1
  · exact h.2
  · exact h.1
theorem total (L : LinearBase r) (a b : Q B) : C.lt a b ∨ a=b ∨ C.lt b a := by
  rcases C.triAll L a b with h|h|h
  · exact .inr (.inl h.1)
  · exact .inl h.1
  · exact .inr (.inr h.2)

def headLess (i a j b : Q B) := i<j ∨ (i=j∧((i=0∧r a b)∨(i≠0∧a≠b∧C.lt a b)))
theorem nodeLex (i a t j b u : Q B) :
    C.lt (node i a t) (node j b u) ↔ C.headLess i a j b ∨ (i=j∧a=b∧C.lt t u) := by
  rw [C.nodeRule,headLess]
  constructor
  · rintro (h|⟨e,h|h|h⟩)
    · exact .inl (.inl h)
    · exact .inl (.inr ⟨e,.inl h⟩)
    · exact .inl (.inr ⟨e,.inr h⟩)
    · exact .inr ⟨e,h⟩
  · rintro ((h|⟨e,h|h⟩)|⟨e,h⟩)
    · exact .inl h
    · exact .inr ⟨e,.inl h⟩
    · exact .inr ⟨e,.inr (.inl h)⟩
    · exact .inr ⟨e,.inr (.inr h)⟩

theorem headTrans (L : LinearBase r) {i a j b k c : Q B}
    (h1 : C.headLess i a j b) (h2 : C.headLess j b k c)
    (rec : C.lt a b→C.lt b c→C.lt a c) : C.headLess i a k c := by
  rcases h1 with h|⟨e,h⟩
  · rcases h2 with g|⟨e,g⟩
    · exact .inl (Numerics.lt_trans h g)
    · exact .inl (e ▸ h)
  · subst j
    rcases h2 with g|⟨e,g⟩
    · exact .inl g
    · subst k
      refine .inr ⟨rfl,?_⟩
      rcases h with ⟨z,ha⟩|⟨nz,_,ha⟩
      · rcases g with ⟨_,hb⟩|⟨nz,_,_⟩
        · exact .inl ⟨z,L.trans _ _ _ ha hb⟩
        · exact (nz z).elim
      · rcases g with ⟨z,_⟩|⟨_,_,hb⟩
        · exact (nz z).elim
        · have hc := rec ha hb
          exact .inr ⟨nz,fun e=>C.irrefl L _ (e.symm ▸ hc),hc⟩

theorem trans (L : LinearBase r) : ∀ a b c,C.lt a b→C.lt b c→C.lt a c := by
  apply ClassicalBuchholz.FullObject.Compare.strongInduction
    (P:=fun a=>∀ b c,C.lt a b→C.lt b c→C.lt a c)
  · apply allQ
    apply allQ
    let a := (Term.here B base).old (s:=.nat) |>.old (s:=.nat)
    let b := (Term.here B (ext .nat base)).old (s:=.nat)
    let c := Term.here B (ext .nat (ext .nat base))
    let h := ((root.next .nat).next .nat).next .nat
    exact Form.arr (C.visible h a b) (Form.arr (C.visible h b c) (C.visible h a c))
  · intro a ih b c hab hbc
    rcases rawCases c with ec|⟨k,f,v,ec⟩
    · rw [ec,zeroExact B] at hbc
      exact (C.zeroRight _ hbc).elim
    · subst c
      rcases rawCases b with eb|⟨j,d,u,eb⟩
      · rw [eb,zeroExact B] at hab
        exact (C.zeroRight _ hab).elim
      · subst b
        rcases rawCases a with ea|⟨i,e,t,ea⟩
        · rw [ea,zeroExact B]
          exact (C.zeroLeft _).mpr (nodeNZ _ _ _)
        · subst a
          apply (C.nodeLex _ _ _ _ _ _).mpr
          rcases (C.nodeLex _ _ _ _ _ _).mp hab with h|⟨ij,ed,h⟩
          · rcases (C.nodeLex _ _ _ _ _ _).mp hbc with g|⟨jk,df,g⟩
            · exact .inl (C.headTrans L h g (fun l m=>ih e
                ((ClassicalBuchholz.FullObject.Compare.packedLT _ _).mp (nodeArg i e t)) d f l m))
            · subst k;subst f;exact .inl h
          · subst j;subst d
            rcases (C.nodeLex _ _ _ _ _ _).mp hbc with g|⟨ik,ef,g⟩
            · exact .inl g
            · subst k;subst f
              exact .inr ⟨rfl,rfl,ih t ((ClassicalBuchholz.FullObject.Compare.packedLT _ _).mp (nodeTail i e t)) u v h g⟩

#print axioms trans
#print axioms triAll
#print axioms existsCompare
#print axioms nodeRule
end RelativeCompare

def join (a b : Q B) : Q B := Aperture.PRA.Packed.pairN a b
def left (x : Q B) := Aperture.PRA.Packed.F x
def right (x : Q B) := Aperture.PRA.Packed.G x
theorem leftVisible : VisibleMap B left := fun _ t=>Term.one first t
theorem rightVisible : VisibleMap B right := fun _ t=>Term.one second t
theorem joinSeen {Y : Type} {a : Y→Assign.Map} {x y : Y→Q B}
    (xt : Term a x) (yt : Term a y) : Term a (fun z=>join (x z) (y z)) := by
  have e : (fun z=>two (Aperture.Code.pair (.proj 0) (.proj 1)) (x z) (y z))=(fun z=>join (x z) (y z)) := by
    funext z
    change Aperture.PRA.eval (Aperture.Code.pair (.proj 0) (.proj 1)) (Aperture.PRA.push (x z) (Aperture.PRA.push (y z) Fin.elim0))=join (x z) (y z)
    rw [Aperture.PRA.Packed.pairE]
    simp [Aperture.PRA.Equations.proj,Aperture.PRA.push,join]
    rfl
  exact e ▸ Term.two (Aperture.Code.pair (.proj 0) (.proj 1)) xt yt
@[simp] theorem leftJoin (a b : Q B) : left (join a b)=a := Aperture.PRA.Packed.fstPair _ _
@[simp] theorem rightJoin (a b : Q B) : right (join a b)=b := Aperture.PRA.Packed.sndPair _ _
theorem joinEta (a : Q B) : join (left a) (right a)=a := Aperture.PRA.Packed.decodePair _
theorem joinEq {a b c d : Q B} (h : join a b=join c d) : a=c ∧ b=d :=
  ⟨by simpa only [leftJoin] using congrArg left h,by simpa only [rightJoin] using congrArg right h⟩

structure ScanSpec (B : Base) where
  take : Q B→Q B→Prop
  takeVisible : BinaryVisible B take
  enter : Q B→Q B→Prop
  enterVisible : BinaryVisible B enter
  emit : Q B→Q B→Q B
  emitVisible : ∀ {Y : Type} {a : Y→Assign.Map} {i x : Y→Q B},
    Rich a→Term a i→Term a x→Term a (fun y=>emit (i y) (x y))

namespace ScanSpec
variable (S : ScanSpec B)
def scanRule (G : Nat) (w key : Q B) : Prop :=
  w≠0 ∧ (VGraph B G (tail w) key ∨
    (S.take (left key) (tag w) ∧ S.emit (tag w) (arg w)=right key) ∨
    (S.enter (left key) (tag w) ∧ VGraph B G (arg w) key))
theorem scanRuleVis : RowVisible B S.scanRule := by
  intro Y a G w key h g wt kt
  let k := leftVisible h kt
  let r := rightVisible h kt
  let j := tagVisible h wt
  let a' := argVisible h wt
  exact Form.conj (same wt (Term.fixed h 0)).neg
    (Form.disj (graphSeen g (tailVisible h wt) kt)
      (Form.disj (Form.conj (S.takeVisible h k j) (same (S.emitVisible h j a') r))
        (Form.conj (S.enterVisible h k j) (graphSeen g a' kt))))
theorem scanLocal : Local B S.scanRule := by
  intro G H i h x
  by_cases hi:i=0
  · simp [scanRule,hi]
  · unfold scanRule
    rw [h (tail i) (tailLess i hi) x,h (arg i) (argLess i hi) x]

structure Scan where
  G : Nat
  spec : ∀ w key,VGraph B G w key↔S.scanRule G w key

theorem existsScan : Nonempty S.Scan := by
  obtain ⟨G,h⟩:=setRecursion S.scanRuleVis S.scanLocal
  exact ⟨⟨G,h⟩⟩

namespace Scan
variable {S} (C : S.Scan)
def contains (i w r : Q B) := VGraph B C.G w (join i r)
theorem visible : TernaryVisible B C.contains := fun h i w r=>
  graphSeen (h .real C.G) w (joinSeen i r)
theorem zero (i r : Q B) : ¬ C.contains i 0 r := by
  rw [contains,C.spec];simp [scanRule]
theorem onNode (i j a t r : Q B) :
    C.contains i (node j a t) r ↔ C.contains i t r ∨
      (S.take i j∧S.emit j a=r) ∨ (S.enter i j∧C.contains i a r) := by
  rw [contains,C.spec]
  simp [scanRule,RelativeCompare.nodeNZ,contains]
#print axioms existsScan
#print axioms onNode
end Scan
end ScanSpec

def childrenSpec (B : Base) : ScanSpec B where
  take _ j := j≠0
  takeVisible h _ j := (same j (Term.fixed h 0)).neg
  enter _ _ := False
  enterVisible _ i _ := (same i i).neg.iffOf fun _=>⟨fun h=>h rfl,False.elim⟩
  emit := join
  emitVisible _ := joinSeen

def exposureSpec (B : Base) : ScanSpec B where
  take i j := j≠0 ∧ j ≤ i
  takeVisible h i j := Form.conj (same j (Term.fixed h 0)).neg (seenLe j i)
  enter i j := i < j
  enterVisible _ := seenLt
  emit := join
  emitVisible _ := joinSeen

def generatorSpec (B : Base) : ScanSpec B where
  take i j := j≠0 ∧ i ≤ j
  takeVisible h i j := Form.conj (same j (Term.fixed h 0)).neg (seenLe i j)
  enter i j := j≠0 ∧ i ≤ j
  enterVisible h i j := Form.conj (same j (Term.fixed h 0)).neg (seenLe i j)
  emit _ a := a
  emitVisible _ _ a := a

end
end FiniteOrderAnalysis.HenkinRelativeWordOrder

