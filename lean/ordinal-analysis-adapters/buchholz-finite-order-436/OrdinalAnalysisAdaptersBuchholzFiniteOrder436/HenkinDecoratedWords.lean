import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinCollapseParameter
import FiniteOrderAnalysis.HenkinDecoratedTrie
import FiniteOrderAnalysis.HenkinWordOrder
set_option autoImplicit false
open scoped Classical
namespace FiniteOrderAnalysis.HenkinDecoratedWords
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinOrderClosure FiniteOrderAnalysis.HenkinNumericRecursion
open FiniteOrderAnalysis.HenkinOrderProduct FiniteOrderAnalysis.HenkinDefinableOrders
open FiniteOrderAnalysis.HenkinSetRecursion FiniteOrderAnalysis.HenkinWordOrder
open FiniteOrderAnalysis.HenkinCollapseWellFounded
open FiniteOrderAnalysis.HenkinRelativeWordOrder
open ClassicalBuchholz.FullObject.Compare (strongInduction)
noncomputable section
variable {B : Base}

def memRule (G : Nat) (w a : Q B) :=
  w≠0∧(head w=a∨VGraph B G (Numerics.tail w) a)
theorem memRuleSeen : RowVisible B memRule := fun h g w a=>
  Form.conj (same w (Term.fixed h 0)).neg (Form.disj (same w.head a) (graphSeen g w.tail a))
theorem memRuleLocal : Local B memRule := by
  intro G H w h a
  rcases word w with rfl|⟨i,t,rfl⟩
  · simp [memRule]
  · simp [memRule,h t (tail_lt i t) a]

structure Membership (B : Base) where
  G : Nat
  spec : ∀ w a,VGraph B G w a↔memRule G w a

theorem membershipExists : Nonempty (Membership B) := by
  obtain ⟨G,h⟩:=setRecursion (memRuleSeen (B:=B)) memRuleLocal
  exact ⟨⟨G,h⟩⟩

namespace Membership
variable (M : Membership B)
def has (w a : Q B) := VGraph B M.G w a
theorem visible : BinaryVisible B M.has := fun h w a=>graphSeen (h .real M.G) w a
theorem zero (a : Q B) : ¬ M.has 0 a := by rw [has,M.spec];simp [memRule]
theorem cons (i w a : Q B) : M.has (push i w) a↔i=a∨M.has w a := by
  rw [has,M.spec];simp [memRule,has]
theorem concat : ∀ w t a,M.has (cat w t) a↔M.has w a∨M.has t a := by
  apply strongInduction (P:=fun w=>∀ t a,M.has (cat w t) a↔M.has w a∨M.has t a)
  · apply allQ;apply allQ
    let w:=(Term.here B base).old (s:=.nat) |>.old (s:=.nat)
    let t:=(Term.here B (ext .nat base)).old (s:=.nat)
    let a:=Term.here B (ext .nat (ext .nat base))
    let h:=((root.next .nat).next .nat).next .nat
    let l:=M.visible h (Term.cat h w t) a
    let rr:=Form.disj (M.visible h w a) (M.visible h t a)
    exact (Form.conj (Form.arr l rr) (Form.arr rr l)).iffOf fun _=>⟨fun h=>⟨h.1,h.2⟩,fun h=>⟨h.mp,h.mpr⟩⟩
  · intro w ih t a
    rcases word w with rfl|⟨i,u,rfl⟩
    · simp [M.zero]
    · rw [cat_push,M.cons,M.cons,ih u (tail_lt _ _)]
      exact or_assoc.symm

def supports (P : Q B→Prop) (w : Q B) := ∀ a,M.has w a→P a
theorem supportsSeen {P : Q B→Prop} (p : UnaryVisible B P) : UnaryVisible B (M.supports P) := by
  intro Y e w h wt
  apply allQ
  exact Form.arr (M.visible (h.next .nat) wt.old (Term.here B e)) (p (h.next .nat) (Term.here B e))
theorem supportsCons {P : Q B→Prop} (i w : Q B) : M.supports P (push i w)↔P i∧M.supports P w := by
  constructor
  · intro h
    exact ⟨h _ ((M.cons _ _ _).mpr (.inl rfl)),fun a ha=>h _ ((M.cons _ _ _).mpr (.inr ha))⟩
  · rintro ⟨hi,hw⟩ a ha
    rcases (M.cons _ _ _).mp ha with e|h
    · exact e ▸ hi
    · exact hw _ h
end Membership

/-- Finite list lexicographic comparison relative to an arbitrary
source-visible base relation. End-of-list is either the bottom
(ordinary lex) or the top (Kleene–Brouwer lex). -/
def lexRule (top : Bool) (r : Q B→Q B→Prop) (G : Nat) (a b : Q B) :=
  (if top then a≠0∧b=0 else a=0∧b≠0)∨
    (a≠0∧b≠0∧(r (head a) (head b)∨(head a=head b∧VGraph B G (Numerics.tail a) (Numerics.tail b))))

theorem lexRuleSeen (top : Bool) {r : Q B→Q B→Prop} (v : BinaryVisible B r) : RowVisible B (lexRule top r) := by
  intro Y e G a b h g aat bt
  let az:=same aat (Term.fixed h 0)
  let bz:=same bt (Term.fixed h 0)
  have l : Form B.table e (fun y=>if top then a y≠0∧b y=0 else a y=0∧b y≠0) := by
    cases top
    · exact Form.conj az bz.neg
    · exact Form.conj az.neg bz
  exact Form.disj l (Form.conj az.neg (Form.conj bz.neg (Form.disj (v h aat.head bt.head)
    (Form.conj (same aat.head bt.head) (graphSeen g aat.tail bt.tail)))))

theorem lexLocal (top : Bool) (r : Q B→Q B→Prop) : Local B (lexRule top r) := by
  intro G H a h b
  rcases word a with rfl|⟨i,t,rfl⟩
  · simp [lexRule]
  · simp [lexRule,h t (tail_lt i t)]

structure Lex (top : Bool) (r : Q B→Q B→Prop) where
  G : Nat
  spec : ∀ a b,VGraph B G a b↔lexRule top r G a b

theorem lexExists (top : Bool) {r : Q B→Q B→Prop} (v : BinaryVisible B r) : Nonempty (Lex top r) := by
  obtain ⟨G,h⟩ := setRecursion (lexRuleSeen top v) (lexLocal top r)
  exact ⟨⟨G,h⟩⟩

namespace Lex
variable {top : Bool} {r : Q B→Q B→Prop} (C : Lex top r)
def lt (a b : Q B) := VGraph B C.G a b
theorem visible : BinaryVisible B C.lt := fun h a b=>graphSeen (h .real C.G) a b
theorem cons (a b t u : Q B) : C.lt (push a t) (push b u)↔r a b∨(a=b∧C.lt t u) := by
  rw [lt,C.spec]
  cases top <;> simp [lexRule,lt]
theorem zeroLeft (b : Q B) : C.lt 0 b↔top=false∧b≠0 := by
  rw [lt,C.spec]
  cases top <;> simp [lexRule]
theorem zeroRight (a : Q B) : C.lt a 0↔top=true∧a≠0 := by
  rw [lt,C.spec]
  cases top <;> simp [lexRule]

theorem trans (lin : RelativeCompare.LinearBase r) : ∀ a b c,C.lt a b → C.lt b c → C.lt a c := by
  apply strongInduction (P:=fun a=>∀ b c,C.lt a b → C.lt b c → C.lt a c)
  · apply allQ;apply allQ
    let a:=(Term.here B base).old (s:=.nat) |>.old (s:=.nat)
    let b:=(Term.here B (ext .nat base)).old (s:=.nat)
    let c:=Term.here B (ext .nat (ext .nat base))
    let h:=((root.next .nat).next .nat).next .nat
    exact Form.arr (C.visible h a b) (Form.arr (C.visible h b c) (C.visible h a c))
  · intro a ih b c h g
    rcases word a with rfl|⟨i,t,rfl⟩
    · have e:=(C.zeroLeft b).mp h
      apply (C.zeroLeft c).mpr
      exact ⟨e.1,fun z=>Bool.noConfusion (e.1.symm.trans ((C.zeroRight b).mp (z ▸ g)).1)⟩
    · rcases word b with rfl|⟨j,u,rfl⟩
      · exact Bool.noConfusion (((C.zeroRight _).mp h).1.symm.trans ((C.zeroLeft _).mp g).1)
      · rcases word c with rfl|⟨k,v,rfl⟩
        · exact (C.zeroRight _).mpr ⟨((C.zeroRight _).mp g).1,push_ne _ _⟩
        · apply (C.cons _ _ _ _).mpr
          rcases (C.cons _ _ _ _).mp h with h|⟨e,h⟩ <;> rcases (C.cons _ _ _ _).mp g with g|⟨f,g⟩
          · exact .inl (lin.trans _ _ _ h g)
          · exact .inl (f ▸ h)
          · exact .inl (e.symm ▸ g)
          · exact .inr ⟨e.trans f,ih t (tail_lt _ _) _ _ h g⟩

theorem irrefl (lin : RelativeCompare.LinearBase r) : ∀ a,¬ C.lt a a := by
  apply strongInduction (P:=fun a=>¬ C.lt a a)
  · exact (C.visible (root.next .nat) (Term.here B base) (Term.here B base)).neg
  · intro a ih h
    rcases word a with rfl|⟨i,t,rfl⟩
    · exact ((C.zeroLeft _).mp h).2 rfl
    · rcases (C.cons _ _ _ _).mp h with h|⟨_,h⟩
      · exact lin.irrefl _ h
      · exact ih t (tail_lt _ _) h

theorem total (lin : RelativeCompare.LinearBase r) : ∀ a b,C.lt a b∨a=b∨C.lt b a := by
  apply strongInduction (P:=fun a=>∀ b,C.lt a b∨a=b∨C.lt b a)
  · apply allQ
    let a:=(Term.here B base).old (s:=.nat)
    let b:=Term.here B (ext .nat base)
    let h:=(root.next .nat).next .nat
    exact Form.disj (C.visible h a b) (Form.disj (same a b) (C.visible h b a))
  · intro a ih b
    rcases word a with rfl|⟨i,t,rfl⟩
    · rcases word b with rfl|⟨j,u,rfl⟩
      · exact .inr (.inl rfl)
      · cases top
        · exact .inl ((C.zeroLeft _).mpr ⟨rfl,push_ne _ _⟩)
        · exact .inr (.inr ((C.zeroRight _).mpr ⟨rfl,push_ne _ _⟩))
    · rcases word b with rfl|⟨j,u,rfl⟩
      · cases top
        · exact .inr (.inr ((C.zeroLeft _).mpr ⟨rfl,push_ne _ _⟩))
        · exact .inl ((C.zeroRight _).mpr ⟨rfl,push_ne _ _⟩)
      · rcases lin.total i j with h|e|h
        · exact .inl ((C.cons _ _ _ _).mpr (.inl h))
        · subst j
          rcases ih t (tail_lt _ _) u with h|e|h
          · exact .inl ((C.cons _ _ _ _).mpr (.inr ⟨rfl,h⟩))
          · exact .inr (.inl (e ▸ rfl))
          · exact .inr (.inr ((C.cons _ _ _ _).mpr (.inr ⟨rfl,h⟩)))
        · exact .inr (.inr ((C.cons _ _ _ _).mpr (.inl h)))

theorem agrees (M : Membership B) {s : Q B→Q B→Prop} (D : Lex top s)
    {P : Q B→Prop} (pv : UnaryVisible B P) (eq : ∀ x y,P x→P y→(r x y↔s x y)) :
    ∀ a b,M.supports P a→M.supports P b→(C.lt a b↔D.lt a b) := by
  apply strongInduction (P:=fun a=>∀ b,M.supports P a→M.supports P b→(C.lt a b↔D.lt a b))
  · apply allQ
    let a:=(Term.here B base).old (s:=.nat)
    let b:=Term.here B (ext .nat base)
    let h:=(root.next .nat).next .nat
    let l:=C.visible h a b
    let rr:=D.visible h a b
    exact Form.arr (M.supportsSeen pv h a) (Form.arr (M.supportsSeen pv h b)
      ((Form.conj (Form.arr l rr) (Form.arr rr l)).iffOf fun _=>⟨fun h=>⟨h.1,h.2⟩,fun h=>⟨h.mp,h.mpr⟩⟩))
  · intro a ih b ha hb
    rcases word a with rfl|⟨i,t,rfl⟩
    · rw [C.zeroLeft,D.zeroLeft]
    · rcases word b with rfl|⟨j,u,rfl⟩
      · rw [C.zeroRight,D.zeroRight]
      · have ha':=(M.supportsCons _ _).mp ha
        have hb':=(M.supportsCons _ _).mp hb
        rw [C.cons,D.cons,eq _ _ ha'.1 hb'.1,ih t (tail_lt _ _) u ha'.2 hb'.2]

#print axioms agrees
#print axioms lexExists
#print axioms total
end Lex

namespace Alphabet
variable (M : Membership B) {r : Q B→Q B→Prop} (C : Lex false r)
def fixed (P : Q B→Prop) (n a b : Q B) := M.supports P a∧M.supports P b∧
  length a=n∧length b=n∧C.lt a b
theorem fixedSeen {P : Q B→Prop} (p : UnaryVisible B P) : TernaryVisible B (fixed M C P) := fun h n a b=>
  Form.conj (M.supportsSeen p h a) (Form.conj (M.supportsSeen p h b)
    (Form.conj (same (Term.one lengthCode a) n) (Form.conj (same (Term.one lengthCode b) n) (C.visible h a b))))
theorem fixedWF {P : Q B→Prop} (pv : UnaryVisible B P) (wf : NoBad B (Restrict P r)) :
    ∀ n,NoBad B (fixed M C P n) := by
  apply inductionQ
  · exact (badVisible (fixedSeen M C pv) (root.next .nat) (Term.here B base)).neg
  · rintro ⟨A,⟨x,hx⟩,step⟩
    obtain ⟨y,hy,_,_,yle,xle,h⟩:=step x hx
    rw [(lengthZeroIff _).mp yle,(lengthZeroIff _).mp xle] at h
    exact ((C.zeroLeft _).mp h).2 rfl
  · intro n ih
    have wf' := dependentLexMapNoBad (u:=head) (v:=Numerics.tail) (fun _ t=>t.head) (fun _ t=>t.tail)
        wf (fun _=>ih)
    intro bad
    apply wf'
    obtain ⟨A,ne,step⟩:=bad
    refine ⟨A,ne,?_⟩
    intro x hx
    obtain ⟨y,hy,yp,xp,yl,xl,lt⟩:=step x hx
    rcases word y with e|⟨a,t,rfl⟩
    · rw [e,lengthZero] at yl
      exact (S_ne_zero _ yl.symm).elim
    rcases word x with e|⟨b,u,rfl⟩
    · rw [e,lengthZero] at xl
      exact (S_ne_zero _ xl.symm).elim
    have yp':=(M.supportsCons _ _).mp yp
    have xp':=(M.supportsCons _ _).mp xp
    rw [lengthPush] at yl xl
    refine ⟨push a t,hy,?_⟩
    simp only [head_push,tail_push]
    rcases (C.cons _ _ _ _).mp lt with h|⟨e,h⟩
    · exact .inl ⟨yp'.1,xp'.1,h⟩
    · exact .inr ⟨e,yp'.2,xp'.2,S_inj.mp yl,S_inj.mp xl,h⟩

def before (a b : Q B) := length a < length b∨(length a=length b∧C.lt a b)
theorem visible : BinaryVisible B (before C) := fun h a b=>
  Form.disj (seenLt (Term.one lengthCode a) (Term.one lengthCode b))
    (Form.conj (same (Term.one lengthCode a) (Term.one lengthCode b)) (C.visible h a b))
theorem linear (lin : RelativeCompare.LinearBase r) : RelativeCompare.LinearBase (before C) where
  trans a b c h g := by
    rcases h with h|⟨e,h⟩ <;> rcases g with g|⟨f,g⟩
    · exact .inl (Numerics.lt_trans h g)
    · exact .inl (f ▸ h)
    · exact .inl (e.symm ▸ g)
    · exact .inr ⟨e.trans f,C.trans lin _ _ _ h g⟩
  irrefl a := by
    rintro (h|⟨_,h⟩)
    · exact Numerics.not_lt (Numerics.le_refl _) h
    · exact C.irrefl lin _ h
  total a b := by
    rcases Numerics.trichotomy (length a) (length b) with h|e|h
    · exact .inl (.inl h)
    · rcases C.total lin a b with h|h|h
      · exact .inl (.inr ⟨e,h⟩)
      · exact .inr (.inl h)
      · exact .inr (.inr (.inr ⟨e.symm,h⟩))
    · exact .inr (.inr (.inl h))
theorem wellFounded {P : Q B→Prop} (pv : UnaryVisible B P) (wf : NoBad B (Restrict P r)) :
    NoBad B (Restrict (M.supports P) (before C)) := by
  have h:=dependentLexMapNoBad (u:=length) (v:=id) (fun _ t=>Term.one lengthCode t) (fun _ t=>t)
    (natNoBad B) (fixedWF M C pv wf)
  apply NoBad.mono h
  intro a b e
  rcases e.2.2 with h|⟨eq,h⟩
  · exact .inl h
  · exact .inr ⟨eq,e.1,e.2.1,eq,rfl,h⟩

#print axioms fixedWF
#print axioms wellFounded
end Alphabet

def digitRule (G : Nat) (w d : Q B) :=
  (w=0∧d=0)∨(w≠0∧∃ t,VGraph B G (Numerics.tail w) t∧d=push (length (head w)) t)
theorem digitRuleSeen : RowVisible B digitRule := by
  intro Y e G w d h g wt dt
  let z:=Term.fixed h (0 : Q B)
  apply Form.disj (Form.conj (same wt z) (same dt z))
  apply Form.conj (same wt z).neg
  apply someQ
  let t:=Term.here B e
  exact Form.conj (graphSeen g.old wt.old.tail t)
    (same dt.old ((Term.one lengthCode wt.old.head).push t))
theorem digitLocal : Local B digitRule := by
  intro G H w h d
  rcases word w with rfl|⟨i,t,rfl⟩
  · simp [digitRule]
  · simp [digitRule,h t (tail_lt i t)]

structure DigitMap (B : Base) where
  G : Nat
  spec : ∀ w d,VGraph B G w d↔digitRule G w d
theorem digitExists : Nonempty (DigitMap B) := by
  obtain ⟨G,h⟩ := setRecursion (digitRuleSeen (B:=B)) digitLocal
  exact ⟨⟨G,h⟩⟩
namespace DigitMap
variable (D : DigitMap B)
def val (w d : Q B) := VGraph B D.G w d
theorem visible : BinaryVisible B D.val := fun h w d=>graphSeen (h .real D.G) w d
theorem zero (d : Q B) : D.val 0 d↔d=0 := by rw [val,D.spec];simp [digitRule]
theorem pushIff (i w d : Q B) : D.val (push i w) d↔∃ t,D.val w t∧d=push (length i) t := by
  rw [val,D.spec];simp [digitRule,val]

theorem total : ∀ w,∃ d,D.val w d := by
  apply strongInduction (P:=fun w=>∃ d,D.val w d)
  · apply someQ
    exact D.visible ((root.next .nat).next .nat) ((Term.here B base).old) (Term.here B (ext .nat base))
  · intro w ih
    rcases word w with rfl|⟨i,t,rfl⟩
    · exact ⟨0,(D.zero _).mpr rfl⟩
    · obtain ⟨d,h⟩:=ih t (tail_lt _ _)
      exact ⟨push (length i) d,(D.pushIff _ _ _).mpr ⟨d,h,rfl⟩⟩

theorem unique : ∀ w a b,D.val w a→D.val w b→a=b := by
  apply strongInduction (P:=fun w=>∀ a b,D.val w a→D.val w b→a=b)
  · apply allQ;apply allQ
    let w:=(Term.here B base).old (s:=.nat) |>.old (s:=.nat)
    let a:=(Term.here B (ext .nat base)).old (s:=.nat)
    let b:=Term.here B (ext .nat (ext .nat base))
    let h:=((root.next .nat).next .nat).next .nat
    exact Form.arr (D.visible h w a) (Form.arr (D.visible h w b) (same a b))
  · intro w ih a b h g
    rcases word w with rfl|⟨i,t,rfl⟩
    · exact ((D.zero _).mp h).trans ((D.zero _).mp g).symm
    · obtain ⟨a',ha,e⟩:=(D.pushIff _ _ _).mp h
      obtain ⟨b',hb,f⟩:=(D.pushIff _ _ _).mp g
      have eq:=ih t (tail_lt _ _) a' b' ha hb
      rw [e,f,eq]

theorem concat : ∀ w t a b,D.val w a→D.val t b→D.val (cat w t) (cat a b) := by
  apply strongInduction (P:=fun w=>∀ t a b,D.val w a→D.val t b→D.val (cat w t) (cat a b))
  · apply allQ;apply allQ;apply allQ
    let w:=(Term.here B base).old (s:=.nat) |>.old (s:=.nat) |>.old (s:=.nat)
    let t:=(Term.here B (ext .nat base)).old (s:=.nat) |>.old (s:=.nat)
    let a:=(Term.here B (ext .nat (ext .nat base))).old (s:=.nat)
    let b:=Term.here B (ext .nat (ext .nat (ext .nat base)))
    let h:=(((root.next .nat).next .nat).next .nat).next .nat
    exact Form.arr (D.visible h w a) (Form.arr (D.visible h t b)
      (D.visible h (Term.cat h w t) (Term.cat h a b)))
  · intro w ih t a b ha hb
    rcases word w with rfl|⟨i,u,rfl⟩
    · rw [cat_zero,(D.zero _).mp ha,cat_zero]
      exact hb
    · obtain ⟨q,hq,e⟩:=(D.pushIff _ _ _).mp ha
      rw [cat_push,e,cat_push]
      exact (D.pushIff _ _ _).mpr ⟨_,ih u (tail_lt _ _) _ _ _ hq hb,rfl⟩

#print axioms concat
end DigitMap
end
end FiniteOrderAnalysis.HenkinDecoratedWords

