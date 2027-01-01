import OrdinalAnalysisAdaptersClosedOpeningReader436.BoardTargetLet
set_option autoImplicit false
namespace Aperture.Graded.Port.DirectReader
open ParameterFreeReaders ReturnTree

/-- Values may carry different finite environments, provided every old
variable access is redirected to a matching value. This is a structural
runtime relation, not equality of closure syntax. -/
inductive ValMatch : Value→Value→Prop
 | same (v : Value) : ValMatch v v
 | lam {t : Term} {e e' : List Value} (r : Nat→Nat) (w : Nat→Value)
     (none : ∀ i,e[i]?=none → e'[r i]?=none)
     (get : ∀ i v,e[i]?=some v → e'[r i]?=some (w i))
     (rel : ∀ i v,e[i]?=some v → ValMatch v (w i)) :
     ValMatch (.lam t e) (.lam (t.rename (Ty.liftRen r)) e')
 | poly {t : Term} {e e' : List Value} (r : Nat→Nat) (w : Nat→Value)
     (none : ∀ i,e[i]?=none → e'[r i]?=none)
     (get : ∀ i v,e[i]?=some v → e'[r i]?=some (w i))
     (rel : ∀ i v,e[i]?=some v → ValMatch v (w i)) :
     ValMatch (.poly t e) (.poly (t.rename r) e')

structure EnvMatch (r : Nat→Nat) (e e' : List Value) : Prop where
 none : ∀ i,e[i]?=none → e'[r i]?=none
 some : ∀ i v,e[i]?=some v → ∃ w,e'[r i]?=some w ∧ ValMatch v w

theorem EnvMatch.refl (e : List Value) : EnvMatch id e e :=
 ⟨fun _ h=>h,fun _ v h=>⟨v,h,.same v⟩⟩

theorem EnvMatch.push {r e e' v w} (h : EnvMatch r e e') (hv : ValMatch v w) :
    EnvMatch (Ty.liftRen r) (v::e) (w::e') := by
  constructor
  · intro i hi
    cases i with
    | zero => contradiction
    | succ i => exact h.none _ hi
  · intro i a hi
    cases i with
    | zero => cases hi; exact ⟨w,rfl,hv⟩
    | succ i => exact h.some _ _ hi

theorem EnvMatch.weaken (e : List Value) (v : Value) : EnvMatch Nat.succ e (v::e) :=
 ⟨fun _ h=>h,fun _ u h=>⟨u,h,.same u⟩⟩

theorem ValMatch.lamOf {t r e e'} (h : EnvMatch r e e') :
    ValMatch (.lam t e) (.lam (t.rename (Ty.liftRen r)) e') := by
 classical
 let w := fun i => (e'[r i]?).getD (.num 0)
 refine .lam r w h.none ?_ ?_
 · intro i v hv
   obtain ⟨b,hb,hrel⟩:=h.some i v hv
   simp [w,hb]
 · intro i v hv
   obtain ⟨b,hb,hrel⟩:=h.some i v hv
   simpa [w,hb] using hrel

theorem ValMatch.polyOf {t r e e'} (h : EnvMatch r e e') :
    ValMatch (.poly t e) (.poly (t.rename r) e') := by
 let w := fun i => (e'[r i]?).getD (.num 0)
 refine .poly r w h.none ?_ ?_
 · intro i v hv
   obtain ⟨b,hb,hrel⟩:=h.some i v hv
   simp [w,hb]
 · intro i v hv
   obtain ⟨b,hb,hrel⟩:=h.some i v hv
   simpa [w,hb] using hrel

theorem ValMatch.numInv {n w} (h : ValMatch (.num n) w) : w=.num n := by cases h; rfl

theorem ValMatch.lamInv {t e w} (h : ValMatch (.lam t e) w) :
    ∃ r e', w=.lam (t.rename (Ty.liftRen r)) e' ∧ EnvMatch r e e' := by
 cases h with
 | same =>
   refine ⟨id,e,?_,EnvMatch.refl e⟩
   have he : Ty.liftRen id=id := by funext i; cases i <;> rfl
   rw [he,Term.rename_id]
 | lam r w hn hg hr =>
   exact ⟨r,_,rfl,⟨hn,fun i v hv=>⟨w i,hg i v hv,hr i v hv⟩⟩⟩

theorem ValMatch.polyInv {t e w} (h : ValMatch (.poly t e) w) :
    ∃ r e', w=.poly (t.rename r) e' ∧ EnvMatch r e e' := by
 cases h with
 | same => exact ⟨id,e,by rw [Term.rename_id],EnvMatch.refl e⟩
 | poly r w hn hg hr =>
   exact ⟨r,_,rfl,⟨hn,fun i v hv=>⟨w i,hg i v hv,hr i v hv⟩⟩⟩

inductive StackMatch : Stack→Stack→Prop
 | done : StackMatch .done .done
 | arg {t e e' k k'} (r : Nat→Nat) : EnvMatch r e e' → StackMatch k k' →
    StackMatch (.arg t e k) (.arg (t.rename r) e' k')
 | fn {v w k k'} : ValMatch v w → StackMatch k k' → StackMatch (.fn v k) (.fn w k')
 | opening {k k'} : StackMatch k k' → StackMatch (.opening k) (.opening k')
 | recN {z f e e' k k'} (r : Nat→Nat) : EnvMatch r e e' → StackMatch k k' →
    StackMatch (.recN z f e k) (.recN (z.rename r) (f.rename r) e' k')
 | recZ {n f e e' k k'} (r : Nat→Nat) : EnvMatch r e e' → StackMatch k k' →
    StackMatch (.recZ n f e k) (.recZ n (f.rename r) e' k')
 | recS {n z z' k k'} : ValMatch z z' → StackMatch k k' → StackMatch (.recS n z k) (.recS n z' k')
 | recAt {i n z z' f f' k k'} : ValMatch z z' → ValMatch f f' → StackMatch k k' →
    StackMatch (.recAt i n z f k) (.recAt i n z' f' k')
 | recNext {i n f f' k k'} : ValMatch f f' → StackMatch k k' →
    StackMatch (.recNext i n f k) (.recNext i n f' k')
 | primL {c t e e' k k'} (r : Nat→Nat) : EnvMatch r e e' → StackMatch k k' →
    StackMatch (.primL c t e k) (.primL c (t.rename r) e' k')
 | primR {c a k k'} : StackMatch k k' → StackMatch (.primR c a k) (.primR c a k')

inductive ConfigMatch : ParameterFreeReaders.Config→ParameterFreeReaders.Config→Prop
 | eval {t e e' k k'} (r : Nat→Nat) : EnvMatch r e e' → StackMatch k k' →
    ConfigMatch (.eval t e k) (.eval (t.rename r) e' k')
 | ret {v w k k'} : ValMatch v w → StackMatch k k' → ConfigMatch (.ret v k) (.ret w k')
 | call {f f' v w k k'} : ValMatch f f' → ValMatch v w → StackMatch k k' →
    ConfigMatch (.call f v k) (.call f' w k')
 | loop {i n z z' f f' k k'} : ValMatch z z' → ValMatch f f' → StackMatch k k' →
    ConfigMatch (.loop i n z f k) (.loop i n z' f' k')

/-- Exact forward labelled step, including every actual draw. -/
theorem ConfigMatch.next {op : ParameterFreeReaders.Op} {c c' d} (h : ConfigMatch c c')
    (a : Nat) (hs : ParameterFreeReaders.next op c a=some d) :
    ∃ d',ParameterFreeReaders.next op c' a=some d' ∧ ConfigMatch d d' := by
 cases h with
 | @eval t e e' k k' r he hk =>
   cases t with
   | var i =>
     simp only [ParameterFreeReaders.next,privateNext,Term.rename] at hs ⊢
     split at hs
     · rename_i ha
       cases e_i:e[i]? with
       | none => simp [e_i] at hs
       | some v =>
         obtain ⟨w,hw,hv⟩:=he.some i v e_i
         simp [e_i] at hs; subst d
         refine ⟨_,?_,.ret hv hk⟩
         simp [ha,hw]
     · contradiction
   | num n =>
     simp [ParameterFreeReaders.next,privateNext,Term.rename] at hs ⊢
     obtain ⟨ha,rfl⟩:=hs
     exact ⟨_,⟨ha,rfl⟩,.ret (.same _) hk⟩
   | lam t =>
     simp [ParameterFreeReaders.next,privateNext,Term.rename] at hs ⊢
     obtain ⟨ha,rfl⟩:=hs
     exact ⟨_,⟨ha,rfl⟩,.ret (.lamOf he) hk⟩
   | app f x =>
     simp [ParameterFreeReaders.next,privateNext,Term.rename] at hs ⊢
     obtain ⟨ha,rfl⟩:=hs
     exact ⟨_,⟨ha,rfl⟩,.eval r he (.arg r he hk)⟩
   | gen t =>
     simp [ParameterFreeReaders.next,privateNext,Term.rename] at hs ⊢
     obtain ⟨ha,rfl⟩:=hs
     exact ⟨_,⟨ha,rfl⟩,.ret (.polyOf he) hk⟩
   | spec t =>
     simp [ParameterFreeReaders.next,privateNext,Term.rename] at hs ⊢
     obtain ⟨ha,rfl⟩:=hs
     exact ⟨_,⟨ha,rfl⟩,.eval r he (.opening hk)⟩
   | draw =>
     cases hs
     exact ⟨_,rfl,.ret (.same _) hk⟩
   | recur n z s =>
     simp [ParameterFreeReaders.next,privateNext,Term.rename] at hs ⊢
     obtain ⟨ha,rfl⟩:=hs
     exact ⟨_,⟨ha,rfl⟩,.eval r he (.recN r he hk)⟩
   | prim c t u =>
     simp [ParameterFreeReaders.next,privateNext,Term.rename] at hs ⊢
     obtain ⟨ha,rfl⟩:=hs
     exact ⟨_,⟨ha,rfl⟩,.eval r he (.primL r he hk)⟩
 | @ret v w k k' hv hk =>
   cases hk with
   | done => simp [ParameterFreeReaders.next,privateNext] at hs
   | arg r he hk =>
     simp [ParameterFreeReaders.next,privateNext] at hs ⊢
     obtain ⟨ha,rfl⟩:=hs
     exact ⟨_,⟨ha,rfl⟩,.eval r he (.fn hv hk)⟩
   | fn hf hk =>
     simp [ParameterFreeReaders.next,privateNext] at hs ⊢
     obtain ⟨ha,rfl⟩:=hs
     exact ⟨_,⟨ha,rfl⟩,.call hf hv hk⟩
   | opening hk =>
     cases v <;> try simp [ParameterFreeReaders.next,privateNext] at hs
     rename_i t e
     obtain ⟨r,e',rfl,he⟩:=hv.polyInv
     simp [ParameterFreeReaders.next,privateNext] at hs ⊢
     obtain ⟨ha,rfl⟩:=hs
     exact ⟨_,⟨ha,rfl⟩,.eval r he hk⟩
   | recN r he hk =>
     cases v <;> try simp [ParameterFreeReaders.next,privateNext] at hs
     have hw:=hv.numInv
     subst w
     simp [ParameterFreeReaders.next,privateNext] at hs ⊢
     obtain ⟨ha,rfl⟩:=hs
     exact ⟨_,⟨ha,rfl⟩,.eval r he (.recZ r he hk)⟩
   | recZ r he hk =>
     simp [ParameterFreeReaders.next,privateNext] at hs ⊢
     obtain ⟨ha,rfl⟩:=hs
     exact ⟨_,⟨ha,rfl⟩,.eval r he (.recS hv hk)⟩
   | recS hz hk =>
     simp [ParameterFreeReaders.next,privateNext] at hs ⊢
     obtain ⟨ha,rfl⟩:=hs
     exact ⟨_,⟨ha,rfl⟩,.loop hz hv hk⟩
   | recAt hz hf hk =>
     simp [ParameterFreeReaders.next,privateNext] at hs ⊢
     obtain ⟨ha,rfl⟩:=hs
     exact ⟨_,⟨ha,rfl⟩,.call hv hz (.recNext hf hk)⟩
   | recNext hf hk =>
     simp [ParameterFreeReaders.next,privateNext] at hs ⊢
     obtain ⟨ha,rfl⟩:=hs
     exact ⟨_,⟨ha,rfl⟩,.loop hv hf hk⟩
   | primL r he hk =>
     cases v <;> try simp [ParameterFreeReaders.next,privateNext] at hs
     have hw:=hv.numInv
     subst w
     simp [ParameterFreeReaders.next,privateNext] at hs ⊢
     obtain ⟨ha,rfl⟩:=hs
     exact ⟨_,⟨ha,rfl⟩,.eval r he (.primR hk)⟩
   | primR hk =>
     cases v <;> try simp [ParameterFreeReaders.next,privateNext] at hs
     have hw:=hv.numInv
     subst w
     simp [ParameterFreeReaders.next,privateNext] at hs ⊢
     obtain ⟨ha,rfl⟩:=hs
     exact ⟨_,⟨ha,rfl⟩,.ret (.same _) hk⟩
 | @call f f' v w k k' hf hv hk =>
   cases f <;> try simp [ParameterFreeReaders.next,privateNext] at hs
   obtain ⟨r,e',rfl,he⟩:=hf.lamInv
   simp [ParameterFreeReaders.next,privateNext] at hs ⊢
   obtain ⟨ha,rfl⟩:=hs
   exact ⟨_,⟨ha,rfl⟩,.eval _ (he.push hv) hk⟩
 | @loop i n z z' f f' k k' hz hf hk =>
   cases n with
   | zero =>
     simp [ParameterFreeReaders.next,privateNext] at hs ⊢
     obtain ⟨ha,rfl⟩:=hs
     exact ⟨_,⟨ha,rfl⟩,.ret hz hk⟩
   | succ n =>
     simp [ParameterFreeReaders.next,privateNext] at hs ⊢
     obtain ⟨ha,rfl⟩:=hs
     exact ⟨_,⟨ha,rfl⟩,.call hf (.same _) (.recAt hz hf hk)⟩

#print axioms ValMatch.lamOf
#print axioms ValMatch.polyOf
#print axioms ConfigMatch.next
end Aperture.Graded.Port.DirectReader
