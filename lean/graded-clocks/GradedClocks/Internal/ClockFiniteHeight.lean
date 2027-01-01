import GradedClocks.Internal.ClockGateBirth
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace Aperture.Graded.RoleContext.PrivateFrames
namespace FiniteHeight

def SmallDigit (o : I) (a : Nat) : Prop :=
 match o with
 | .ask _ | .launch => a≤1
 | _ => True

theorem buildRepresentative (p : Nat) (u : List V) (x : V) (k : List I) (a : Nat) :
 ∃ b≤5*u.length+4, step (clock 0 4) x k a (.build p u)=step (clock 0 4) x k b (.build p u) := by
 cases p with
 | zero =>
   cases u with
   | nil => exact ⟨0,by omega,rfl⟩
   | cons z u =>
     refine ⟨a%(z::u).length,by have := Nat.mod_lt a (show 0<(z::u).length by simp); omega,?_⟩
     simp [step,clock,Nat.mod_mod]
 | succ p =>
   rcases show a%5=0 ∨ a%5=1 ∨ a%5=2 ∨ a%5=3 ∨ a%5=4 by omega with h|h|h|h|h
   · cases u with
     | nil =>
       refine ⟨0,by omega,?_⟩
       simp [step,clock,h,pick]
     | cons z u =>
       let i := a/5%(z::u).length
       have hi : i<(z::u).length := Nat.mod_lt _ (by simp)
       refine ⟨5*i,by omega,?_⟩
       have hm : (5*i)%5=0 := by omega
       have hd : (5*i)/5=i := by omega
       simp [step,clock,h,hm,hd,i,Nat.mod_mod]
   · exact ⟨1,by omega,by simp [step,clock,h]⟩
   · exact ⟨2,by omega,by simp [step,clock,h]⟩
   · exact ⟨3,by omega,by simp [step,clock,h]⟩
   · exact ⟨4,by omega,by simp [step,clock,h]⟩

theorem wireRepresentative (w z : Nat) (r : Bool) (x : V) (k : List I) (a : Nat) :
 ∃ b≤3, step (clock 0 4) x k a (.wire w z r)=step (clock 0 4) x k b (.wire w z r) := by
 cases w with
 | zero =>
   cases a with
   | zero => exact ⟨0,by decide,rfl⟩
   | succ a => exact ⟨1,by decide,by simp [step,clock,Nat.mod_one]⟩
 | succ w =>
   cases a with
   | zero => exact ⟨0,by decide,rfl⟩
   | succ a =>
     cases a with
     | zero => exact ⟨1,by decide,rfl⟩
     | succ a =>
       cases a with
       | zero => exact ⟨2,by decide,rfl⟩
       | succ a => exact ⟨3,by decide,by simp [step,clock,Nat.mod_one]⟩

theorem representatives (x : V) (k : List I) (o : I) :
 ∃ B, ∀ a, SmallDigit o a → ∃ b≤B, SmallDigit o b ∧
  Early.step (clock 0 4) x k a o=Early.step (clock 0 4) x k b o := by
 cases o with
 | launch => exact ⟨1,fun a ha=>⟨a,ha,ha,rfl⟩⟩
 | ask f => exact ⟨1,fun a ha=>⟨a,ha,ha,rfl⟩⟩
 | build p u =>
   refine ⟨5*u.length+4,?_⟩
   intro a ha
   obtain ⟨b,hb,he⟩:=buildRepresentative p u x k a
   exact ⟨b,hb,trivial,he⟩
 | wire w z r =>
   refine ⟨3,?_⟩
   intro a ha
   obtain ⟨b,hb,he⟩:=wireRepresentative w z r x k a
   exact ⟨b,hb,trivial,he⟩
 | call f =>
   cases f <;> try exact ⟨0,fun a _=>⟨0,Nat.le_refl 0,trivial,rfl⟩⟩
   · refine ⟨1,?_⟩
     intro a ha
     by_cases e:a=0
     · subst a; exact ⟨0,by decide,trivial,rfl⟩
     · exact ⟨1,by decide,trivial,by simp [Early.step,e]⟩
 | loop n f => cases n <;> exact ⟨0,fun a _=>⟨0,Nat.le_refl 0,trivial,rfl⟩⟩
 | _ => exact ⟨0,fun a _=>⟨0,Nat.le_refl 0,trivial,rfl⟩⟩

/-- Height bound on actual early-jump paths with binary numeric input.
All rule-choice digits remain unrestricted. -/
def Bound : Nat → State Nat Nat → Prop
 | _, .blocked | _, .run _ [] => True
 | 0, .run _ (_::_) => False
 | n+1, .run x (o::k) =>
     ∀ a, SmallDigit o a → Bound n (Early.step (clock 0 4) x k a o)

theorem Bound.succ {n : Nat} {s : State Nat Nat} (h : Bound n s) : Bound (n+1) s := by
 induction n generalizing s with
 | zero =>
   cases s with
   | blocked => trivial
   | run x k => cases k with
     | nil => trivial
     | cons o k => exact False.elim h
 | succ n ih =>
   cases s with
   | blocked => trivial
   | run x k => cases k with
     | nil => trivial
     | cons o k => exact fun a ha=>ih (h a ha)

theorem Bound.mono {n m : Nat} {s : State Nat Nat} (h : Bound n s) (hm : n≤m) : Bound m s := by
 induction m with
 | zero =>
   have e:n=0:=by omega
   simpa [e] using h
 | succ m ih =>
   by_cases e:n=m+1
   · subst n; exact h
   · exact (ih (by omega)).succ

theorem finiteUniform (B : Nat) (P : Nat → Nat → Prop)
 (hm : ∀ b n m, P b n → n≤m → P b m)
 (h : ∀ b≤B, ∃ n, P b n) : ∃ n, ∀ b≤B,P b n := by
 induction B with
 | zero =>
   obtain ⟨n,hn⟩:=h 0 (by decide)
   refine ⟨n,?_⟩
   intro b hb
   have e:b=0:=by omega
   simpa [e] using hn
 | succ B ih =>
   obtain ⟨n,hn⟩:=ih (fun b hb=>h b (by omega))
   obtain ⟨m,hm'⟩:=h (B+1) (by omega)
   refine ⟨max n m,?_⟩
   intro b hb
   by_cases e:b=B+1
   · subst b; exact hm _ _ _ hm' (Nat.le_max_right _ _)
   · exact hm _ _ _ (hn b (by omega)) (Nat.le_max_left _ _)

theorem stopsBound {s : State Nat Nat} (h : Early.Stops (clock 0 4) s) :
 ∃ n, Bound n s := by
 induction h with
 | blocked => exact ⟨0,trivial⟩
 | done => exact ⟨0,trivial⟩
 | @next x k o all ih =>
   obtain ⟨B,hB⟩:=representatives x k o
   obtain ⟨n,hn⟩:=finiteUniform B (fun b n=>Bound n (Early.step (clock 0 4) x k b o)) (fun _ _ _ h hm=>h.mono hm) (fun b _=>ih b)
   refine ⟨n+1,?_⟩
   intro a ha
   obtain ⟨b,hb,hb',he⟩:=hB a ha
   rw [he]
   exact hn b hb


def askScene (f : V) : State Nat Nat :=
 .run (wrap 4 (.tag 0 0 (.gate f))) [.ask f]

theorem smallLocal {o : I} (ho : Local o) (a : Nat) : SmallDigit o a := by
 cases o <;> first | trivial | exact False.elim ho

theorem Bound.next {x : V} {o : I} {k : List I} {n : Nat}
 (h : Bound n (.run x (o::k))) (a : Nat) (ha : SmallDigit o a) :
 ∃ m<n, Bound m (Early.step (clock 0 4) x k a o) := by
 cases n with
 | zero => exact False.elim h
 | succ n => exact ⟨n,by omega,h a ha⟩

theorem Bound.birth {x f : V} {u : List I} {j : Nat} (h : Birth x u f j)
 (k : List I) {n : Nat} (hb : Bound n (.run x (u++k))) :
 ∃ m<n, Bound m (askScene f) := by
 induction h generalizing n with
 | here x u =>
   obtain ⟨m,hm,hb'⟩:=hb.next 1 trivial
   change Bound m (.run (wrap 4 (.tag 0 0 (.gate x))) [.observe]) at hb'
   obtain ⟨m',hm',hb''⟩:=hb'.next 0 trivial
   exact ⟨m',by omega,hb''⟩
 | @next x y z o u v j a ho e ht ih =>
   obtain ⟨m,hm,hb'⟩:=hb.next (digitFor o a) (smallLocal ho _)
   change Bound m (Early.step (clock 0 4) x (u++k) (digitFor o a) o) at hb'
   rw [←localDigitEq x (u++k) o a ho] at hb'
   have he := stepAppend (clock 0 4) x [] (u++k) a o ho
   simp only [List.nil_append,e,extend] at he
   rw [he] at hb'
   have hb'' : Bound m (.run y ((v++u)++k)) := by simpa [List.append_assoc] using hb'
   obtain ⟨m',hm',hh⟩:=ih hb''
   exact ⟨m',by omega,hh⟩

theorem gateBirthDecrease {f g : V} {a n : Nat} (hb : Bound n (askScene f))
 (ha : a≤1) (h : GateBirth f g a) : ∃ m<n, Bound m (askScene g) := by
 obtain ⟨m,hm,hb'⟩:=hb.next a ha
 obtain ⟨j,hj⟩:=h
 obtain ⟨m',hm',hb''⟩:=Bound.birth hj [.observe] hb'
 exact ⟨m',by omega,hb''⟩

theorem initialBound (p : Nat) :
 ∃ n, Bound n (.run .dot [.build p [wrap 4 .dot],.observe]) := by
 have h := Early.clockStops 0 4
 cases h with
 | next hs => exact stopsBound (hs p)

/-- Any literal gate born in the initial stage already has a finite
binary-input-height bound. No enumeration of abstract templates is
needed: the bound is taken on the actual physical representative. -/
theorem initialBirthDecrease {p n j : Nat} {f : V}
 (hb : Bound n (.run .dot [.build p [wrap 4 .dot],.observe]))
 (h : Birth .dot [.build p [wrap 4 .dot]] f j) :
 ∃ m<n, Bound m (askScene f) := Bound.birth h [.observe] hb

#print axioms Bound.birth
#print axioms initialBound
#print axioms gateBirthDecrease
#print axioms representatives
#print axioms stopsBound
end FiniteHeight
end Aperture.Graded.RoleContext.PrivateFrames
