import SourceProofTransport.Calculus.GentzenTypedEStructuralQuote

namespace Aperture.Tier.GentzenTypedECompositional
open Aperture.Pure.Oracle (E Data Dialogue Job Eval Has Total join follow reached)
open Aperture.Pure (extend)
open Aperture.Descent (Stream)

def certified {j t c} (p : Bill j t c) : Cfg := ⟨j,t,c,p⟩

/-- A certificate-directed evaluation proof visit, not an arbitrary
paid-state comparison. In a sequence the second job uses exactly the
actual first value on the fixed addressed stream. -/
inductive Unpack (g : Stream) : Cfg → List Cfg → Prop where
  | ret {i : Nat} {ρ : Env} :
      Unpack g (certified (Bill.ret (i:=i) (ρ:=ρ))) []
  | lam {m : E} {ρ : Env} :
      Unpack g (certified (Bill.lam (m:=m) (ρ:=ρ))) []
  | zero {ρ : Env} : Unpack g (certified (Bill.zero (ρ:=ρ))) []
  | succ {i n : Nat} {ρ : Env} (h : ρ i = .num n) :
      Unpack g (certified (Bill.succ h)) []
  | call {i j n} {ρ : Env} {t} (p : Bill (.invoke (ρ i) (ρ j)) t n) :
      Unpack g (certified (Bill.call p)) [certified p]
  | beta {b ρ x t n} (p : Bill (.run b (extend x ρ)) t n) :
      Unpack g (certified (Bill.beta p)) [certified p]
  | read {i} : Unpack g (certified (Bill.read (i:=i))) []
  | bind {m b ρ t n q} {k : Data → Dialogue} (p : Bill (.run m ρ) t n)
      (tail : ∀ x, Has x t → Bill (.run b (extend x ρ)) (k x) q) :
      Unpack g (certified (Bill.bind p tail))
        [certified p,certified (tail (follow g t) (reached g t))]
  | base {z h : Data} : Unpack g (certified (Bill.base (z:=z) (h:=h))) []
  | step {z h n t b c} {k : Data → Dialogue} (p : Bill (.iter z h n) t b)
      (tail : ∀ x, Has x t → Bill (.advance h n x) (k x) c) :
      Unpack g (certified (Bill.step p tail))
        [certified p,certified (tail (follow g t) (reached g t))]
  | advance {h a n t b c} {k : Data → Dialogue} (p : Bill (.invoke h (.num n)) t b)
      (tail : ∀ x, Has x t → Bill (.invoke x a) (k x) c) :
      Unpack g (certified (Bill.advance p tail))
        [certified p,certified (tail (follow g t) (reached g t))]
  | releaseSlack {j t a b} (p : Bill j t a) (le : a ≤ b) (drop : a < b) :
      Unpack g (certified (Bill.pad p le)) [certified p]

def weight : List Cfg → Nat
  | [] => 0
  | x::xs => x.balance + weight xs

theorem Unpack.paid {g c xs} (h : Unpack g c xs) : weight xs < c.balance := by
  cases h <;> simp [weight,certified] <;> omega

theorem Bill.can_unpack {g j t n} (p : Bill j t n) :
    ∃ xs, Unpack g (certified p) xs := by
  induction p with
  | ret => exact ⟨_,.ret⟩
  | lam => exact ⟨_,.lam⟩
  | zero => exact ⟨_,.zero⟩
  | succ h => exact ⟨_,.succ h⟩
  | call h ih => exact ⟨_,.call h⟩
  | bind head tail ih jh => exact ⟨_,.bind head tail⟩
  | beta p ih => exact ⟨_,.beta p⟩
  | read => exact ⟨_,.read⟩
  | base => exact ⟨_,.base⟩
  | step head tail ih jh => exact ⟨_,.step head tail⟩
  | advance head tail ih jh => exact ⟨_,.advance head tail⟩
  | @pad j t a b p le ih =>
    by_cases same : a = b
    · cases same
      exact ih
    · exact ⟨_,.releaseSlack p le (Nat.lt_of_le_of_ne le same)⟩

inductive Move (g : Stream) : List Cfg → List Cfg → Prop where
  | visit {c xs ys} : Unpack g c ys → Move g (ys ++ xs) (c :: xs)

theorem weight_append (xs ys : List Cfg) : weight (xs++ys) = weight xs + weight ys := by
  induction xs with
  | nil => simp [weight]
  | cons x xs ih => simp [weight,ih,Nat.add_assoc]

theorem Move.pays {g xs ys} (h : Move g ys xs) : weight ys < weight xs := by
  cases h with
  | visit u =>
    rw [weight_append]
    exact Nat.add_lt_add_right u.paid _

theorem actual_local_rank (g : Stream) : WellFounded (Move g) :=
  Subrelation.wf (fun {_ _} h => Move.pays h) (InvImage.wf weight Nat.lt_wfRel.wf)

inductive Steps (g : Stream) : Nat → List Cfg → List Cfg → Prop where
  | done (xs) : Steps g 0 xs xs
  | one {n src next dst} : Move g next src → Steps g n next dst → Steps g (n+1) src dst

theorem clears_within_budget (g : Stream) (todo : List Cfg) :
    ∃ visits, visits ≤ weight todo ∧ Steps g visits todo [] := by
  induction todo using (actual_local_rank g).induction with
  | h now ih =>
    cases now with
    | nil => exact ⟨0,Nat.le_refl _,.done []⟩
    | cons a rest =>
      obtain ⟨next,paid⟩ := a.proof.can_unpack (g:=g)
      let edge : Move g (next++rest) (a::rest) := .visit paid
      obtain ⟨visits,fee,turns⟩ := ih _ edge
      have decrease := edge.pays
      exact ⟨visits+1,by omega,.one edge turns⟩

def QTy.erase : QTy → Ty
  | .num => .ground
  | .arr a b _ => .arr a.erase b.erase

noncomputable def typed_erasure {Γ m a n} (q : TypedQuote Γ m a n) (grade : Nat) :
    Native.Ask.Check grade (Γ.map QTy.erase) m a.erase := by
  have lookup : ∀ {E : List QTy} {i : Nat} {A : QTy}, E[i]? = some A → (E.map QTy.erase)[i]? = some A.erase :=
    fun {E i A} e => by rw [List.getElem?_map,e]; rfl
  induction q with
  | ret r => exact .ret (lookup r)
  | lam t ih => exact .lam ih
  | zero => exact .zero
  | succ s => exact .succ (lookup s)
  | call f x => exact .call (lookup f) (lookup x)
  | bind h t ih jh => exact .bind ih jh

theorem constructor_rank_from_syntax {Γ ρ m a n} (q : TypedQuote Γ m a n) (h : QEnv Γ ρ)
    (g : Stream) :
    ∃ (t : Dialogue) (p : Bill (.run m ρ) t n) (visits : Nat), Eval (.run m ρ) t ∧ (∀ x, Has x t → QVal a x) ∧
      visits ≤ n ∧ Steps g visits [certified p] [] := by
  obtain ⟨t,b,values⟩ := q.sound h
  obtain ⟨visits,length,path⟩ := clears_within_budget g [certified b]
  exact ⟨t,b,visits,b.readback,values,by simpa [weight,certified] using length,path⟩

#print axioms actual_local_rank
#print axioms clears_within_budget
#print axioms constructor_rank_from_syntax

end Aperture.Tier.GentzenTypedECompositional
