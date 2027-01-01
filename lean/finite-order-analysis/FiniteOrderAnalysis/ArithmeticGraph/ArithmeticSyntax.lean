import FiniteOrderAnalysis.ArithmeticGraph.BetaExtension
import ArithmeticCalculus.Scope

/-! A finite scoped arithmetic-only syntax, compiled into the actual
Stock Fm without a set quantifier. Its interpretation is exact in each
Henkin numerical quotient, not just in standard Nat. -/
namespace Aperture.Names.Mixed.Numerics.ArithmeticSyntax
open Z3Source Z3Source.Diagram Bridge Formula
noncomputable section
variable {B : Base}

inductive CT (n : Nat) where
  | var : Fin n → CT n
  | zero : CT n
  | succ : CT n → CT n
  | add : CT n → CT n → CT n
  | mul : CT n → CT n → CT n

def CT.ren {n m : Nat} (r : Fin n→Fin m) : CT n→CT m
  | .var i=>.var (r i)
  | .zero=>.zero
  | .succ t=>.succ (t.ren r)
  | .add t u=>.add (t.ren r) (u.ren r)
  | .mul t u=>.mul (t.ren r) (u.ren r)

def CT.wk {n : Nat} (t : CT n) : CT (n+1) := t.ren Fin.succ

def CT.raw {n : Nat} (xs : Terms n) : CT n→NumTm
  | .var i=>xs i
  | .zero=>.zero
  | .succ t=>.succ (t.raw xs)
  | .add t u=>.add (t.raw xs) (u.raw xs)
  | .mul t u=>.mul (t.raw xs) (u.raw xs)

def CT.value {n : Nat} (xs : Args B n) : CT n→Q B
  | .var i=>xs i
  | .zero=>0
  | .succ t=>S (t.value xs)
  | .add t u=>t.value xs+u.value xs
  | .mul t u=>t.value xs*u.value xs

theorem CT.renValue {n m : Nat} (t : CT n) (r : Fin n→Fin m) (xs : Args B m) :
    (t.ren r).value xs=t.value (xs ∘ r) := by
  induction t <;> simp_all [CT.ren,CT.value]

theorem CT.rawValue {n : Nat} (t : CT n) (xs : Terms n) :
    lit B (t.raw xs)=t.value (lit B ∘ xs) := by
  induction t <;> simp_all [CT.raw,CT.value,lit_next,literalAddExact,lit_mul]

theorem CT.assign {n : Nat} (t : CT n) (xs : Terms n) (r : Assign.Map) :
    Assign.num r.nv (t.raw xs)=t.raw (Assign.num r.nv ∘ xs) := by
  induction t <;> simp_all [CT.raw,Assign.num]

theorem CT.wf {n : Nat} (t : CT n) (xs : Terms n) (ctx : Ctx)
    (hc : ctx.allows .nat=true) (hxs : ∀ i, (xs i).wf ctx=true) :
    (t.raw xs).wf ctx=true := by
  induction t <;> simp_all [CT.raw,NumTm.wf]

inductive CF : Nat→Type where
  | bot {n} : CF n
  | eq {n} : CT n→CT n→CF n
  | neg {n} : CF n→CF n
  | imp {n} : CF n→CF n→CF n
  | conj {n} : CF n→CF n→CF n
  | ex {n} : CF (n+1)→CF n
  | all {n} : CF (n+1)→CF n

def pushRaw {n : Nat} (xs : Terms n) : Terms (n+1) :=
  terms (.var 0) (fun i=>(xs i).lift 0)

def CF.raw {n : Nat} (xs : Terms n) : CF n→Fm
  | .bot=>.bot
  | .eq t u=>.eqN (t.raw xs) (u.raw xs)
  | .neg f=>.neg (f.raw xs)
  | .imp f q=>.imp (f.raw xs) (q.raw xs)
  | .conj f q=>.and (f.raw xs) (q.raw xs)
  | .ex f=>.ex .nat (f.raw (pushRaw xs))
  | .all f=>.all .nat (f.raw (pushRaw xs))

def CF.holds {n : Nat} (xs : Args B n) : CF n→Prop
  | .bot=>False
  | .eq t u=>t.value xs=u.value xs
  | .neg f=>¬f.holds xs
  | .imp f q=>f.holds xs→q.holds xs
  | .conj f q=>f.holds xs ∧ q.holds xs
  | .ex f=>∃ x, f.holds (addArg x xs)
  | .all f=>∀ x, f.holds (addArg x xs)

theorem pushAssign {n : Nat} (xs : Terms n) (r : Assign.Map) :
    Assign.num (Assign.up r .nat).nv ∘ pushRaw xs =
      pushRaw (Assign.num r.nv ∘ xs) := by
  funext i
  cases i using Fin.cases with
  | zero=>rfl
  | succ i=>exact Assign.num_shift _ _

theorem CF.assign {n : Nat} (f : CF n) (xs : Terms n) (r : Assign.Map) :
    Assign.fm r (f.raw xs)=f.raw (Assign.num r.nv ∘ xs) := by
  induction f generalizing r with
  | bot=>rfl
  | eq t u=>simp [CF.raw,Fm.eqN,Assign.fm,Assign.tm,CT.assign]
  | neg f ih=>simp [CF.raw,Assign.fm,ih]
  | imp f g ih jh=>simp [CF.raw,Assign.fm,ih,jh]
  | conj f g ih jh=>simp [CF.raw,Assign.fm,ih,jh]
  | ex f ih=>simp [CF.raw,Assign.fm,ih,pushAssign]
  | all f ih=>simp [CF.raw,Assign.fm,ih,pushAssign]

theorem openRaw {n : Nat} (f : CF (n+1)) (xs : Terms n) (u : NumTm) :
    (f.raw (pushRaw xs)).subst .nat 0 (.num u)=f.raw (terms u xs) := by
  rw [←Assign.fm_pick (u:=.num u) (s:=.nat) rfl 0,CF.assign]
  have e : Assign.num (Assign.pick 0 (.num u)).nv ∘ pushRaw xs=terms u xs := by
    funext i
    cases i using Fin.cases with
    | zero=>rfl
    | succ i=>exact (Assign.num_pick 0 u _).trans (Assign.num_strip _ _)
  rw [e]

theorem CF.shape {n k : Nat} (hk : 2≤k) (f : CF n) (xs : Terms n) :
    Shape k (f.raw xs) := by
  induction f with
  | bot=>trivial
  | eq=>exact ⟨by change 0<k;omega,rfl,rfl⟩
  | neg _ ih=>exact ih _
  | imp _ _ ih jh=>exact ⟨ih _,jh _⟩
  | conj _ _ ih jh=>exact ⟨ih _,jh _⟩
  | ex _ ih=>exact ⟨by change 0<k;omega,ih _⟩
  | all _ ih=>exact ⟨by change 0<k;omega,ih _⟩

theorem CF.wf {n : Nat} (f : CF n) (xs : Terms n) (ctx : Ctx)
    (hc : ctx.allows .nat=true) (hxs : ∀ i, (xs i).wf ctx=true) :
    (f.raw xs).wf ctx=true := by
  induction f generalizing ctx with
  | bot=>rfl
  | eq t u=>simp [CF.raw,Fm.eqN,Fm.wf,Tm.has,Tm.wf,Tm.ty,hc,t.wf xs ctx hc hxs,u.wf xs ctx hc hxs]
  | neg f ih=>exact ih _ _ hc hxs
  | imp f q ih jh=>simp [CF.raw,Fm.wf,ih _ _ hc hxs,jh _ _ hc hxs]
  | conj f q ih jh=>simp [CF.raw,Fm.wf,ih _ _ hc hxs,jh _ _ hc hxs]
  | ex f ih | all f ih=>
    simp only [CF.raw,Fm.wf,hc,Bool.true_and]
    apply ih _ _ (by rwa [Ctx.allows_push])
    intro i
    cases i using Fin.cases with
    | zero=>simp [pushRaw,terms,NumTm.wf,Ctx.allows_push,hc,OpenWf.depth hc,under]
    | succ i=>simpa [pushRaw,terms] using Z3Source.OpenWf.lift_num (xs i) .nat 0 (hxs i)

theorem CF.truthExact {n : Nat} (f : CF n) (xs : Terms n) :
    B.table.truth (f.raw xs) ↔ f.holds (lit B ∘ xs) := by
  induction f with
  | bot=>
    change B.table.truth .bot ↔ False
    have l : (Ctx.empty B.level).length=B.level := by simp [Ctx.empty]
    exact ⟨fun h=>(B.table.laws l).zero h,False.elim⟩
  | eq t u=>
    change Equal B.table (t.raw xs) (u.raw xs) ↔ _
    rw [←lit_eq,CT.rawValue,CT.rawValue]
    rfl
  | neg f ih=>
    exact (Says.neg (fun _=>ih xs)) (CF.shape B.enough (.neg f) xs).ready
  | imp f q ih jh=>
    exact (Says.arr (fun _=>ih xs) (fun _=>jh xs)) (CF.shape B.enough (.imp f q) xs).ready
  | conj f q ih jh=>
    exact (Says.conj (fun _=>ih xs) (fun _=>jh xs)) (CF.shape B.enough (.conj f q) xs).ready
  | ex f ih=>
    have h := Says.someN (M:=B.table) (x:=f.raw (pushRaw xs))
      (F:=fun u=>f.holds (addArg (lit B u) (lit B ∘ xs)))
      (fun u _=>by rw [openRaw,ih,liftArgs])
    refine (h (CF.shape B.enough (.ex f) xs).ready).trans ?_
    constructor
    · rintro ⟨u,h⟩; exact ⟨lit B u,h⟩
    · rintro ⟨u,h⟩; exact ⟨Numerics.raw u,by rwa [lit_raw]⟩
  | all f ih=>
    have h := Says.everyN (M:=B.table) (x:=f.raw (pushRaw xs))
      (F:=fun u=>f.holds (addArg (lit B u) (lit B ∘ xs)))
      (fun u _=>by rw [openRaw,ih,liftArgs])
    refine (h (CF.shape B.enough (.all f) xs).ready).trans ?_
    constructor
    · intro h u; simpa only [lit_raw] using h (Numerics.raw u)
    · intro h u; exact h (lit B u)

#print axioms CF.wf
#print axioms CF.truthExact
end
end Aperture.Names.Mixed.Numerics.ArithmeticSyntax
