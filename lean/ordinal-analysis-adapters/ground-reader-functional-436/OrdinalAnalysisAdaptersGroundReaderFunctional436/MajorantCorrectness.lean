import OrdinalAnalysisAdaptersGroundReaderFunctional436.RelativeMajorization
/-! Exact numerical and oracle-locality theorem for syntax-directed
majorization of the actual ground RPR terms. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false
namespace Ground.RelativeFrontend
open Aperture.Bridge Aperture.Batch Ground.Small.Op

def Controls {n : Nat} (p : RPR n) (g : Oracle) : Prop :=
  ∀ (f h : Oracle), (∀ k,f k≤g k)→∀ (B : Nat) (xs : Fin n→Nat),
    (∀ i,xs i≤B)→
    p.eval f xs≤val (majorize p) g B ∧
    ((∀ k≤val (majorize p) g B,f k=h k)→p.eval f xs=p.eval h xs)

theorem argMajorCovers {n : Nat} (q : Fin n→RTerm) (g : Oracle) (B : Nat) (i : Fin n) :
    val (q i) g B≤val (argMajor q) g B := by
  rw [argMajorExact]
  have h:=termSumLe n q g B i
  omega

theorem majorControls {n : Nat} (p : RPR n) (g : Oracle) (hg : Increasing g) :
    Controls p g := by
  induction p with
  | zero=>
    intro f h fg B xs hx
    constructor
    · exact Nat.zero_le _
    · intro _; rfl
  | succ=>
    intro f h fg B xs hx
    constructor
    · change xs 0+1≤B+1
      have := hx 0
      omega
    · intro _; rfl
  | proj i=>
    intro f h fg B xs hx
    exact ⟨hx i,fun _=>rfl⟩
  | ask=>
    intro f h fg B xs hx
    rw [majorAskExact]
    change (f (xs 0)≤B+g B) ∧ ((∀ k≤B+g B,f k=h k)→f (xs 0)=h (xs 0))
    have le:=hg _ _ (hx 0)
    have bf:=fg (xs 0)
    constructor
    · omega
    · intro same; exact same (xs 0) (by have := hx 0; omega)
  | comp a bs ih is=>
    intro f h fg B xs hx
    rw [majorCompExact]
    let A:=val (argMajor (fun i=>majorize (bs i))) g B
    have child (i) := is i f h fg B xs hx
    have le (i) : (bs i).eval f xs≤A :=
      Nat.le_trans (child i).1 (argMajorCovers (fun i=>majorize (bs i)) g B i)
    have pa:=ih f h fg A (fun i=>(bs i).eval f xs) le
    change a.eval f (fun i=>(bs i).eval f xs)≤val (majorize a) g A ∧
      ((∀ k≤val (majorize a) g A,f k=h k)→
        a.eval f (fun i=>(bs i).eval f xs)=a.eval h (fun i=>(bs i).eval h xs))
    refine ⟨pa.1,fun same=>?_⟩
    have eq : (fun i=>(bs i).eval f xs)=(fun i=>(bs i).eval h xs) := by
      funext i
      apply (child i).2
      intro k hk
      exact same k (Nat.le_trans hk (Nat.le_trans (argMajorCovers (fun i=>majorize (bs i)) g B i) (majorInflate a g A)))
    rw [←eq]
    exact pa.2 same
  | @recN l b s ih jh=>
    intro f h fg B xs hx
    rw [majorRecExact]
    let R : Fin l→Nat := fun i=>xs i.succ
    let F (n : Nat) := Nat.rec (motive:=fun _=>Nat) (b.eval f R) (fun i a=>s.eval f (cons a (cons i R))) n
    let H (n : Nat) := Nat.rec (motive:=fun _=>Nat) (b.eval h R) (fun i a=>s.eval h (cons a (cons i R))) n
    let M:=iterate (val (majorize s) g) (val (majorize b) g B)
    have infl (n : Nat) : B≤M n :=
      Nat.le_trans (majorInflate b g B) (iterateInflate _ (majorInflate s g) _ _)
    have mono (i j : Nat) (hij:i≤j) : M i≤M j :=
      iterateCountMono _ (majorInflate s g) _ _ _ hij
    have aux : ∀ n≤B,F n≤M n ∧ ((∀ k≤M n,f k=h k)→F n=H n) := by
      intro n
      induction n with
      | zero=>
        intro _
        exact ih f h fg B R (fun i=>hx i.succ)
      | succ n indd=>
        intro hn
        have prev:=indd (by omega)
        let input:=cons (F n) (cons n R)
        have bound : ∀ i,input i≤M n := by
          intro i
          refine Fin.cases ?_ (fun i=>Fin.cases ?_ (fun j=>?_) i) i
          · exact prev.1
          · change n≤M n
            have v:=infl n
            omega
          · exact Nat.le_trans (hx j.succ) (infl n)
        have step:=jh f h fg (M n) input bound
        change s.eval f input≤val (majorize s) g (M n) ∧
          ((∀ k≤val (majorize s) g (M n),f k=h k)→
            s.eval f input=s.eval h (cons (H n) (cons n R)))
        refine ⟨step.1,fun same=>?_⟩
        have eq:=prev.2 (fun k hk=>same k (Nat.le_trans hk (majorInflate s g (M n))))
        have hr:=step.2 same
        rw [hr]
        simp [input,eq]
    change F (xs 0)≤M B ∧ ((∀ k≤M B,f k=h k)→F (xs 0)=H (xs 0))
    have a:=aux (xs 0) (hx 0)
    refine ⟨Nat.le_trans a.1 (mono _ _ (hx 0)),fun same=>?_⟩
    exact a.2 (fun k hk=>same k (Nat.le_trans hk (mono _ _ (hx 0))))

theorem majorBound {n : Nat} (p : RPR n) (g f : Oracle) (hg : Increasing g)
    (fg : ∀ k,f k≤g k) (B : Nat) (xs : Fin n→Nat) (hx : ∀ i,xs i≤B) :
    p.eval f xs≤val (majorize p) g B :=
  (majorControls p g hg f f fg B xs hx).1

theorem majorLocality {n : Nat} (p : RPR n) (g f h : Oracle) (hg : Increasing g)
    (fg : ∀ k,f k≤g k) (B : Nat) (xs : Fin n→Nat) (hx : ∀ i,xs i≤B)
    (same : ∀ k≤val (majorize p) g B,f k=h k) :
    p.eval f xs=p.eval h xs :=
  (majorControls p g hg f h fg B xs hx).2 same

#print axioms majorControls
#print axioms majorBound
#print axioms majorLocality
end Ground.RelativeFrontend
