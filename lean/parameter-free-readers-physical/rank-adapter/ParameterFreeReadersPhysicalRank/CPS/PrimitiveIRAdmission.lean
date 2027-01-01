import ParameterFreeReadersPhysicalRank.CPS.DispatcherAnnotatedIR
import ParameterFreeReadersPhysical.CoreTyping

namespace ParameterFreeReaders.PhysicalPlacement
open Aperture.Graded.Port Aperture.Bridge
set_option autoImplicit false
set_option linter.unusedSimpArgs false
local infixr:55 " ⇒ " => Form.arr
local infixl:65 " @@" => IR.app

theorem memFindMark {p : PoolMark} {ctx : List PoolMark} (h : p∈ctx) :
    ∃ j, findMark p ctx=some j := by
  induction ctx with
  | nil=>contradiction
  | cons a as ih=>
    by_cases e : p=a
    · exact ⟨0,by simp [findMark,e]⟩
    · obtain ⟨j,hj⟩:=ih ((List.mem_cons.mp h).resolve_left e)
      exact ⟨j+1,by simp [findMark,e,Ne.symm e,hj]⟩

theorem ckVar {m n : Nat} {a : Form} {base : Bool} {ctx : List PoolMark} {i : Nat}
    (ha : GoalValid m n base a) (h : PoolMark.val i a∈ctx) :
    (IR.var i a).checkedCore true m n base ctx := ⟨ha,memFindMark h⟩

theorem prCheckedGoal {churchPhase : Bool} {m n : Nat} {base : Bool} {ctx : List PoolMark} {t : IR}
    (h : t.checkedCore churchPhase m n base ctx) : GoalValid m n base t.form := by
  cases t <;> exact h.1

theorem ckLam {m n : Nat} {ctx : List PoolMark} {i : Nat} {a : Form} {t : IR} {base : Bool}
    (ha : GoalValid m n base a)
    (ht : t.checkedCore true m n base (.val i a::ctx))
    (hm : base=true→a.plain ∧ t.form.plain) :
    (IR.lam i a t).checkedCore true m n base ctx :=
  ⟨ha.arr (prCheckedGoal ht) hm,by cases base <;> rfl,ha,ht⟩

theorem ckLamOrd {m n : Nat} {ctx : List PoolMark} {i : Nat} {a : Form} {t : IR}
    (ha : GoalValid m n false a)
    (ht : t.checkedCore true m n false (.val i a::ctx)) :
    (IR.lam i a t).checkedCore true m n false ctx :=
  ckLam ha ht (by simp)

theorem ckApp {m n : Nat} {ctx : List PoolMark} {f x : IR} {b : Form} {base : Bool}
    (hf : f.checkedCore true m n base ctx) (hx : x.checkedCore true m n base ctx)
    (he : f.form=.arr x.form b) : (f@@x).checkedCore true m n base ctx := by
  have hg : GoalValid m n base (.arr x.form b) := he ▸ prCheckedGoal hf
  have eq : (f@@x).form=b := by simp [IR.form,he]
  refine ⟨eq.symm ▸ hg.arrRight,?_⟩
  refine ⟨?_,hf,hx,?_⟩
  · rw [eq]
    cases base with
    | false=>rfl
    | true=>have hp:=hg.arrPlain.2; cases b <;> simp_all [Form.flat,Form.plain]
  · rw [eq]; exact he

theorem ckNumSpec {m n : Nat} {ctx : List PoolMark} {t : IR} {a : Form} {base : Bool}
    (ht : t.checkedCore true m n base ctx) (he : t.form=N) (ha : GoalValid m n base a)
    (hp : base=true→a.plain) :
    (IR.spec t a).checkedCore true m n base ctx := by
  have eq : (IR.spec t a).form=(a⇒a)⇒a⇒a := by simp [IR.form,he,N,Form.numeral,Form.body,Form.plug]
  have hA:=ha.self hp
  refine ⟨eq.symm ▸ hA.self (by intro h; simp [Form.plain,hp h]),?_⟩
  refine ⟨?_,ha,ht,?_,?_⟩
  · rw [eq]; cases base <;> rfl
  · rw [he]; exact ⟨_,rfl⟩
  · rw [he]; cases base with
    | false=>rfl
    | true=>simpa [N,Form.numeral,Form.flat] using hp rfl

theorem numGoal (m n : Nat) (base : Bool) : GoalValid m n base N := by
  cases base <;> simp [GoalValid,N,Form.numeral,Form.fits,Form.plain,Form.flat,Form.level]

theorem xGoal (m n : Nat) (base : Bool) : GoalValid m (n+1) base X := by
  cases base <;> simp [GoalValid,X,Form.fits,Form.plain,Form.flat,Form.level]

theorem numBodyChecked (m n d k : Nat) (ctx : List PoolMark)
    (hx : PoolMark.val (d+1) X∈ctx) (hf : PoolMark.val d (X⇒X)∈ctx) :
    (numIRBody d k).checkedCore true m (n+1) true ctx := by
  induction k with
  | zero=>exact ckVar (xGoal _ _ _) hx
  | succ k ih=>
    exact ckApp (b:=X) (ckVar ((xGoal m n true).plain rfl) hf) ih
      (by simp [IR.form,numBodyForm])

theorem numIRChecked (m n d k : Nat) (ctx : List PoolMark) :
    (numIR d k).checkedCore true m n false ctx := by
  refine ⟨numIRForm d k ▸ numGoal m n false, rfl,?_⟩
  apply ckLam ((xGoal m n true).plain rfl)
  · apply ckLam (xGoal m n true)
    · exact numBodyChecked m n d k _ (by simp) (by simp)
    · simp [numBodyForm,X,Form.plain]
  · simp [IR.form,numBodyForm,X,Form.plain]

theorem succIRChecked (m n d : Nat) (ctx : List PoolMark) :
    (succIR d).checkedCore true m n false ctx := by
  apply ckLamOrd (numGoal m n false)
  refine ⟨numGoal m n false,rfl,?_⟩
  apply ckLam ((xGoal m n true).plain rfl)
  · apply ckLam (xGoal m n true)
    · have hnum : (IR.var d N).checkedCore true m (n+1) true
          (.val (d+2) X::.val (d+1) (X⇒X)::(.val d N::ctx).map PoolMark.freeze) :=
          ckVar (numGoal _ _ _) (by simp [PoolMark.freeze,N,Form.numeral])
      have hf : (IR.var (d+1) (X⇒X)).checkedCore true m (n+1) true
          (.val (d+2) X::.val (d+1) (X⇒X)::(.val d N::ctx).map PoolMark.freeze) :=
          ckVar ((xGoal m n true).plain rfl) (by simp)
      have hx : (IR.var (d+2) X).checkedCore true m (n+1) true
          (.val (d+2) X::.val (d+1) (X⇒X)::(.val d N::ctx).map PoolMark.freeze) :=
          ckVar (xGoal m n true) (by simp)
      exact ckApp hf (ckApp (ckApp (ckNumSpec hnum rfl (xGoal m n true) (by simp [X,Form.plain])) hf rfl) hx rfl) rfl
    · simp [IR.form,X,Form.plain]
  · simp [IR.form,X,Form.plain]

theorem loopIRChecked {m n d : Nat} {a : Form} {ctx : List PoolMark}
    (ha : GoalValid m n false a)
    (hn : PoolMark.val d N∈ctx) (hz : PoolMark.val (d+1) a∈ctx)
    (hs : PoolMark.val (d+2) (N⇒a⇒a)∈ctx) :
    (loopIR a d).checkedCore true m n false ctx := by
  let Q:=N⇒a⇒a
  have hQ : GoalValid m n false Q := (numGoal _ _ _).arr ha.ordinary (by simp)
  have hcount := ckVar (numGoal m n false) hn
  have hbase := ckVar ha hz
  have hstep : (IR.lam (d+3) Q (.lam (d+4) N (.lam (d+5) a
    (.var (d+3) Q @@ (succIR (d+6) @@ .var (d+4) N) @@
      (.var (d+2) Q @@ .var (d+4) N @@ .var (d+5) a))))).checkedCore true m n false ctx := by
    apply ckLamOrd hQ
    apply ckLamOrd (numGoal _ _ _)
    apply ckLamOrd ha
    have hk : (IR.var (d+3) Q).checkedCore true m n false
        (.val (d+5) a::.val (d+4) N::.val (d+3) Q::ctx) := ckVar hQ (by simp)
    have hi : (IR.var (d+4) N).checkedCore true m n false
        (.val (d+5) a::.val (d+4) N::.val (d+3) Q::ctx) := ckVar (numGoal _ _ _) (by simp)
    have hacc : (IR.var (d+5) a).checkedCore true m n false
        (.val (d+5) a::.val (d+4) N::.val (d+3) Q::ctx) := ckVar ha (by simp)
    have hsf : (IR.var (d+2) Q).checkedCore true m n false
        (.val (d+5) a::.val (d+4) N::.val (d+3) Q::ctx) := ckVar hQ (by simp [Q,hs])
    exact ckApp (ckApp hk (ckApp (succIRChecked _ _ _ _) hi rfl) rfl) (ckApp (ckApp hsf hi rfl) hacc rfl) rfl
  have hzero : (IR.lam (d+3) N (.lam (d+4) a (.var (d+4) a))).checkedCore true m n false ctx := by
    apply ckLamOrd (numGoal _ _ _)
    apply ckLamOrd ha
    exact ckVar ha (by simp)
  have hsp := ckNumSpec hcount rfl hQ (by simp)
  have h1 := ckApp (b:=Q⇒Q) hsp hstep rfl
  have h2 := ckApp (b:=Q) h1 hzero rfl
  have h3 := ckApp (b:=a⇒a) h2 (numIRChecked m n (d+3) 0 ctx)
    (by simp [IR.form,Form.numeral,N,Form.body,Form.plug,numIRForm,Q])
  exact ckApp (b:=a) h3 hbase rfl

def IRArgsChecked {k : Nat} (m n : Nat) (ctx : List PoolMark) (xs : IRArg k) : Prop :=
  (∀ i d, (xs i d).form=N) ∧
  ∀ i d ctx', (∀ x∈ctx, x∈ctx') → (xs i d).checkedCore true m n false ctx'

theorem irStepArgsChecked {k m n : Nat} {ctx : List PoolMark} {xs : IRArg (k+1)}
    (h : IRArgsChecked m n ctx xs) (base d : Nat) :
    IRArgsChecked m n (.val (base+d+3) N::.val (base+d+2) N::.val (base+d+1) N::.val (base+d) N::ctx)
      (irStepArgs xs base d) := by
  constructor
  · intro i j
    refine Fin.cases ?_ (fun i=>Fin.cases ?_ ?_ i) i
    · rfl
    · rfl
    · intro i; exact h.1 _ _
  · intro i j ctx' inc
    refine Fin.cases ?_ (fun i=>Fin.cases ?_ ?_ i) i
    · exact ckVar (numGoal _ _ _) (inc _ (by simp))
    · exact ckVar (numGoal _ _ _) (inc _ (by simp))
    · intro i
      exact h.2 _ _ _ (fun x hx=>inc x (by simp [hx]))

theorem prIRChecked {k : Nat} (p : PR k) :
    ∀ m n ctx xs base d, IRArgsChecked m n ctx xs →
      (prIR p xs base d).checkedCore true m n false ctx := by
  induction p with
  | zero=>intros; exact numIRChecked _ _ _ _ _
  | succ=>intro m n ctx xs base d h; exact ckApp (succIRChecked _ _ _ _) (h.2 _ _ _ (fun _ hx=>hx)) (by rw [h.1]; rfl)
  | proj i=>intro m n ctx xs base d h; exact h.2 _ _ _ (fun _ hx=>hx)
  | comp f as ihf iha=>
    intro m n ctx xs base d h
    apply ihf
    refine ⟨fun i d=>prIRForm _ _ _ _ h.1,?_⟩
    intro i d ctx' inc
    exact iha i m n ctx' xs base d ⟨h.1,fun i d ctx'' inc' =>h.2 i d ctx'' (fun x hx=>inc' x (inc x hx))⟩
  | recN b s ihb ihs=>
    intro m n ctx xs base d h
    let D:=base+d
    let Q:=N⇒N⇒N
    have hN:=numGoal m n false
    have hQ : GoalValid m n false Q := hN.arr hN.ordinary (by simp)
    have hcount := h.2 0 d ctx (fun _ hx=>hx)
    have hbase := ihb m n (.val D N::ctx) (fun i k=>xs i.succ k) base (d+1)
      ⟨fun i d=>h.1 _ _,fun i d ctx' inc=>h.2 _ _ _ (fun x hx=>inc x (by simp [hx]))⟩
    have hstep : (IR.lam (D+2) N (.lam (D+3) N (prIR s (irStepArgs xs base d) (D+4) 0))).checkedCore true m n false
        (.val (D+1) N::.val D N::ctx) := by
      apply ckLamOrd hN
      apply ckLamOrd hN
      exact ihs m n _ _ _ _ (irStepArgsChecked h base d)
    have hloop : (loopIR N D).checkedCore true m n false (.val (D+2) Q::.val (D+1) N::.val D N::ctx) :=
      loopIRChecked hN (by simp) (by simp) (by simp [Q])
    have hsform : (IR.lam (D+2) N (.lam (D+3) N (prIR s (irStepArgs xs base d) (D+4) 0))).form=Q := by
      simp [IR.form,Q,prIRForm _ _ _ _ (irStepArgsChecked h base d).1]
    have hbform : (prIR b (fun i k=>xs i.succ k) base (d+1)).form=N :=
      prIRForm _ _ _ _ (fun i d=>h.1 _ _)
    have h1 := ckApp (b:=N) (ckLamOrd hQ hloop) hstep
      (by change Q⇒(loopIR N D).form = _; rw [loopIRForm,hsform])
    have h2 := ckApp (b:=N) (ckLamOrd hN h1) hbase
      (by change N⇒_ = _; rw [hbform]; rfl)
    exact ckApp (b:=N) (ckLamOrd hN h2) hcount
      (by simp [IR.form,h.1,loopIRForm])

#print axioms prIRChecked
end ParameterFreeReaders.PhysicalPlacement
