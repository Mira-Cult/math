import PALogic.PATrace
import PALogic.DerivationBuilders
import ArithmeticCoding.Primitive

/-! Ordinary first-order arithmetic representation of concrete
primitive-recursive graph descriptions. Reuses the original PA
formula syntax and its already proved finite Gödel beta encoding. -/
set_option autoImplicit false
set_option warningAsError true
namespace PALogic.PRRepresentation
open Spec.PA Spec.TraceEncoding PATrace PAControls Aperture.Bridge

/-- A representation allows any actual argument and output terms. -/
def Represents {n : Nat} (f : (Fin n→Nat)→Nat) : Prop :=
  ∀ (ts : Fin n→Term) (out : Term), ∃ p : Form, ∀ env,
    p.holds env ↔ f (fun i => (ts i).eval env) = out.eval env

def bound {n : Nat} (ts : Fin n→Term) (out : Term) : Nat :=
  freshVar (11 :: out.vars ++ (List.ofFn ts).flatMap Term.vars)

theorem boundOut {n : Nat} (ts : Fin n→Term) (out : Term) :
    ∀ x ∈ out.vars, x < bound ts out := by
  intro x hx
  unfold bound freshVar
  have le := le_maxVar (vs := 11 :: out.vars ++ (List.ofFn ts).flatMap Term.vars)
    (v:=x) (by simp [hx])
  omega

theorem boundArg {n : Nat} (ts : Fin n→Term) (out : Term) (i : Fin n) :
    ∀ x ∈ (ts i).vars, x < bound ts out := by
  intro x hx
  unfold bound freshVar
  have hm : x∈(List.ofFn ts).flatMap Term.vars := by
    apply List.mem_flatMap.mpr
    refine ⟨ts i,?_ ,hx⟩
    simp
  have le := le_maxVar (vs := 11 :: out.vars ++ (List.ofFn ts).flatMap Term.vars)
    (v:=x) (by simp [hm])
  omega

theorem boundEleven {n : Nat} (ts : Fin n→Term) (out : Term) : 11 < bound ts out := by
  unfold bound freshVar
  have le := le_maxVar (vs := 11 :: out.vars ++ (List.ofFn ts).flatMap Term.vars)
    (v:=11) (by simp)
  omega

def quantify (lo : Nat) : Nat → Form → Form
  | 0,p => p
  | m+1,p => .ex lo (quantify (lo+1) m p)

def assign {m : Nat} (env : Env) (lo : Nat) (vs : Fin m→Nat) : Env :=
  fun x => if h : lo≤x ∧ x<lo+m then vs ⟨x-lo,by omega⟩ else env x

theorem assignZero (env : Env) (lo : Nat) (vs : Fin 0→Nat) : assign env lo vs=env := by
  funext x
  unfold assign
  split <;> omega

theorem assignSucc {m : Nat} (env : Env) (lo : Nat) (v : Nat) (vs : Fin m→Nat) :
    assign (env.update lo v) (lo+1) vs = assign env lo (cons v vs) := by
  funext x
  by_cases h : x=lo
  · subst x
    simp [assign,Env.update,cons,show ¬lo+1≤lo by omega]
  · by_cases h' : lo+1≤x ∧ x<lo+1+m
    · have h'' : lo≤x ∧ x<lo+(m+1) := by omega
      unfold assign
      rw [dite_eq_left h',dite_eq_left h'']
      have idx : (⟨x-lo,by omega⟩ : Fin (m+1))=(⟨x-(lo+1),by omega⟩ : Fin m).succ := by
        apply Fin.ext
        simp
        omega
      rw [idx]
      rfl
    · have h'' : ¬ (lo≤x ∧ x<lo+(m+1)) := by omega
      simp [assign,h',h'',Env.update,h]

theorem quantifyExact (m lo : Nat) (p : Form) (env : Env) :
    (quantify lo m p).holds env ↔ ∃ vs : Fin m→Nat, p.holds (assign env lo vs) := by
  induction m generalizing lo env with
  | zero =>
    simp only [quantify,assignZero]
    exact ⟨fun h => ⟨Fin.elim0,h⟩,fun ⟨_,h⟩ => h⟩
  | succ m ih =>
    rw [quantify,ex_holds]
    simp only [ih]
    constructor
    · rintro ⟨v,vs,h⟩
      exact ⟨cons v vs,by simpa only [assignSucc] using h⟩
    · rintro ⟨vs,h⟩
      refine ⟨vs 0,fun i => vs i.succ,?_⟩
      rw [assignSucc]
      have eq : cons (vs 0) (fun i => vs i.succ)=vs := by
        funext i; exact Fin.cases rfl (fun _ => rfl) i
      rwa [eq]

theorem readAssign {m : Nat} (env : Env) (lo : Nat) (vs : Fin m→Nat) (i : Fin m) :
    (Term.var (lo+i.val)).eval (assign env lo vs)=vs i := by
  simp only [Term.eval,assign]
  have h : lo≤lo+i.val ∧ lo+i.val<lo+m := by omega
  rw [dite_eq_left h]
  congr
  omega

theorem evalAssign {m : Nat} (env : Env) (lo : Nat) (vs : Fin m→Nat) (t : Term)
    (lt : ∀ x∈t.vars, x<lo) : t.eval (assign env lo vs)=t.eval env := by
  induction t with
  | var x =>
    have h := lt x (by simp [Term.vars])
    simp [Term.eval,assign,show ¬lo≤x by omega]
  | zero => rfl
  | succ t ih => simp [Term.eval,ih (by simpa [Term.vars] using lt)]
  | add t u ih jh =>
    simp [Term.vars] at lt
    simp [Term.eval,ih (fun x h => lt x (.inl h)),jh (fun x h => lt x (.inr h))]
  | mul t u ih jh =>
    simp [Term.vars] at lt
    simp [Term.eval,ih (fun x h => lt x (.inl h)),jh (fun x h => lt x (.inr h))]

def valueSeq {n : Nat} (base : (Fin n→Nat)→Nat) (step : (Fin (n+2)→Nat)→Nat)
    (xs : Fin n→Nat) (i : Nat) : Nat :=
  Nat.rec (base xs) (fun j a => step (cons a (cons j xs))) i

theorem betaRecExact {n : Nat} (base : (Fin n→Nat)→Nat) (step : (Fin (n+2)→Nat)→Nat)
    (xs : Fin n→Nat) (N y : Nat) :
    (∃ b c, betaSlot b c 0 (base xs) ∧
      (∀ i<N, ∃ u v, betaSlot b c i u ∧ betaSlot b c (i+1) v ∧ step (cons u (cons i xs))=v) ∧
      betaSlot b c N y) ↔ valueSeq base step xs N=y := by
  constructor
  · rintro ⟨b,c,start,advance,last⟩
    have uniq {i a b' : Nat} (h : betaSlot b c i a) (h' : betaSlot b c i b') : a=b' :=
      ((betaSlot_exact _ _ _ _).mp h).trans ((betaSlot_exact _ _ _ _).mp h').symm
    have beta : ∀ i≤N, betaSlot b c i (valueSeq base step xs i) := by
      intro i
      induction i with
      | zero => intro _; exact start
      | succ i ih =>
        intro hi
        obtain ⟨u,v,hu,hv,eq⟩ := advance i (by omega)
        have e := uniq hu (ih (by omega))
        subst u
        change betaSlot b c (i+1) (step (cons (valueSeq base step xs i) (cons i xs)))
        rwa [eq]
    exact uniq (beta N (Nat.le_refl _)) last
  · intro eq
    obtain ⟨b,c,h⟩ := finiteBeta (valueSeq base step xs) N
    refine ⟨b,c,h 0 (Nat.zero_le _),?_ ,eq ▸ h N (Nat.le_refl _)⟩
    intro i hi
    exact ⟨_,_,h i (by omega),h (i+1) (by omega),rfl⟩

def RepresentsBy {n : Nat} (f : (Fin n→Nat)→Nat) (c : (Fin n→Term)→Term→Form) : Prop :=
  ∀ ts out env, (c ts out).holds env ↔ f (fun i => (ts i).eval env)=out.eval env

def compSyntax {n m : Nat} (cf : (Fin m→Term)→Term→Form)
    (cg : Fin m→(Fin n→Term)→Term→Form) (ts : Fin n→Term) (out : Term) : Form :=
  let lo := bound ts out
  let zs : Fin m→Term := fun i=>.var (lo+i.val)
  quantify lo m (.and (conjList (List.ofFn fun i=>cg i ts (zs i))) (cf zs out))

def recSyntax {n : Nat} (cb : (Fin n→Term)→Term→Form) (cs : (Fin (n+2)→Term)→Term→Form)
    (ts : Fin (n+1)→Term) (out : Term) : Form :=
  let lo := bound ts out
  let B := lo+0
  let C := lo+1
  let I := lo+2
  let U := lo+3
  let V := lo+4
  let rest : Fin n→Term := fun i=>ts i.succ
  let stepArgs : Fin (n+2)→Term := Fin.cases (.var U) (Fin.cases (.var I) rest)
  let pb := cb rest (.var U)
  let ps := cs stepArgs (.var V)
  let beta0 := betaForm (.var B) (.var C) .zero (.var U)
  let betaI := betaForm (.var B) (.var C) (.var I) (.var U)
  let betaNext := betaForm (.var B) (.var C) (.succ (.var I)) (.var V)
  let init := Form.ex U (.and beta0 pb)
  let move := Form.bAll I (ts 0) (.ex U (.ex V (.and betaI (.and betaNext ps))))
  let last := Form.ex I (.ex U (.and (.eq (.var I) (ts 0)) (.and betaI (.eq (.var U) out))))
  .ex B (.ex C (.and init (.and move last)))

theorem compCorrect {n m : Nat} {f : (Fin m→Nat)→Nat}
    {g : Fin m→(Fin n→Nat)→Nat} {cf : (Fin m→Term)→Term→Form} {cg : Fin m→(Fin n→Term)→Term→Form}
    (rf : RepresentsBy f cf) (rg : ∀ i, RepresentsBy (g i) (cg i)) :
    RepresentsBy (fun xs => f (fun i => g i xs)) (compSyntax cf cg) := by
  intro ts out env
  let lo := bound ts out
  let zs : Fin m→Term := fun i => .var (lo+i.val)
  let P := cf zs out
  have HP := rf zs out
  let Q (i : Fin m) := cg i ts (zs i)
  have HQ (i : Fin m) := rg i ts (zs i)
  change (quantify lo m (.and (conjList (List.ofFn Q)) P)).holds env ↔ _
  rw [quantifyExact]
  simp only [and_holds,conjList_holds]
  constructor
  · rintro ⟨vs,hqs,hp⟩
    have vals : ∀ i, g i (fun j => (ts j).eval env)=vs i := by
      intro i
      have h := (HQ i _).mp (hqs (Q i) (by simp))
      simpa only [zs,readAssign,evalAssign env lo vs _ (boundArg ts out _)] using h
    have eq := (HP _).mp hp
    simp only [zs,readAssign,evalAssign env lo vs _ (boundOut ts out)] at eq
    rwa [funext vals]
  · intro h
    let vs : Fin m→Nat := fun i => g i (fun j => (ts j).eval env)
    refine ⟨vs,?_ ,?_⟩
    · intro q hq
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
      apply (HQ i _).mpr
      simp only [zs,readAssign,evalAssign env lo vs _ (boundArg ts out _),vs]
    · apply (HP _).mpr
      simpa only [zs,readAssign,evalAssign env lo vs _ (boundOut ts out),vs] using h

theorem recCorrect {n : Nat} {base : (Fin n→Nat)→Nat} {step : (Fin (n+2)→Nat)→Nat}
    {cb : (Fin n→Term)→Term→Form} {cs : (Fin (n+2)→Term)→Term→Form}
    (rb : RepresentsBy base cb) (rs : RepresentsBy step cs) :
    RepresentsBy (fun ts => valueSeq base step (fun i => ts i.succ) (ts 0)) (recSyntax cb cs) := by
  intro ts out env
  let lo := bound ts out
  let B := lo+0
  let C := lo+1
  let I := lo+2
  let U := lo+3
  let V := lo+4
  let rest : Fin n→Term := fun i => ts i.succ
  let stepArgs : Fin (n+2)→Term :=
    Fin.cases (.var U) (Fin.cases (.var I) rest)
  let pb := cb rest (.var U)
  let ps := cs stepArgs (.var V)
  have hb := rb rest (.var U)
  have hs := rs stepArgs (.var V)
  let beta0 := betaForm (.var B) (.var C) .zero (.var U)
  let betaI := betaForm (.var B) (.var C) (.var I) (.var U)
  let betaNext := betaForm (.var B) (.var C) (.succ (.var I)) (.var V)
  let init := Form.ex U (.and beta0 pb)
  let move := Form.bAll I (ts 0) (.ex U (.ex V (.and betaI (.and betaNext ps))))
  let last := Form.ex I (.ex U (.and (.eq (.var I) (ts 0)) (.and betaI (.eq (.var U) out))))
  have orig (e : Env) (j : Fin (n+1)) (k v : Nat) :
      (ts j).eval (e.update (lo+k) v)=(ts j).eval e :=
    eval_update_of_vars_lt e _ lo _ _ (boundArg ts out j) (by omega)
  have origOut (e : Env) (k v : Nat) :
      out.eval (e.update (lo+k) v)=out.eval e :=
    eval_update_of_vars_lt e _ lo _ _ (boundOut ts out) (by omega)
  have lo11 : 11<lo := boundEleven ts out
  have initSpec (e : Env) : init.holds e ↔ betaSlot (e B) (e C) 0 (base (fun j => (rest j).eval e)) := by
    simp only [init,ex_holds,and_holds,pb,hb,beta0]
    have be (u : Nat) : (betaForm (.var B) (.var C) .zero (.var U)).holds (e.update U u) ↔ betaSlot (e B) (e C) 0 u := by
      rw [betaForm_exact]; · simp [Term.eval,Env.update,B,C,U]
      all_goals (simp [Term.vars,B,C,U]; try omega)
    simp only [be,rest,Term.eval,show ∀ (u : Nat) (j : Fin n), (ts j.succ).eval (e.update U u)=(ts j.succ).eval e by intros; exact orig _ _ _ _,Env.update,ite_true]
    constructor
    · rintro ⟨u,hu,rfl⟩; exact hu
    · intro h; exact ⟨_,h,rfl⟩
  have moveSpec (e : Env) : move.holds e ↔ ∀ i<(ts 0).eval e,
      ∃ u v, betaSlot (e B) (e C) i u ∧ betaSlot (e B) (e C) (i+1) v ∧
      step (cons u (cons i (fun j => (rest j).eval e)))=v := by
    dsimp only [move]
    rw [bAll_holds]
    · apply forall_congr' fun i => imp_congr_right fun _ => ?_
      simp only [ex_holds,and_holds,ps,hs,betaI,betaNext]
      have h1 (u v : Nat) : (betaForm (.var B) (.var C) (.var I) (.var U)).holds (((e.update I i).update U u).update V v) ↔ betaSlot (e B) (e C) i u := by
        rw [betaForm_exact]; · simp [Term.eval,Env.update,B,C,I,U,V]
        all_goals (simp [Term.vars,B,C,I,U]; try omega)
      have h2 (u v : Nat) : (betaForm (.var B) (.var C) (.succ (.var I)) (.var V)).holds (((e.update I i).update U u).update V v) ↔ betaSlot (e B) (e C) (i+1) v := by
        rw [betaForm_exact]; · simp [Term.eval,Env.update,B,C,I,U,V]
        all_goals (simp [Term.vars,B,C,I,V]; try omega)
      have args (u v : Nat) :
          (fun j => (stepArgs j).eval (((e.update I i).update U u).update V v)) =
          cons u (cons i (fun j => (rest j).eval e)) := by
        funext j
        refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) j
        · simp [stepArgs,cons,Term.eval,Env.update,I,U,V]
        · change (Term.var I).eval (((e.update I i).update U u).update V v)=i
          simp [Term.eval,Env.update,I,U,V]
        · simp only [stepArgs,cons,Fin.cases_succ,rest]
          rw [show (ts k.succ).eval (((e.update I i).update U u).update V v)=(ts k.succ).eval e by
            rw [orig _ _ 4 _,orig _ _ 3 _,orig _ _ 2 _]]
      simp only [h1,h2,args,Term.eval,Env.update,ite_true]
    · intro hm
      have lt := boundArg ts out 0 I hm
      dsimp [I] at lt
      omega
  have endSpec (e : Env) : last.holds e ↔ betaSlot (e B) (e C) ((ts 0).eval e) (out.eval e) := by
    simp only [last,ex_holds,and_holds,betaI]
    have h1 (i u : Nat) : (betaForm (.var B) (.var C) (.var I) (.var U)).holds ((e.update I i).update U u) ↔ betaSlot (e B) (e C) i u := by
      rw [betaForm_exact]; · simp [Term.eval,Env.update,B,C,I,U]
      all_goals (simp [Term.vars,B,C,I,U]; try omega)
    have hx (i u : Nat) : (.eq (.var I) (ts 0) : Form).holds ((e.update I i).update U u) ↔ i=(ts 0).eval e := by
      change (Term.var I).eval ((e.update I i).update U u)=(ts 0).eval ((e.update I i).update U u) ↔ _
      rw [orig _ _ 3 _,orig _ _ 2 _]
      simp [Term.eval,Env.update,I,U]
    have hy (i u : Nat) : (.eq (.var U) out : Form).holds ((e.update I i).update U u) ↔ u=out.eval e := by
      change (Term.var U).eval ((e.update I i).update U u)=out.eval ((e.update I i).update U u) ↔ _
      rw [origOut _ 3 _,origOut _ 2 _]
      simp [Term.eval,Env.update,U]
    simp only [h1,hx,hy]
    constructor
    · rintro ⟨i,u,rfl,h,rfl⟩; exact h
    · intro h; exact ⟨_,_,rfl,h,rfl⟩
  change (Form.ex B (.ex C (.and init (.and move last)))).holds env ↔ _
  simp only [ex_holds,and_holds,initSpec,moveSpec,endSpec,rest]
  have xs (b c : Nat) (j : Fin (n+1)) : (ts j).eval ((env.update B b).update C c)=(ts j).eval env := by
    rw [orig _ _ 1 _,orig _ _ 0 _]
  have ys (b c : Nat) : out.eval ((env.update B b).update C c)=out.eval env := by
    rw [origOut _ 1 _,origOut _ 0 _]
  simp only [xs,ys,Env.update,B,C,show lo+0≠lo+1 by omega,ite_false,ite_true]
  exact betaRecExact base step _ _ _



def compile : {n : Nat} → PR n → (Fin n→Term)→Term→Form
  | _,.zero,_,out => .eq .zero out
  | _,.succ,ts,out => .eq (.succ (ts 0)) out
  | _,.proj i,ts,out => .eq (ts i) out
  | _,.comp f args,ts,out => compSyntax (compile f) (fun i=>compile (args i)) ts out
  | _,.recN base step,ts,out => recSyntax (compile base) (compile step) ts out

theorem compileCorrect {n : Nat} (p : PR n) : RepresentsBy p.eval (compile p) := by
  induction p with
  | zero => intro ts out env; rfl
  | succ => intro ts out env; rfl
  | proj i => intro ts out env; rfl
  | comp f args ih jh => exact compCorrect ih jh
  | recN base step ih jh => exact recCorrect ih jh

/-- Recover the earlier existential interface by selecting any supplied
representations. The executable compiler itself does not use choice. -/
theorem representsComp {n m : Nat} {f : (Fin m→Nat)→Nat}
    {g : Fin m→(Fin n→Nat)→Nat} (rf : Represents f) (rg : ∀ i, Represents (g i)) :
    Represents (fun xs => f (fun i => g i xs)) := by
  let cf t u := Classical.choose (rf t u)
  let cg i t u := Classical.choose (rg i t u)
  have hf : RepresentsBy f cf := fun t u=>Classical.choose_spec (rf t u)
  have hg (i : Fin m) : RepresentsBy (g i) (cg i) := fun t u=>Classical.choose_spec (rg i t u)
  exact fun ts out=>⟨compSyntax cf cg ts out,compCorrect hf hg ts out⟩

theorem representsRec {n : Nat} {base : (Fin n→Nat)→Nat} {step : (Fin (n+2)→Nat)→Nat}
    (rb : Represents base) (rs : Represents step) :
    Represents (fun ts => valueSeq base step (fun i => ts i.succ) (ts 0)) := by
  let cb t u := Classical.choose (rb t u)
  let cs t u := Classical.choose (rs t u)
  have hb : RepresentsBy base cb := fun t u=>Classical.choose_spec (rb t u)
  have hs : RepresentsBy step cs := fun t u=>Classical.choose_spec (rs t u)
  exact fun ts out=>⟨recSyntax cb cs ts out,recCorrect hb hs ts out⟩

theorem allPR {n : Nat} (p : PR n) : Represents p.eval :=
  fun ts out=>⟨compile p ts out,compileCorrect p ts out⟩

#print axioms representsComp
#print axioms betaRecExact
#print axioms compileCorrect
#print axioms allPR
end PALogic.PRRepresentation
