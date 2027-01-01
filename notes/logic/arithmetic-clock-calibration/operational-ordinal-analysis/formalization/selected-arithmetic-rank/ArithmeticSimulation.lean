import ArithmeticRelationBase
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 12000000
set_option linter.unusedTactic false
namespace SelectedArithmetic
set_option allowUnsafeReducibility true
attribute [local reducible] V
open Aperture Aperture.Tree Aperture.InfinitaryTyped
open Aperture.Pure.Oracle (Data Dialogue Has Eval Job initial hasJoin)

theorem advanceInv {h x:Data}{n:Nat}{t:Dialogue}(ev:Eval (.advance h n x) t):
 ∃ u f,Eval (.invoke h (.num n)) u ∧
   (∀ y,Has y u→Eval (.invoke y x) (f y)) ∧ t=Aperture.Pure.Oracle.join u f := by
 cases ev with
 | advance e1 e2=>exact ⟨_,_,e1,e2,rfl⟩

theorem iterRel {e:Nat→Nat→Nat}{a:STy}{z h:Data}{Z:Value a}{H:Value (.arr .ground (.arr a a))}
 (hz:Rel e a z Z)(hh:Rel e (.arr .ground (.arr a a)) h H)(n:Nat)
 {t:Dialogue}(r:Eval (.iter z h n) t)(k:Data→List Nat→Tree)(κ:Cont a)
 (hk:∀ x,Has x t→∀ v,Rel e a x v→∀ q,k x q≼κ v)(p:List Nat):
 replay e t p k≼iterSem Z H n κ:=by
 induction n generalizing t k κ p with
 | zero=>cases r; exact hk z .here Z hz p
 | succ n ih=>
   cases r with
   | step r1 r2=>
     rw [replayJoin,iterSem]
     apply ih r1
     intro x hxt v hx q
     obtain ⟨u,f,ev1,ev2,eq⟩:=advanceInv (r2 x hxt)
     rw [eq,replayJoin]
     apply hh (.num n) .leaf ⟨n,rfl⟩ _ ev1
     intro g hg G hG q'
     apply hG x v hx _ (ev2 g hg)
     intro y hy w hw s
     exact hk y (hasJoin hxt (eq.symm ▸ hasJoin hg hy)) w hw s

theorem compileSound {g Γ m a}(d:Check g Γ m a)(hs:simpleOnly d=true)
 {e:Nat→Nat→Nat}{ρ : Aperture.Pure.Oracle.Env}{η : Env (VCtx Γ)}
 (h:GoodEnv e Γ ρ η){t:Dialogue}(r:Eval (.run m ρ) t)
 (k:Data→List Nat→Tree)(κ:Cont a)
 (hk:∀ x,Has x t→∀ v,Rel e a x v→∀ q,k x q≼κ v)(p:List Nat):
 replay e t p k≼(compile d hs).eval η κ:=by
 induction d generalizing ρ t k p with
 | ret f=>
   cases r
   rw [show compile (.ret f) hs=pureT (.var (lookup f)) from rfl,pureEval]
   exact hk _ .here _ (h f) p
 | zero=>
   cases r
   change k (.num 0) p≼κ .leaf
   exact hk _ .here _ ⟨0,rfl⟩ p
 | succ f=>
   cases r
   change k (.num _) p≼κ .leaf
   exact hk _ .here _ ⟨_,rfl⟩ p
 | lam d ih=>
   cases r
   have hs' : simpleOnly d=true := hs
   rw [show compile (.lam d) hs=pureT (.lam (compile d hs')) from rfl]
   simp only [pureT,Term.eval,Env.cons,weakenEval]
   change k (.clos _ ρ) p≼κ (fun v=>(compile d hs').eval (η.cons v))
   apply hk _ .here _ _ p
   intro x v hx t ev
   cases ev with
   | beta ev=>exact ih hs' (envExtend h hx) ev
 | call f a=>
   cases r with
   | call ev=>
     exact (h f) _ _ (h a) _ ev k κ hk p
 | bind d1 d2 ih jh=>
   have hss:(simpleOnly d1=true) ∧ (simpleOnly d2=true):=by
     simpa [simpleOnly,Bool.and_eq_true] using hs
   cases r with
   | bind ev1 ev2=>
     rw [replayJoin]
     rw [show compile (.bind d1 d2) hs=bindT (compile d1 hss.1) (compile d2 hss.2) from rfl,bindEval]
     apply ih hss.1 h ev1
     intro x hx v hv q
     apply jh hss.2 (envExtend h hv) (ev2 x hx)
     intro y hy w hw s
     exact hk y (hasJoin hx hy) w hw s
 | recN z h' n=>
   cases r with
   | recN eq ev=>
     rw [show compile (.recN z h' n) hs=choiceT (iterT (.var (lookup z)) (.var (lookup h'))) from rfl,choiceEval]
     apply replayChoice p _
     rw [iterEval]
     exact iterRel (h z) (h h') _ ev k κ hk p
 | gen _ _=>simp [simpleOnly] at hs
 | spec _ _ _ _=>simp [simpleOnly] at hs

theorem oracleRel {e : Nat→Nat→Nat}{Γ : List Ty}(η : Env Γ):
 Rel e (.arr .ground .ground) .oracle (oracleT.eval η):=by
 intro d v hv t ev k κ hk p
 obtain ⟨i,rfl⟩:=hv
 cases ev
 change replay e (.read i (fun j=>.leaf (.num j))) p k≼
   (choiceT (fun n=>delayT n (pureT (a:=.ground) .leaf))).eval (η.cons v) κ
 rw [choiceEval]
 apply replayChoice p (i+1-p.length)
 rw [delayEval]
 change _≼waitTree _ (κ .leaf)
 apply fillBound
 intro q
 exact hk (.num (Cache.lookup q i)) (.next .here) .leaf ⟨_,rfl⟩ q

def emptyEnv : Env [] := fun {_} v=>nomatch v

theorem initialRel (e:Nat→Nat→Nat):
 GoodEnv e [.arr .ground .ground] initial
   (emptyEnv.cons (oracleT.eval emptyEnv)) := by
 intro i a j
 cases i with
 | zero=>
   have aeq : Aperture.Tier.Ty.arr .ground .ground=a:=Option.some.inj j
   subst a
   exact oracleRel _
 | succ i=>simp at j

theorem finalBound {Γ:List Ty}(η:Env Γ)(e:Nat→Nat→Nat)(x:Data)(v:Value .ground)
 (h:Rel e .ground x v)(p:List Nat):
 (match x with
  | .num m=>Cache.fill e (m+2-p.length) p (fun _=>.leaf)
  | _=>.leaf)≼(finalT.eval η) v := by
 obtain ⟨m,rfl⟩:=h
 change Cache.fill e (m+2-p.length) p (fun _=>.leaf)≼.node _
 have hfill := fillBound (e:=e) (k:=fun _=>.leaf) (t:=.leaf) (m+2-p.length) p (fun _=>True.intro)
 refine Tree.trans hfill (Tree.trans ?_ (Tree.child _ (m+2-p.length)))
 change waitTree _ .leaf≼(waitT _ (.leaf : Term (V .ground::Γ) .o)).eval (η.cons v)
 rw [waitEval]
 exact Tree.refl _

theorem actualCacheBound (e:Nat→Nat→Nat)(w:Aperture.Tier.Native.Ask.Source 0)
 (hs:simpleOnly w.typed=true):
 Cache.reader e w.tree []≼(closedT w hs).eval emptyEnv := by
 rw [←replayResult]
 change replay e (Aperture.Pure.Oracle.result w.tree) [] _≼
    (compile w.typed hs).eval (emptyEnv.cons (oracleT.eval emptyEnv)) (finalT.eval emptyEnv)
 apply compileSound w.typed hs (initialRel e) w.evaluates
 intro x _ v hv p
 exact finalBound emptyEnv e x v hv p

#print axioms iterRel
#print axioms compileSound
#print axioms actualCacheBound
end SelectedArithmetic
