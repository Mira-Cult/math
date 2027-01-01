import ArchiveTypedSemantics
import ModeAcaArithLeaves

/-! Soundness of the actual arithmeticLeaves and arbitrary original
preprocessor Proof in the definable-set expansion of a PA(P,Q) model.
Every set instance uses the precise arithmetic predicate of that rule. -/
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace Subclock.Deduction.Aca.Model
open Subclock.Deduction Subclock.Deduction.Model
open L2Logic.ACA0.DefinableSets
variable {M:Type}(A:Arithmetic M){P Q:M→Prop}
variable {n r:Nat}

def Denied (a:Fin n→M)(b:Fin r→DSet A P Q)(v:Signed n r):Prop:=
  if v.1 then ¬truth A v.2.val a b else truth A v.2.val a b

def AllDenied (G:Context n r)(a:Fin n→M)(b:Fin r→DSet A P Q):Prop:=
  ∀ v∈G,Denied A a b v

def Sound (G:Context n r):Prop:=
  ∀ a:Fin n→M,∀ b:Fin r→DSet A P Q,¬AllDenied A G a b

theorem deniedPos (a:Fin n→M)(b:Fin r→DSet A P Q)(p:Formula n r):
    Denied A a b (pos p)↔¬truth A p.val a b:=Iff.rfl
theorem deniedNeg (a:Fin n→M)(b:Fin r→DSet A P Q)(p:Formula n r):
    Denied A a b (neg p)↔truth A p.val a b:=Iff.rfl
theorem deniedCons {G:Context n r}{a:Fin n→M}{b:Fin r→DSet A P Q}{v:Signed n r}
    (h:Denied A a b v)(g:AllDenied A G a b):AllDenied A (v::G) a b:=by
  intro z m;rcases List.mem_cons.mp m with rfl|m <;> solve | exact h | exact g z m

theorem deniedWeakNum {G:Context n r}{a:Fin n→M}{b:Fin r→DSet A P Q}
    (h:AllDenied A G a b)(v:M):
    AllDenied A G.num (Fin.cases v a) b:=by
  intro z m
  obtain ⟨w,hw,rfl⟩:=List.mem_map.mp m
  have e:=truthWeakNum A w.2.val a b v
  have q:=h w hw
  cases w with
  | mk sign f=>cases sign
               · exact e.mpr q
               · exact fun t=>q (e.mp t)

theorem deniedWeakSet {G:Context n r}{a:Fin n→M}{b:Fin r→DSet A P Q}
    (h:AllDenied A G a b)(S:DSet A P Q):
    AllDenied A G.real a (Fin.cases S b):=by
  intro z m
  obtain ⟨w,hw,rfl⟩:=List.mem_map.mp m
  have e:=truthWeakSet A w.2.val a b S
  have q:=h w hw
  cases w with
  | mk sign f=>cases sign
               · exact e.mpr q
               · exact fun t=>q (e.mp t)

theorem truthStep (p:Formula (n+1) r)(a:Fin n→M)(b:Fin r→DSet A P Q)(v:M):
    truth A p.step.val (Fin.cases v a) b↔truth A p.val (Fin.cases (A.succ v) a) b:=by
  change truth A (p.val.run (Fin.cases (.succ (.atN 0)) (fun j=>.atN j.succ)) id) (Fin.cases v a) b↔_
  rw [truthRun]
  have e:(fun i=>eval A (Fin.cases (.succ (.atN 0)) (fun j : Fin n=>N.atN j.succ) i) (Fin.cases v a))=Fin.cases (A.succ v) a:=by
    funext i;cases i using Fin.cases <;> rfl
  rw [e];rfl

theorem inductionTruth (H:PAWithPredicates A P Q)(p:Formula (n+1) r)(flat:p.degree=0)
    (a:Fin n→M)(b:Fin r→DSet A P Q)
    (hz:truth A p.val (Fin.cases A.zero a) b)
    (hs:∀ v,truth A p.val (Fin.cases v a) b→truth A p.val (Fin.cases (A.succ v) a) b):
    ∀ v,truth A p.val (Fin.cases v a) b:=
  H.induction (predValue A ⟨p.val,flat⟩ a b).val (predValue A ⟨p.val,flat⟩ a b).property hz hs

theorem leafSound (H:PAWithPredicates A P Q){G:Context n r}(l:ArithmeticLeaf n r G):Sound A (P:=P) (Q:=Q) G:=by
  intro a b deny
  cases l with
  | pa p=>
    have h:¬truth A (Formula.pa p : Formula n r).val a b:=deny (pos (Formula.pa p)) (by simp)
    apply h
    cases p
    · exact H.succNeZero
    · exact fun x y=>H.succInject
    · exact H.addZero
    · exact H.addSucc
    · exact H.mulZero
    · exact H.mulSucc
  | refl t=>
    exact deny (pos (Formula.eq t t)) (by simp) rfl
  | eqSubst p flat t u=>
    have e:eval A t a=eval A u a:=deny (neg (Formula.eq t u)) (by simp)
    have h:truth A (p.instN t).val a b:=deny (neg (p.instN t)) (by simp)
    have v:¬truth A (p.instN u).val a b:=deny (pos (p.instN u)) (by simp)
    have hh:truth A p.val (Fin.cases (eval A t a) a) b:=(truthInstNum A p.val t a b).mp h
    rw [e] at hh
    exact v ((truthInstNum A p.val u a b).mpr hh)
  | ind p flat=>
    have h:¬truth A p.ind.val a b:=deny (pos p.ind) (by simp)
    apply h
    intro hz hs
    apply inductionTruth A H p flat a b ((truthInstNum A p.val .zero a b).mp hz)
    intro v hv
    exact (truthStep A p a b v).mp (hs v hv)

theorem proofSound (H:PAWithPredicates A P Q){k:Nat}{G:Context n r}
    (p:Proof arithmeticLeaves k G):Sound A (P:=P) (Q:=Q) G:=by
  induction p with
  | initial f h j=>exact fun a b d=>d _ h (d _ j)
  | bottom h=>exact fun a b d=>d _ h
  | arith l incl=>exact fun a b d=>leafSound A H l a b (fun x hx=>d x (incl hx))
  | cut f bound p q ih jh=>
    intro a b d
    by_cases hf:truth A f.val a b
    · exact jh a b (deniedCons A hf d)
    · exact ih a b (deniedCons A hf d)
  | negPos f h p ih=>
    intro a b d
    have nf:¬¬truth A f.val a b:=d _ h
    exact ih a b (deniedCons A (Classical.byContradiction nf) d)
  | negNeg f h p ih=>exact fun a b d=>ih a b (deniedCons A (v:=pos f) (d (neg f.neg) h) d)
  | impPos f g h p ih=>
    intro a b d
    have v:¬(truth A f.val a b→truth A g.val a b):=d _ h
    have hf:truth A f.val a b:=Classical.byContradiction fun n=>v (fun y=>False.elim (n y))
    have ng:¬truth A g.val a b:=fun y=>v (fun _=>y)
    exact ih a b (deniedCons A hf (deniedCons A ng d))
  | impNeg f g h p q ih jh=>
    intro a b d
    by_cases hf:truth A f.val a b
    · exact jh a b (deniedCons A (d _ h hf) d)
    · exact ih a b (deniedCons A hf d)
  | andPos f g h p q ih jh=>
    intro a b d
    by_cases hf:truth A f.val a b
    · exact jh a b (deniedCons A (fun hg=>d _ h ⟨hf,hg⟩) d)
    · exact ih a b (deniedCons A hf d)
  | andNeg f g h p ih=>
    intro a b d
    have v:truth A f.val a b∧truth A g.val a b:=d _ h
    exact ih a b (deniedCons A v.1 (deniedCons A v.2 d))
  | orPos f g h p ih=>
    intro a b d
    have v:¬(truth A f.val a b∨truth A g.val a b):=d _ h
    exact ih a b (deniedCons A (fun hf=>v (.inl hf)) (deniedCons A (fun hg=>v (.inr hg)) d))
  | orNeg f g h p q ih jh=>
    intro a b d
    have v:truth A f.val a b∨truth A g.val a b:=d _ h
    exact v.elim (fun hf=>ih a b (deniedCons A hf d)) (fun hg=>jh a b (deniedCons A hg d))
  | allNPos f h p ih=>
    intro a b d
    have bad:¬∀ v,truth A f.val (Fin.cases v a) b:=d _ h
    apply bad
    intro v
    apply Classical.byContradiction
    intro hf
    have hh:Denied A (Fin.cases v a) b (pos f):=(deniedPos A _ _ _).mpr hf
    exact ih (Fin.cases v a) b (deniedCons A hh (deniedWeakNum A d v))
  | allNNeg f h t p ih=>
    intro a b d
    have good:∀ v,truth A f.val (Fin.cases v a) b:=d _ h
    exact ih a b (deniedCons A ((truthInstNum A f.val t a b).mpr (good _)) d)
  | exNPos f h t p ih=>
    intro a b d
    have bad:¬∃ v,truth A f.val (Fin.cases v a) b:=d _ h
    exact ih a b (deniedCons A (fun v=>bad ⟨_,(truthInstNum A f.val t a b).mp v⟩) d)
  | exNNeg f h p ih=>
    intro a b d
    have z:∃ v,truth A f.val (Fin.cases v a) b:=d (neg f.exN) h
    obtain ⟨v,hv⟩:=z
    have hh:Denied A (Fin.cases v a) b (neg f):=(deniedNeg A _ _ _).mpr hv
    exact ih (Fin.cases v a) b (deniedCons A hh (deniedWeakNum A d v))
  | allRPos f h p ih=>
    intro a b d
    have bad:¬∀ S,truth A f.val a (Fin.cases S b):=d _ h
    apply bad
    intro S
    apply Classical.byContradiction
    intro hf
    have hh:Denied A a (Fin.cases S b) (pos f):=(deniedPos A _ _ _).mpr hf
    exact ih a (Fin.cases S b) (deniedCons A hh (deniedWeakSet A d S))
  | allRNeg f h t p ih=>
    intro a b d
    have good:∀ S,truth A f.val a (Fin.cases S b):=d _ h
    exact ih a b (deniedCons A ((truthPredInst A f.val t.val a b).mpr (good _)) d)
  | exRPos f h t p ih=>
    intro a b d
    have bad:¬∃ S,truth A f.val a (Fin.cases S b):=d _ h
    exact ih a b (deniedCons A (fun v=>bad ⟨_,(truthPredInst A f.val t.val a b).mp v⟩) d)
  | exRNeg f h p ih=>
    intro a b d
    have z:∃ S,truth A f.val a (Fin.cases S b):=d (neg f.exR) h
    obtain ⟨S,hS⟩:=z
    have hh:Denied A a (Fin.cases S b) (neg f):=(deniedNeg A _ _ _).mpr hS
    exact ih a (Fin.cases S b) (deniedCons A hh (deniedWeakSet A d S))
  | induct f flat t h p q ih jh=>
    intro a b d
    have hzero:truth A f.val (Fin.cases A.zero a) b:=by
      apply Classical.byContradiction
      intro no
      exact ih a b (deniedCons A (fun h=>no ((truthInstNum A f.val .zero a b).mp h)) d)
    have hstep:∀ v,truth A f.val (Fin.cases v a) b→truth A f.val (Fin.cases (A.succ v) a) b:=by
      intro v hf
      apply Classical.byContradiction
      intro no
      have hp:Denied A (Fin.cases v a) b (neg f):=(deniedNeg A _ _ _).mpr hf
      have hq:Denied A (Fin.cases v a) b (pos f.step):=(deniedPos A _ _ _).mpr (fun g=>no ((truthStep A f a b v).mp g))
      exact jh (Fin.cases v a) b (deniedCons A hp (deniedCons A hq (deniedWeakNum A d v)))
    exact d _ h ((truthInstNum A f.val t a b).mpr (inductionTruth A H f flat a b hzero hstep _))

#print axioms leafSound
#print axioms proofSound
end Subclock.Deduction.Aca.Model
