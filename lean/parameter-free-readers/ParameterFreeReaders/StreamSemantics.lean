
import ParameterFreeReaders.ChronologicalService
import ParameterFreeReaders.Execution

namespace ParameterFreeReaders.Stream

/-! Big-step semantics for the actual chronological reader. Draw
consumes exactly one value from g and increments the visible index;
all private instructions retain the index. -/
mutual
inductive Eval (op : Op) (g : Nat → Nat) : Term → List Value → Nat → Value → Nat → Prop where
  | var {i e v q} : e[i]?=some v → Eval op g (.var i) e q v q
  | num {n e q} : Eval op g (.num n) e q (.num n) q
  | lam {t e q} : Eval op g (.lam t) e q (.lam t e) q
  | gen {t e q} : Eval op g (.gen t) e q (.poly t e) q
  | draw {e q} : Eval op g .draw e q (.num (g q)) (q+1)
  | app {f x e v a w q r s z} : Eval op g f e q v r → Eval op g x e r a s →
      Apply op g v a s w z → Eval op g (.app f x) e q w z
  | spec {t e b ρ v q r z} : Eval op g t e q (.poly b ρ) r → Eval op g b ρ r v z →
      Eval op g (.spec t) e q v z
  | recur {n z s e k a f v q r u w j} : Eval op g n e q (.num k) r →
      Eval op g z e r a u → Eval op g s e u f w → Iterate op g f 0 k a w v j →
      Eval op g (.recur n z s) e q v j
  | prim {c t u e a b q r s} : Eval op g t e q (.num a) r → Eval op g u e r (.num b) s →
      Eval op g (.prim c t u) e q (.num (op c a b)) s

inductive Apply (op : Op) (g : Nat → Nat) : Value → Value → Nat → Value → Nat → Prop where
  | beta {t e a v q r} : Eval op g t (a::e) q v r → Apply op g (.lam t e) a q v r

inductive Iterate (op : Op) (g : Nat → Nat) : Value → Nat → Nat → Value → Nat → Value → Nat → Prop where
  | zero {f i z q} : Iterate op g f i 0 z q z q
  | succ {f i n z a b v q r s w} : Apply op g f (.num i) q a r →
      Apply op g a z r b s → Iterate op g f (i+1) n b s v w →
      Iterate op g f i (n+1) z q v w
end

def isDraw : Config → Bool
  | .eval .draw _ _ => true
  | _ => false

def consume (c : Config) (q : Nat) : Nat := if isDraw c then q+1 else q

def digit (g : Nat → Nat) (c : Config) (q : Nat) : Nat := if isDraw c then g q else 0

inductive Trace (op : Op) (g : Nat → Nat) : Config → Nat → Config → Nat → Prop where
  | refl (c : Config) (q : Nat) : Trace op g c q c q
  | step {c d q} : next op c (digit g c q)=some d →
      Trace op g c q d (consume c q)
  | trans {c d e q r s} : Trace op g c q d r → Trace op g d r e s →
      Trace op g c q e s

theorem privateTrace {op g c d q} (h : Step op d c) (hn : isDraw c=false) :
    Trace op g c q d q := by
  have hl : LabelStep op c 0 d := by
    cases h <;> simp_all [isDraw,LabelStep] <;> constructor <;> assumption
  have hs := Trace.step (op := op) (g := g) (q := q)
    (c := c) (d := d) (by simpa [digit,hn] using next_iff.mpr hl)
  simpa [consume,hn] using hs

theorem drawTrace (op : Op) (g : Nat → Nat) (e : List Value) (k : Stack) (q : Nat) :
    Trace op g (.eval .draw e k) q (.ret (.num (g q)) k) (q+1) :=
  Trace.step (by rfl)

theorem evalTrace {op g t e q v r} (h : Eval op g t e q v r) (k : Stack) :
    Trace op g (.eval t e k) q (.ret v k) r := by
  have result : ∀ k, Trace op g (.eval t e k) q (.ret v k) r := by
    apply Eval.rec
      (motive_1 := fun t e q v r _ => ∀ k, Trace op g (.eval t e k) q (.ret v k) r)
      (motive_2 := fun f a q v r _ => ∀ k, Trace op g (.call f a k) q (.ret v k) r)
      (motive_3 := fun f i n z q v r _ => ∀ k, Trace op g (.loop i n z f k) q (.ret v k) r)
      _ _ _ _ _ _ _ _ _ _ _ _ h
    · intro i e v q he k
      exact privateTrace (Step.var he) rfl
    · intros; exact privateTrace Step.num rfl
    · intros; exact privateTrace Step.lam rfl
    · intros; exact privateTrace Step.gen rfl
    · intros; exact drawTrace _ _ _ _ _
    · intro f x e v a w q r s z hf hx ha ifun ix ia k
      exact (privateTrace Step.app rfl).trans
        ((ifun _).trans ((privateTrace Step.argument rfl).trans
          ((ix _).trans ((privateTrace Step.function rfl).trans (ia k)))))
    · intro t e b ρ v q r z ht hb it ib k
      exact (privateTrace Step.spec rfl).trans
        ((it _).trans ((privateTrace Step.openPoly rfl).trans (ib k)))
    · intro n z s e k a f v q r u w j hn hz hs hi in' iz is ii stack
      exact (privateTrace Step.recur rfl).trans
        ((in' _).trans ((privateTrace Step.recCount rfl).trans
          ((iz _).trans ((privateTrace Step.recBase rfl).trans
            ((is _).trans ((privateTrace Step.recStep rfl).trans (ii stack)))))))
    · intro c t u e a b q r s ht hu it iu k
      exact (privateTrace Step.prim rfl).trans
        ((it _).trans ((privateTrace Step.primLeft rfl).trans
          ((iu _).trans (privateTrace Step.primRight rfl))))
    · intro t e a v q r h ih k
      exact (privateTrace Step.beta rfl).trans (ih k)
    · intros; exact privateTrace Step.loopZero rfl
    · intro f i n z a b v q r s w ha hb hi ia ib ii k
      exact (privateTrace Step.loopSucc rfl).trans
        ((ia _).trans ((privateTrace Step.loopAt rfl).trans
          ((ib _).trans ((privateTrace Step.loopNext rfl).trans (ii k)))))
  exact result k

theorem applyTrace {op g f a q v r} (h : Apply op g f a q v r) (k : Stack) :
    Trace op g (.call f a k) q (.ret v k) r := by
  cases h with
  | beta h => exact (privateTrace Step.beta rfl).trans (evalTrace h k)

#print axioms evalTrace
#print axioms applyTrace

end ParameterFreeReaders.Stream
