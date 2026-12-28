import LaverEmbeddingPeriods.RelNodes

/-! Exact finite disjunctions, two authenticated child links, and
closure under the definitions at every node of one bounded chart. -/
set_option autoImplicit false
open LaverCopy.SetImage

namespace LaverCopy.Traces.Binary
universe u
variable {V : Type u} {m : Rel V} {d : V → V → V} {S A B T : V}

def pickLeaf (p : Leaf → Form) : Form :=
  .or (p .mem) (.or (p .eq) (.or (p .fst) (p .snd)))

def pickOp (p : Op → Form) : Form :=
  .or (p .and) (.or (p .imp) (.or (p .swap) (p .comp)))

theorem chooseLeaf (m : Rel V) (S : V) (σ : Nat → V) (p : Leaf → Form) :
    Sat m S σ (pickLeaf p) ↔ ∃ a, Sat m S σ (p a) := by
  constructor
  · rintro (h|h|h|h)
    · exact ⟨.mem,h⟩
    · exact ⟨.eq,h⟩
    · exact ⟨.fst,h⟩
    · exact ⟨.snd,h⟩
  · rintro ⟨a,h⟩
    cases a with
    | mem => exact Or.inl h
    | eq => exact Or.inr (Or.inl h)
    | fst => exact Or.inr (Or.inr (Or.inl h))
    | snd => exact Or.inr (Or.inr (Or.inr h))

theorem chooseOp (m : Rel V) (S : V) (σ : Nat → V) (p : Op → Form) :
    Sat m S σ (pickOp p) ↔ ∃ a, Sat m S σ (p a) := by
  constructor
  · rintro (h|h|h|h)
    · exact ⟨.and,h⟩
    · exact ⟨.imp,h⟩
    · exact ⟨.swap,h⟩
    · exact ⟨.comp,h⟩
  · rintro ⟨a,h⟩
    cases a with
    | and => exact Or.inl h
    | imp => exact Or.inr (Or.inl h)
    | swap => exact Or.inr (Or.inr (Or.inl h))
    | comp => exact Or.inr (Or.inr (Or.inr h))

/-- After the four quantified payloads X,Y,Z,W: slots 3 and 1
are the respective left-side predicates; 2 and 0 are their mates. -/
def fork (a b T t p q : Nat) : Form :=
  .and (childF T t 3 2) (.and (childF T t 1 0)
    (pickOp (fun o => .and (opF o a p 3 1) (opF o b q 2 0))))

def localF (a b T t p q : Nat) : Form :=
  .or (pickLeaf (fun l => .and (baseF l a p) (baseF l b q)))
    (.ex (.ex (.ex (.ex (fork (a+4) (b+4) (T+4) (t+4) (p+4) (q+4))))))

def validF (a b T : Nat) : Form :=
  .all (.imp (.mem 0 (T+1)) (.ex (.ex (.ex
    (.and (named 3 2 1 0) (localF (a+4) (b+4) (T+4) 2 1 0))))))

def derivesF (a b T p q : Nat) : Form :=
  .and (validF a b T)
    (.ex (.ex (.and (.mem 1 (T+2)) (named 1 0 (p+2) (q+2)))))

namespace Ambient
variable (s : Ambient m d S)
include s

theorem fork_code (σ : Nat → V) (a b T t p q : Nat)
    (ha : m (σ a) S) (hb : m (σ b) S) (ht : m (σ T) S)
    (hp : m (σ p) S) (hq : m (σ q) S)
    (x : m (σ 3) S) (y : m (σ 2) S) (z : m (σ 1) S) (w : m (σ 0) S) :
    Sat m S σ (fork a b T t p q) ↔
      Child m d (σ T) (σ t) (σ 3) (σ 2) ∧
      Child m d (σ T) (σ t) (σ 1) (σ 0) ∧
        ∃ o, OpAt m d (σ a) (σ p) (σ 3) (σ 1) o ∧ OpAt m d (σ b) (σ q) (σ 2) (σ 0) o := by
  unfold fork
  refine and_congr (s.child_code _ _ _ _ _ ht x y) (and_congr
    (s.child_code _ _ _ _ _ ht z w) ?_)
  rw [chooseOp]
  exact exists_congr fun o => and_congr (s.op_code σ a p 3 1 ha hp x z o)
    (s.op_code σ b q 2 0 hb hq y w o)

theorem local_code (σ : Nat → V) (a b T t p q : Nat)
    (ha : m (σ a) S) (hb : m (σ b) S) (ht : m (σ T) S)
    (hp : m (σ p) S) (hq : m (σ q) S)
    (ta : Transitive m (σ a)) (tb : Transitive m (σ b)) :
    Sat m S σ (localF a b T t p q) ↔
      Local m d (σ a) (σ b) (σ T) (σ t) (σ p) (σ q) := by
  apply or_congr
  · rw [chooseLeaf]
    exact exists_congr fun l => and_congr (s.base_code σ a p ha hp ta l)
      (s.base_code σ b q hb hq tb l)
  · have body (X Y Z W : V) (xs : m X S) (ys : m Y S) (zs : m Z S) (ws : m W S) :=
      s.fork_code (push W (push Z (push Y (push X σ))))
        (a+4) (b+4) (T+4) (t+4) (p+4) (q+4) ha hb ht hp hq xs ys zs ws
    constructor
    · rintro ⟨X,xs,Y,ys,Z,zs,W,ws,h⟩
      exact ⟨X,Y,Z,W,(body X Y Z W xs ys zs ws).mp h⟩
    · rintro ⟨X,Y,Z,W,left,right,h⟩
      obtain ⟨xs,ys⟩ := s.labels ht left
      obtain ⟨zs,ws⟩ := s.labels ht right
      exact ⟨X,xs,Y,ys,Z,zs,W,ws,(body X Y Z W xs ys zs ws).mpr ⟨left,right,h⟩⟩

theorem valid_code (σ : Nat → V) (a b T : Nat)
    (ha : m (σ a) S) (hb : m (σ b) S) (ht : m (σ T) S)
    (ta : Transitive m (σ a)) (tb : Transitive m (σ b)) :
    Sat m S σ (validF a b T) ↔ Valid m d (σ a) (σ b) (σ T) := by
  let body := Form.and (named 3 2 1 0) (localF (a+4) (b+4) (T+4) 2 1 0)
  have step (u t P Q : V) (us : m u S) (ts : m t S) (ps : m P S) (qs : m Q S) :
      Sat m S (push Q (push P (push t (push u σ)))) body ↔
      u=tag d t P Q ∧ Local m d (σ a) (σ b) (σ T) t P Q := by
    let τ := push Q (push P (push t (push u σ)))
    exact and_congr (s.name_code τ 3 2 1 0 us ts ps qs)
      (s.local_code τ (a+4) (b+4) (T+4) 2 1 0 ha hb ht ps qs ta tb)
  constructor
  · intro h u ut
    have us := s.tr _ ht _ ut
    obtain ⟨t,ts,P,ps,Q,qs,h⟩ := h _ us ut
    exact ⟨t,P,Q,(step u t P Q us ts ps qs).mp h⟩
  · intro h u us ut
    obtain ⟨t,P,Q,eq,h⟩ := h _ ut
    have seen : m (tag d t P Q) S := eq ▸ us
    obtain ⟨ts,ps,qs⟩ := s.unpack seen
    exact ⟨t,ts,P,ps,Q,qs,(step u t P Q us ts ps qs).mpr ⟨eq,h⟩⟩

theorem derives_code (σ : Nat → V) (a b T p q : Nat)
    (ha : m (σ a) S) (hb : m (σ b) S) (ht : m (σ T) S)
    (hp : m (σ p) S) (hq : m (σ q) S)
    (ta : Transitive m (σ a)) (tb : Transitive m (σ b)) :
    Sat m S σ (derivesF a b T p q) ↔ Derives m d (σ a) (σ b) (σ T) (σ p) (σ q) := by
  refine and_congr (s.valid_code σ a b T ha hb ht ta tb) ?_
  have root (u t : V) (us : m u S) (ts : m t S) :=
    s.name_code (push t (push u σ)) 1 0 (p+2) (q+2) us ts hp hq
  constructor
  · rintro ⟨u,us,t,ts,ut,h⟩
    have eq : u=tag d t (σ p) (σ q) := (root u t us ts).mp h
    subst u
    exact ⟨t,ut⟩
  · rintro ⟨t,ut⟩
    have us := s.tr _ ht _ ut
    have ts := (s.unpack us).1
    exact ⟨_,us,t,ts,ut,(root _ _ us ts).mpr rfl⟩

end Ambient

#print axioms Ambient.local_code
#print axioms Ambient.valid_code
#print axioms Ambient.derives_code

end LaverCopy.Traces.Binary
