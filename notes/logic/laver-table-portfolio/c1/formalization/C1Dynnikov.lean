import Lean
import C1BraidBridge
namespace C1Dynnikov
abbrev Pair := Int × Int
def p (x : Int) := max x 0
def n (x : Int) := min x 0
def Fpos (a b : Pair) : Pair × Pair :=
  let x := a.1
  let y := a.2
  let u := b.1
  let v := b.2
  let z := x - n y - u + p v
  ((x + p y + p (p v - z), v - p z),
   (u + n v + n (n y + z), y + p z))
def Fneg (a b : Pair) : Pair × Pair :=
  let x := a.1
  let y := a.2
  let u := b.1
  let v := b.2
  let z := x + n y - u - p v
  ((x - p y - p (p v + z), v + n z),
   (u - n v - n (n y - z), y - n z))
def L (a b c : Pair) : Pair × Pair × Pair :=
  let ab := Fpos a b
  (ab.1,ab.2,c)
def R (a b c : Pair) : Pair × Pair × Pair :=
  let bc := Fpos b c
  (a,bc.1,bc.2)
def left (q : Pair × Pair × Pair) := L q.1 q.2.1 q.2.2
def right (q : Pair × Pair × Pair) := R q.1 q.2.1 q.2.2
set_option maxHeartbeats 10000000 in
theorem inverse_pos_neg (x y u v : Int) :
    Fpos (Fneg (x,y) (u,v)).1 (Fneg (x,y) (u,v)).2 = ((x,y),(u,v)) := by
  simp only [Fpos,Fneg,p,n,Prod.mk.injEq]
  repeat' constructor <;> omega
set_option maxHeartbeats 10000000 in
theorem inverse_neg_pos (x y u v : Int) :
    Fneg (Fpos (x,y) (u,v)).1 (Fpos (x,y) (u,v)).2 = ((x,y),(u,v)) := by
  simp only [Fpos,Fneg,p,n,Prod.mk.injEq]
  repeat' constructor <;> omega
def LocalYB : Prop := ∀ (x y u v r s : Int),
    left (right (left ((x,y),(u,v),(r,s)))) = right (left (right ((x,y),(u,v),(r,s))))

open C1BraidBridge
abbrev State := Nat → Pair

def localAct (b : Bool) (a c : Pair) : Pair × Pair := if b then Fpos a c else Fneg a c

def coordAct (l : Letter) (st : State) : State :=
  fun k => if k=l.1 then (localAct l.2 (st l.1) (st (l.1+1))).1
           else if k=l.1+1 then (localAct l.2 (st l.1) (st (l.1+1))).2
           else st k

theorem act_at (i : Nat) (b : Bool) (st : State) :
    coordAct (i,b) st i = (localAct b (st i) (st (i+1))).1 := by
  simp [coordAct]
theorem act_next (i : Nat) (b : Bool) (st : State) :
    coordAct (i,b) st (i+1) = (localAct b (st i) (st (i+1))).2 := by
  simp [coordAct]
theorem act_other (i k : Nat) (b : Bool) (st : State) (h : k≠i) (g : k≠i+1) :
    coordAct (i,b) st k = st k := by simp [coordAct,h,g]

theorem local_inverse (a b : Pair) (sgn : Bool) :
    localAct sgn (localAct (!sgn) a b).1 (localAct (!sgn) a b).2 = (a,b) := by
  rcases a with ⟨x,y⟩
  rcases b with ⟨u,v⟩
  cases sgn
  · exact inverse_neg_pos x y u v
  · exact inverse_pos_neg x y u v

theorem act_inverse (l : Letter) (st : State) :
    coordAct l (coordAct (flip l) st) = st := by
  rcases l with ⟨i,b⟩
  funext k
  by_cases hk : k=i
  · subst k
    rw [act_at,show flip (i,b)=(i,!b) by rfl,act_at,act_next,local_inverse]
  · by_cases hn : k=i+1
    · subst k
      rw [act_next,show flip (i,b)=(i,!b) by rfl,act_at,act_next,local_inverse]
    · rw [act_other _ _ _ _ hk hn,show flip (i,b)=(i,!b) by rfl,act_other _ _ _ _ hk hn]

theorem act_far (i j : Nat) (h : i+1<j) (st : State) :
    coordAct (i,true) (coordAct (j,true) st) = coordAct (j,true) (coordAct (i,true) st) := by
  funext k
  by_cases hi : k=i
  · subst k
    rw [act_at,act_other j i _ _ (by omega) (by omega),
      act_other j (i+1) _ _ (by omega) (by omega),
      act_other j i _ _ (by omega) (by omega),act_at]
  · by_cases hi1 : k=i+1
    · subst k
      rw [act_next,act_other j i _ _ (by omega) (by omega),
        act_other j (i+1) _ _ (by omega) (by omega),
        act_other j (i+1) _ _ (by omega) (by omega),act_next]
    · by_cases hj : k=j
      · subst k
        rw [act_other i j _ _ hi hi1,act_at,act_at,
          act_other i j _ _ hi hi1,act_other i (j+1) _ _ (by omega) (by omega)]
      · by_cases hj1 : k=j+1
        · subst k
          rw [act_other i (j+1) _ _ hi hi1,act_next,act_next,
            act_other i j _ _ (by omega) (by omega),act_other i (j+1) _ _ hi hi1]
        · rw [act_other i k _ _ hi hi1,act_other j k _ _ hj hj1,
            act_other j k _ _ hj hj1,act_other i k _ _ hi hi1]

def localTriple (i : Nat) (st : State) : Pair × Pair × Pair :=
  (st i,st (i+1),st (i+2))
theorem triple_left (i : Nat) (st : State) :
    localTriple i (coordAct (i,true) st) = left (localTriple i st) := by
  unfold localTriple left L
  rw [act_at,act_next,act_other i (i+2) _ _ (by omega) (by omega)]
  rfl
theorem triple_right (i : Nat) (st : State) :
    localTriple i (coordAct (i+1,true) st) = right (localTriple i st) := by
  unfold localTriple right R
  rw [act_other (i+1) i _ _ (by omega) (by omega),act_at]
  rw [show i+2=(i+1)+1 by omega,act_next]
  rfl

theorem act_braid (hyb : LocalYB) (i : Nat) (st : State) :
    coordAct (i,true) (coordAct (i+1,true) (coordAct (i,true) st)) =
      coordAct (i+1,true) (coordAct (i,true) (coordAct (i+1,true) st)) := by
  let a := coordAct (i,true) (coordAct (i+1,true) (coordAct (i,true) st))
  let b := coordAct (i+1,true) (coordAct (i,true) (coordAct (i+1,true) st))
  have ht : localTriple i a = localTriple i b := by
    dsimp [a,b]
    rw [triple_left,triple_right,triple_left,triple_right,triple_left,triple_right]
    exact hyb _ _ _ _ _ _
  funext k
  by_cases h0 : k=i
  · subst k
    exact congrArg Prod.fst ht
  · by_cases h1 : k=i+1
    · subst k
      exact congrArg (fun p => p.2.1) ht
    · by_cases h2 : k=i+2
      · subst k
        exact congrArg (fun p => p.2.2) ht
      · dsimp [a,b]
        simp only [act_other _ _ _ _ h0 h1,
          act_other (i+1) k _ _ h1 (by omega)]

def action (w : BWord) (st : State) : State :=
  match w with
  | [] => st
  | l::ws => coordAct l (action ws st)

theorem action_append (a b : BWord) (st : State) :
    action (a++b) st = action a (action b st) := by
  induction a with
  | nil => rfl
  | cons l ls ih => simp only [List.cons_append,action,ih]

theorem action_inverse_word (a : BWord) (st : State) :
    action (inverseWord a) (action a st)=st := by
  induction a generalizing st with
  | nil => rfl
  | cons l ls ih =>
    change action (inverseWord ([l]++ls)) (coordAct l (action ls st))=st
    rw [inverse_append,action_append]
    change action (inverseWord ls) (coordAct (flip l) (coordAct l (action ls st)))=st
    have h := act_inverse (flip l) (action ls st)
    rw [C1BraidBridge.flip_flip] at h
    rw [h,ih]

theorem action_word_inverse (a : BWord) (st : State) :
    action a (action (inverseWord a) st)=st := by
  have h := action_inverse_word (inverseWord a) st
  rwa [inverse_inverse] at h

theorem action_congr (hyb : LocalYB) {a b : BWord} (h : BEqv a b) (st : State) :
    action a st=action b st := by
  induction h generalizing st with
  | refl => rfl
  | symm _ ih => exact (ih st).symm
  | trans _ _ ih1 ih2 => exact (ih1 st).trans (ih2 st)
  | append _ _ ih1 ih2 => rw [action_append,action_append,ih1,ih2]
  | @inverse a' b' h ih =>
    have he := ih (action (inverseWord b') st)
    rw [action_word_inverse] at he
    have h' := congrArg (action (inverseWord a')) he
    rw [action_inverse_word] at h'
    exact h'.symm
  | cancel l => exact act_inverse l st
  | far i j h => exact act_far i j h st
  | braid i => exact act_braid hyb i st

def initial : State := fun _ => (0,1)
theorem first_increases (a b : Pair) : a.1 ≤ (Fpos a b).1.1 := by
  rcases a with ⟨x,y⟩
  rcases b with ⟨u,v⟩
  simp [Fpos,p,n]
  omega

theorem first_jump (b : Pair) : 0 < (Fpos (0,1) b).1.1 := by
  rcases b with ⟨u,v⟩
  simp [Fpos,p,n]
  omega

-- Track first coordinate under every word with no negative lowest generator.
theorem first_neutral_or_positive (w : BWord) (h : (0,false) ∉ w) :
    if (0,true) ∈ w then 0 < (action w initial 0).1
    else action w initial 0=(0,1) := by
  induction w with
  | nil => rfl
  | cons l ls ih =>
    have htail : (0,false)∉ls := fun ht => h (List.mem_cons_of_mem _ ht)
    have ht := ih htail
    rcases l with ⟨i,b⟩
    by_cases hi : i=0
    · subst i
      cases b
      · exact False.elim (h (by simp))
      · simp only [List.mem_cons, true_or, if_pos,action]
        rw [act_at]
        change 0 < (Fpos (action ls initial 0) (action ls initial 1)).1.1
        by_cases hp : (0,true)∈ls
        · rw [if_pos hp] at ht
          exact Int.lt_of_lt_of_le ht (first_increases _ _)
        · rw [if_neg hp] at ht
          rw [ht]
          exact first_jump _
    · have hn : 0 ≠ i := Ne.symm hi
      have hn1 : 0 ≠ i+1 := by omega
      have he : (0,true) ≠ (i,b) := fun h' => hi ((congrArg Prod.fst h').symm)
      simp only [List.mem_cons, he, false_or, action]
      rw [act_other _ _ _ _ hn hn1]
      exact ht

theorem sigma_nontrivial_of_yb (hyb : LocalYB) : SigmaPosNontrivial := by
  intro w hp he
  have h := first_neutral_or_positive w hp.2
  rw [if_pos hp.1] at h
  rw [action_congr hyb he initial] at h
  change 0 < (0:Int) at h
  omega

#print axioms sigma_nontrivial_of_yb
end C1Dynnikov

