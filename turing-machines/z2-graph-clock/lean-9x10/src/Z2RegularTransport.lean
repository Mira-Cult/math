import Z2WarmOverlay96

/- A generic two-stack certificate for a one-dimensional moving machine.
   Each half tape is an infinite word of pairs (logical, physical), with a
   finite-state grammar accepting it. The active half includes the head. -/
namespace Z2RegularTransport
open TMLib.Sparse TMLib.Stream Z2WarmExact

structure Edge where
  src : Nat
  dst : Nat
  tail : Nat
deriving DecidableEq, Repr

structure Role where
  src : Nat
  dst : Nat
  face : Direction
  front : Nat
  back : Nat
deriving DecidableEq

abbrev Grammar := Nat → List Edge
abbrev Word := Nat → Nat × Nat

def Accept (G : Grammar) (k : Nat) (w : Word) : Prop :=
  ∃ s : Nat→Nat, s 0=k ∧ ∀ i, (⟨(w i).1,(w i).2,s (i+1)⟩ : Edge) ∈ G (s i)

variable {G : Grammar} {k j : Nat} {w : Word}

theorem Accept.pop (ok : Accept G k w) :
    ∃ t, (⟨(w 0).1,(w 0).2,t⟩ : Edge) ∈ G k ∧ Accept G t (fun i => w (i+1)) := by
  obtain ⟨s,rfl,h⟩ := ok
  exact ⟨s 1,h 0,(fun i=>s (i+1)),rfl,fun i=>h (i+1)⟩

theorem Accept.push (es : (⟨(w 0).1,(w 0).2,j⟩ : Edge) ∈ G k)
    (ok : Accept G j (fun i => w (i+1))) : Accept G k w := by
  obtain ⟨s,rfl,h⟩ := ok
  refine ⟨fun i => match i with | 0 => k | n+1 => s n, rfl, ?_⟩
  rintro (_|i)
  · exact es
  · exact h i

def Sub (G : Grammar) (a b : Nat) := ∀ e ∈ G a, e ∈ G b
instance (G : Grammar) (a b : Nat) : Decidable (Sub G a b) := by unfold Sub; infer_instance

theorem Accept.widen (ok : Accept G k w) (sub : Sub G k j) : Accept G j w := by
  obtain ⟨_,es,tail⟩ := ok.pop
  exact Accept.push (sub _ es) tail

def front (d : Direction) (h : Int) (x y : Int → Nat) (i : Nat) : Nat × Nat :=
  let z := if d=.right then h+i else h-i
  (x z, y z)

def back (d : Direction) (h : Int) (x y : Int → Nat) (i : Nat) : Nat × Nat :=
  let z := if d=.right then h-i-1 else h+i+1
  (x z, y z)

theorem frontZero (d : Direction) (h : Int) (x y : Int→Nat) :
    front d h x y 0=(x h,y h) := by cases d <;> simp [front]

theorem moveFront (d f : Direction) (h : Int) (x y : Int→Nat) (a b : Nat) :
    front d (d.move h) (patch x h a) (patch y h b) =
    if d=f then (fun i => front f h x y (i+1)) else back f h x y := by
  funext i
  cases d <;> cases f <;> simp [front,back,Direction.move,patch] <;>
    split_ifs <;> first | omega | constructor <;> congr 1 <;> omega

theorem moveBack (d f : Direction) (h : Int) (x y : Int→Nat) (a b : Nat) :
    let z := back d (d.move h) (patch x h a) (patch y h b)
    z 0 = (a,b) ∧ (fun i => z (i+1)) =
    if d=f then back f h x y else (fun i=> front f h x y (i+1)) := by
  constructor
  · cases d <;> simp [back,Direction.move,patch]
  · funext i
    cases d <;> cases f <;> simp [front,back,Direction.move,patch] <;>
      first | constructor <;> intro <;> omega | split_ifs <;> first | omega | constructor <;> congr 1 <;> omega

def Sim (G : Grammar) (S : List Role) (x y : Config) : Prop :=
  ∃ r ∈ S, ∃ (h : Int) (t u : Int→Nat), x=C r.src h t ∧ y=C r.dst h u ∧
    Accept G r.front (front r.face h t u) ∧ Accept G r.back (back r.face h t u)

def Link (G : Grammar) (r : Role) (e : Edge) (a b : Arm) (s : Role) :=
    a.next = .work s.src ∧ b.next = .work s.dst ∧ a.pre=b.pre ∧
    a.dir=s.face ∧ b.dir=s.face ∧
    Sub G (if s.face=r.face then e.tail else r.back) s.front ∧
    (⟨a.write,b.write,if s.face=r.face then r.back else e.tail⟩ : Edge) ∈ G s.back
instance (G : Grammar) (r : Role) (e : Edge) (a b : Arm) (s : Role) :
    Decidable (Link G r e a b s) := by unfold Link; infer_instance

def safe (A B : Table) (G : Grammar) (S : List Role) (avoid : Nat→Nat→Bool)
    (r : Role) (e : Edge) : Bool :=
  match A r.src e.src with
  | none => true
  | some a =>
    match B r.dst e.dst with
    | none => false
    | some b => !avoid r.dst e.dst && S.any fun s => decide (Link G r e a b s)

def Closed (A B : Table) (G : Grammar) (S : List Role) (avoid : Nat→Nat→Bool) :=
  ∀ r ∈ S, ∀ e ∈ G r.front, safe A B G S avoid r e=true
instance (A B : Table) (G : Grammar) (S : List Role) (avoid : Nat→Nat→Bool) :
    Decidable (Closed A B G S avoid) := by unfold Closed; infer_instance

theorem forward {A B : Table} {S : List Role} {avoid : Nat→Nat→Bool} {x y : Config}
    (cl : Closed A B G S avoid) (sim : Sim G S x y) (paid : Paid A x) :
    Sim G S (step A x).1 (step B y).1 ∧ (step A x).2=(step B y).2 ∧
      avoid y.state (y.tape y.head)=false := by
  rcases sim with ⟨r,hr,h,t,u,rfl,rfl,near,other⟩
  obtain ⟨j,hj,after⟩ := near.pop
  rw [frontZero] at hj
  let e : Edge := ⟨t h,u h,j⟩
  have good := cl r hr e hj
  unfold safe at good
  have due : (A r.src (t h)).isSome=true := paid.2
  cases ha : A r.src (t h) with
  | none => simp [ha] at due
  | some a =>
    have hz : e.src=t h := rfl
    have hy : e.dst=u h := rfl
    rw [hz,ha] at good
    cases hb : B r.dst (u h) with
    | none => simp [hy,hb] at good
    | some b =>
      simp only [hy,hb,Bool.and_eq_true,Bool.not_eq_true',List.any_eq_true,decide_eq_true_eq] at good
      obtain ⟨untouched,s,hs,edge⟩ := good
      obtain ⟨aa,bb,pre,da,db,hh,tail⟩ := edge
      rw [step_paid A rfl ha,step_paid B rfl hb]
      rcases a with ⟨w,d,n,p⟩
      rcases b with ⟨v,f,m,z⟩
      change n=.work s.src at aa
      change m=.work s.dst at bb
      change p=z at pre
      change d=s.face at da
      change f=s.face at db
      subst n m p d f
      refine ⟨⟨s,hs,s.face.move h,patch t h w,patch u h v,rfl,rfl,?_,?_⟩,rfl,untouched⟩
      · rw [moveFront s.face r.face h t u w v]
        apply Accept.widen _ hh
        split <;> first | exact after | exact other
      · obtain ⟨head,turn⟩ := moveBack s.face r.face h t u w v
        apply Accept.push (j:=if s.face=r.face then r.back else e.tail)
        · rw [head]; exact tail
        · rw [turn]; split <;> first | exact after | exact other

theorem Sim.head {S : List Role} {x y : Config} (link : Sim G S x y) :
    x.head=y.head ∧ y.status=.running := by
  rcases link with ⟨_,_,_,_,_,rfl,rfl,_,_⟩
  exact ⟨rfl,rfl⟩

end Z2RegularTransport
#print axioms Z2RegularTransport.forward

