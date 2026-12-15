import Z2RegularTransport

/- Deterministic erasure of a refinement in a regular half-tape witness.
   A grammar endomorphism acts on type indices only. It fixes both the
   logical letter and physical ink at every position, including all
   unbounded tails. No inspection of the run or its neighbor is added. -/
namespace Z2RibbonProjection
open TMLib.Sparse TMLib.Stream Z2WarmExact Z2RegularTransport

def Law (G : Grammar) (P : Nat → Nat) : Prop :=
  ∀ i, ∀ e ∈ G i, (⟨e.src,e.dst,P e.tail⟩ : Edge) ∈ G (P i)

variable {G : Grammar} {P : Nat → Nat} {k j : Nat} {w : Word}

theorem erase (law : Law G P) (ok : Accept G k w) : Accept G (P k) w := by
  rcases ok with ⟨s,rfl,h⟩
  exact ⟨fun i => P (s i),rfl,fun i => law _ _ (h i)⟩

def Wide (G : Grammar) (P : Nat → Nat) (a b : Nat) : Prop :=
  Sub G a b ∨ Sub G (P a) b
instance (G : Grammar) (P : Nat → Nat) (a b : Nat) : Decidable (Wide G P a b) := by
  unfold Wide; infer_instance

theorem transfer (law : Law G P) (ok : Accept G k w) (h : Wide G P k j) :
    Accept G j w :=
  h.elim ok.widen (erase law ok).widen

def ProjectedLink (G : Grammar) (P : Nat → Nat) (r : Role) (e : Edge) (a b : Arm) (s : Role) :=
    a.next = .work s.src ∧ b.next = .work s.dst ∧ a.pre=b.pre ∧
    a.dir=s.face ∧ b.dir=s.face ∧
    Wide G P (if s.face=r.face then e.tail else r.back) s.front ∧
    (⟨a.write,b.write,if s.face=r.face then r.back else e.tail⟩ : Edge) ∈ G s.back
instance (G : Grammar) (P : Nat → Nat) (r : Role) (e : Edge) (a b : Arm) (s : Role) :
    Decidable (ProjectedLink G P r e a b s) := by unfold ProjectedLink; infer_instance

def projectedSafe (A B : Table) (G : Grammar) (P : Nat → Nat) (S : List Role) (avoid : Nat→Nat→Bool)
    (r : Role) (e : Edge) : Bool :=
  match A r.src e.src with
  | none => true
  | some a =>
    match B r.dst e.dst with
    | none => false
    | some b => !avoid r.dst e.dst && S.any fun s => decide (ProjectedLink G P r e a b s)

def ProjectedClosed (A B : Table) (G : Grammar) (P : Nat → Nat) (S : List Role) (avoid : Nat→Nat→Bool) :=
  ∀ r ∈ S, ∀ e ∈ G r.front, projectedSafe A B G P S avoid r e=true
instance (A B : Table) (G : Grammar) (P : Nat → Nat) (S : List Role) (avoid : Nat→Nat→Bool) :
    Decidable (ProjectedClosed A B G P S avoid) := by unfold ProjectedClosed; infer_instance

theorem projectedForward {A B : Table} {S : List Role} {avoid : Nat→Nat→Bool} {x y : Config}
    (law : Law G P) (cl : ProjectedClosed A B G P S avoid) (sim : Sim G S x y) (paid : Paid A x) :
    Sim G S (step A x).1 (step B y).1 ∧ (step A x).2=(step B y).2 ∧
      avoid y.state (y.tape y.head)=false := by
  rcases sim with ⟨r,hr,h,t,u,rfl,rfl,near,other⟩
  obtain ⟨j,hj,after⟩ := near.pop
  rw [frontZero] at hj
  let e : Edge := ⟨t h,u h,j⟩
  have good := cl r hr e hj
  unfold projectedSafe at good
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
        apply transfer law _ hh
        split <;> first | exact after | exact other
      · obtain ⟨head,turn⟩ := moveBack s.face r.face h t u w v
        apply Accept.push (j:=if s.face=r.face then r.back else e.tail)
        · rw [head]; exact tail
        · rw [turn]; split <;> first | exact after | exact other

end Z2RibbonProjection
#print axioms Z2RibbonProjection.projectedForward
