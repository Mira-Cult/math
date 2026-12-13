import Z2RibbonProjection

/- A unilateral, nonemitting ray at a recurrent source is unreachable.
   This negative certificate is not a licence to change the source and
   assume that the changed chart recurs: the hypothesis is independently
   proved for a fixed logical run. -/
namespace Z2RibbonTrap
open TMLib.Sparse TMLib.Stream Z2WarmExact Z2RegularTransport Z2RibbonProjection

abbrev Traps := List (Nat × Nat)

def shut (A : Table) (G : Grammar) (D : Traps) (q : Nat) (e : Edge) : Bool :=
  match A q e.src with
  | none => true
  | some a => D.any fun s => decide (a.next = .work s.1 ∧ a.dir = .right ∧
      a.pre = none ∧ Sub G e.tail s.2)

def Sealed (A : Table) (G : Grammar) (D : Traps) : Prop :=
  ∀ z ∈ D, ∀ e ∈ G z.2, shut A G D z.1 e = true
instance (A : Table) (G : Grammar) (D : Traps) : Decidable (Sealed A G D) := by
  unfold Sealed; infer_instance

def Trapped (G : Grammar) (D : Traps) (x : Config) : Prop :=
  ∃ z ∈ D, ∃ (h : Int) (t u : Int→Nat), x=C z.1 h t ∧ Accept G z.2 (front .right h t u)

variable {A B : Table} {G : Grammar} {D : Traps} {P : Nat→Nat}

theorem silent {x : Config} (lock : Sealed A G D) (trap : Trapped G D x)
    (paid : Paid A x) : Trapped G D (step A x).1 ∧ (step A x).2=[] := by
  rcases trap with ⟨z,hz,h,t,u,rfl,near⟩
  obtain ⟨j,hj,after⟩ := near.pop
  rw [frontZero] at hj
  have good := lock z hz ⟨t h,u h,j⟩ hj
  have due : (A z.1 (t h)).isSome=true := paid.2
  cases ha : A z.1 (t h) with
  | none => simp [ha] at due
  | some a =>
    simp only [shut,ha,List.any_eq_true,decide_eq_true_eq] at good
    obtain ⟨s,hs,aa,dd,pp,sub⟩ := good
    rw [step_paid A rfl ha]
    rcases a with ⟨w,d,n,p⟩
    change n=.work s.1 at aa
    change d=.right at dd
    change p=none at pp
    subst n d p
    refine ⟨⟨s,hs,Direction.right.move h,patch t h w,patch u h 0,rfl,?_⟩,rfl⟩
    rw [moveFront .right .right h t u w 0,if_pos rfl]
    exact after.widen sub

theorem excludes {start : Nat} (lock : Sealed A G D)
    (recurs : PRE0Recurs (system A start)) (paid : ∀ n, Paid A ((system A start).run n))
    (n : Nat) : ¬Trapped G D ((system A start).run n) := by
  intro blocked
  let M := system A start
  have stuck (m : Nat) :
      Trapped G D (M.run (n+m)) ∧ M.emittedPrefix (n+m)=M.emittedPrefix n := by
    induction m with
    | zero => exact ⟨blocked,rfl⟩
    | succ m ih =>
      have s := silent lock ih.1 (paid _)
      rw [←Nat.add_assoc,WordEventSystem.run_succ,WordEventSystem.emittedPrefix_succ,ih.2]
      exact ⟨s.1,by rw [show (M.step (M.run (n+m))).2=[] from s.2,List.append_nil]⟩
  obtain ⟨p,hp,t,w,hw⟩ := recurs (M.emittedPrefix n).length
  change M.emittedPrefix t = _ at hw
  have bigger : (M.emittedPrefix n).length < (M.emittedPrefix t).length := by
    rw [hw,List.length_append,List.length_append,hp]; simp; omega
  have large : n ≤ t := by
    by_contra h
    have small := M.emittedPrefix_length_mono (show t ≤ n by omega)
    omega
  obtain ⟨k,rfl⟩ : ∃ k, t=n+k := ⟨t-n,by omega⟩
  rw [(stuck k).2] at bigger
  exact Nat.lt_irrefl _ bigger

def Retired (G : Grammar) (D : Traps) (r : Role) (e : Edge) : Prop :=
  r.face=.right ∧ ∃ z ∈ D, r.src=z.1 ∧ e ∈ G z.2
instance (G : Grammar) (D : Traps) (r : Role) (e : Edge) : Decidable (Retired G D r e) := by
  unfold Retired; infer_instance

def Guarded (A B : Table) (G : Grammar) (P : Nat→Nat) (D : Traps)
    (S : List Role) (avoid : Nat→Nat→Bool) :=
  ∀ r ∈ S, ∀ e ∈ G r.front, projectedSafe A B G P S avoid r e=true ∨ Retired G D r e
instance (A B : Table) (G : Grammar) (P : Nat→Nat) (D : Traps)
    (S : List Role) (avoid : Nat→Nat→Bool) : Decidable (Guarded A B G P D S avoid) := by
  unfold Guarded; infer_instance

theorem guardedForward {S : List Role} {avoid : Nat→Nat→Bool} {x y : Config}
    (law : Law G P) (cl : Guarded A B G P D S avoid) (live : ¬Trapped G D x) (sim : Sim G S x y) (paid : Paid A x) :
    Sim G S (step A x).1 (step B y).1 ∧ (step A x).2=(step B y).2 ∧
      avoid y.state (y.tape y.head)=false := by
  rcases sim with ⟨r,hr,h,t,u,rfl,rfl,near,other⟩
  obtain ⟨j,hj,after⟩ := near.pop
  rw [frontZero] at hj
  let e : Edge := ⟨t h,u h,j⟩
  have good := (cl r hr e hj).resolve_right (by
    rintro ⟨face,z,hz,src,he⟩
    apply live
    refine ⟨z,hz,h,t,u,?_,?_⟩
    · rw [src]
    · rw [←face]
      exact Accept.push (j:=j) (by rw [frontZero]; exact he) after)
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

end Z2RibbonTrap
#print axioms Z2RibbonTrap.excludes
#print axioms Z2RibbonTrap.guardedForward
