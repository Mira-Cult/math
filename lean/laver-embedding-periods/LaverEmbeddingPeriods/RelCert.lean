import LaverEmbeddingPeriods.RelTuple

/-! Paired derivations as sets of nodes. The child links descend by
actual membership three times, not by an asserted natural rank field. -/
set_option autoImplicit false
open LaverCopy.SetImage

namespace LaverCopy.Traces.Binary
universe u v
variable {V : Type u} {Index : Type v} {m : Rel V} {d : V → V → V}
    {A B D P Q X Y T U t u : V} {L : Index → V}

def rel (m : Rel V) (d : V → V → V) (P : V) : Rel V :=
  fun x y => m (pair d x y) P

def Presents (m : Rel V) (d : V → V → V) (A P : V) (R : Rel V) :=
  ∀ x y, m x A → m y A → (rel m d P x y ↔ R x y)

def LeafAt (m : Rel V) (d : V → V → V) (A P : V) (a : Leaf) :=
  Presents m d A P (atom m d A a)

def OpAt (m : Rel V) (d : V → V → V) (A P X Y : V) (o : Op) :=
  Presents m d A P (applyOp m A (rel m d X) (rel m d Y) o)

theorem subst_children {R S : Rel V} (o : Op)
    (out : OpAt m d A P X Y o) (left : Presents m d A X R) (right : Presents m d A Y S) :
    Presents m d A P (applyOp m A R S o) := by
  intro x y xa ya
  apply (out x y xa ya).trans
  cases o with
  | and => exact and_congr (left x y xa ya) (right x y xa ya)
  | imp => exact imp_congr (left x y xa ya) (right x y xa ya)
  | swap => exact left y x ya xa
  | comp =>
    constructor
    · rintro ⟨z,za,xz,zy⟩
      exact ⟨z,za,(left x z xa za).mp xz,(right z y za ya).mp zy⟩
    · rintro ⟨z,za,xz,zy⟩
      exact ⟨z,za,(left x z xa za).mpr xz,(right z y za ya).mpr zy⟩

def tag (d : V → V → V) (t P Q : V) := pair d t (pair d P Q)

def Child (m : Rel V) (d : V → V → V) (T t X Y : V) :=
  ∃ r, m (tag d r X Y) T ∧ m (tag d r X Y) t

def Local (m : Rel V) (d : V → V → V) (A B T t P Q : V) :=
  (∃ a, LeafAt m d A P a ∧ LeafAt m d B Q a) ∨
  ∃ X Y Z W, Child m d T t X Y ∧ Child m d T t Z W ∧
    ∃ o, OpAt m d A P X Z o ∧ OpAt m d B Q Y W o

def Valid (m : Rel V) (d : V → V → V) (A B T : V) :=
  ∀ u, m u T → ∃ t P Q, u=tag d t P Q ∧ Local m d A B T t P Q

def Derives (m : Rel V) (d : V → V → V) (A B T P Q : V) :=
  Valid m d A B T ∧ ∃ t, m (tag d t P Q) T

def Linked (m : Rel V) (d : V → V → V) (A B P Q : V) :=
  ∃ e, Presents m d A P (eval m d A e) ∧ Presents m d B Q (eval m d B e)

theorem triple_induction (wf : WellFounded m) (R : V → Prop)
    (step : ∀ u, (∀ a, m a u → ∀ b, m b a → ∀ c, m c b → R c) → R u) :
    ∀ u, R u := by
  have aux (u : V) : R u ∧ ∀ a, m a u → R a ∧ ∀ b, m b a → R b := by
    induction u using wf.induction with
    | h u ih =>
      exact ⟨step u (fun a h b k => ((ih a h).2 b k).2),fun a h =>
        ⟨(ih a h).1,fun b k => ((ih a h).2 b k).1⟩⟩
  exact fun u => (aux u).1

theorem valid_local (dbl : Double m d) (ok : Valid m d A B T)
    (ut : m (tag d t P Q) T) : Local m d A B T t P Q := by
  obtain ⟨a,b,c,h,here⟩ := ok _ ut
  obtain ⟨rfl,hp⟩ := pair_inj dbl h
  obtain ⟨rfl,rfl⟩ := pair_inj dbl hp
  exact here

theorem Derives.sound (wf : WellFounded m) (dbl : Double m d)
    (cert : Derives m d A B T P Q) : Linked m d A B P Q := by
  let R := fun u => ∀ t X Y, u=tag d t X Y → m u T → Linked m d A B X Y
  have all : ∀ u, R u := by
    apply triple_induction wf
    intro u ih t X Y eq ut
    subst u
    rcases valid_local dbl cert.1 ut with ⟨a,h,k⟩|⟨P₁,Q₁,P₂,Q₂,l,r,o,a,b⟩
    · exact ⟨.base a,h,k⟩
    · have go {C E : V} (child : Child m d T t C E) : Linked m d A B C E := by
        obtain ⟨s,st,sc⟩ := child
        have p : m (d t t) (tag d t X Y) := (dbl _ _ _).mpr (Or.inl rfl)
        have q : m t (d t t) := (dbl _ _ _).mpr (Or.inl rfl)
        exact ih _ p _ q _ sc s C E rfl st
      obtain ⟨e,h₁,k₁⟩ := go l
      obtain ⟨f,h₂,k₂⟩ := go r
      exact ⟨.node o e f,subst_children o a h₁ h₂,subst_children o b k₁ k₂⟩
  obtain ⟨t,h⟩ := cert.2
  exact all _ t P Q rfl h

#print axioms Derives.sound

theorem Child.weaken (sub : SetImage.Sub m T U) (h : Child m d T t X Y) :
    Child m d U t X Y := by
  obtain ⟨r,xt,yt⟩ := h
  exact ⟨r,sub _ xt,yt⟩

theorem Local.weaken (sub : SetImage.Sub m T U) (h : Local m d A B T t P Q) :
    Local m d A B U t P Q := by
  rcases h with leaf|⟨x,y,z,w,l,r,q⟩
  · exact Or.inl leaf
  · exact Or.inr ⟨x,y,z,w,l.weaken sub,r.weaken sub,q⟩

theorem low_present (W : Layers m d D L) (aD : m A D) (R : Rel V) :
    ∃ P, m P D ∧ Presents m d A P R := by
  obtain ⟨i,ai,_⟩ := W.joint A A aD aD
  obtain ⟨P,pD,ok⟩ := W.code i R
  exact ⟨P,pD,fun x y xa ya => ok x y (W.transL _ _ ai _ xa) (W.transL _ _ ai _ ya)⟩

theorem union3 (W : Layers m d D L) (tD : m T D) (uD : m U D) {z : V} (zD : m z D) :
    ∃ S, m S D ∧ ∀ x, m x S ↔ m x T ∨ m x U ∨ x=z := by
  obtain ⟨k,tk,uk⟩ := W.joint _ _ tD uD
  obtain ⟨j,kj,zj⟩ := W.joint _ _ (W.layer k) zD
  obtain ⟨S,sD,h⟩ := W.subsets _ (W.layer j) (fun x => m x T ∨ m x U ∨ x=z)
  refine ⟨S,sD,fun x => ?_⟩
  rw [h]
  refine ⟨And.right,fun e => ⟨?_,e⟩⟩
  rcases e with a|b|eq
  · exact W.transL _ _ kj _ (W.transL _ _ tk _ a)
  · exact W.transL _ _ kj _ (W.transL _ _ uk _ b)
  · rw [eq]; exact zj

theorem low_tag (W : Layers m d D L) (tD : m t D) (pD : m P D) (qD : m Q D) :
    m (tag d t P Q) D :=
  W.low_pair tD (W.low_pair pD qD)

/-- One resident certificate for each external expression.
We never ask either structure to collect all certificates. -/
theorem complete (W : Layers m d D L) (aD : m A D) (bD : m B D) (e : Expr) :
    ∃ T P Q, m T D ∧ m P D ∧ m Q D ∧ Derives m d A B T P Q ∧
       Presents m d A P (eval m d A e) ∧ Presents m d B Q (eval m d B e) := by
  induction e with
  | base a =>
    obtain ⟨P,pD,p⟩ := low_present W aD (atom m d A a)
    obtain ⟨Q,qD,q⟩ := low_present W bD (atom m d B a)
    let u := tag d A P Q
    have uD := low_tag W aD pD qD
    refine ⟨d u u,P,Q,W.low_double uD uD,pD,qD,⟨?_,A,(W.dbl _ _ _).mpr (Or.inl rfl)⟩,p,q⟩
    intro v vu
    have eq : v=u := ((W.dbl _ _ _).mp vu).elim id id
    exact ⟨A,P,Q,eq,Or.inl ⟨a,p,q⟩⟩
  | node o l r il ir =>
    obtain ⟨T,X,Y,tD,_,_,⟨vt,a,at'⟩,xl,yl⟩ := il
    obtain ⟨U,Z,H,uD,_,_,⟨vu,b,bu⟩,zr,hr⟩ := ir
    obtain ⟨P,pD,p⟩ := low_present W aD (applyOp m A (rel m d X) (rel m d Z) o)
    obtain ⟨Q,qD,q⟩ := low_present W bD (applyOp m B (rel m d Y) (rel m d H) o)
    let t := d (tag d a X Y) (tag d b Z H)
    have td : m t D := W.low_double (W.trans _ tD _ at') (W.trans _ uD _ bu)
    obtain ⟨S,sD,ss⟩ := union3 W tD uD (low_tag W td pD qD)
    have ts : SetImage.Sub m T S := fun x xt => (ss _).mpr (Or.inl xt)
    have us : SetImage.Sub m U S := fun x xu => (ss _).mpr (Or.inr (Or.inl xu))
    refine ⟨S,P,Q,sD,pD,qD,⟨?_,t,(ss _).mpr (Or.inr (Or.inr rfl))⟩,
      subst_children o p xl zr,subst_children o q yl hr⟩
    intro v vs
    rcases (ss _).mp vs with a'|b'|eq
    · obtain ⟨c,E,I,vh,ok⟩ := vt _ a'
      exact ⟨c,E,I,vh,ok.weaken ts⟩
    · obtain ⟨c,E,I,vh,ok⟩ := vu _ b'
      exact ⟨c,E,I,vh,ok.weaken us⟩
    · exact ⟨t,P,Q,eq,Or.inr ⟨X,Y,Z,H,
        ⟨a,ts _ at',(W.dbl _ _ _).mpr (Or.inl rfl)⟩,
        ⟨b,us _ bu,(W.dbl _ _ _).mpr (Or.inr rfl)⟩,o,p,q⟩⟩

#print axioms complete

end LaverCopy.Traces.Binary
