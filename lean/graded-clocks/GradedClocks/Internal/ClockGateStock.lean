import GradedClocks.Internal.ClockFiniteHeight
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace Aperture.Graded.RoleContext.PrivateFrames

mutual
def Stock (P : V→Prop) : V → Prop
 | .gate f => P f ∧ Stock P f
 | .tag _ _ f | .arr _ _ _ _ f | .pair _ _ _ f | .iter _ f | .guard _ _ _ f => Stock P f
 | .clos _ l => PoolStock P l
 | _ => True

def PoolStock (P : V→Prop) : List V → Prop
 | [] => True
 | x::l => Stock P x ∧ PoolStock P l
end

def OpStock (P : V→Prop) : I → Prop
 | .build _ l | .second _ l => PoolStock P l
 | .call f | .ask f | .loop _ f => Stock P f
 | _ => True

def ListStock (P : V→Prop) : List I → Prop
 | [] => True
 | o::k => OpStock P o ∧ ListStock P k

def StateStock (P : V→Prop) : State Nat Nat → Prop
 | .blocked => True
 | .run x k => Stock P x ∧ ListStock P k

mutual
theorem stockMono {P Q : V→Prop} (h : ∀ f, P f→Q f) (x : V) : Stock P x → Stock Q x := by
 cases x with
 | gate f => exact fun hx=>⟨h _ hx.1,stockMono h f hx.2⟩
 | tag c i f => exact stockMono h f
 | clos p u => exact poolMono h u
 | arr u v z r f => exact stockMono h f
 | pair u z r f => exact stockMono h f
 | iter n f => exact stockMono h f
 | guard d m r f => exact stockMono h f
 | _ => exact fun _=>trivial
 termination_by sizeOf x

theorem poolMono {P Q : V→Prop} (h : ∀ f, P f→Q f) (u : List V) : PoolStock P u → PoolStock Q u := by
 cases u with
 | nil => exact fun _=>trivial
 | cons x u => exact fun hx=>⟨stockMono h x hx.1,poolMono h u hx.2⟩
 termination_by sizeOf u
end

theorem opMono {P Q : V→Prop} (h : ∀ f, P f→Q f) (o : I) : OpStock P o→OpStock Q o := by
 cases o <;> first | exact fun _=>trivial | exact poolMono h _ | exact stockMono h _

theorem listMono {P Q : V→Prop} (h : ∀ f, P f→Q f) (u : List I) : ListStock P u→ListStock Q u := by
 induction u with
 | nil => exact fun _=>trivial
 | cons o u ih => exact fun h' => ⟨opMono h o h'.1,ih h'.2⟩

theorem stateMono {P Q : V→Prop} (h : ∀ f, P f→Q f) (s : State Nat Nat) :
 StateStock P s → StateStock Q s := by
 cases s with
 | blocked => exact fun _=>trivial
 | run x k => exact fun hs=>⟨stockMono h x hs.1,listMono h k hs.2⟩

theorem stockAtom {P : V→Prop} {x u : V} {c i : Nat} (hx : Stock P x)
 (e : atom x=some (c,i,u)) : Stock P u := by
 cases x with
 | dot => simp [atom] at e; obtain ⟨rfl,rfl,rfl⟩:=e; trivial
 | tag => simp [atom] at e; obtain ⟨rfl,rfl,rfl⟩:=e; exact hx
 | guard h m r x =>
   simp only [atom] at e
   cases ha:atom x with
   | none => simp [ha] at e
   | some z =>
     obtain ⟨b,j,v⟩:=z
     cases hm:m.get r b j with
     | none => simp [ha,hm] at e
     | some q =>
       simp [ha,hm] at e
       obtain ⟨_,rfl,rfl,rfl⟩:=e
       exact stockAtom (x:=x) (u:=v) hx ha
 | _ => contradiction
 termination_by sizeOf x

theorem pickStock {P : V→Prop} {u : List V} (hu : PoolStock P u) (a : Nat) (k : List I)
 (hk : ListStock P k) : StateStock P (pick u a k) := by
 cases u with
 | nil => trivial
 | cons x u =>
   cases a with
   | zero => exact ⟨hu.1,hk⟩
   | succ a => exact pickStock hu.2 a k hk
 termination_by a

theorem mapGuardStock {P : V→Prop} {u : List V} (hu : PoolStock P u) (h : Nat) (m : Link) (r : Bool) :
 PoolStock P (u.map (.guard h m r)) := by
 induction u with
 | nil => trivial
 | cons x u ih => exact ⟨hu.1,ih hu.2⟩

theorem hitStock {P : V→Prop} {x : V} {k : List I} (hx : Stock P x) (hk : ListStock P k)
 (d z c : Nat) (r : Bool) : StateStock P (hit d z r c x k) := by
 unfold hit
 split
 · trivial
 · cases r with
   | true => exact ⟨hx,hk⟩
   | false =>
     simp only [Bool.false_eq_true,ite_false]
     cases e:atom (wrap d x) with
     | none => trivial
     | some t =>
       obtain ⟨b,i,u⟩:=t
       simp only [e]
       split
       · split
         · exact ⟨stockAtom (u:=u) (show Stock P (wrap d x) from hx) e,hk⟩
         · trivial
       · trivial

/-- The only new gate payload is the literal argument to a raw dot call. -/
def DotStock (P : V→Prop) (x : V) (o : I) : Prop := o=.call .dot → P x

theorem stepStock {P : V→Prop} {x : V} {k : List I} {o : I}
 (h : StateStock P (.run x (o::k))) (hd : DotStock P x o) (a : Nat) :
 StateStock P (step (clock 0 4) x k a o) := by
 obtain ⟨hx,ho,hk⟩:=h
 cases o with
 | launch => exact ⟨hx,⟨trivial,trivial⟩,trivial,hk⟩
 | build p u =>
   simp only [step]
   split
   · exact pickStock ho _ _ hk
   · exact ⟨ho,hk⟩
   · exact ⟨hx,ho,ho,hk⟩
   · exact ⟨hx,ho,trivial,trivial,hk⟩
   · exact ⟨hx,ho,trivial,trivial,hk⟩
 | second p u => exact ⟨hx,ho,hx,hk⟩
 | transport => exact ⟨hx,hk⟩
 | call f =>
   cases f with
   | dot => exact ⟨⟨hd rfl,hx⟩,hk⟩
   | clos p u => exact ⟨hx,⟨hx,ho⟩,hk⟩
   | arr => exact ⟨hx,trivial,ho,trivial,hk⟩
   | num => exact ⟨hx,hk⟩
   | iter => exact ⟨hx,ho,hk⟩
   | guard d m r f => cases d with
     | zero => trivial
     | succ d => exact ⟨hx,ho,trivial,hk⟩
   | _ => trivial
 | «unseal» => exact ⟨hx,trivial,hk⟩
 | opening =>
   cases x with
   | clos p u => exact ⟨hx,mapGuardStock hx _ _ _,hk⟩
   | pair => exact ⟨hx,trivial,trivial,hk⟩
   | guard d m r f => cases d with
     | zero => trivial
     | succ d => exact ⟨hx,trivial,trivial,hk⟩
   | num n b => cases b <;> trivial
   | _ => trivial
 | wire w z r =>
   simp only [step]
   split
   · exact ⟨hx,hk⟩
   · exact hitStock hx hk _ _ _ _
   · exact ⟨hx,hk⟩
   · exact ⟨hx,hk⟩
 | loop n f =>
   cases n with
   | zero => exact ⟨hx,hk⟩
   | succ n => exact ⟨hx,ho,ho,hk⟩
 | observe =>
   simp only [step]
   split
   · exact ⟨hx,trivial⟩
   · rename_i f e
     have h' := stockAtom (show Stock P (wrap 4 x) from hx) e
     exact ⟨hx,h'.2,hk⟩
   · trivial
 | ask f => exact ⟨trivial,ho,trivial,hk⟩

theorem earlyStepStock {P : V→Prop} {x : V} {k : List I} {o : I}
 (h : StateStock P (.run x (o::k))) (hd : DotStock P x o) (a : Nat) :
 StateStock P (Early.step (clock 0 4) x k a o) := by
 cases o with
 | call f =>
   cases f <;> try exact stepStock h hd a
   simp only [Early.step]
   split
   · exact stepStock h hd a
   · exact ⟨⟨hd rfl,h.1⟩,trivial,trivial⟩
 | _ => exact stepStock h hd a

#print axioms stockMono
#print axioms stockAtom
#print axioms earlyStepStock
end Aperture.Graded.RoleContext.PrivateFrames
