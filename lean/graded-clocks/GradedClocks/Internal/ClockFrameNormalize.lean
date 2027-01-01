import GradedClocks.Internal.ClockPrivateFrames
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace Aperture.Graded.RoleContext.PrivateFrames

def normCount (n : Nat) : Nat := if n=0 then 0 else 1
def NormRel (n m : Nat) : Prop := m=normCount n

theorem loopRawMarker {x f : V} {k : List I} {n : Nat}
 (h : StateGood (.run x (.loop n f::k))) : RawMarker x := by
 cases h with
 | run hx hk hp =>
   cases hk with
   | loop hf hb hk => exact opaqueRaw hx (outsideOpaque hx hp.1)

theorem Exec.noReject {x y : V} {u : List I} {n : Nat} (h : Exec x u y n)
 (hr : BlocksByGuards (.run x u)) : False := by
 induction h with
 | nil => cases hr
 | @next x y z o k l n a hl e h ih =>
   apply ih
   cases hr with
   | next hg hn =>
     have he := stepAppend (clock 0 4) x [] k a o hl
     simp only [List.nil_append,e,extend] at he
     rw [←he]
     exact hn a

theorem Birth.noReject {x y : V} {u : List I} {n : Nat} (h : Birth x u y n)
 (hr : BlocksByGuards (.run x u)) : False := by
 induction h with
 | here => exact hr.noDot
 | @next x y z o k l n a hl e h ih =>
   apply ih
   cases hr with
   | next hg hn =>
     have he := stepAppend (clock 0 4) x [] k a o hl
     simp only [List.nil_append,e,extend] at he
     rw [←he]
     exact hn a

/-- A completed actual loop leaves an opaque outside accumulator, using
only its checked literal loop invariant and finite frame decomposition. -/
theorem Exec.loopExitMarker {x y f : V} {n m : Nat} {k : List I}
 (h : Exec x [.loop n f] y m) (hg : StateGood (.run x (.loop n f::k))) :
 RawMarker y := by
 cases n with
 | zero =>
   cases h with
   | next a hl e ht =>
     simp [step] at e
     obtain ⟨rfl,rfl⟩:=e
     cases ht
     exact loopRawMarker hg
 | succ n =>
   cases h with
   | next a hl e ht =>
     simp [step] at e
     obtain ⟨rfl,rfl⟩:=e
     have hs := stepGood x k (.loop (n+1) f) a hg
     obtain ⟨z,i,j,hij,hi,hj⟩:=Exec.split (u:=[.call (wrap 4 f)]) (v:=[.loop n f]) ht
     have hz := hi.good (.loop n f::k) hs
     exact loopExitMarker hj hz
 termination_by n

/-- A birth inside an actual loop occurs in one actual call of its step.
Skipped earlier iterations are represented by the opaque accumulator
in the selected loop-entry state. -/
theorem Birth.loopExtract {x y f : V} {n m : Nat} {k : List I}
 (h : Birth x [.loop n f] y m) (hg : StateGood (.run x (.loop n f::k))) :
 ∃ z i j, i<m ∧ StateGood (.run z (.loop (j+1) f::k)) ∧
   Birth z [.call (wrap 4 f)] y i := by
 cases n with
 | zero =>
   cases h with
   | next a hl e ht =>
     simp [step] at e
     obtain ⟨rfl,rfl⟩:=e
     cases ht
 | succ n =>
   cases h with
   | next a hl e ht =>
     simp [step] at e
     obtain ⟨rfl,rfl⟩:=e
     have hs := stepGood x k (.loop (n+1) f) a hg
     cases Birth.split (u:=[.call (wrap 4 f)]) (v:=[.loop n f]) ht with
     | inl h =>
       obtain ⟨i,rfl,hi⟩:=h
       exact ⟨x,i,n,by omega,hg,hi⟩
     | inr h =>
       obtain ⟨z,i,j,hij,hi,hj⟩:=h
       have hz := hi.good (.loop n f::k) hs
       obtain ⟨w,b,c,hbc,hw,hh⟩:=loopExtract hj hz
       exact ⟨w,b,c,by omega,hw,hh⟩
 termination_by n


theorem StackMatch.append {R : Nat → Nat → Prop} {u v k l : List I}
 (h : RoleContext.StackMatch R u v) (ht : RoleContext.StackMatch R k l) :
 RoleContext.StackMatch R (u++k) (v++l) := by
 induction h <;> first | exact ht | constructor <;> assumption

theorem StackMatch.headTail {R : Nat → Nat → Prop} {o q : I} {u v : List I}
 (h : RoleContext.StackMatch R (o::u) (q::v)) :
 RoleContext.StackMatch R [o] [q] ∧ RoleContext.StackMatch R u v := by
 cases h <;> constructor <;> first | assumption | constructor <;> first | assumption | exact .nil

theorem StackMatch.nonempty {R : Nat → Nat → Prop} {o : I} {u v : List I}
 (h : RoleContext.StackMatch R (o::u) v) : ∃ q w, v=q::w := by
 cases h <;> exact ⟨_,_,rfl⟩

def digitFor (o : I) (a : Nat) : Nat :=
 match o with
 | .build .. | .wire .. => a
 | _ => 0

theorem localDigitEq (x : V) (k : List I) (o : I) (a : Nat) (ho : Local o) :
 step (clock 0 4) x k a o=Early.step (clock 0 4) x k (digitFor o a) o := by
 cases o <;> try rfl
 · contradiction
 · rename_i f; cases f <;> rfl
 · rename_i n f; cases n <;> rfl
 · contradiction

theorem localPair {o q : I} (hm : RoleContext.StackMatch NormRel [o] [q]) (ho : Local o) (a : Nat) :
 Local q ∧ digitFor o a=digitFor q a := by
 cases hm <;> first | exact ⟨trivial,rfl⟩ | contradiction

def NoPositiveLoop (o : I) : Prop :=
 ∀ n f, o=.loop (n+1) f → False

theorem localHeadMatch {x y : V} (hx : BoxMatch NormRel x y) {o q : I}
 (hm : RoleContext.StackMatch NormRel [o] [q]) (a : Nat)
 (ho : Local o) (hn : NoPositiveLoop o) :
 StateMatch NormRel (step (clock 0 4) x [] a o) (step (clock 0 4) y [] a q) ∨
 (BlocksByGuards (.run x [o]) ∧ BlocksByGuards (.run y [q])) := by
 obtain ⟨hq,hd⟩:=localPair hm ho a
 rw [localDigitEq x [] o a ho,localDigitEq y [] q a hq,←hd]
 apply templateStepMatch hx hm (digitFor o a)
 · intro e; subst o; exact ho
 · intro f e; subst o; exact False.elim ho
 · intro n m f g e1 e2 hr
   cases n with
   | zero => exact .inl ⟨rfl,hr⟩
   | succ n => exact False.elim (hn n f e1)

theorem localHeadAdvance {x y z : V} {o q : I} {u : List I}
 (hx : BoxMatch NormRel x y) (hm : RoleContext.StackMatch NormRel [o] [q])
 (a : Nat) (ho : Local o) (hn : NoPositiveLoop o)
 (e : step (clock 0 4) x [] a o=.run z u) :
 (∃ w v, step (clock 0 4) y [] a q=.run w v ∧
   BoxMatch NormRel z w ∧ RoleContext.StackMatch NormRel u v) ∨
 BlocksByGuards (.run x [o]) := by
 rcases localHeadMatch hx hm a ho hn with hp|hr
 · rw [e] at hp
   generalize ee: step (clock 0 4) y [] a q=t at hp
   cases hp with
   | run hx hk => exact .inl ⟨_,_,rfl,hx,hk⟩
 · exact .inr hr.1


theorem frameStepGood {x y : V} {o : I} {u v k : List I} (a : Nat)
 (ho : Local o) (e : step (clock 0 4) x [] a o=.run y v)
 (hg : StateGood (.run x ((o::u)++k))) : StateGood (.run y ((v++u)++k)) := by
 have hs := stepGood x (u++k) o a hg
 have he := stepAppend (clock 0 4) x [] (u++k) a o ho
 simp only [List.nil_append,e,extend] at he
 rw [he] at hs
 simpa [List.append_assoc] using hs

theorem Exec.normalize {x y z : V} {u v k l : List I} {n : Nat}
 (h : Exec x u z n) (hx : BoxMatch NormRel x y)
 (hs : RoleContext.StackMatch NormRel u v)
 (hg : StateGood (.run x (u++k))) (hy : StateGood (.run y (v++l))) :
 ∃ w m, Exec y v w m ∧ BoxMatch NormRel z w := by
 cases h with
 | nil =>
   cases hs
   exact ⟨y,0,.nil y,hx⟩
 | @next x x' z o u u' n a ho e ht =>
   obtain ⟨q,v,rfl⟩:=StackMatch.nonempty hs
   obtain ⟨hh,hk⟩:=StackMatch.headTail hs
   by_cases hn : NoPositiveLoop o
   · rcases localHeadAdvance hx hh a ho hn e with ⟨w,wops,ew,hw,hm⟩|hr
     · obtain ⟨hq,_⟩:=localPair hh ho a
       have hg' := frameStepGood a ho e hg
       have hy' := frameStepGood a hq ew hy
       obtain ⟨w',m,hm',hb⟩:=normalize ht hw (StackMatch.append hm hk) hg' hy'
       exact ⟨w',m+1,.next a hq ew hm',hb⟩
     · obtain ⟨w,i,j,hij,hi,hj⟩:=Exec.split (u:=[o]) (v:=u) (Exec.next a ho e ht)
       exact False.elim (hi.noReject hr)
   · obtain ⟨r,hr⟩:=Classical.not_forall.mp hn
     obtain ⟨f,hf⟩:=Classical.not_forall.mp hr
     have hO : o=.loop (r+1) f := Classical.byContradiction fun hne=>hf (fun e=>hne e)
     subst o
     cases hh with
     | @loop _ m _ g _ _ hrm hfg hnil =>
       have hm : m=1 := by simpa [NormRel,normCount] using hrm
       subst m
       simp [step] at e
       obtain ⟨rfl,rfl⟩:=e
       obtain ⟨x1,i,j,hij,hcall,hrest⟩:=Exec.split (u:=[.call (wrap 4 f)]) (v:=.loop r f::u) ht
       obtain ⟨x2,j1,j2,hjj,hloop,htail⟩:=Exec.split (u:=[.loop r f]) (v:=u) hrest
       have hg1 : StateGood (.run x ([.call (wrap 4 f)]++(.loop r f::u++k))) := stepGood x (u++k) (.loop (r+1) f) a hg
       have hy1 : StateGood (.run y ([.call (wrap 4 g)]++(.loop 0 g::v++l))) := stepGood y (v++l) (.loop 1 g) a hy
       obtain ⟨w1,m1,hcall',_⟩:=normalize hcall hx (.call (.guard hfg) .nil) hg1 hy1
       have hg2 := hcall.good (.loop r f::u++k) hg1
       have hy2 := hcall'.good (.loop 0 g::v++l) hy1
       have hx2 := hloop.loopExitMarker hg2
       have hw1 := loopRawMarker hy2
       have hg3 := hloop.good (u++k) hg2
       have hy3 := stepGood w1 (v++l) (.loop 0 g) a hy2
       obtain ⟨w2,m2,htail',he⟩:=normalize htail (.marker hx2 hw1) hk hg3 hy3
       have hzero : Exec w1 (.loop 0 g::v) w2 (m2+1) := .next a trivial rfl htail'
       have hall := hcall'.append hzero
       exact ⟨w2,m1+(m2+1)+1,.next a trivial rfl hall,he⟩
 termination_by n
 decreasing_by all_goals omega


theorem normDotRight {f : V} (h : BoxMatch NormRel .dot f) : f=.dot := by
 cases h with
 | marker h1 h2 => exact False.elim (h1.1.elim id id)
 | dot => rfl

theorem Birth.normalize {x y z : V} {u v k l : List I} {n : Nat}
 (h : Birth x u z n) (hx : BoxMatch NormRel x y)
 (hs : RoleContext.StackMatch NormRel u v)
 (hg : StateGood (.run x (u++k))) (hy : StateGood (.run y (v++l))) :
 ∃ w m, Birth y v w m ∧ BoxMatch NormRel z w := by
 cases h with
 | here x u =>
   cases hs with
   | call hf hk =>
     obtain rfl:=normDotRight hf
     exact ⟨y,0,.here y _,hx⟩
 | @next x x' z o u u' n a ho e ht =>
   obtain ⟨q,v,rfl⟩:=StackMatch.nonempty hs
   obtain ⟨hh,hk⟩:=StackMatch.headTail hs
   by_cases hn : NoPositiveLoop o
   · rcases localHeadAdvance hx hh a ho hn e with ⟨w,wops,ew,hw,hm⟩|hr
     · obtain ⟨hq,_⟩:=localPair hh ho a
       have hg' := frameStepGood a ho e hg
       have hy' := frameStepGood a hq ew hy
       obtain ⟨w',m,hm',hb⟩:=normalize ht hw (StackMatch.append hm hk) hg' hy'
       exact ⟨w',m+1,.next a hq ew hm',hb⟩
     · rcases Birth.split (u:=[o]) (v:=u) (Birth.next a ho e ht) with ⟨i,hi,hh⟩|⟨w,i,j,hij,hi,hj⟩
       · exact False.elim (hh.noReject hr)
       · exact False.elim (hi.noReject hr)
   · obtain ⟨r,hr⟩:=Classical.not_forall.mp hn
     obtain ⟨f,hf⟩:=Classical.not_forall.mp hr
     have hO : o=.loop (r+1) f := Classical.byContradiction fun hne=>hf (fun e=>hne e)
     subst o
     cases hh with
     | @loop _ m _ g _ _ hrm hfg hnil =>
       have hm : m=1 := by simpa [NormRel,normCount] using hrm
       subst m
       rcases Birth.split (u:=[.loop (r+1) f]) (v:=u) (Birth.next a ho e ht) with ⟨i,hi,hbirth⟩|⟨w,i,j,hij,hex,hbirth⟩
       · obtain ⟨x1,j1,j2,hj,hg0,hb⟩:=hbirth.loopExtract (k:=u++k) hg
         have hx1 := loopRawMarker hg0
         have hy0 := loopRawMarker hy
         have hg1 : StateGood (.run x1 ([.call (wrap 4 f)]++(.loop j2 f::u++k))) :=
           stepGood x1 (u++k) (.loop (j2+1) f) a hg0
         have hy1 : StateGood (.run y ([.call (wrap 4 g)]++(.loop 0 g::v++l))) := stepGood y (v++l) (.loop 1 g) a hy
         obtain ⟨w1,m1,hcall',hmatch⟩:=normalize hb (.marker hx1 hy0) (.call (.guard hfg) .nil) hg1 hy1
         have hb' := hcall'.append (.loop 0 g::v)
         exact ⟨w1,m1+1,.next a trivial rfl hb',hmatch⟩
       · have hi : 0<i := by cases hex; omega
         obtain ⟨w1,m1,hex',hmatch⟩:=Exec.normalize hex hx (.loop (by simp [NormRel,normCount]) hfg .nil) hg hy
         have hg' := hex.good (u++k) hg
         have hy' := hex'.good (v++l) hy
         obtain ⟨w2,m2,hbirth',hmatch'⟩:=normalize hbirth hmatch hk hg' hy'
         exact ⟨w2,m1+m2,hex'.birthAppend hbirth',hmatch'⟩
 termination_by n
 decreasing_by all_goals omega

#print axioms Exec.normalize
#print axioms Birth.normalize
#print axioms Exec.noReject
#print axioms Birth.noReject
#print axioms Exec.loopExitMarker
#print axioms Birth.loopExtract
end Aperture.Graded.RoleContext.PrivateFrames
