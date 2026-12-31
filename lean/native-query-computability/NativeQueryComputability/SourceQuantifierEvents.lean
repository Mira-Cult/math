import NativeQueryComputability.SourceNumberEvents
import NativeQueryComputability.SourceTypeCompiler
import GradedClocks.Internal.ApertureTierSetRules
import GradedClocks.Internal.ApertureTierNumRules
import NativeQueryComputability.SourceEventPrune

/-! The actual source quantifier templates. The event list ignores
proof-valued WF, typing and grade equalities but retains every
annotation and address of the dependent source compiler. -/
namespace NativeQuery.SourceQuantifierEvents
open Z3Source Aperture.Tier.Source
open Aperture.Tier (Ty)
open NativeQuery.SourceLogicalEvents NativeQuery.SourceCheckEvents
open NativeQuery.SourceNumberEvents NativeQuery.SourceEventPrune
open Aperture.Tier.Native.Ask (Check)
local infixr:67 " +: " => Frame.push

variable {c : Ctx} {L K : List Fm} {a : Fm} {x : NumTm}

-- Grade transports are invisible to raw events.
theorem eventsGrade {g g' : Nat} {Γ : List Ty} {m : Aperture.Pure.Oracle.E} {a : Ty}
    (e : g=g') (d : Check g Γ m a) : events (e ▸ d)=events d := by cases e; rfl

theorem eventsGradeCast {g g' : Nat} {Γ : List Ty} {m : Aperture.Pure.Oracle.E} {a : Ty}
    (e : g=g') (d : Check g Γ m a) : events (cast (congrArg (fun i=>Check i Γ m a) e) d)=events d := by cases e; rfl

@[simp] theorem eventsTameTypeCast {g : Nat} {Γ : List Ty} {m : Aperture.Pure.Oracle.E} {a a' : Ty}
    (e : a=a') (d : Tame.Check g Γ m a) :
    events ((cast (congrArg (fun j=>Tame.Check g Γ m j) e) d).typing)=events d.typing := by cases e; rfl
@[simp] theorem eventsTameTypeMpr {g : Nat} {Γ : List Ty} {m : Aperture.Pure.Oracle.E} {a a' : Ty}
    (e : a'=a) (d : Tame.Check g Γ m a) :
    events (((congrArg (fun j=>Tame.Check g Γ m j) e).mpr d).typing)=events d.typing := by cases e; rfl
theorem eventsTameGradeHEq {g g' : Nat} {Γ Γ' : List Ty} {m m' : Aperture.Pure.Oracle.E} {a a' : Ty}
    (d : Tame.Check g Γ m a) (d' : Tame.Check g' Γ' m' a') (hg:g=g')
    (hΓ:Γ=Γ') (hm:m=m') (ha:a=a') (hd:HEq d d') : events d.typing=events d'.typing := by
  subst g'; subst Γ'; subst m'; subst a'; cases hd; rfl

theorem eventsTameMprOf {g : Nat} {Γ : List Ty} {m : Aperture.Pure.Oracle.E} {a a' : Ty}
    (h : Tame.Check g Γ m a'=Tame.Check g Γ m a) (d : Tame.Check g Γ m a) (e:a'=a) :
    events (h.mpr d).typing=events d.typing := by cases e; rfl

theorem eventsTameCastOf {g : Nat} {Γ : List Ty} {m : Aperture.Pure.Oracle.E} {a a' : Ty}
    (h : Tame.Check g Γ m a=Tame.Check g Γ m a') (d : Tame.Check g Γ m a) (e:a=a') :
    events (cast h d).typing=events d.typing := by cases e; rfl

theorem numericAllLExact (good : x.wf c=true) (d : Proof c (a.subst .nat 0 (.num x)::L) K)
    (Δ : Frame c) (l : Ls Δ (.all .nat a::L)) (k : Rs Δ K) :
    emitProof (Num.specialize good d) Δ l k=
      bindE G G (events (numberTyped x Δ good).typing)
        (bindE (ty (a.subst .nat 0 (.num x))) G (callE (l.top+1) 0)
          (emitProof d (ty (a.subst .nat 0 (.num x))+:G+:Δ) (.add 0 rfl ((l.tail.up _).up _)) ((k.up _).up _))) := rfl

def numPackageE (a : Ty) (e : Events) : Events :=
  lamE (fn G (fn a G)) G (bindE G G e (bindE (fn a G) G (callE 1 0) (callE 0 3)))

theorem numericExRExact (good : x.wf c=true) (d : Proof c L (a.subst .nat 0 (.num x)::K))
    (Δ : Frame c) (l : Ls Δ L) (k : Rs Δ (.ex .nat a::K)) :
    emitProof (Num.exhibit good d) Δ l k=
      bindE (dual (a.subst .nat 0 (.num x))) G
        (lamE (ty a) G (bindE (ty (.ex .nat a)) G
          (numPackageE (ty a) (events (numberTyped x (fn G (dual a)+:ty a+:Δ) good).typing)) (callE (k.top+2) 0)))
        (emitProof d (dual (a.subst .nat 0 (.num x))+:Δ) (l.up _) (.add 0 rfl (k.tail.up _))) := by
  simp only [emitProof,Num.exhibit,Tame.Check.bind,events,id_eq]
  rw [eventsTameMprOf _ _ (congrArg (fun t=>fn t G) (Num.tySub 0 x a))]
  rfl

theorem eventsCastTameGrade {g g' : Nat} {Γ : List Ty} {m : Aperture.Pure.Oracle.E} {a : Ty}
    (e : g=g') (d : Tame.Check g Γ m a) :
    events ((cast (congrArg (fun j=>Tame.Check j Γ m a) e) d).typing)=events d.typing := by cases e; rfl

theorem numericAllRExact (e : c.allows .nat=true) (s : Stable (c.push .nat) a)
    (d : Proof (c.push .nat) (L.map (Fm.lift .nat 0)) (a::K.map (Fm.lift .nat 0)))
    (Δ : Frame c) (l : Ls Δ L) (k : Rs Δ (.all .nat a::K)) :
    emitProof (Num.universality e s d) Δ l k=
      bindE (fn G (ty a)) G
        (lamE G (ty a) (events (realizeTyped s d (Δ.pushNum e) (Num.above e l) (Num.below e k.tail)).typing))
        (callE (k.top+1) 0) := by
  simp [emitProof,Num.universality,Tame.Check.bind,Tame.Check.lam,Tame.Check.call,events,bindE,lamE,callE]
  apply eventsTameGradeHEq
  · exact (gradePush _ _).symm
  · rfl
  · rfl
  · rfl
  · exact cast_heq _ _

theorem numericExLExact (e : c.allows .nat=true)
    (d : Proof (c.push .nat) (a::L.map (Fm.lift .nat 0)) (K.map (Fm.lift .nat 0)))
    (Δ : Frame c) (l : Ls Δ (.ex .nat a::L)) (k : Rs Δ K) :
    emitProof (Num.unpack e d) Δ l k=
      bindE (fn G (dual a)) G
        (lamE G (dual a) (lamE (ty a) G
          (emitProof d (ty a+:Δ.pushNum e) (.add 0 rfl ((Num.above e l.tail).up _)) ((Num.below e k).up _))))
        (callE (l.top+1) 0) := by
  simp [emitProof,Num.unpack,Tame.Check.bind,Tame.Check.lam,Tame.Check.call,events,bindE,lamE,callE]
  apply eventsTameGradeHEq
  · exact (gradePush _ _).symm
  · rfl
  · rfl
  · rfl
  · exact cast_heq _ _

-- A named positive argument is specialized using the actual two
-- methods in the caller frame. The type substitution is not inferred
-- from emitted events; it is the original instantiation.
def specE (j : Nat) (a b : Ty) (body : Events) : Events :=
  body++[event 8 (direct b) (specOperand j a)]

def genE (j : Nat) (a : Ty) (body : Events) : Events :=
  [event 9 none none j]++body++[event 10 none none j,event 7 (direct (.all j a)) none 0 j]

def useE (j i : Nat) (a b : Ty) (f s d : Nat) : Events :=
  bindE (methods j i b) b
    (specE j (Aperture.Tier.Alias.long j i) (methods j i b) (retE (allT j a) f))
    (bindE (fn (gdT j i) b) b (callE 0 (s+1)) (callE 0 (d+2)))

theorem useExact {r : Nat} {Γ : List Ty} {j i f s d : Nat} {a : Ty}
    (hj : j≤r) (p : Γ[f]?=some (allT j a)) (x : Γ[s]?=some (stT j i)) (y : Γ[d]?=some (gdT j i)) :
    events (useTyped hj p x y).typing=useE j i a (Aperture.Tier.inst j 0 (Aperture.Tier.Alias.long j i) a) f s d := by
  simp only [useTyped,Tame.Check.bind,events,openName]
  rw [eventsTameMprOf _ _ (specialized j i a).symm]
  unfold useE specE retE bindE callE
  simp [Tame.Check.named,Tame.Check.spec,Tame.Check.ret,Tame.Check.call,events,Signature.bind,specialized]

theorem setAllLExact (t : SortTy) (allow : c.allows (.set t)=true)
    (i : Nat) (hi : i<c.depth (.set t))
    (p : Proof c (a.subst (.set t) 0 (.setVar t i)::L) K)
    (Δ : Frame c) (l : Ls Δ (.all (.set t) a::L)) (k : Rs Δ K) :
    emitProof (specializeLeft t allow i hi p) Δ l k=
      bindE (ty (a.subst (.set t) 0 (.setVar t i))) G
        (useE t.level i (ty a) (ty (a.subst (.set t) 0 (.setVar t i))) l.top (Δ.st t i) (Δ.gd t i))
        (emitProof p (ty (a.subst (.set t) 0 (.setVar t i))+:Δ) (.add 0 rfl (l.tail.up _)) (k.up _)) := by
  simp only [emitProof,specializeLeft,leftTyped,events,bindE,Tame.Check.bind,atSet]
  rw [eventsTameMprOf _ _ (atName t a 0 i)]
  erw [useExact]
  rw [←atName]
  rfl

def setPackageE (j i : Nat) (a b : Ty) (f s d : Nat) : Events :=
  lamE (allT j (fn a G)) G
    (bindE (fn b G) G (useE j i (fn a G) (fn b G) 0 (s+1) (d+1)) (callE 0 (f+2)))

theorem eventsTameMpOf {g : Nat} {Γ : List Ty} {m : Aperture.Pure.Oracle.E} {a a' : Ty}
    (h : Tame.Check g Γ m a=Tame.Check g Γ m a') (d : Tame.Check g Γ m a) (e:a=a') :
    events (h.mp d).typing=events d.typing := by cases e; rfl

theorem packageExact {r : Nat} {Γ : List Ty} {t : SortTy} {i f s d : Nat} {u : Fm}
    (hj : t.level≤r) (p : Γ[f]?=some (ty (u.subst (.set t) 0 (.setVar t i))))
    (x : Γ[s]?=some (stT t.level i)) (y : Γ[d]?=some (gdT t.level i)) :
    events (packageTyped t hj p x y).typing=
      setPackageE t.level i (ty u) (ty (u.subst (.set t) 0 (.setVar t i))) f s d := by
  simp only [packageTyped,Tame.Check.lam,events,Tame.Check.bind,setPackageE,lamE,bindE,callE,Tame.Check.call]
  have hn : Aperture.Tier.inst t.level 0 (Aperture.Tier.Alias.long t.level i) G=G := by rw [Aperture.Tier.Alias.resolved]; rfl
  erw [eventsTameMpOf _ _ (congrArg (fun v=>fn (Aperture.Tier.inst t.level 0 (Aperture.Tier.Alias.long t.level i) (ty u)) v) hn)]
  erw [eventsTameMpOf _ _ Aperture.Tier.Scan.instArr]
  erw [useExact]
  rw [Aperture.Tier.Scan.instArr,hn,←atName]
  rfl

theorem setExRExact (t : SortTy) (allow : c.allows (.set t)=true)
    (i : Nat) (hi : i<c.depth (.set t))
    (p : Proof c L (a.subst (.set t) 0 (.setVar t i)::K))
    (Δ : Frame c) (l : Ls Δ L) (k : Rs Δ (.ex (.set t) a::K)) :
    emitProof (specializeRight t allow i hi p) Δ l k=
      bindE (dual (a.subst (.set t) 0 (.setVar t i))) G
        (lamE (ty (a.subst (.set t) 0 (.setVar t i))) G
          (bindE (ty (.ex (.set t) a)) G
            (setPackageE t.level i (ty a) (ty (a.subst (.set t) 0 (.setVar t i))) 0 (Δ.st t i+1) (Δ.gd t i+1))
            (callE (k.top+2) 0)))
        (emitProof p (dual (a.subst (.set t) 0 (.setVar t i))+:Δ) (l.up _) (.add 0 rfl (k.tail.up _))) := by
  simp [emitProof,specializeRight,events,Tame.Check.bind,rightTyped,Tame.Check.lam,packageExact,bindE,callE,lamE,Tame.Check.call]
  rfl

theorem setAllRExact (t : SortTy) (e : c.allows (.set t)=true) (s : Stable (c.push (.set t)) a)
    (p : Proof (c.push (.set t)) (L.map (next t)) (a::K.map (next t)))
    (Δ : Frame c) (l : Ls Δ L) (k : Rs Δ (.all (.set t) a::K)) :
    emitProof (abstractRight t e s p) Δ l k=
      bindE (allT t.level (ty a)) G
        (genE t.level (methods t.level 0 (ty a))
          (lamE (stT t.level 0) (fn (gdT t.level 0) (ty a))
            (lamE (gdT t.level 0) (ty a) (events (realizeTyped s p (Frame.enter t e Δ) (above t e l) (below t e k.tail)).typing))))
        (callE (k.top+1) 0) := by
  simp [emitProof,abstractRight,events,Tame.Check.bind,Tame.Check.lam,Tame.Check.gen,Tame.Check.call,bindE,lamE,callE,genE]
  apply eventsTameGradeHEq
  · exact (gradePush _ _).symm
  · rfl
  · rfl
  · rfl
  · exact cast_heq _ _

theorem setExLExact (t : SortTy) (e : c.allows (.set t)=true)
    (p : Proof (c.push (.set t)) (a::L.map (next t)) (K.map (next t)))
    (Δ : Frame c) (l : Ls Δ (.ex (.set t) a::L)) (k : Rs Δ K) :
    emitProof (abstractLeft t e p) Δ l k=
      bindE (allT t.level (dual a)) G
        (genE t.level (methods t.level 0 (dual a))
          (lamE (stT t.level 0) (fn (gdT t.level 0) (dual a))
            (lamE (gdT t.level 0) (dual a)
              (lamE (ty a) G (emitProof p (ty a+:Frame.enter t e Δ)
                (.add 0 rfl ((above t e l.tail).up _)) ((below t e k).up _))))))
        (callE (l.top+1) 0) := by
  simp [emitProof,abstractLeft,events,Tame.Check.bind,Tame.Check.lam,Tame.Check.gen,Tame.Check.call,bindE,lamE,callE,genE]
  apply eventsTameGradeHEq
  · exact (gradePush _ _).symm
  · rfl
  · rfl
  · rfl
  · exact cast_heq _ _

#print axioms numericAllLExact
#print axioms numericExRExact
#print axioms numericAllRExact
#print axioms numericExLExact
#print axioms useExact
#print axioms setAllLExact
#print axioms packageExact
#print axioms setExRExact
#print axioms setAllRExact
#print axioms setExLExact
end NativeQuery.SourceQuantifierEvents
