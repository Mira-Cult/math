import NativeQueryComputability.SourceExchangeEnvironment
import NativeQueryComputability.SourceStableMachine

/-! Erasure of the original Exchange routes to their numerical
event templates. Environment changes are explicit, including
the actual physical equality and value slots. -/
namespace NativeQuery.SourceExchangeEvents
open Z3Source Aperture.Tier.Source
open Aperture.Tier.Source.Exchange
open Aperture.Tier (Ty)
open NativeQuery.SourceLogicalEvents NativeQuery.SourceCheckEvents
open NativeQuery.SourceNumberEvents NativeQuery.SourceQuantifierEvents NativeQuery.SourceStabilityEvents
open NativeQuery.SourceStableMachine NativeQuery.SourceTypeRename
open Aperture.Pure.Oracle (E)
local infixr:67 " +: " => Frame.push

variable {c : Ctx} {e a b u w : Fm}

def emitRoute (p : To c e a b) (Δ : Frame c) (f x : Nat)
    (he : Δ.types[f]?=some (ty e)) (hx : Δ.types[x]?=some (ty a)) : Events :=
  events (p.typed Δ f x he hx).typing

def emitEvidence (p : Evidence c e a b) (Δ : Frame c) (f : Nat)
    (he : Δ.types[f]?=some (ty e)) : Events :=
  events (p.typed Δ f he).typing

theorem keepExact (Δ : Frame c) (f x : Nat) (he : Δ.types[f]?=some (ty e)) (hx : Δ.types[x]?=some (ty a)) :
    emitRoute (keep c e a).1 Δ f x he hx=retE (ty a) x := rfl

theorem proofExact (p : To c e a b) (Δ : Frame c) (l : Ls Δ [e,a]) (k : Rs Δ [b]) :
    emitProof (proof p) Δ l k=bindE (ty b) G
      (emitRoute p Δ l.top l.tail.top l.typed l.tail.typed) (callE (k.top+1) 0) := rfl

def arrowE (a b u w : Ty) (x : Nat) (p q : Events) :=
  lamE b w (bindE a w p (bindE u w (callE (x+2) 0) q))

theorem arrowExact (p : To c e b a) (q : To c e u w) (Δ : Frame c) (f x : Nat)
    (he : Δ.types[f]?=some (ty e)) (hx : Δ.types[x]?=some (ty (.imp a u))) :
    emitRoute (arrow p q) Δ f x he hx=arrowE (ty a) (ty b) (ty u) (ty w) x
      (emitRoute p (ty b+:Δ) (f+1) 0 he rfl)
      (emitRoute q (ty u+:ty a+:ty b+:Δ) (f+3) 0 he rfl) := rfl

def numbersE (a b : Ty) (x : Nat) (p : Events) := lamE G b (bindE a b (callE (x+1) 0) p)

theorem numbersExact (h : c.allows .nat=true) (p : To (c.push .nat) (e.lift .nat 0) a b)
    (Δ : Frame c) (f x : Nat) (he : Δ.types[f]?=some (ty e)) (hx : Δ.types[x]?=some (ty (.all .nat a))) :
    emitRoute (numbers h p) Δ f x he hx=numbersE (ty a) (ty b) x
      (emitRoute p (ty a+:Δ.pushNum h) (f+2) 0 (by erw [Num.tyLift];exact he) rfl) := by
  simp only [emitRoute,numbers,Tame.Check.lam,Tame.Check.bind,events,Tame.Check.call,numbersE,lamE,bindE,callE]
  congr 3
  apply eventsTameGradeHEq
  · exact (gradePush _ _).symm
  · rfl
  · rfl
  · rfl
  · exact cast_heq _ _

def setsE (j : Nat) (a b : Ty) (x : Nat) (p : Events) :=
  genE j (methods j 0 b)
    (lamE (stT j 0) (fn (gdT j 0) b) (lamE (gdT j 0) b
      (bindE a b (useE j 0 (Aperture.Tier.rename (Aperture.Tier.lift (Aperture.Tier.bump j) j) a) a (x+2) 1 0) p)))

theorem setsExact (t : SortTy) (h : c.allows (.set t)=true)
    (p : To (c.push (.set t)) (e.lift (.set t) 0) a b)
    (Δ : Frame c) (f x : Nat) (he : Δ.types[f]?=some (ty e)) (hx : Δ.types[x]?=some (ty (.all (.set t) a))) :
    emitRoute (sets t h p) Δ f x he hx=setsE t.level (ty a) (ty b) x
      (emitRoute p (ty a+:Δ.enter t h) (f+3) 0 (by
        have ee:=shifted t.level he
        rw [←liftTy] at ee
        exact ee) rfl) := by
  simp only [emitRoute,sets,Tame.Check.gen,Tame.Check.lam,Tame.Check.bind,setsE,genE,lamE,bindE]
  dsimp only [id]
  simp only [events]
  erw [eventsTameMpOf _ _ ((Aperture.Tier.Alias.cancels t.level).mapped (ty a))]
  erw [eventsTameMpOf _ _ (Aperture.Tier.Alias.resolved t.level 0 0 (Aperture.Tier.rename (Aperture.Tier.lift (Aperture.Tier.bump t.level) t.level) (ty a)))]
  erw [useExact]
  rw [Aperture.Tier.Alias.resolved,(Aperture.Tier.Alias.cancels t.level).mapped]
  congr 6
  apply eventsTameGradeHEq
  · exact (gradePush _ _).symm
  · rfl
  · rfl
  · rfl
  · exact cast_heq _ _

def projectE (rev : Bool) (A B : Ty) (s f x : Nat) : Events :=
  let C:=side rev B A
  bindE (jt C) C
    (lamE (fn C G) G
      (bindE (biArg A B) G
        (lamE (fn A B) (fn (fn B A) G) (lamE (fn B A) G
          (bindE C G (callE (side rev 1 0) (x+3)) (callE 3 0))))
        (callE (f+2) 0)))
    (callE (s+1) 0)

theorem projectExact {r : Nat} {Γ : List Ty} {s f x : Nat} {A B : Ty} (rev : Bool)
    (hs : Γ[s]?=some (sty (side rev B A))) (hf : Γ[f]?=some (biT A B))
    (hx : Γ[x]?=some (side rev A B)) :
    events (projectTyped (r:=r) rev hs hf hx).typing=projectE rev A B s f x := rfl

def selectE (rev : Bool) (A B : Ty) (x : Nat) (p s : Events) :=
  bindE (biT A B) (side rev B A) p
    (bindE (sty (side rev B A)) (side rev B A) s (projectE rev A B 0 1 (x+2)))

theorem selectExact (rev : Bool) (p : Evidence c e a b) (s : Stable c (side rev b a)) (Δ : Frame c) (f x : Nat)
    (he : Δ.types[f]?=some (ty e)) (hx : Δ.types[x]?=some (ty (side rev a b))) :
    emitRoute (select rev p s) Δ f x he hx=selectE rev (ty a) (ty b) x
      (emitEvidence p Δ f he) (emitStable s (biT (ty a) (ty b)+:Δ)) := by cases rev <;> rfl

theorem numberPairExact (c : Ctx) (i j : Nat) (t : NumTm) (h : t.wf c=true)
    (Δ : Frame c) (f : Nat) (he : Δ.types[f]?=some (ty (equation .nat i j))) :
    emitEvidence (numberPair c i j t h) Δ f he=bindE G (biT (.var i) (.var j)) (events (numberTyped t Δ h).typing) (callE (f+1) 0) := rfl

def headPairE (j i l x f s d : Nat) : Events :=
  useE j x (biT (point j i 0) (point j l 0)) (biT (point j i x) (point j l x)) f s d

theorem headPairExact (t : SortTy) (h : c.allows (.set t)=true) (i j x : Nat) (hx : x<c.depth (.set t))
    (Δ : Frame c) (f : Nat) (he : Δ.types[f]?=some (ty (equation (.set t) i j))) :
    emitEvidence (headPair t h i j x hx) Δ f he=headPairE t.level i j x f (Δ.st t x) (Δ.gd t x) := by
  simp only [emitEvidence,headPair,headPairE]
  erw [eventsTameMprOf _ _ (congrArg (fun v=>biT v (ty (member t x j))) (memberTy t x i))]
  erw [eventsTameMprOf _ _ (congrArg (fun v=>biT (point t.level i x) v) (memberTy t x j))]
  erw [eventsTameMpOf _ _ (pointPair t.level i j x)]
  erw [useExact]
  rw [pointPair]

def guardE (k z i j h s d u w f : Nat) : Events :=
  bindE (allT k (ending k z (i+1) 0)) (biT (point k z i) (point k z j))
    (useE k i (allT k (ending k z 1 0)) (allT k (ending k z (i+1) 0)) h s d)
    (bindE (ending k z i j) (biT (point k z i) (point k z j))
      (useE k j (ending k z (i+1) 0) (ending k z i j) 0 (u+1) (w+1)) (callE 0 (f+2)))

theorem guardTypedExact {Γ : List Ty} {r k z h s d u w f i j : Nat} (hk : k≤r)
    (hh : Γ[h]?=some (gdT (k+1) z))
    (hs : Γ[s]?=some (stT k i)) (hd : Γ[d]?=some (gdT k i))
    (hu : Γ[u]?=some (stT k j)) (hw : Γ[w]?=some (gdT k j))
    (hf : Γ[f]?=some (eqT k i j)) :
    events (guardTyped hk hh hs hd hu hw hf).typing=guardE k z i j h s d u w f := by
  simp only [guardTyped,Tame.Check.bind,events,Tame.Check.call,guardE,bindE,callE]
  erw [eventsTameMpOf _ _ (firstArg k z i)]
  erw [eventsTameMpOf _ _ (secondArg k z i j)]
  erw [useExact,useExact]
  rw [firstArg,secondArg]

theorem argPairExact (t : SortTy) (h : c.allows (.set t)=true) (i j z : Nat) (hi : i<c.depth (.set t))
    (hj : j<c.depth (.set t)) (hz : z<c.depth (.set (.set t))) (Δ : Frame c) (f : Nat)
    (he : Δ.types[f]?=some (ty (equation t i j))) :
    emitEvidence (argPair t h i j z hi hj hz) Δ f he=
      guardE t.level z i j (Δ.gd (.set t) z) (Δ.st t i) (Δ.gd t i) (Δ.st t j) (Δ.gd t j) f := by
  simp only [emitEvidence,argPair]
  erw [eventsTameMprOf _ _ (congrArg (fun v=>biT v (ty (member t j z))) (memberTy t i z))]
  erw [eventsTameMprOf _ _ (congrArg (fun v=>biT (point t.level z i) v) (memberTy t j z))]
  erw [guardTypedExact]

#print axioms setsExact
#print axioms headPairExact
#print axioms argPairExact
#print axioms arrowExact
#print axioms selectExact
end NativeQuery.SourceExchangeEvents
