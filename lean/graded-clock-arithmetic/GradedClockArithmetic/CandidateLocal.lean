import GradedClockArithmetic.CandidateModel

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
namespace Aperture.Graded.ArrowFloor.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.Graded.ArrowFloor.Arithmetic Aperture.Bridge
open Aperture.Graded
open scoped Aperture.PRA.Packed
variable {M : Type} [Ops M] [Model M]

def bit (b : Bool) : M:=if b then O else Z
def modelGuard (h : Nat) (r : Bool) (f : M) := guardBox (lit h) (shift Z) (bit r) f
def modelTag (u : M) := let v:=consN Z (pairN Z u); frame 3 v v
def modelNum (n : M) := frame 7 (pairN n O)
def modelIter (n f : M) := frame 8 (pairN n f)
def modelClos (n l : M) := frame 4 (pairN n l)
def modelGate (f : M) := frame 2 f
def modelAtom (f u:M) := G f = consN Z (pairN Z u)
def modelPool (l y : M) := ∃ i,i<ₚ F l ∧ getAt (G l) i=y
def modelPush (a : Candidate.Act M) (k : M) : M :=
  match a with
  | .launch=>put 0 Z k
  | .build n l=>put 1 (pairN n l) k
  | .second n l=>put 2 (pairN n l) k
  | .call f=>put 3 f k
  | .transport h r=>put 6 (pairN (lit h) (pairN (shift Z) (bit r))) k
  | .loop n f=>put 8 (pairN n f) k
  | .observe=>put 9 Z k
  | .ask f=>put 10 f k

def modelOps (R : M→M→Prop) : Candidate.Ops M where
  zero:=Z
  succ:=S
  atom:=modelAtom
  pool:=modelPool
  run:=R
  push:=modelPush
  guard:=modelGuard
  tag:=modelTag
  endM u:=tag u=lit 1
  gateM u f:=tag u=lit 2 ∧ args u=f
  gate:=modelGate
  dot:=Arithmetic.dot
  nil:=pairN Z Z
  cons:=prepend
  clos:=modelClos
  num:=modelNum
  iter:=modelIter

theorem shiftId (r c i : M) : linkAt r c (shift Z) i=S i:=by
  unfold linkAt shift
  simp only [fstPair,sndPair,large (leZ i),addZ,subZ]
  rcases casesZS r with e|⟨n,e⟩
  · rw [e,condZ]
  · rw [e,condS]
theorem summaryId (r v : M):summaryAt (shift Z) r v=v:=by
  rcases splitWord v with e|⟨c,p,e⟩
  · rw [e,summaryAt,condZ]
  · rw [e]
    unfold summaryAt
    dsimp only
    rw [condNZ (show consN c p ≠ Z from Equations.nz _)]
    simp only [headCons,tailCons,shiftId,predS,decodePair,condS]
    rcases casesZS c with h|⟨n,h⟩
    · rw [h,condZ]
    · rw [h,condS,show (S Z:M)=O by rfl,eqvHit _ _ rfl]

theorem modelAtomGuard (h : Nat) (r : Bool) (f u : M):
  modelAtom (modelGuard h r f) u↔modelAtom f u:=by
  unfold modelAtom modelGuard guardBox
  rw [frame,sndPair,summaryId]
theorem protectModel (d : Nat) (f : M):
  protect (lit d) f=modelGuard d false f:=by rw [protectEq];rfl
theorem flipBit (r:Bool):flip (bit r : M)=bit (!r):=by cases r <;> simp [Arithmetic.flip,bit,O,condZ,condS]
theorem atomTag {u y:M} (h:modelAtom (modelTag u) y):y=u:=by
  unfold modelAtom modelTag frame at h
  rw [sndPair] at h
  have eq:=congrArg G (congrArg tail h)
  rw [tailCons,tailCons,sndPair,sndPair] at eq
  exact eq.symm

theorem getZero (k w : M) : getAt (consN k w) Z=k:=by rw [getAt,runZ,headCons]
theorem getSucc (k w i:M):getAt (consN k w) (S i)=getAt w i:=by
  have e : S i=O ⊕ₚ i:=by rw [O,addSucc,addZero]
  unfold getAt
  rw [e,runPlus,O,runS,runZ]
  have q:at1 Aperture.Code.tails (consN k w)=w:=by
    unfold at1 Aperture.Code.tails
    rw [tailE,Equations.proj]
    exact tailCons _ _
  rw [q]

theorem poolNil (y:M):¬modelPool (pairN Z Z) y:=by
  rintro ⟨i,h,_⟩
  rw [fstPair] at h
  exact noSuccZ _ h
theorem poolCons {x l y:M}(h:modelPool (prepend x l) y):y=x∨modelPool l y:=by
  simp only [modelPool,prepend,fstPair,sndPair] at h
  obtain ⟨i,hi,eq⟩:=h
  rcases casesZS i with e|⟨j,e⟩
  · rw [e,getZero] at eq
    exact .inl eq.symm
  · rw [e,getSucc] at eq
    rw [e] at hi
    exact .inr ⟨j,lePred hi,eq⟩

theorem paysRead {R : M→M→Prop} {d:Nat}(C:Closed R d) {l k:M}
    (h:∀ y,modelPool l y→R y k)(i:M):pays R (Arithmetic.read l i k):=by
  unfold Arithmetic.read
  rcases leOrLt (F l) i with q|q
  · rw [large q]; exact paysHalt C
  · rw [small q]; exact paysOut (h _ ⟨i,q,rfl⟩)

theorem belowLit (n:Nat)(x:M)(h:x<ₚ lit n):∃ a<n,x=lit a:=by
  induction n generalizing x with
  | zero=>exact (noSuccZ _ h).elim
  | succ n ih=>
    rcases casesZS x with e|⟨y,e⟩
    · exact ⟨0,by omega,e⟩
    · rw [e] at h
      obtain ⟨a,ha,ea⟩:=ih y (lePred h)
      exact ⟨a+1,by omega,by rw [e,ea];rfl⟩

theorem noAtomFrame (t:Nat)(x u:M):¬modelAtom (frame t x) u:=by
  intro h
  change G (frame t x)=consN Z (pairN Z u) at h
  rw [frame,sndPair] at h
  exact Equations.nz _ h.symm

theorem frameTag (t:Nat)(x u:M):tag (frame t x u)=lit t:=by rw [tag,frame,fstPair,fstPair]
theorem frameArgs (t:Nat)(x u:M):args (frame t x u)=x:=by rw [args,frame,fstPair,sndPair]
theorem dotAtom {u:M}(h:modelAtom (Arithmetic.dot:M) u):tag u=lit 1:=by
  unfold modelAtom at h
  rw [dotEq,frame,sndPair] at h
  have q:=congrArg G (congrArg tail h)
  rw [tailCons,tailCons,sndPair,sndPair] at q
  rw [←q,frameTag]

set_option linter.unusedSimpArgs false in
theorem localModel {R:M→M→Prop}{d:Nat}(C:Closed R d):Candidate.Local (modelOps R) d:=by
  constructor
  · intro h r f u
    exact (modelAtomGuard h r f u).mp
  · intro r f x k
    change R x (put 3 (modelGuard 0 r f) k)
    apply operation C (by simp [supportedTag])
    intro a
    simp (config:={decide:=true}) only [disabledAt,dispatch,fstPair,sndPair,eqvLit,ite_true,ite_false,condZ,
      call,modelGuard,frameTag,frameArgs,guardBox,callGuard,predZ,condLit,ite_true]
    exact paysHalt C
  · intro h r f x k q
    change R (modelGuard h (!r) x) (put 3 f (put 6 (pairN (lit h) (pairN (shift Z) (bit r))) k)) at q
    change R x (put 3 (modelGuard (h+1) r f) k)
    apply operation C (by simp [supportedTag])
    intro a
    simp (config:={decide:=true}) only [disabledAt,dispatch,fstPair,sndPair,eqvLit,ite_true,ite_false,condZ,
      call,modelGuard,frameTag,frameArgs,guardBox,callGuard,condS,predS,flipBit]
    rw [show (lit (h+1):M)=S (lit h) by rfl,condS,predS]
    exact paysOut q
  · intro h r f k q
    change R (modelGuard h r f) k at q
    change R f (put 6 (pairN (lit h) (pairN (shift Z) (bit r))) k)
    apply operation C (by simp [supportedTag])
    intro a
    simp (config:={decide:=true}) only [disabledAt,dispatch,fstPair,sndPair,eqvLit,ite_true,ite_false,condZ,transport]
    exact paysOut q
  · exact fun _ _=>atomTag
  · intro u x k
    change R x (put 3 (modelTag u) k)
    apply operation C (by simp [supportedTag])
    intro a
    simp (config:={decide:=true}) only [disabledAt,dispatch,fstPair,sndPair,eqvLit,ite_true,ite_false,condZ,
      call,modelTag,frameTag,frameArgs,condLit]
    exact paysHalt C
  · exact poolNil
  · exact fun _ _ _=>poolCons
  · intro l x k h
    change R x (put 1 (pairN Z l) k)
    apply operation C (by simp [supportedTag])
    intro a
    simp (config:={decide:=true}) only [disabledAt,dispatch,fstPair,sndPair,eqvLit,ite_true,ite_false,condZ,build,predZ]
    exact paysRead C h _
  · intro n l x k h b f
    change R x (put 1 (pairN (S n) l) k)
    apply operation C (by simp [supportedTag])
    intro a
    simp (config:={decide:=true}) only [disabledAt,dispatch,fstPair,sndPair,eqvLit,ite_true,ite_false,condZ,condS,build,predS]
    rcases leOrLt (lit 3) (at2 Aperture.Code.remainder a (lit 5)) with e|e
    · rw [large e,show (O:M)=S Z by rfl,condS]; exact paysHalt C
    · rw [small e,condZ]
      obtain ⟨j,hj,eq⟩:=belowLit 3 _ e
      rw [eq]
      have : j=0 ∨ j=1 ∨ j=2:=by omega
      rcases this with rfl|rfl|rfl
      · rw [condLit,ite_eq_left rfl]; exact paysRead C h _
      · rw [condLit,ite_eq_right (by decide),eqvLit,ite_eq_left rfl,protectModel]; exact paysOut b
      · rw [condLit,ite_eq_right (by decide),eqvLit,ite_eq_right (by decide),eqvLit,ite_eq_left rfl]
        exact paysOut f
  · intro n l u
    exact noAtomFrame 4 _ _
  · intro n l x k h
    change R x (put 3 (modelClos n l) k)
    apply operation C (by simp [supportedTag])
    intro a
    simp (config:={decide:=true}) only [disabledAt,dispatch,fstPair,sndPair,eqvLit,ite_true,ite_false,condZ,
      call,modelClos,frameTag,frameArgs,callClosure]
    exact paysOut h
  · intro n l f k h
    change R f (put 2 (pairN n l) k)
    apply operation C (by simp [supportedTag])
    intro a
    simp (config:={decide:=true}) only [disabledAt,dispatch,fstPair,sndPair,eqvLit,ite_true,ite_false,condZ,
      Arithmetic.second,protectModel]
    exact paysOut h
  · intro f x k h
    change R x (put 8 (pairN Z f) k)
    apply operation C (by simp [supportedTag])
    intro a
    simp (config:={decide:=true}) only [disabledAt,dispatch,fstPair,sndPair,eqvLit,ite_true,ite_false,condZ,Arithmetic.loop]
    exact paysOut h
  · intro n f x k h
    change R x (put 8 (pairN (S n) f) k)
    apply operation C (by simp [supportedTag])
    intro a
    simp (config:={decide:=true}) only [disabledAt,dispatch,fstPair,sndPair,eqvLit,ite_true,ite_false,condZ,
      Arithmetic.loop,condS,predS,protectModel]
    exact paysOut h
  · intro n u;exact noAtomFrame 7 _ _
  · intro n f k h
    change R f (put 3 (modelNum n) k)
    apply operation C (by simp [supportedTag])
    intro a
    simp (config:={decide:=true}) only [disabledAt,dispatch,fstPair,sndPair,eqvLit,ite_true,ite_false,condZ,
      call,modelNum,frameTag,frameArgs,condLit,protectModel]
    exact paysOut h
  · intro n f u;exact noAtomFrame 8 _ _
  · intro n f x k h
    change R x (put 3 (modelIter n f) k)
    apply operation C (by simp [supportedTag])
    intro a
    simp (config:={decide:=true}) only [disabledAt,dispatch,fstPair,sndPair,eqvLit,ite_true,ite_false,condZ,
      call,modelIter,frameTag,frameArgs,condLit]
    exact paysOut h
  · exact fun _=>dotAtom
  · intro f k h
    change R f (put 3 Arithmetic.dot k)
    apply operation C (by simp [supportedTag])
    intro a
    simp (config:={decide:=true}) only [disabledAt,dispatch,fstPair,sndPair,eqvLit,ite_true,ite_false,condZ,
      call,dotEq,frameTag,frameArgs,condLit,protectModel]
    exact paysOut h
  · intro f
    exact ⟨frameTag 2 f Z,frameArgs 2 f Z⟩
  · intro x k h
    change R x (put 9 Z k)
    apply operation C (by simp [supportedTag])
    intro a
    simp (config:={decide:=true}) only [disabledAt,dispatch,fstPair,sndPair,eqvLit,ite_true,ite_false,condZ,observe]
    let v:=G (protect (lit d) x)
    let f:=G (tail v)
    change pays R (cond v halt (cond (head v) (cond (F (tail v))
      (eqv (tag f) (lit 1) (out x Z) (eqv (tag f) (lit 2) (out x (put 10 (args f) k)) halt)) halt) halt))
    by_cases ev:v=Z
    · rw [ev,condZ];exact paysHalt C
    · rw [condNZ ev]
      by_cases ec:head v=Z
      · rw [ec,condZ]
        by_cases ei:F (tail v)=Z
        · rw [ei,condZ]
          by_cases e1:tag f=lit 1
          · rw [eqvHit _ _ e1];exact paysOut (closedDone C x)
          · rw [eqvMiss _ _ e1]
            by_cases e2:tag f=lit 2
            · rw [eqvHit _ _ e2]
              have eq:v=consN Z (pairN Z f):=by
                have e:=decodePair (tail v)
                rw [ei] at e
                change pairN Z f=tail v at e
                calc
                  v = consN (head v) (tail v) := by
                    unfold consN head tail
                    rw [decodePair]
                    exact (pos ev).symm
                  _ = consN Z (pairN Z f) := by rw [ec,←e]
              have a:modelAtom (modelGuard d false x) f:=by
                unfold modelAtom;rw [←protectModel];exact eq
              rcases h f a with q|⟨g,p,r⟩
              · exact (e1 q).elim
              · change tag f=lit 2∧args f=g at p
                rw [p.2];exact paysOut r
            · rw [eqvMiss _ _ e2];exact paysHalt C
        · rw [condNZ ei];exact paysHalt C
      · rw [condNZ ec];exact paysHalt C
  · intro f x k h
    change R x (put 10 f k)
    apply operation C (by simp [supportedTag])
    intro a
    simp (config:={decide:=true}) only [disabledAt,dispatch,fstPair,sndPair,eqvLit,ite_true,ite_false,condZ,ask,protectModel]
    exact paysOut (h a)
  · intro k h
    change R Arithmetic.dot (put 0 Z k)
    apply operation C (by simp [supportedTag])
    intro a
    simp (config:={decide:=true}) only [disabledAt,dispatch,fstPair,sndPair,eqvLit,ite_true,ite_false,condZ,
      launch,protectModel]
    rw [show (lit (Graded.Code.pool []):M)=pairN Z Z by rw [Graded.Code.pool,litPair];rfl]
    exact paysOut (h a)

#print axioms localModel
#print axioms summaryId
#print axioms modelAtomGuard
end Aperture.Graded.ArrowFloor.Model
