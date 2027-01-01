import FiniteOrderAnalysis.ArithmeticGraph.ArithmeticSyntax
import FiniteOrderAnalysis.ArithmeticGraph.BetaRecursor

namespace Aperture.Names.Mixed.Numerics.ArithmeticSyntax
open Z3Source Z3Source.Diagram Bridge Formula
noncomputable section
variable {B : Base}

theorem CT.wkValue {n : Nat} (t : CT n) (xs : Args B n) (x : Q B) :
    t.wk.value (addArg x xs)=t.value xs := by
  rw [CT.wk,CT.renValue]
  rfl

def CT.shift {n : Nat} (t : CT n) (m : Nat) : CT (n+m) :=
  t.ren (fun i=>⟨m+i.val,by omega⟩)

def frontVar {n m : Nat} (i : Fin m) : CT (n+m) := .var ⟨i.val,by omega⟩

def envJoin {n m : Nat} (ys : Args B m) (xs : Args B n) : Args B (n+m) :=
  fun i=>if h:i.val<m then ys ⟨i.val,h⟩ else xs ⟨i.val-m,by omega⟩

theorem CT.shiftValue {n m : Nat} (t : CT n) (xs : Args B n) (ys : Args B m) :
    (t.shift m).value (envJoin ys xs)=t.value xs := by
  rw [CT.shift,CT.renValue]
  have e : envJoin ys xs ∘ (fun i : Fin n=> (⟨m+i.val,by omega⟩ : Fin (n+m)))=xs := by
    funext i
    simp [envJoin,show ¬m+i.val<m by omega]
  rw [e]

theorem frontValue {n m : Nat} (i : Fin m) (xs : Args B n) (ys : Args B m) :
    (frontVar (n:=n) i).value (envJoin ys xs)=ys i := by
  simp [frontVar,CT.value,envJoin,i.isLt]

theorem envJoinZero {n : Nat} (ys : Args B 0) (xs : Args B n) :
    envJoin ys xs=xs := by
  funext i
  simp [envJoin]

theorem envJoinSucc {n m : Nat} (x : Q B) (ys : Args B m) (xs : Args B n) :
    addArg x (envJoin ys xs)=envJoin (addArg x ys) xs := by
  funext i
  cases i using Fin.cases with
  | zero=>simp [envJoin]
  | succ i=>
    by_cases h:i.val<m
    · have h' : i.val+1<m+1:=by omega
      simp [envJoin,h,h',addArg]
    · have h' : ¬i.val+1<m+1:=by omega
      simp [envJoin,h,h']

def existsMany {n : Nat} : (m : Nat)→CF (n+m)→CF n
  | 0,f=>f
  | m+1,f=>existsMany m (.ex f)

theorem existsManyHolds {n : Nat} (m : Nat) (f : CF (n+m)) (xs : Args B n) :
    (existsMany m f).holds xs ↔ ∃ ys : Args B m, f.holds (envJoin ys xs) := by
  induction m with
  | zero=>simp only [existsMany,envJoinZero]; exact ⟨fun h=>⟨Fin.elim0,h⟩,fun ⟨_,h⟩=>h⟩
  | succ m ih=>
    rw [existsMany,ih]
    simp only [CF.holds,envJoinSucc]
    constructor
    · rintro ⟨ys,x,h⟩; exact ⟨addArg x ys,h⟩
    · rintro ⟨ys,h⟩
      refine ⟨fun i=>ys i.succ,ys 0,?_⟩
      have e : addArg (ys 0) (fun i=>ys i.succ)=ys := by
        funext i; cases i using Fin.cases <;> rfl
      rwa [e]

def conjunctMany {n : Nat} : (m : Nat)→(Fin m→CF n)→CF n
  | 0,_=>.neg .bot
  | m+1,f=>.conj (f 0) (conjunctMany m (fun i=>f i.succ))

theorem conjunctManyHolds {n : Nat} (m : Nat) (f : Fin m→CF n) (xs : Args B n) :
    (conjunctMany m f).holds xs ↔ ∀ i, (f i).holds xs := by
  induction m with
  | zero=>simp [conjunctMany,CF.holds]
  | succ m ih=>
    rw [conjunctMany,CF.holds,ih]
    exact ⟨fun ⟨h,k⟩ i=>Fin.cases h k i,fun h=>⟨h 0,fun i=>h i.succ⟩⟩

def CF.lt {n : Nat} (t u : CT n) : CF n :=
  .ex (.eq (.add (.succ t.wk) (.var 0)) u.wk)

theorem CF.ltHolds {n : Nat} (t u : CT n) (xs : Args B n) :
    (CF.lt t u).holds xs ↔ t.value xs<u.value xs := by
  simp only [CF.lt,CF.holds,CT.value,CT.wkValue,argZero]
  rfl

def modulusCT {n : Nat} (c i : CT n) : CT n := .succ (.mul (.succ i) c)

theorem modulusValue {n : Nat} (c i : CT n) (xs : Args B n) :
    (modulusCT c i).value xs=modulus (c.value xs) (i.value xs) := rfl

def CF.beta {n : Nat} (b c i u : CT n) : CF n :=
  .conj (.ex (.eq b.wk (.add (.mul (.var 0) (modulusCT c.wk i.wk)) u.wk)))
    (CF.lt u (modulusCT c i))

theorem CF.betaHolds {n : Nat} (b c i u : CT n) (xs : Args B n) :
    (CF.beta b c i u).holds xs ↔ Beta (b.value xs) (c.value xs) (i.value xs) (u.value xs) := by
  simp only [CF.beta,CF.holds,CT.value,modulusValue,CF.ltHolds,CT.wkValue,argZero,Beta]

def CF.bAll {n : Nat} (t : CT n) (f : CF (n+1)) : CF n :=
  .all (.imp (CF.lt (.var 0) t.wk) f)

theorem CF.bAllHolds {n : Nat} (t : CT n) (f : CF (n+1)) (xs : Args B n) :
    (CF.bAll t f).holds xs ↔ ∀ i, i<t.value xs→f.holds (addArg i xs) := by
  simp only [CF.bAll,CF.holds,CF.ltHolds,CT.value,CT.wkValue,argZero]

def Generator (n : Nat) := {l : Nat} → (Fin n→CT l)→CT l→CF l

def graphComp {m n : Nat} (f : Generator m) (gs : Fin m→Generator n) : Generator n :=
  fun {_} ts out =>
    existsMany m (.conj
      (conjunctMany m (fun i=>gs i (fun j=>(ts j).shift m) (frontVar i)))
      (f frontVar (out.shift m)))

def recInit {n l : Nat} (base : Generator n) (ts : Fin n→CT l) (b c : CT l) : CF l :=
  .ex (.conj (CF.beta b.wk c.wk .zero (.var 0))
    (base (fun j=>(ts j).wk) (.var 0)))

def recMoves {n l : Nat} (step : Generator (n+2)) (ts : Fin n→CT l) (b c k : CT l) : CF l :=
  CF.bAll k <| .ex <| .ex <| .conj
    (CF.beta ((b.wk).wk).wk ((c.wk).wk).wk (.var 2) (.var 1))
    (.conj (CF.beta ((b.wk).wk).wk ((c.wk).wk).wk (.succ (.var 2)) (.var 0))
      (step (Fin.cases (.var 1) (Fin.cases (.var 2) (fun j=>((ts j).wk).wk.wk))) (.var 0)))

def graphRec {n : Nat} (base : Generator n) (step : Generator (n+2)) : Generator (n+1) :=
  fun {_} ts out=> .ex (.ex (.conj
    (recInit base (fun j=>(ts j.succ).wk.wk) (.var 1) (.var 0))
    (.conj (recMoves step (fun j=>(ts j.succ).wk.wk) (.var 1) (.var 0) (ts 0).wk.wk)
      (CF.beta (.var 1) (.var 0) (ts 0).wk.wk out.wk.wk))))

def graph : {n : Nat} → PR n → Generator n
  | _,.zero=>fun _ out=>.eq .zero out
  | _,.succ=>fun ts out=>.eq (.succ (ts 0)) out
  | _,.proj i=>fun ts out=>.eq (ts i) out
  | _,.comp f gs=>graphComp (graph f) (fun i=>graph (gs i))
  | _,.recN b s=>graphRec (graph b) (graph s)

def Represents {n : Nat} (p : PR n) (G : Generator n) : Prop :=
  ∀ {l : Nat} (ts : Fin n→CT l) (out : CT l) (xs : Args B l),
    (G ts out).holds xs ↔ eval B p (fun i=>(ts i).value xs)=out.value xs

theorem graphCompExact {n m : Nat} (p : PR m) (gs : Fin m→PR n)
    {f : Generator m} {cg : Fin m→Generator n}
    (h : Represents (B:=B) p f) (k : ∀ i, Represents (B:=B) (gs i) (cg i)) :
    Represents (B:=B) (.comp p gs) (graphComp f cg) := by
  intro l ts out xs
  unfold Represents at h k
  simp only [graphComp,existsManyHolds,CF.holds,conjunctManyHolds,h,k,CT.shiftValue,frontValue,evComp]
  constructor
  · rintro ⟨ys,hy,ho⟩
    have e : (fun i=>eval B (gs i) (fun j=>(ts j).value xs))=ys := funext hy
    rwa [e]
  · intro h
    exact ⟨fun i=>eval B (gs i) (fun j=>(ts j).value xs),fun _=>rfl,h⟩

theorem recInitExact {n l : Nat} (p : PR n) {cb : Generator n}
    (h : Represents (B:=B) p cb) (ts : Fin n→CT l) (b c : CT l) (xs : Args B l) :
    (recInit cb ts b c).holds xs ↔
      Beta (b.value xs) (c.value xs) 0 (eval B p (fun i=>(ts i).value xs)) := by
  unfold Represents at h
  simp only [recInit,CF.holds,CF.betaHolds,h,CT.value,CT.wkValue,argZero]
  constructor
  · rintro ⟨u,hu,e⟩; exact e.symm ▸ hu
  · intro h; exact ⟨_,h,rfl⟩

theorem recMovesExact {n l : Nat} (p : PR (n+2)) {cs : Generator (n+2)}
    (h : Represents (B:=B) p cs) (ts : Fin n→CT l) (b c k : CT l) (xs : Args B l) :
    (recMoves cs ts b c k).holds xs ↔
      ∀ i, i<k.value xs→∃ u v, Beta (b.value xs) (c.value xs) i u ∧
        Beta (b.value xs) (c.value xs) (S i) v ∧
        eval B p (addArg u (addArg i (fun j=>(ts j).value xs)))=v := by
  unfold Represents at h
  simp only [recMoves,CF.bAllHolds,CF.holds,CF.betaHolds,h,CT.wkValue,CT.value]
  have e (i u v : Q B) :
      (fun j=>CT.value (addArg v (addArg u (addArg i xs)))
        (Fin.cases (.var 1) (Fin.cases (.var 2) (fun j=>((ts j).wk).wk.wk)) j)) =
      addArg u (addArg i (fun j=>(ts j).value xs)) := by
    funext j
    cases j using Fin.cases with
    | zero=>rfl
    | succ j=>cases j using Fin.cases with
      | zero=>rfl
      | succ j=>simp [CT.wkValue,addArg]
  apply forall_congr'
  intro i
  apply imp_congr_right
  intro hi
  apply exists_congr
  intro u
  apply exists_congr
  intro v
  rw [e]
  rfl

theorem graphRecExact {n : Nat} (b : PR n) (s : PR (n+2))
    {cb : Generator n} {cs : Generator (n+2)}
    (hb : Represents (B:=B) b cb) (hs : Represents (B:=B) s cs) :
    Represents (B:=B) (.recN b s) (graphRec cb cs) := by
  intro l ts out xs
  simp only [graphRec,CF.holds,recInitExact b hb,recMovesExact s hs,CF.betaHolds,
    CT.value,CT.wkValue,argZero]
  have e : (fun i=>(ts i).value xs) =
      addArg ((ts 0).value xs) (fun i=>(ts i.succ).value xs) := by
    funext i; cases i using Fin.cases <;> rfl
  rw [e]
  exact recTraceExact b s (fun i=>(ts i.succ).value xs) ((ts 0).value xs) (out.value xs)

theorem graphExact {n : Nat} (p : PR n) : Represents (B:=B) p (graph p) := by
  induction p with
  | zero=>intro l ts out xs; simp [graph,CF.holds,CT.value]
  | succ=>intro l ts out xs; simp [graph,CF.holds,CT.value]
  | proj i=>intro l ts out xs; simp [graph,CF.holds]
  | comp f gs ih jh=>exact graphCompExact f gs ih jh
  | recN b s ih jh=>exact graphRecExact b s ih jh

#print axioms graphRecExact
#print axioms graphExact
end
end Aperture.Names.Mixed.Numerics.ArithmeticSyntax
