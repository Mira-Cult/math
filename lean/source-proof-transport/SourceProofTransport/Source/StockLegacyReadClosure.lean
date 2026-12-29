import SourceProofTransport.Source.StockLegacySetRefute
import SourceProofTransport.Source.StockLinkedNumberTotal
import SourceProofTransport.Source.StockLowerNatDiagonal
import SourceProofTransport.Source.StockFiniteFormulaType
import SourceProofTransport.Source.StockLocalNumberCheck

/-! Exact old Nat arithmetic branch and old read-only higher closure.
The newer scheduler and its distinct NatView are not used to supply an
old batch transition. Shared target constructors are checked by the
same ordinary literal checker. -/
namespace StockLegacyReadClosure
open Z3Source RichGentzen RichGentzen.Signed StockGroundTarget
open StockSealedRelation StockLegacyBucketShape StockLegacySetRefute
open StockLegacyIff StockLegacyOpening StockLegacyReadMove
open StockLocalNumberCheck StockFiniteFormulaType

structure Read (k : Nat) (r : Request) : Prop where
  witness : ∃ x y i, r.d = .read x y i ∧ r.mode = .relation ∧
    OK k [] x (.obj r.sort.level) ∧ OK k [] y (.obj r.sort.level) ∧
    r.roof[i]? = some (pos (.equality r.sort x y)) ∧
    r.roof[r.negativePort]? = some (neg (.equality r.sort x y))
  roof : well k r.roof = true

theorem typed {k : Nat} {r : Request} (H : Read k r) : TypedRequest k r := by
  obtain ⟨x,y,i,d,m,tx,ty,_,neg'⟩ := H.witness
  exact ⟨H.roof,x,y,_,by rw [d];rfl,by rw [m];rfl,tx,ty,neg'⟩

theorem ground {k : Nat} {r : Request} (hk : 1 < k) (h : Read k r) (nat : r.sort = .nat) :
    ∃ p, prepare k r = some (.ready p) ∧ p.audit k r.roof = true := by
  obtain ⟨x,y,i,d,m,Tx,Ty,positive,negative⟩ := h.witness
  rw [nat] at Tx Ty positive negative
  let C := r.roof
  let nx := E.number x
  let ny := E.number y
  let e := E.eq x y
  let D := [pos ny,pos e,pos nx,pos (.conj ny e)] ++ C
  let v : NatView := ⟨x,2,.refl x,.hyp x y,.hyp x y⟩
  let p := natTarget (neg nx::D) v x v.l
  let q := natTarget (neg ny::neg (.conj ny e)::D) v y v.r
  let B := Tree.andF nx (.conj ny e) p (.andF ny e q (.clashE v.lr))
  let out := StockLowerNatDiagonal.wrapRead x y B
  have hx : OK k [] nx .fm := number hk Tx
  have hy : OK k [] ny .fm := number hk Ty
  have yn : pos nx ∈ neg ny::neg (.conj ny e)::D := by
    exact .tail _ (.tail _ (.tail _ (.tail _ (List.Mem.head _))))
  have ep : pos e ∈ neg e::neg (.conj ny e)::D := by
    exact .tail _ (.tail _ (.tail _ (List.Mem.head _)))
  have ep' : pos e ∈ neg ny::neg (.conj ny e)::D := by
    exact .tail _ (.tail _ (.tail _ (List.Mem.head _)))
  have pOK : p.check k (neg nx::D) = true := by
    have own : pos nx ∈ neg nx::D := .tail _ (.tail _ (.tail _ (List.Mem.head _)))
    change (natTarget (neg nx::D) v x v.l).check k _ = true
    have eq : natTarget (neg nx::D) v x v.l = StockCanonicalSpec.identity nx (neg nx::D) := by
      simp [natTarget,v,nx]
    rw [eq]
    exact StockCanonicalSpec.identity_check hx own (List.Mem.head _)
  have qOK : q.check k (neg ny::neg (.conj ny e)::D) = true := by
    by_cases same : x = y
    · have own : pos ny ∈ neg ny::neg (.conj ny e)::D := by exact .tail _ (.tail _ (List.Mem.head _))
      change (natTarget (neg ny::neg (.conj ny e)::D) v y v.r).check k _ = true
      have eq : natTarget (neg ny::neg (.conj ny e)::D) v y v.r =
          StockCanonicalSpec.identity ny (neg ny::neg (.conj ny e)::D) := by simp [natTarget,v,ny,same]
      rw [eq]
      exact StockCanonicalSpec.identity_check hy own (List.Mem.head _)
    · change (natTarget (neg ny::neg (.conj ny e)::D) v y v.r).check k _ = true
      have eq : natTarget (neg ny::neg (.conj ny e)::D) v y v.r =
          StockPALeavesSymbolicThree.numberFrom (neg ny::neg (.conj ny e)::D) x y (.hyp x y) := by
        simp [natTarget,v,same]
      rw [eq]
      exact numberFromChecked yn (List.Mem.head _) Tx Ty hk (decide_eq_true ep') rfl
  have eqOK : (Tree.clashE v.lr).check k (neg e::neg (.conj ny e)::D) = true := by
    change ((Line.hyp x y).check k (neg e::neg (.conj ny e)::D) &&
      decide (neg e ∈ neg e::neg (.conj ny e)::D)) = true
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true ep,decide_eq_true (List.Mem.head _)⟩
  have auditRoot : out.audit k C = true := by
    have near : neg (.conj ny e) ∈ neg (.conj ny e)::D := List.Mem.head _
    have want : neg (.conj nx (.conj ny e)) ∈ D := List.mem_append_right _ (StockLinkedNumberTotal.memAt negative)
    exact Bool.and_eq_true_iff.mpr ⟨h.roof,StockLowerNatDiagonal.readWrap
      (StockLinkedNumberTotal.memAt positive) (StockTesterGoodGuards.andFChecked want pOK
        (StockTesterGoodGuards.andFChecked near qOK eqOK))⟩
  have picked : atPort C r.negativePort (neg (.equality .nat x y)) = true := decide_eq_true negative
  have pos' : atPort C (0+i) (pos (.equality .nat x y)) = true := by rw [Nat.zero_add]; exact decide_eq_true positive
  have dN : atPort D 2 (pos nx) = true := decide_eq_true (by rfl)
  have eqD : pos e ∈ D := .tail _ (List.Mem.head _)
  have l0 : v.l.check k D = true := decide_eq_true Tx.check
  have l1 : v.r.check k D = true := decide_eq_true eqD
  refine ⟨out,?_,auditRoot⟩
  simp only [prepare,nat,m,d,Desc.ends,goal,bind,Option.bind,show r.roof = C from rfl,picked,Bool.not_true]
  change (natRefute k r x y).map Sketch.ready = _
  unfold natRefute
  rw [d,expose.eq_1]
  rw [show atPort r.roof (0+i) (pos (.equality .nat x y)) = true from pos']
  change (((if !atPort D 2 (pos nx) then none else
    if ¬ ((v.l.ends = (x,x)) ∧ (v.r.ends = (x,y)) ∧ (v.lr.ends = (x,y))) then none
    else if !(v.l.check k D && v.r.check k D && v.lr.check k D) then none
    else match r.mode with | .good => _ | .relation => some B).bind
      (fun p => some (StockLowerNatDiagonal.wrapRead x y p))).map Sketch.ready) = _
  have ends0 : v.l.ends = (x,x) ∧ v.r.ends = (x,y) ∧ v.lr.ends = (x,y) := ⟨rfl,rfl,rfl⟩
  have l2 : v.lr.check k D = true := l1
  simp [dN,ends0,l0,l1,l2,m,out]

theorem deeper {k : Nat} {r : Request} {t : SortTy} (h : Read k r) (s : r.sort = .set t)
    (fit : t.level < k) :
    ∃ sk qs, prepare k r = some sk ∧ Shape k r.sort.level r.roof sk qs ∧
      ∀ q ∈ qs, q.sort = t ∧ Read k q := by
  obtain ⟨x,y,i,d,m,tx,ty,pos',neg'⟩ := h.witness
  rw [s] at tx ty pos' neg'
  let J : CodeRoof := ⟨t,x,y,r.roof⟩
  have aOK : OK k [] J.a (.obj t.level) := .p fit
  have bOK : OK k [] J.b (.obj t.level) := .p fit
  have cutL : J.L[J.L.length-J.C.length+i]? = some (pos (.equality (.set t) x y)) := by
    obtain ⟨P,e⟩ := J.leftPrefix
    rw [e,show (P++J.C).length-J.C.length = P.length by simp,StockPreparedNatPair.hereOrOld]
    exact pos'
  have cutR : J.R[J.R.length-J.C.length+i]? = some (pos (.equality (.set t) x y)) := by
    obtain ⟨P,e⟩ := J.rightPrefix
    rw [e,show (P++J.C).length-J.C.length = P.length by simp,StockPreparedNatPair.hereOrOld]
    exact pos'
  let l := StockLegacyReadMove.read (rank := (SortTy.set t).level) (q := J.readPair) (rev := false)
    (Nat.lt_succ_self _) (closedOfOK tx) (closedOfOK ty) aOK bOK cutL J.firstLeft
  let rr := StockLegacyReadMove.read (rank := (SortTy.set t).level) (q := J.readPair) (rev := true)
    (Nat.lt_succ_self _) (closedOfOK tx) (closedOfOK ty) aOK bOK cutR J.firstRight
  let castPass {d e : Desc} (eq : d = e) {off : Nat} {rev : Bool} {U : Br}
      (p : Pass k (SortTy.set t).level t e off J.x J.y J.a J.b J.readPair rev U) :
      Pass k (SortTy.set t).level t d off J.x J.y J.a J.b J.readPair rev U := eq.symm ▸ p
  have castJobs {d e : Desc} (eq : d = e) {off : Nat} {rev : Bool} {U : Br}
      (p : Pass k (SortTy.set t).level t e off J.x J.y J.a J.b J.readPair rev U) :
      (castPass eq p).jobs = p.jobs := by subst d; rfl
  let dl := castPass d l
  let dr := castPass d rr
  have g : goal (.set t) r.mode x y = some (.equality (.set t) x y) := by rw [m]; rfl
  obtain ⟨sk,plan,shape⟩ := actualShape J rfl s (by rw [d];rfl) g neg'
    (closedOfOK tx) (closedOfOK ty) fit dl dr
  have planL : dl.jobs = l.jobs := castJobs d l
  have planR : dr.jobs = rr.jobs := castJobs d rr
  rw [planL,planR] at shape
  have S : Shape k r.sort.level r.roof sk (l.jobs++rr.jobs) := by rw [s]; exact shape
  refine ⟨sk,l.jobs++rr.jobs,plan,S,?_⟩
  intro q m
  have roof := StockLegacyShapeWell.each S h.roof q m
  rcases List.mem_append.mp m with m | m
  · have one : l.jobs = [aperture (.equality t J.a J.b) t x J.a y J.b (J.readPair.raise 2)
        .relation (afterOpen t x y J.a J.b J.L)] := rfl
    rw [one] at m
    have eq := List.mem_singleton.mp m
    subst q
    exact ⟨rfl,⟨J.a,J.b,10,rfl,rfl,aOK,bOK,rfl,rfl⟩,roof⟩
  · have one : rr.jobs = [aperture (.equality t J.a J.b) t x J.a y J.b (J.readPair.raise 2)
        .relation (afterOpen t x y J.a J.b J.R)] := rfl
    rw [one] at m
    have eq := List.mem_singleton.mp m
    subst q
    exact ⟨rfl,⟨J.a,J.b,10,rfl,rfl,aOK,bOK,rfl,rfl⟩,roof⟩

inductive Ready (k : Nat) : Request → Prop where
  | cells {r : Request} {sk : Sketch} {rs : List Request} :
    r.sort.level < k → well k r.roof = true → prepare k r = some sk →
    Shape k r.sort.level r.roof sk rs → (∀ q ∈ rs, TypedRequest k q) →
    (∀ q ∈ rs, Ready k q) → Ready k r

theorem closed {k n : Nat} (hk : 1 < k) {r : Request} (clock : r.sort.level < n)
    (fit : r.sort.level < k) (h : Read k r) : Ready k r := by
  induction n generalizing r with
  | zero => omega
  | succ n ih =>
    cases s : r.sort with
    | nat =>
      obtain ⟨p,e,audit⟩ := ground hk h s
      exact .cells fit h.roof e (.ready _ (Bool.and_eq_true_iff.mp audit).2) (by simp) (by simp)
    | set t =>
      have f : t.level < k := by rw [s] at fit; change t.level+1 < k at fit; omega
      obtain ⟨sk,rs,e,shape,children⟩ := deeper h s f
      refine .cells fit h.roof e shape (fun q m => typed (children q m).2) ?_
      intro q m
      obtain ⟨w,lower⟩ := children q m
      have small : q.sort.level < n := by rw [s] at clock; rw [w]; exact Nat.lt_of_succ_lt_succ clock
      exact ih small (w.symm ▸ f) lower

end StockLegacyReadClosure
