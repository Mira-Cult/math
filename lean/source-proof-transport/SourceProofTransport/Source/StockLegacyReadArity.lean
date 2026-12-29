import SourceProofTransport.Source.StockLegacyReadClosure

/-! The genuine older prepare exhibits exactly two lower read requests
per positive rank, without evaluating their material. -/
namespace StockLegacyReadArity
open Z3Source RichGentzen RichGentzen.Signed StockGroundTarget
open StockSealedRelation StockLegacyBucketShape StockLegacySetRefute
open StockLegacyIff StockLegacyOpening StockLegacyReadMove StockLegacyReadClosure

theorem twoChildren {k : Nat} {r : Request} {t : SortTy} (h : Read k r) (s : r.sort = .set t)
    (fit : t.level < k) :
    ∃ sk qs, prepare k r = some sk ∧ Shape k r.sort.level r.roof sk qs ∧
      qs.length = 2 ∧ ∀ q ∈ qs, q.sort = t ∧ Read k q := by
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
  refine ⟨sk,l.jobs++rr.jobs,plan,S,rfl,?_⟩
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

/-- Fully typed dry prepared forest, with the *actual collector equations*
at every node. No returned high-rank Tree is stored. -/
inductive Plan (k : Nat) : Request → Nat → Prop where
  | base {r : Request} {p : Tree} :
    r.sort = .nat → prepare k r = some (.ready p) → p.audit k r.roof = true →
    StockRelationBuckets.collect 0 r.roof (.ready p) = some [] → Plan k r 1
  | split {r a b : Request} {t : SortTy} {sk : Sketch} {m n : Nat} :
    r.sort = .set t → a.sort = t → b.sort = t →
    prepare k r = some sk → StockRelationBuckets.collect r.sort.level r.roof sk = some [a,b] →
    Plan k a m → Plan k b n → Plan k r (1+m+n)

def units : Nat → Nat
  | 0 => 1
  | n+1 => 1+units n+units n

theorem exactUnits {k : Nat} {r : Request} {n : Nat} (P : Plan k r n) :
    n = units r.sort.level := by
  induction P with
  | base sort _ _ _ => rw [sort]; rfl
  | split root a b _ _ _ _ il ir =>
    rw [root,a,b] at *
    rw [il,ir]
    rfl

theorem power (j : Nat) : units j + 1 = 2^(j+1) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [units,show j+1+1 = (j+1)+1 from rfl,Nat.pow_succ]
    omega

theorem fullWithin (k n : Nat) (hk : 1 < k) {r : Request} (clock : r.sort.level < n)
    (fit : r.sort.level < k) (owner : Read k r) : Plan k r (units r.sort.level) := by
  induction n generalizing r with
  | zero => omega
  | succ n ih =>
    cases e : r.sort with
    | nat =>
      obtain ⟨p,step,checked⟩ := ground hk owner e
      exact Plan.base e step checked rfl
    | set t =>
      have low : t.level < n := by rw [e] at clock; exact Nat.lt_of_succ_lt_succ clock
      have foot := Nat.lt_trans (show t.level < r.sort.level by rw [e]; exact Nat.lt_succ_self _) fit
      obtain ⟨sk,qs,step,shape,size,each⟩ := twoChildren owner e foot
      cases qs with
      | nil => simp at size
      | cons a qs =>
        cases qs with
        | nil => simp at size
        | cons b qs =>
          cases qs with
          | cons q qs => simp at size
          | nil =>
            obtain ⟨S,ha⟩ := each a (List.Mem.head _)
            obtain ⟨T,hb⟩ := each b (.tail _ (List.Mem.head _))
            have na : a.sort.level = t.level := congrArg SortTy.level S
            have nb : b.sort.level = t.level := congrArg SortTy.level T
            have A : Plan k a (units t.level) := by
              rw [← na]; exact ih (na.symm ▸ low) (na.symm ▸ foot) ha
            have B : Plan k b (units t.level) := by
              rw [← nb]; exact ih (nb.symm ▸ low) (nb.symm ▸ foot) hb
            have ready := Plan.split e S T step
              (StockLegacyBucketRoster.collectOfRoster (shapeRoster shape)) A B
            simpa only [e,SortTy.level,units] using ready

theorem full (k : Nat) (hk : 1 < k) (r : Request) (fit : r.sort.level < k)
    (owner : Read k r) : Plan k r (units r.sort.level) :=
  fullWithin k k hk fit fit owner

end StockLegacyReadArity
