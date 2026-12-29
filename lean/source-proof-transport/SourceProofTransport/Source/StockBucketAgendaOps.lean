import SourceProofTransport.Source.StockBucketOrderedFill

/-! Pure structural algebra for the unchanged physical bucket implementation.
The permutation remembers every exact record, including repeated headers
with different fresh ids. -/
namespace StockBucketAgendaOps
open StockTermRelationBuckets StockBucketOrderedFill
open StockSealedRelationTermSelf (Request)
open Z3Source

def Ordered {α : Type} (key : α → Nat) : Nat → List (List α) → Prop
  | _,[] => True
  | k,xs::tail => (∀ x ∈ xs, key x = k) ∧ Ordered key (k+1) tail

theorem atBlock {α : Type} {key : α → Nat} {b i : Nat} {blocks : List (List α)} {xs : List α}
    (ord : Ordered key b blocks) (hit : blocks[i]? = some xs) :
    ∀ x ∈ xs, key x = b+i := by
  induction blocks generalizing b i with
  | nil => simp at hit
  | cons ys bs ih =>
    cases i with
    | zero =>
      have eq : ys = xs := Option.some.inj hit
      subst xs
      exact ord.1
    | succ i =>
      intro x mem
      have e := ih ord.2 (show bs[i]? = some xs from hit) x mem
      rwa [show b+1+i = b+(i+1) by omega] at e

theorem findBlock {α : Type} (bs : List (List α)) (i : Nat) (h : i < bs.length) :
    ∃ prev xs tail, bs = prev++xs::tail ∧ prev.length = i := by
  induction bs generalizing i with
  | nil => simp at h
  | cons q qs ih =>
    cases i with
    | zero => exact ⟨[],q,qs,rfl,rfl⟩
    | succ i =>
      obtain ⟨l,x,y,rfl,n⟩ := ih i (by simpa using h)
      exact ⟨q::l,x,y,rfl,by simp [n]⟩

theorem getAt {α : Type} (l r : List (List α)) (q : List α) : (l++q::r)[l.length]? = some q := by
  induction l with
  | nil => rfl
  | cons a l ih => exact ih

theorem putAt {α : Type} (l r : List (List α)) (p q : List α) :
    put l.length p (l++q::r) = some (l++p::r) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [put,ih]

theorem orderedWrite {α : Type} {key : α → Nat} (l r : List (List α)) (p q : List α) (k : Nat)
    (old : Ordered key k (l++q::r)) (good : ∀ x ∈ p, key x = k+l.length) :
    Ordered key k (l++p::r) := by
  induction l generalizing k with
  | nil => exact ⟨good,old.2⟩
  | cons a l ih =>
    refine ⟨old.1,ih (k+1) old.2 ?_⟩
    intro x at'
    have e := good x at'
    simp only [List.length_cons] at e
    rwa [show k+(l.length+1) = k+1+l.length by omega] at e

theorem insert {α : Type} {key : α → Nat} {xs : List (List α)} {i k : Nat} {x : α}
    (room : i < xs.length) (orig : Ordered key k xs) (level : key x = k+i) :
    ∃ ys, push i x xs = some ys ∧ ys.length = xs.length ∧ Ordered key k ys ∧
      ys.flatten.Perm (x::xs.flatten) := by
  obtain ⟨l,p,r,rfl,n⟩ := findBlock xs i room
  subst i
  refine ⟨l++(p++[x])::r,?_,by simp,orderedWrite l r _ p k orig ?_,?_⟩
  · simp [push,putAt]
  · intro y hit
    rcases List.mem_append.mp hit with in' | un
    · exact atBlock orig (getAt l r p) y in'
    · have eq := List.mem_singleton.mp un
      rwa [eq]
  · simpa only [List.flatten_append,List.flatten_cons,List.append_assoc,List.singleton_append] using
      (List.perm_middle (a := x) (l₁ := l.flatten++p) (l₂ := r.flatten))

theorem erase {α : Type} {key : α → Nat} {xs : List (List α)} {i k : Nat}
    (room : i < xs.length) (orig : Ordered key k xs) :
    ∃ buf ys, xs[i]? = some buf ∧ put i [] xs = some ys ∧
      ys.length = xs.length ∧ Ordered key k ys ∧ ys[i]? = some [] ∧ xs.flatten.Perm (buf++ys.flatten) := by
  obtain ⟨l,p,r,rfl,n⟩ := findBlock xs i room
  subst i
  refine ⟨p,l++[]::r,getAt l r p,putAt l r [] p,by simp,orderedWrite l r [] p k orig (by simp),getAt l r [],?_⟩
  simpa only [List.flatten_append,List.flatten_cons,List.nil_append] using
    (List.perm_append_comm_assoc l.flatten p r.flatten)

def level (j : Job) := j.request.sort.level

theorem alloc {A : Agenda} {rs : List Request} (ord : Ordered level 0 A.pending)
    (fit : ∀ r ∈ rs, r.sort.level < A.pending.length) :
    ∃ B, allocAll A rs = some (B,jobsFrom A.next rs) ∧
      B.next = past A.next rs ∧ B.sealed = A.sealed ∧ B.pending.length = A.pending.length ∧
      Ordered level 0 B.pending ∧ B.pending.flatten.Perm (jobsFrom A.next rs++A.pending.flatten) := by
  induction rs generalizing A with
  | nil => exact ⟨A,rfl,rfl,rfl,rfl,ord,List.Perm.refl _⟩
  | cons r rs ih =>
    let j := Job.mk A.next r
    obtain ⟨P,push',size,new,step⟩ := insert (fit r (List.Mem.head _)) ord (x := j) (by simp [level,j])
    let J : Agenda := {A with next := A.next+1,pending := P}
    have alloc' : allocate A r = some (J,j) := by simp [allocate,push',J,j]
    obtain ⟨B,e,num,same,len,ordered,perm⟩ := ih (A := J) new
      (fun v mem => by change v.sort.level < P.length; rw [size]; exact fit v (List.Mem.tail _ mem))
    refine ⟨B,?_,num,same,len.trans size,ordered,?_⟩
    · simp [allocAll,alloc',e,j,J,jobsFrom]
    · change B.pending.flatten.Perm ((j :: jobsFrom (A.next+1) rs)++A.pending.flatten)
      have compose := perm.trans (step.append_left (jobsFrom (A.next+1) rs))
      exact compose.trans List.perm_middle

theorem whereRank {α : Type} {key : α → Nat} {bs : List (List α)} (ord : Ordered key 0 bs)
    {x : α} (hit : x ∈ bs.flatten) :
    ∃ xs, bs[key x]? = some xs ∧ x ∈ xs := by
  obtain ⟨ys,there,inside⟩ := List.mem_flatten.mp hit
  obtain ⟨i,at'⟩ := List.getElem?_of_mem there
  have num := atBlock ord at' x inside
  exact ⟨ys,by simpa only [num,Nat.zero_add] using at',inside⟩

theorem levelJobs {i : Nat} {rs : List Request} {j : Job} (m : j ∈ jobsFrom i rs) :
    j.request ∈ rs := by
  induction rs generalizing i with
  | nil => cases m
  | cons r rs ih =>
    rcases List.mem_cons.mp m with yes | no
    · subst j; exact List.Mem.head _
    · exact List.Mem.tail _ (ih no)

theorem idsExt (n : Nat) (rs : List Request) :
    ((jobsFrom n rs).map Job.id ++ List.range n).Perm (List.range (past n rs)) := by
  induction rs generalizing n with
  | nil => exact List.Perm.refl _
  | cons r rs ih =>
    change (n :: (jobsFrom (n+1) rs).map Job.id ++ List.range n).Perm _
    rw [past]
    have one : (n :: List.range n).Perm (List.range (n+1)) := by
      rw [List.range_succ]
      exact (List.perm_append_singleton n (List.range n)).symm
    exact List.perm_middle.symm.trans ((one.append_left _).trans (ih (n+1)))

theorem allEmpty {α : Type} {bs : List (List α)} (no : bs.flatten = []) :
    bs.all List.isEmpty = true := by
  induction bs with
  | nil => rfl
  | cons zs rest ih =>
    have both : zs = [] ∧ rest.flatten = [] := List.append_eq_nil_iff.mp no
    simp [both.1,ih both.2]

theorem orderedEmpty {α : Type} (key : α → Nat) (n base : Nat) :
    Ordered key base (List.replicate n []) := by
  induction n generalizing base with
  | zero => exact True.intro
  | succ n ih => exact ⟨by simp,ih _⟩

end StockBucketAgendaOps
