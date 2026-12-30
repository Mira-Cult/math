import CollapsingOrdinals.StagedBH
import FiniteOrderCollapsing.Structural.StructuralMajorant
import FiniteOrderCollapsing.Structural.OperatorCertificate
namespace FiniteTrace.StructuralTrace
open StructuralMajorant
open OperatorCertificate (Cert)

inductive Tag where
  | fixed (i : Nat)
  | indices (l : List Nat)
  deriving Repr, DecidableEq

structure Mark where
  tag : Tag
  steps : Nat
  deriving Repr, DecidableEq

abbrev Path := List Mark

structure Trace where
  operator : Cert
  path : Path
  deriving Repr, DecidableEq

def listOK (n : Nat) (l : List Nat) : Bool :=
  l.all (fun i => decide (i<n)) && decide (l.Pairwise (·<·))

theorem listOKIff (n : Nat) (l : List Nat) : listOK n l = true ↔
    (∀ i ∈ l, i<n) ∧ l.Pairwise (·<·) := by
  simp [listOK,List.all_eq_true]

theorem rangeOK {i n : Nat} (h : i≤n) : listOK n (List.range i) = true := by
  rw [listOKIff]
  exact ⟨fun _ e => Nat.lt_of_lt_of_le (List.mem_range.mp e) h,List.pairwise_lt_range⟩

def child (n : Nat) (c : Cost) (s : Mark) : Option Cost :=
  match c,s.tag with
  | .applyCosts _ _,.indices l =>
    if listOK n l then certifiedChild c l.length s.steps else none
  | .applyCosts _ _,.fixed _ => none
  | _,.indices _ => none
  | _,.fixed i => certifiedChild c i s.steps

/-- Finite path membership relative to n ordered supports. -/
def checked (n : Nat) (c : Cost) : Path → Bool
  | [] => match c with | .one => true | _ => false
  | a::p => match child n c a with
    | none => false
    | some d => checked n d p

def marksSupport (p : Path) : List Nat :=
  p.flatMap fun a => match a.tag with
    | .fixed _ => []
    | .indices l => l

def covers (n : Nat) (p : Path) : Bool :=
  (List.range n).all fun i => (marksSupport p).contains i

def legal (grade stage : Nat) (t : Trace) (supportLen : Nat) : Bool :=
  OperatorCertificate.admitted (min grade stage) stage t.operator &&
    checked supportLen (assign (OperatorCertificate.source t.operator)) t.path &&
    covers supportLen t.path

/-- Comparison of equally long incidence words uses the supplied cross
comparison of support positions, not the numerical indices themselves. -/
def listCmp (cmp : Nat → Nat → Ordering) : List Nat → List Nat → Ordering
  | [],[] => .eq
  | [],_::_ => .lt
  | _::_,[] => .gt
  | i::a,j::b =>
    match cmp i j with
    | .lt => .lt
    | .gt => .gt
    | .eq => listCmp cmp a b

def tagCmp (cmp : Nat → Nat → Ordering) : Tag → Tag → Ordering
  | .fixed i,.fixed j => compare i j
  | .fixed _,.indices _ => .lt
  | .indices _,.fixed _ => .gt
  | .indices a,.indices b =>
    match compare a.length b.length with
    | .lt => .lt
    | .gt => .gt
    | .eq => listCmp cmp a b

def pathCmp (cmp : Nat → Nat → Ordering) : Path → Path → Ordering
  | [],[] => .eq
  | [],_::_ => .lt
  | _::_,[] => .gt
  | a::p,b::q =>
    match tagCmp cmp a.tag b.tag with
    | .lt => .lt
    | .gt => .gt
    | .eq => pathCmp cmp p q

def cmp (a b : Trace) (cross : Nat → Nat → Ordering) : Ordering :=
  match StructuralMajorant.pathCmp (OperatorCertificate.tokens a.operator)
      (OperatorCertificate.tokens b.operator) with
  | .lt => .lt
  | .gt => .gt
  | .eq => pathCmp cross a.path b.path

def mapMark (f : Nat → Nat) (s : Mark) : Mark :=
  match s.tag with
  | .fixed _ => s
  | .indices l => ⟨.indices (l.map f),s.steps⟩

def mapPath (f : Nat → Nat) (p : Path) := p.map (mapMark f)

theorem listOK_map {n m : Nat} {l : List Nat} (f : Nat → Nat)
    (hr : ∀ i, i<n → f i<m)
    (hm : ∀ i j, i<n → j<n → i<j → f i<f j)
    (hl : listOK n l = true) : listOK m (l.map f) = true := by
  obtain ⟨hb,hi⟩ := (listOKIff _ _).mp hl
  apply (listOKIff _ _).mpr
  refine ⟨?_,?_⟩
  · intro i e
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp e
    exact hr j (hb j hj)
  · rw [List.pairwise_map]
    exact hi.imp_of_mem fun {a b} ha hb' hlt => hm a b (hb a ha) (hb b hb') hlt

theorem childMap {n m : Nat} {c : Cost} {s : Mark} {d : Cost}
    (f : Nat → Nat) (hr : ∀ i, i<n → f i<m)
    (hm : ∀ i j, i<n → j<n → i<j → f i<f j)
    (h : child n c s = some d) : child m c (mapMark f s) = some d := by
  cases s with
  | mk tag steps =>
    cases c <;> cases tag <;> simp_all [child,mapMark]
    rename_i fam x l
    exact listOK_map f hr hm h.1

theorem checkedMap {n m : Nat} (f : Nat → Nat) (hr : ∀ i, i<n → f i<m)
    (hm : ∀ i j, i<n → j<n → i<j → f i<f j)
    {c : Cost} {p : Path} (h : checked n c p = true) :
    checked m c (mapPath f p) = true := by
  induction p generalizing c with
  | nil => simpa [mapPath,checked] using h
  | cons s p ih =>
    simp only [checked] at h
    cases e : child n c s with
    | none => simp [e] at h
    | some d =>
      simp only [e] at h
      have h' := childMap f hr hm e
      simp only [mapPath,List.map_cons,checked,h']
      exact ih h

theorem listCmp_map (f h : Nat → Nat) (cmp cmp' : Nat → Nat → Ordering)
    (rel : ∀ i j, cmp' (f i) (h j) = cmp i j)
    (a b : List Nat) :
    listCmp cmp' (a.map f) (b.map h) = listCmp cmp a b := by
  induction a generalizing b with
  | nil => cases b <;> rfl
  | cons i a ih =>
    cases b with
    | nil => rfl
    | cons j b =>
      simp only [List.map_cons,listCmp,rel]
      split <;> simp_all

theorem tagCmp_map (f h : Nat → Nat) (cmp cmp' : Nat → Nat → Ordering)
    (rel : ∀ i j, cmp' (f i) (h j) = cmp i j)
    (a b : Mark) :
    tagCmp cmp' (mapMark f a).tag (mapMark h b).tag = tagCmp cmp a.tag b.tag := by
  rcases a with ⟨a,s⟩
  rcases b with ⟨b,t⟩
  cases a <;> cases b <;> simp [mapMark,tagCmp,listCmp_map f h cmp cmp' rel]

theorem pathCmp_map (f h : Nat → Nat) (cmp cmp' : Nat → Nat → Ordering)
    (rel : ∀ i j, cmp' (f i) (h j) = cmp i j)
    (a b : Path) :
    pathCmp cmp' (mapPath f a) (mapPath h b) = pathCmp cmp a b := by
  induction a generalizing b with
  | nil => cases b <;> rfl
  | cons i a ih =>
    cases b with
    | nil => rfl
    | cons j b =>
      simp only [mapPath,List.map_cons,pathCmp,tagCmp_map f h cmp cmp' rel]
      split
      · rfl
      · rfl
      · exact ih b

/-- Embed an old certified source cost position by replacing every
countable index i by its canonical first i support indices. The union of
these lists is itself an initial segment, so exact support normalization
needs only a maximum, not search or evaluation. -/
def oldTag (c : Cost) (i : Nat) : Tag :=
  match c with
  | .applyCosts _ _ => .indices (List.range i)
  | _ => .fixed i

def oldWidth (c : Cost) (i : Nat) : Nat :=
  match c with
  | .applyCosts _ _ => i
  | _ => 0

def translateMarker (c : Cost) : List (Nat × Nat) → Option (Path × Nat)
  | [] => some ([],0)
  | (i,t)::p => do
    let d ← certifiedChild c i t
    let (q,k) ← translateMarker d p
    return (⟨oldTag c i,t⟩ :: q,max (oldWidth c i) k)

theorem childOld (c : Cost) (i t k : Nat) :
    child (max (oldWidth c i) k) c ⟨oldTag c i,t⟩ = certifiedChild c i t := by
  cases c <;> simp [child,oldTag,oldWidth,rangeOK (Nat.le_max_left i k)]

theorem supportOld (c : Cost) (i t : Nat) (q : Path) :
    marksSupport (⟨oldTag c i,t⟩ :: q) = List.range (oldWidth c i) ++ marksSupport q := by
  cases c <;> rfl

theorem mapPathId (p : Path) : mapPath id p = p := by
  induction p with
  | nil => rfl
  | cons s p ih =>
    rcases s with ⟨tag,t⟩
    cases tag <;> simp_all [mapPath,mapMark]

theorem checkedMono {n m : Nat} (h : n≤m) {c : Cost} {p : Path}
    (ok : checked n c p = true) : checked m c p = true := by
  have e := checkedMap id (fun i hi => Nat.lt_of_lt_of_le hi h)
    (fun _ _ _ _ hlt => hlt) ok
  simpa only [mapPathId] using e

theorem translateSound (c : Cost) (p : List (Nat × Nat))
    (h : StructuralMajorant.checked c p = true) :
    ∃ q k, translateMarker c p = some (q,k) ∧ checked k c q = true ∧
      (∀ i, i ∈ marksSupport q ↔ i<k) := by
  induction p generalizing c with
  | nil =>
    refine ⟨[],0,rfl,?_,?_⟩
    · cases c <;> simp_all [checked,StructuralMajorant.checked]
    · simp [marksSupport]
  | cons s p ih =>
    rcases s with ⟨i,t⟩
    simp only [StructuralMajorant.checked] at h
    cases e : certifiedChild c i t with
    | none => simp [e] at h
    | some d =>
      simp only [e] at h
      obtain ⟨q,k,eq,hq,hs⟩ := ih d h
      refine ⟨⟨oldTag c i,t⟩::q,max (oldWidth c i) k,?_,?_,?_⟩
      · simp [translateMarker,e,eq]
      · simp only [checked,childOld,e]
        exact checkedMono (Nat.le_max_right _ _) hq
      · intro j
        rw [supportOld,List.mem_append,List.mem_range,hs]
        omega

theorem coversExact {q : Path} {k : Nat} (h : ∀ i, i ∈ marksSupport q ↔ i<k) :
    covers k q = true := by
  simp only [covers,List.all_eq_true,List.mem_range,List.contains_eq_mem,decide_eq_true_eq]
  exact fun i e => (h i).mpr e

#print axioms translateSound
#print axioms listOK_map
#print axioms checkedMap
#print axioms pathCmp_map
end FiniteTrace.StructuralTrace

namespace FiniteTrace.StructuralTrace
open StructuralMajorant (Cost assign certifiedChild childCertificateUnique)
open OperatorCertificate (Cert)
def spec : StagedBH.TraceSpec Trace where
  legal := legal
  cmp := cmp

def assignPosition (operator : Cert) (s : Nat) (p : List (Nat × Nat)) :
    Option (StagedBH.Term Trace) := do
  let (q,k) ← translateMarker (assign (OperatorCertificate.source operator)) p
  return StagedBH.Term.psi s ⟨operator,q⟩ (StagedBH.omegaSupports s (List.range k))

theorem omegaStrictInc (s : Nat) (l : List Nat) (h : l.Pairwise (·<·)) :
    StagedBH.strictInc spec (StagedBH.omegaSupports s l) = true := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    cases l with
    | nil => rfl
    | cons j l =>
      obtain ⟨hp,ht⟩ := List.pairwise_cons.mp h
      have e := StagedBH.natCmp_lt (hp j (List.mem_cons_self ..))
      simp [StagedBH.omegaSupports,StagedBH.strictInc,StagedBH.omegaCompare,e]
      exact ih ht

theorem assignedLegal {operator : Cert} {g s : Nat} {p : List (Nat × Nat)}
    (hoperator : OperatorCertificate.admitted (min g s) s operator = true)
    (hp : StructuralMajorant.checked (assign (OperatorCertificate.source operator)) p = true) :
    ∃ t, assignPosition operator s p = some t ∧ StagedBH.legal spec g t = true := by
  obtain ⟨q,k,eq,hq,hs⟩ := translateSound _ p hp
  refine ⟨StagedBH.Term.psi s ⟨operator,q⟩ (StagedBH.omegaSupports s (List.range k)),?_,?_⟩
  · simp [assignPosition,eq]
  · rw [StagedBH.sourceImageLegal]
    have hst := omegaStrictInc s (List.range k) List.pairwise_lt_range
    rw [StagedBH.omegaSupportsInc] at hst
    simp [spec,legal,hoperator,hq,coversExact hs,hst]

theorem listCmpSelf (l : List Nat) : listCmp compare l l = .eq := by
  induction l <;> simp_all [listCmp]

theorem oldTagCmp (c : Cost) (i j : Nat) :
    tagCmp compare (oldTag c i) (oldTag c j) = compare i j := by
  cases c <;> simp [oldTag,tagCmp]
  generalize e : compare i j = r
  cases r <;> simp_all
  have h : i=j := by simpa using e
  subst j
  exact listCmpSelf _

theorem translateComparison (c : Cost) (p q : List (Nat × Nat))
    {tp tq : Path} {k l : Nat}
    (hp : translateMarker c p = some (tp,k))
    (hq : translateMarker c q = some (tq,l)) :
    pathCmp compare tp tq = StructuralMajorant.pathCmp (p.map Prod.fst) (q.map Prod.fst) := by
  induction p generalizing c q tp tq k l with
  | nil =>
    simp [translateMarker] at hp
    obtain ⟨rfl,rfl⟩ := hp
    cases q with
    | nil =>
      simp [translateMarker] at hq
      obtain ⟨rfl,rfl⟩ := hq
      rfl
    | cons x q =>
      rcases x with ⟨i,t⟩
      simp only [translateMarker] at hq
      cases e : certifiedChild c i t with
      | none => simp [e] at hq
      | some d =>
        cases e' : translateMarker d q with
        | none => simp [e,e'] at hq
        | some p =>
          rcases p with ⟨tq',l'⟩
          simp [e,e'] at hq
          obtain ⟨rfl,rfl⟩ := hq
          rfl
  | cons x p ih =>
    rcases x with ⟨i,t⟩
    simp only [translateMarker] at hp
    cases ep : certifiedChild c i t with
    | none => simp [ep] at hp
    | some dp =>
      cases ehp : translateMarker dp p with
      | none => simp [ep,ehp] at hp
      | some pp =>
        rcases pp with ⟨tp',k'⟩
        simp [ep,ehp] at hp
        obtain ⟨rfl,rfl⟩ := hp
        cases q with
        | nil =>
          simp [translateMarker] at hq
          obtain ⟨rfl,rfl⟩ := hq
          rfl
        | cons y q =>
          rcases y with ⟨j,r⟩
          simp only [translateMarker] at hq
          cases eq : certifiedChild c j r with
          | none => simp [eq] at hq
          | some dq =>
            cases ehq : translateMarker dq q with
            | none => simp [eq,ehq] at hq
            | some qq =>
              rcases qq with ⟨tq',l'⟩
              simp [eq,ehq] at hq
              obtain ⟨rfl,rfl⟩ := hq
              simp only [pathCmp,StructuralMajorant.pathCmp,List.map_cons,oldTagCmp]
              cases e : compare i j with
              | lt => rfl
              | gt => rfl
              | eq =>
                have h : i=j := by simpa using e
                subst j
                have er := childCertificateUnique ep eq
                subst r
                have hd : dp=dq := Option.some.inj (ep.symm.trans eq)
                subst dq
                exact ih dp q ehp ehq

theorem indexCmpRange (k l i j : Nat) :
    StagedBH.indexCmp (List.range k) (List.range l) i j = compare i j := by
  have nce (a b : Nat) : StagedBH.natCmp a b = compare a b := by
    rcases Nat.lt_trichotomy a b with h|h|h
    · rw [StagedBH.natCmp_lt h]; exact (Nat.compare_eq_lt.mpr h).symm
    · subst b; simp
    · rw [StagedBH.natCmp_gt h]; exact (Nat.compare_eq_gt.mpr h).symm
  by_cases hi : i<k
  · rw [StagedBH.indexCmp,List.getElem?_range hi]
    by_cases hj : j<l
    · simp [List.getElem?_range hj,nce]
    · have en : (List.range l)[j]? = none := List.getElem?_eq_none (by simp; omega)
      simp [en,nce]
  · have en : (List.range k)[i]? = none := List.getElem?_eq_none (by simp; omega)
    simp [StagedBH.indexCmp,en,nce]

theorem assignedCompare {operator : Cert} {s : Nat} {p q : List (Nat × Nat)}
    {a b : StagedBH.Term Trace}
    (hp : assignPosition operator s p = some a)
    (hq : assignPosition operator s q = some b) :
    StagedBH.compare spec a b = StructuralMajorant.pathCmp (p.map Prod.fst) (q.map Prod.fst) := by
  simp only [assignPosition] at hp hq
  cases ep : translateMarker (assign (OperatorCertificate.source operator)) p with
  | none => simp [ep] at hp
  | some pa =>
    rcases pa with ⟨tp,k⟩
    cases eq : translateMarker (assign (OperatorCertificate.source operator)) q with
    | none => simp [eq] at hq
    | some pb =>
      rcases pb with ⟨tq,l⟩
      simp [ep] at hp
      simp [eq] at hq
      subst a
      subst b
      rw [StagedBH.sourceImageCompare]
      have h := (StructuralMajorant.pathCmpEq (OperatorCertificate.tokens operator)
        (OperatorCertificate.tokens operator)).mpr rfl
      simp only [spec,cmp,h]
      have he : StagedBH.indexCmp (List.range k) (List.range l) = compare := by
        funext i j; exact indexCmpRange k l i j
      rw [he]
      exact translateComparison _ p q ep eq

#print axioms assignedLegal
#print axioms assignedCompare
end FiniteTrace.StructuralTrace

namespace FiniteTrace.StructuralTrace
open Aperture.Tier.Native
open StructuralMajorant (Cost assign)
open OperatorCertificate (Cert extract source costSize actualGrade)

/-- The fixed stage is specified by an actual independent typing
certificate, not by a proof code or the numerical rank of a run. -/
def sourceStage (g : Nat) (operator : Cert) := max g (costSize operator)

def assignSource {g : Nat} {m : Aperture.Pure.S} {a : Aperture.Tier.Ty}
    (d : CBV g [] m a) (p : List (Nat × Nat)) : Option (StagedBH.Term Trace) :=
  assignPosition (extract d) (sourceStage g (extract d)) p

theorem sourceAdmitted {g : Nat} {m : Aperture.Pure.S} {a : Aperture.Tier.Ty}
    (d : CBV g [] m a) :
    OperatorCertificate.admitted (min g (sourceStage g (extract d)))
      (sourceStage g (extract d)) (extract d) = true := by
  have h : g ≤ sourceStage g (extract d) := Nat.le_max_left _ _
  rw [Nat.min_eq_left h]
  exact OperatorCertificate.admittedLater (OperatorCertificate.admittedExtract d)
    (Nat.le_refl _) (Nat.le_max_right _ _)

theorem sourceLegal {g : Nat} {m : Aperture.Pure.S} {a : Aperture.Tier.Ty}
    (d : CBV g [] m a) (p : List (Nat × Nat))
    (hp : StructuralMajorant.checked (assign m) p = true) :
    ∃ t, assignSource d p = some t ∧ StagedBH.legal spec g t = true := by
  have he : OperatorCertificate.source (extract d) = m := OperatorCertificate.extractSource d
  exact assignedLegal (sourceAdmitted d) (he.symm ▸ hp)

theorem sourceComparator {g : Nat} {m : Aperture.Pure.S} {a : Aperture.Tier.Ty}
    (d : CBV g [] m a) {p q : List (Nat × Nat)}
    {x y : StagedBH.Term Trace} (hp : assignSource d p = some x) (hq : assignSource d q = some y) :
    StagedBH.compare spec x y =
      StructuralMajorant.pathCmp (p.map Prod.fst) (q.map Prod.fst) :=
  assignedCompare hp hq

theorem sourceDescent {g : Nat} {m : Aperture.Pure.S} {a : Aperture.Tier.Ty}
    (d : CBV g [] m a) {p q : List (Nat × Nat)}
    (step : StructuralMajorant.compareChecked (assign m) p q = some .lt) :
    ∃ x y, assignSource d p = some x ∧ assignSource d q = some y ∧
       StagedBH.legal spec g x = true ∧ StagedBH.legal spec g y = true ∧
       StagedBH.compare spec x y = .lt := by
  unfold StructuralMajorant.compareChecked at step
  split at step
  · rename_i hh
    have e : StructuralMajorant.checked (assign m) p = true ∧ StructuralMajorant.checked (assign m) q = true := by simpa using hh
    obtain ⟨x,hx,hx'⟩ := sourceLegal d p e.1
    obtain ⟨y,hy,hy'⟩ := sourceLegal d q e.2
    exact ⟨x,y,hx,hy,hx',hy', (sourceComparator d hx hy).trans (Option.some.inj step)⟩
  · contradiction

#print axioms sourceLegal
#print axioms sourceDescent
end FiniteTrace.StructuralTrace

namespace FiniteTrace.StructuralTrace
open StructuralMajorant (Cost)

def markSupport (s : Mark) : List Nat := match s.tag with
  | .fixed _ => []
  | .indices l => l

theorem supportCons (s : Mark) (p : Path) :
    marksSupport (s::p) = markSupport s ++ marksSupport p := rfl

theorem childSupport {n : Nat} {c : Cost} {s : Mark} {d : Cost}
    (h : child n c s = some d) (i : Nat) (hi : i ∈ markSupport s) : i<n := by
  rcases s with ⟨t,k⟩
  cases t with
  | fixed j => simp [markSupport] at hi
  | indices l =>
    cases c <;> simp_all [child,markSupport]
    exact ((listOKIff _ _).mp h.1).1 i hi

theorem checkedSupport {n : Nat} {c : Cost} {p : Path}
    (h : checked n c p = true) (i : Nat) (hi : i ∈ marksSupport p) : i<n := by
  induction p generalizing c with
  | nil => simp [marksSupport] at hi
  | cons s p ih =>
    rw [supportCons,List.mem_append] at hi
    simp only [checked] at h
    cases e : child n c s with
    | none => simp [e] at h
    | some d =>
      simp only [e] at h
      rcases hi with ha|hb
      · exact childSupport e i ha
      · exact ih h hb

theorem listOK_mapLocal {n m : Nat} {l : List Nat} (f : Nat → Nat)
    (hr : ∀ i ∈ l, f i<m)
    (hm : ∀ i j, i∈l → j∈l → i<j → f i<f j)
    (hl : listOK n l = true) : listOK m (l.map f) = true := by
  obtain ⟨_,hi⟩ := (listOKIff _ _).mp hl
  apply (listOKIff _ _).mpr
  refine ⟨?_,?_⟩
  · intro i e
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp e
    exact hr j hj
  · rw [List.pairwise_map]
    exact hi.imp_of_mem fun {a b} ha hb hlt => hm a b ha hb hlt

theorem childMapLocal {n m : Nat} {c : Cost} {s : Mark} {d : Cost}
    (f : Nat → Nat) (hr : ∀ i ∈ markSupport s, f i<m)
    (hm : ∀ i j, i∈markSupport s → j∈markSupport s → i<j → f i<f j)
    (h : child n c s = some d) : child m c (mapMark f s) = some d := by
  cases s with
  | mk tag steps =>
    cases c <;> cases tag <;> simp_all [child,mapMark,markSupport]
    exact listOK_mapLocal f hr hm h.1

theorem checkedMapLocal {n m : Nat} (f : Nat → Nat) {c : Cost} {p : Path}
    (hr : ∀ i ∈ marksSupport p, f i<m)
    (hm : ∀ i j, i∈marksSupport p → j∈marksSupport p → i<j → f i<f j)
    (h : checked n c p = true) : checked m c (mapPath f p) = true := by
  induction p generalizing c with
  | nil => simpa [mapPath,checked] using h
  | cons s p ih =>
    simp only [supportCons,List.mem_append] at hr hm
    simp only [checked] at h
    cases e : child n c s with
    | none => simp [e] at h
    | some d =>
      simp only [e] at h
      have h' := childMapLocal f
        (fun i hi => hr i (Or.inl hi))
        (fun i j hi hj hlt => hm i j (Or.inl hi) (Or.inl hj) hlt) e
      simp only [mapPath,List.map_cons,checked,h']
      exact ih (fun i hi => hr i (Or.inr hi))
        (fun i j hi hj hlt => hm i j (Or.inr hi) (Or.inr hj) hlt) h

theorem supportMap (f : Nat → Nat) (p : Path) :
    marksSupport (mapPath f p) = (marksSupport p).map f := by
  induction p with
  | nil => rfl
  | cons s p ih =>
    rcases s with ⟨tag,k⟩
    cases tag <;> simp_all [mapPath,mapMark,marksSupport,List.map_append]

theorem mapPointwise (f h : Nat → Nat) (p : Path)
    (eq : ∀ i∈marksSupport p, f i=h i) : mapPath f p = mapPath h p := by
  induction p with
  | nil => rfl
  | cons s p ih =>
    simp only [supportCons,List.mem_append] at eq
    have e := ih (fun i hi => eq i (Or.inr hi))
    simp only [mapPath,List.map_cons] at e ⊢
    congr 1
    · rcases s with ⟨t,k⟩
      cases t with
      | fixed _ => rfl
      | indices l =>
        simp only [mapMark]
        congr 2
        exact List.map_congr_left fun i hi => eq i (Or.inl hi)

theorem mapCompose (f h : Nat → Nat) (p : Path) :
    mapPath f (mapPath h p) = mapPath (f ∘ h) p := by
  induction p with
  | nil => rfl
  | cons s p ih =>
    rcases s with ⟨tag,k⟩
    cases tag <;> simp_all [mapPath,mapMark,List.map_map]

/-- Exact support-image result for a supplied inverse on the actual finite
support. No assumption about the inverse away from that support. -/
theorem reflectSupport {n m : Nat} {c : Cost} {q : Path}
    (f back : Nat → Nat)
    (hf : ∀ a b, a<n → b<n → a<b → f a<f b)
    (hb : ∀ i∈marksSupport q, back i<n ∧ f (back i)=i)
    (hq : checked m c q = true) :
    checked n c (mapPath back q) = true ∧ mapPath f (mapPath back q) = q := by
  constructor
  · apply checkedMapLocal back (fun i hi => (hb i hi).1) ?_ hq
    intro i j hi hj hlt
    have hi' := hb i hi
    have hj' := hb j hj
    by_cases e : back i<back j
    · exact e
    · by_cases ee : back i=back j
      · rw [ee,hj'.2] at hi'; omega
      · have hw := hf (back j) (back i) hj'.1 hi'.1 (by omega)
        rw [hi'.2,hj'.2] at hw
        omega
  · rw [mapCompose]
    have e := mapPointwise (f ∘ back) id q (fun i hi => (hb i hi).2)
    rw [e,mapPathId]

/-- The exact finite-support criterion on finite orders: any target
position whose support lies in the image admits a preimage. -/
theorem exactImage {n m : Nat} {c : Cost} {q : Path}
    (f : Nat → Nat)
    (hf : ∀ a b, a<n → b<n → a<b → f a<f b)
    (hs : ∀ i∈marksSupport q, ∃ j<n, f j=i)
    (hq : checked m c q = true) :
    ∃ p, checked n c p = true ∧ mapPath f p=q := by
  classical
  let back : Nat → Nat := fun i => if h : ∃ j<n, f j=i then Classical.choose h else 0
  have hb : ∀ i∈marksSupport q, back i<n ∧ f (back i)=i := by
    intro i hi
    simp only [back,dite_eq_left (hs i hi)]
    exact Classical.choose_spec (hs i hi)
  exact ⟨mapPath back q,reflectSupport f back hf hb hq⟩

#print axioms checkedSupport
#print axioms supportMap
#print axioms exactImage
end FiniteTrace.StructuralTrace

namespace FiniteTrace.StructuralTrace

theorem legalMonotone {g h s t : Nat} {tr : Trace} {k : Nat}
    (hg : g≤h) (hs : s≤t) (ok : legal g s tr k = true) :
    legal h t tr k = true := by
  simp only [legal,Bool.and_eq_true] at ok ⊢
  exact ⟨⟨OperatorCertificate.admittedLater ok.1.1
    (by omega) hs,ok.1.2⟩,ok.2⟩

theorem legalGrade {g h s : Nat} (hg : g≤h) (t : Trace) (k : Nat)
    (ok : spec.legal g s t k = true) : spec.legal h s t k = true :=
  legalMonotone hg (Nat.le_refl _) ok

#print axioms legalMonotone
end FiniteTrace.StructuralTrace

namespace FiniteTrace.StructuralTrace
open StructuralMajorant (Cost certifiedChild childCertificateUnique)

theorem listCmpEq (a b : List Nat) : listCmp compare a b = .eq ↔ a=b := by
  induction a generalizing b with
  | nil => cases b <;> simp [listCmp]
  | cons i a ih =>
    cases b with
    | nil => simp [listCmp]
    | cons j b =>
      simp only [listCmp,List.cons.injEq]
      cases e : compare i j with
      | lt =>
        have h : i≠j := by intro he; subst j; simp at e
        simp [h]
      | gt =>
        have h : i≠j := by intro he; subst j; simp at e
        simp [h]
      | eq =>
        have h : i=j := by simpa using e
        subst j
        simpa using ih b

theorem tagCmpEq (a b : Tag) : tagCmp compare a b = .eq ↔ a=b := by
  cases a <;> cases b <;> simp [tagCmp]
  rename_i l r
  cases e : compare l.length r.length with
  | lt =>
    have h : l≠r := by intro he; subst r; simp at e
    simp [h]
  | gt =>
    have h : l≠r := by intro he; subst r; simp at e
    simp [h]
  | eq => exact listCmpEq l r

theorem pathCmpEq (p q : Path) : pathCmp compare p q = .eq ↔
    p.map Mark.tag = q.map Mark.tag := by
  induction p generalizing q with
  | nil => cases q <;> simp [pathCmp]
  | cons a p ih =>
    cases q with
    | nil => simp [pathCmp]
    | cons b q =>
      simp only [pathCmp,List.map_cons,List.cons.injEq]
      cases e : tagCmp compare a.tag b.tag with
      | lt =>
        have h : a.tag≠b.tag := by intro he; rw [he] at e; have z := (tagCmpEq b.tag b.tag).mpr rfl; rw [z] at e; contradiction
        simp [h]
      | gt =>
        have h : a.tag≠b.tag := by intro he; rw [he] at e; have z := (tagCmpEq b.tag b.tag).mpr rfl; rw [z] at e; contradiction
        simp [h]
      | eq =>
        have h := (tagCmpEq a.tag b.tag).mp e
        simpa [h] using ih q

theorem childUnique {n : Nat} {c : Cost} {a b : Mark} {d d' : Cost}
    (ha : child n c a = some d) (hb : child n c b = some d')
    (et : a.tag = b.tag) : a=b ∧ d=d' := by
  rcases a with ⟨atg,as'⟩
  rcases b with ⟨btg,bs'⟩
  simp only at et
  subst btg
  have h : as'=bs' := by
    cases c <;> cases atg <;> simp_all [child]
    all_goals first | exact childCertificateUnique ha hb | exact childCertificateUnique ha.2 hb | exact childCertificateUnique ha hb.2 | exact childCertificateUnique ha.2 hb.2
  subst bs'
  exact ⟨rfl,Option.some.inj (ha.symm.trans hb)⟩

theorem checkedTraceUnique {n : Nat} {c : Cost} {p q : Path}
    (hp : checked n c p = true) (hq : checked n c q = true)
    (eq : p.map Mark.tag = q.map Mark.tag) : p=q := by
  induction p generalizing c q with
  | nil => cases q <;> simp_all
  | cons a p ih =>
    cases q with
    | nil => simp at eq
    | cons b q =>
      simp only [List.map_cons,List.cons.injEq] at eq
      obtain ⟨et,er⟩ := eq
      simp only [checked] at hp hq
      cases e : child n c a with
      | none => simp [e] at hp
      | some d =>
        cases e' : child n c b with
        | none => simp [e'] at hq
        | some d' =>
          obtain ⟨rfl,rfl⟩ := childUnique e e' et
          simp only [e] at hp hq
          exact congrArg (List.cons a) (ih hp hq er)

open StructuralMajorant (assign)

theorem traceCmpEq {g s k : Nat} {a b : Trace}
    (ha : legal g s a k = true) (hb : legal g s b k = true) :
    cmp a b compare = .eq ↔ a=b := by
  rcases a with ⟨a,p⟩
  rcases b with ⟨b,q⟩
  simp only [cmp]
  cases et : StructuralMajorant.pathCmp (OperatorCertificate.tokens a) (OperatorCertificate.tokens b) with
  | lt =>
    have h : a≠b := by intro e; subst b; have z := (StructuralMajorant.pathCmpEq (OperatorCertificate.tokens a) _).mpr rfl; rw [z] at et; contradiction
    simp [h]
  | gt =>
    have h : a≠b := by intro e; subst b; have z := (StructuralMajorant.pathCmpEq (OperatorCertificate.tokens a) _).mpr rfl; rw [z] at et; contradiction
    simp [h]
  | eq =>
    have h := OperatorCertificate.tokensInjective ((StructuralMajorant.pathCmpEq _ _).mp et)
    subst b
    simp only [legal,Bool.and_eq_true] at ha hb
    constructor
    · intro h
      have e := checkedTraceUnique ha.1.2 hb.1.2 ((pathCmpEq p q).mp h)
      subst q
      rfl
    · intro e
      cases e
      exact (pathCmpEq p p).mpr rfl

#print axioms checkedTraceUnique
#print axioms traceCmpEq
end FiniteTrace.StructuralTrace
