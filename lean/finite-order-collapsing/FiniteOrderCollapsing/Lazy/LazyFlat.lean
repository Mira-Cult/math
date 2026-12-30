import FiniteOrderCollapsing.Lazy.LazyAlignment
import CollapsingOrdinals.SingleBH
import FiniteOrderCollapsing.Structural.StagedOperatorBound
namespace FiniteTrace.LazyFlat
open LazyMajorant
open OperatorCertificate (Cert costSize actualGrade extract admitted)
open StructuralTrace (Tag)

structure Mark where
  tag : Tag
  receipt : Receipt
  deriving Repr, DecidableEq
abbrev Path := List Mark
structure LabelTrace where
  operator : Cert
  path : Path
  last : Receipt
  deriving Repr, DecidableEq

inductive Label where
  | position (t : LabelTrace)
  | endpoint (e : Cert)
  deriving Repr, DecidableEq

def operator : Label → Cert
  | .position t => t.operator
  | .endpoint e => e

def weight (a : Label) := max (costSize (operator a)) (actualGrade (operator a))
def certWeight (e : Cert) := max (costSize e) (actualGrade e)

def child (n : Nat) (c : CostD) (a : Mark) : Option CostD :=
  match c,a.tag with
  | .family _ _,.indices l =>
    if StructuralTrace.listOK n l then next c l.length a.receipt else none
  | .family _ _,.fixed _ => none
  | _,.indices _ => none
  | _,.fixed i => next c i a.receipt

def check (n : Nat) (c : CostD) (p : Path) (last : Receipt) : Bool :=
  match p with
  | [] => leaf c last
  | a::p => match child n c a with
    | none => false
    | some d => check n d p last

def erase (p : Path) : StructuralTrace.Path := p.map (fun a => ⟨a.tag,0⟩)
def legal (g _ : Nat) (a : Label) (n : Nat) : Bool :=
  match a with
  | .position t =>
    admitted (min g (certWeight t.operator)) (certWeight t.operator) t.operator &&
    check n (.root (StructuralMajorant.emit (OperatorCertificate.source t.operator))) t.path t.last &&
    StructuralTrace.covers n (erase t.path)
  | .endpoint e => admitted (min g (certWeight e)) (certWeight e) e && n == 0

def cmp (a b : Label) (cross : Nat → Nat → Ordering) : Ordering :=
  match StagedBH.natCmp (weight a) (weight b) with
  | .lt => .lt
  | .gt => .gt
  | .eq =>
    match StructuralMajorant.pathCmp (OperatorCertificate.tokens (operator a)) (OperatorCertificate.tokens (operator b)) with
    | .lt => .lt
    | .gt => .gt
    | .eq =>
      match a,b with
      | .position lhs,.position rhs => StructuralTrace.pathCmp cross (erase lhs.path) (erase rhs.path)
      | .position _,.endpoint _ => .lt
      | .endpoint _,.position _ => .gt
      | .endpoint _,.endpoint _ => .eq

def spec : StagedBH.TraceSpec Label := ⟨legal,cmp⟩
abbrev Term := StagedBH.Term Label
def valid (g : Nat) (t : Term) := (t.stage==0) && StagedBH.legal spec g t
def compare := StagedBH.compare spec

def tagOf (c : CostD) (i : Nat) : Tag :=
  match c with
  | .family _ _ => .indices (List.range i)
  | _ => .fixed i

def widthOf (c : CostD) (i : Nat) : Nat :=
  match c with | .family _ _ => i | _ => 0

def translate (c : CostD) (p : Prefix) : Option (Path × Nat) :=
  match p with
  | [] => some ([],0)
  | (i,r)::p => do
    let d ← next c i r
    let (q,k) ← translate d p
    return (⟨tagOf c i,r⟩::q,max (widthOf c i) k)

theorem childOld {c d : CostD} {i : Nat} {r : Receipt} {n : Nat}
    (h : next c i r = some d) (hw : widthOf c i ≤ n) :
    child n c ⟨tagOf c i,r⟩ = some d := by
  cases c <;> simp_all [child,tagOf,widthOf]
  exact StructuralTrace.rangeOK hw

theorem checkMono {n m : Nat} (h : n≤m) {c : CostD} {p : Path} {r : Receipt}
    (hc : check n c p r = true) : check m c p r = true := by
  induction p generalizing c with
  | nil => exact hc
  | cons a p ih =>
    simp only [check] at hc
    cases e : child n c a with
    | none => simp [e] at hc
    | some d =>
      have ee : child m c a = some d := by
        rcases a with ⟨tag,r⟩
        cases c <;> cases tag <;> simp_all [child]
        rename_i fam x l
        have hm := (StructuralTrace.listOKIff _ _).mp e.1
        exact (StructuralTrace.listOKIff _ _).mpr ⟨fun i hi => Nat.lt_of_lt_of_le (hm.1 i hi) h,hm.2⟩
      simp only [e] at hc
      simp only [check,ee]
      exact ih hc

theorem supportOld (c : CostD) (i : Nat) (r : Receipt) (q : Path) :
    StructuralTrace.marksSupport (erase (⟨tagOf c i,r⟩::q)) =
      List.range (widthOf c i) ++ StructuralTrace.marksSupport (erase q) := by
  cases c <;> rfl

theorem translateSound {c : CostD} {p : Prefix} {last : Receipt}
    (h : LazyMajorant.check c p last = true) :
    ∃ q k, translate c p = some (q,k) ∧ check k c q last = true ∧
      ∀ i, i ∈ StructuralTrace.marksSupport (erase q) ↔ i<k := by
  induction p generalizing c with
  | nil => exact ⟨[],0,rfl,h,by simp [erase,StructuralTrace.marksSupport]⟩
  | cons a p ih =>
    rcases a with ⟨i,r⟩
    simp only [LazyMajorant.check] at h
    cases e : next c i r with
    | none => simp [e] at h
    | some d =>
      simp only [e] at h
      obtain ⟨q,k,eq,hq,hs⟩ := ih h
      refine ⟨⟨tagOf c i,r⟩::q,max (widthOf c i) k,?_,?_,?_⟩
      · simp [translate,e,eq]
      · simp only [check,childOld e (Nat.le_max_left _ _)]
        exact checkMono (Nat.le_max_right _ _) hq
      · intro j
        rw [supportOld,List.mem_append,List.mem_range,hs]
        omega

theorem oldTagCmp (c : CostD) (i j : Nat) :
    StructuralTrace.tagCmp (fun a b : Nat => Ord.compare a b) (tagOf c i) (tagOf c j) = Ord.compare i j := by
  cases c <;> simp [tagOf,StructuralTrace.tagCmp]
  generalize e : Ord.compare i j = r
  cases r <;> simp_all
  have h : i=j := by simpa using e
  subst j
  exact StructuralTrace.listCmpSelf _

theorem translateComparison {c : CostD} {p q : Prefix} {pp qq : Path} {k l : Nat}
    (hp : translate c p = some (pp,k)) (hq : translate c q = some (qq,l)) :
    StructuralTrace.pathCmp (fun a b : Nat => Ord.compare a b) (erase pp) (erase qq) =
    StructuralMajorant.pathCmp (pathTags p) (pathTags q) := by
  induction p generalizing c q pp qq k l with
  | nil =>
    simp [translate] at hp
    obtain ⟨rfl,rfl⟩ := hp
    cases q with
    | nil =>
      simp [translate] at hq
      obtain ⟨rfl,rfl⟩ := hq
      rfl
    | cons x q =>
      rcases x with ⟨i,t⟩
      simp only [translate] at hq
      cases e : next c i t with
      | none => simp [e] at hq
      | some d =>
        cases e' : translate d q with
        | none => simp [e,e'] at hq
        | some p =>
          rcases p with ⟨tq',l'⟩
          simp [e,e'] at hq
          obtain ⟨rfl,rfl⟩ := hq
          rfl
  | cons x p ih =>
    rcases x with ⟨i,t⟩
    simp only [translate] at hp
    cases ep : next c i t with
    | none => simp [ep] at hp
    | some dp =>
      cases ehp : translate dp p with
      | none => simp [ep,ehp] at hp
      | some pa =>
        rcases pa with ⟨tp',k'⟩
        simp [ep,ehp] at hp
        obtain ⟨rfl,rfl⟩ := hp
        cases q with
        | nil =>
          simp [translate] at hq
          obtain ⟨rfl,rfl⟩ := hq
          rfl
        | cons y q =>
          rcases y with ⟨j,r⟩
          simp only [translate] at hq
          cases eq : next c j r with
          | none => simp [eq] at hq
          | some dq =>
            cases ehq : translate dq q with
            | none => simp [eq,ehq] at hq
            | some qa =>
              rcases qa with ⟨tq',l'⟩
              simp [eq,ehq] at hq
              obtain ⟨rfl,rfl⟩ := hq
              simp only [erase,List.map_cons,StructuralTrace.pathCmp,pathTags,StructuralMajorant.pathCmp,oldTagCmp]
              cases e : Ord.compare i j with
              | lt => rfl
              | gt => rfl
              | eq =>
                have h : i=j := by simpa using e
                subst j
                obtain ⟨rfl,rfl⟩ := nextUnique ep eq
                exact ih ehp ehq

def assign (e : Cert) (p : Position) : Option Term := do
  let (q,k) ← translate (.root (StructuralMajorant.emit (OperatorCertificate.source e))) p.1
  return StagedBH.Term.psi 0 (.position ⟨e,q,p.2⟩) (StagedBH.omegaSupports 0 (List.range k))

def bound (e : Cert) : Term := StagedBH.Term.psi 0 (.endpoint e) []

theorem admittedSource {g : Nat} {m : Aperture.Pure.S} {a : Aperture.Tier.Ty}
    (d : Aperture.Tier.Native.CBV g [] m a) :
    admitted (min g (certWeight (extract d))) (certWeight (extract d)) (extract d) = true := by
  have hg := OperatorCertificate.reqLe d
  have hd : actualGrade (extract d) ≤ min g (certWeight (extract d)) :=
    Nat.le_min.mpr ⟨hg,Nat.le_max_right _ _⟩
  have hi := OperatorCertificate.gradeStable (extract d) g (min g (certWeight (extract d))) (Γ := []) hg hd
  simp only [admitted,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨⟨Nat.le_max_left _ _,hd⟩,?_⟩
  rw [← hi,OperatorCertificate.extractInfer d]
  rfl

theorem strictRange (n : Nat) : StagedBH.strictNat (List.range n) = true := by
  have h := StructuralTrace.omegaStrictInc 0 (List.range n) List.pairwise_lt_range
  rwa [StagedBH.omegaSupportsInc] at h

theorem assignedLegal {e : Cert} {g : Nat} {p : Position}
    (he : admitted (min g (certWeight e)) (certWeight e) e = true)
    (hp : LazyMajorant.check (.root (StructuralMajorant.emit (OperatorCertificate.source e))) p.1 p.2 = true) :
    ∃ t, assign e p = some t ∧ valid g t = true := by
  obtain ⟨q,k,eq,hq,hs⟩ := translateSound hp
  refine ⟨StagedBH.Term.psi 0 (.position ⟨e,q,p.2⟩) (StagedBH.omegaSupports 0 (List.range k)),?_,?_⟩
  · simp [assign,eq]
  · simp only [valid,StagedBH.Term.stage,beq_self_eq_true,Bool.true_and]
    rw [StagedBH.sourceImageLegal]
    simp [spec,legal,he,hq,StructuralTrace.coversExact hs,strictRange]

theorem assignedCompare {e : Cert} {p q : Position} {a b : Term}
    (hp : assign e p = some a) (hq : assign e q = some b) :
    compare a b = comparePosition p q := by
  simp only [assign] at hp hq
  cases ep : translate (.root (StructuralMajorant.emit (OperatorCertificate.source e))) p.1 with
  | none => simp [ep] at hp
  | some pa =>
    rcases pa with ⟨pp,k⟩
    cases eq : translate (.root (StructuralMajorant.emit (OperatorCertificate.source e))) q.1 with
    | none => simp [eq] at hq
    | some qa =>
      rcases qa with ⟨qq,l⟩
      simp [ep] at hp
      simp [eq] at hq
      subst a; subst b
      unfold compare
      rw [StagedBH.sourceImageCompare]
      have h := (StructuralMajorant.pathCmpEq (OperatorCertificate.tokens e) (OperatorCertificate.tokens e)).mpr rfl
      simp only [spec,cmp,weight,operator,StagedBH.natCmp_same,h]
      have he : StagedBH.indexCmp (List.range k) (List.range l) = (fun a b : Nat => Ord.compare a b) := by
        funext i j; exact StructuralTrace.indexCmpRange k l i j
      rw [he]
      exact translateComparison ep eq

theorem boundLegal {e : Cert} {g : Nat} (he : admitted (min g (certWeight e)) (certWeight e) e = true) :
    valid g (bound e) = true := by
  simp only [valid,bound,StagedBH.Term.stage,beq_self_eq_true,Bool.true_and]
  rw [StagedBH.psiLegalEquation]
  simp [spec,legal,he,StagedBH.strictInc]

theorem assignedBelow {e : Cert} {p : Position} {a : Term} (h : assign e p = some a) :
    compare a (bound e) = .lt := by
  unfold assign at h
  cases e' : translate (.root (StructuralMajorant.emit (OperatorCertificate.source e))) p.1 with
  | none => simp [e'] at h
  | some b =>
    rcases b with ⟨q,k⟩
    simp [e'] at h
    subst a
    change StagedBH.compare spec _ (StagedBH.Term.psi 0 (.endpoint e) (StagedBH.omegaSupports 0 [])) = .lt
    rw [StagedBH.sourceImageCompare]
    have h := (StructuralMajorant.pathCmpEq (OperatorCertificate.tokens e) (OperatorCertificate.tokens e)).mpr rfl
    simp [spec,cmp,weight,operator,h]

/-- Every actual source transition produces two literal legal, strictly
    ordered flat ψ terms below the same static typed operator endpoint. -/
theorem sourceDescent {g : Nat} {m : Aperture.Pure.S} {a : Aperture.Tier.Ty}
    (d : Aperture.Tier.Native.CBV g [] m a)
    (closed : StructuralMajorant.width (StructuralMajorant.emit m)=0)
    {s t : Shadow} {n : Nat} (hr : Trace m s) (hs : sourceStep n s = some t) :
    ∃ x y, assign (extract d) (marker t) = some x ∧ assign (extract d) (marker s) = some y ∧
      valid g x = true ∧ valid g y = true ∧ compare x y = .lt ∧
      compare y (bound (extract d)) = .lt := by
  obtain ⟨hp,hq,hc⟩ := traceDescent closed hr hs
  have es := OperatorCertificate.extractSource d
  obtain ⟨x,hx,hx'⟩ := assignedLegal (admittedSource d) (es.symm ▸ hq)
  obtain ⟨y,hy,hy'⟩ := assignedLegal (admittedSource d) (es.symm ▸ hp)
  exact ⟨x,y,hx,hy,hx',hy',(assignedCompare hx hy).trans hc,assignedBelow hy⟩

#print axioms translateSound
#print axioms translateComparison
#print axioms assignedLegal
#print axioms assignedCompare
#print axioms sourceDescent
end FiniteTrace.LazyFlat
namespace FiniteTrace.LazyFlat
open StructuralMajorant (Cost certifiedChild childCertificateUnique)
open LazyMajorant
open StructuralTrace (Tag)

def isFamily : CostD → Bool
  | .family _ _ => true
  | _ => false

def eagerFamily : Cost → Bool
  | .applyCosts _ _ => true
  | _ => false

def tagIndex : Tag → Nat
  | .fixed i => i
  | .indices l => l.length

def tagAllowed (n : Nat) (fam : Bool) : Tag → Bool
  | .fixed _ => !fam
  | .indices l => fam && StructuralTrace.listOK n l

theorem sameFamily {d : CostD} {c : Cost} (al : Aligned d c) :
    isFamily d = eagerFamily c := by cases al <;> rfl

theorem lazyChildEq (n : Nat) (d : CostD) (t : Tag) (r : Receipt) :
    child n d ⟨t,r⟩ =
      if tagAllowed n (isFamily d) t then next d (tagIndex t) r else none := by
  cases d <;> cases t <;> simp [child,tagAllowed,tagIndex,isFamily]

theorem eagerChildEq (n : Nat) (c : Cost) (t : Tag) (s : Nat) :
    StructuralTrace.child n c ⟨t,s⟩ =
      if tagAllowed n (eagerFamily c) t then certifiedChild c (tagIndex t) s else none := by
  cases c <;> cases t <;> simp [StructuralTrace.child,tagAllowed,tagIndex,eagerFamily]

def TraceDomain (n : Nat) (d : CostD) (tags : List Tag) : Prop :=
  ∃ p r, (p : Path).map Mark.tag=tags ∧ check n d p r=true

def EagerTraceDomain (n : Nat) (c : Cost) (tags : List Tag) : Prop :=
  ∃ p : StructuralTrace.Path, p.map StructuralTrace.Mark.tag=tags ∧ StructuralTrace.checked n c p=true

theorem traceDomainIso {d : CostD} {c : Cost} (al : Aligned d c) (g : GoodCost c) (n : Nat)
    (tags : List Tag) : TraceDomain n d tags ↔ EagerTraceDomain n c tags := by
  induction tags generalizing d c with
  | nil =>
    constructor
    · rintro ⟨p,r,hp,hr⟩
      cases p with
      | nil =>
        have eq := (leafIff al).mp ⟨r,hr⟩
        subst c
        exact ⟨[],rfl,rfl⟩
      | cons _ _ => simp at hp
    · rintro ⟨p,hp,hr⟩
      cases p with
      | nil =>
        have eq : c=.one := by cases c <;> simp_all [StructuralTrace.checked]
        obtain ⟨r,hr⟩ := (leafIff al).mpr eq
        exact ⟨[],r,rfl,hr⟩
      | cons _ _ => simp at hp
  | cons t ts ih =>
    have hf := sameFamily al
    by_cases ok : tagAllowed n (isFamily d) t = true
    · have oke : tagAllowed n (eagerFamily c) t = true := hf ▸ ok
      rcases syncedChildren al g (tagIndex t) with ⟨hn,hm⟩ | ⟨r,s,d',c',hd,hc,hal,hgood⟩
      · constructor
        · rintro ⟨p,a,hp,ha⟩
          cases p with
          | nil => simp at hp
          | cons v p =>
            rcases v with ⟨tag,z⟩
            simp only [List.map_cons,List.cons.injEq] at hp
            obtain ⟨eq,_⟩ := hp
            subst tag
            simp [check,lazyChildEq,ok,hn] at ha
        · rintro ⟨p,hp,ha⟩
          cases p with
          | nil => simp at hp
          | cons v p =>
            rcases v with ⟨tag,z⟩
            simp only [List.map_cons,List.cons.injEq] at hp
            obtain ⟨eq,_⟩ := hp
            subst tag
            simp [StructuralTrace.checked,eagerChildEq,oke,hm] at ha
      · constructor
        · rintro ⟨p,a,hp,ha⟩
          cases p with
          | nil => simp at hp
          | cons v p =>
            rcases v with ⟨tag,z⟩
            simp only [List.map_cons,List.cons.injEq] at hp
            obtain ⟨eq,hp⟩ := hp
            subst tag
            simp only [check,lazyChildEq,ok,ite_true] at ha
            cases e : next d (tagIndex t) z with
            | none => simp [e] at ha
            | some dd =>
              obtain ⟨rfl,rfl⟩ := nextUnique hd e
              simp only [hd] at ha
              obtain ⟨q,hq,hq'⟩ := (ih hal hgood).mp ⟨p,a,hp,ha⟩
              exact ⟨⟨t,s⟩::q,by simp [hq],by simp [StructuralTrace.checked,eagerChildEq,oke,hc,hq']⟩
        · rintro ⟨p,hp,ha⟩
          cases p with
          | nil => simp at hp
          | cons v p =>
            rcases v with ⟨tag,z⟩
            simp only [List.map_cons,List.cons.injEq] at hp
            obtain ⟨eq,hp⟩ := hp
            subst tag
            simp only [StructuralTrace.checked,eagerChildEq,oke,ite_true] at ha
            cases e : certifiedChild c (tagIndex t) z with
            | none => simp [e] at ha
            | some dd =>
              have eq := childCertificateUnique hc e
              subst z
              have eq' := Option.some.inj (hc.symm.trans e)
              subst dd
              simp only [hc] at ha
              obtain ⟨q,a,hq,hq'⟩ := (ih hal hgood).mpr ⟨p,hp,ha⟩
              exact ⟨⟨t,r⟩::q,a,by simp [hq],by simp [check,lazyChildEq,ok,hd,hq']⟩
    · have oke : tagAllowed n (eagerFamily c) t ≠ true := hf ▸ ok
      constructor
      · rintro ⟨p,a,hp,ha⟩
        cases p with
        | nil => simp at hp
        | cons v p =>
          rcases v with ⟨tag,z⟩
          simp only [List.map_cons,List.cons.injEq] at hp
          obtain ⟨eq,_⟩ := hp
          subst tag
          simp [check,lazyChildEq,ok] at ha
      · rintro ⟨p,hp,ha⟩
        cases p with
        | nil => simp at hp
        | cons v p =>
          rcases v with ⟨tag,z⟩
          simp only [List.map_cons,List.cons.injEq] at hp
          obtain ⟨eq,_⟩ := hp
          subst tag
          simp [StructuralTrace.checked,eagerChildEq,oke] at ha

#print axioms traceDomainIso
end FiniteTrace.LazyFlat

namespace FiniteTrace.LazyFlat
open LazyMajorant
open OperatorCertificate (Cert costSize actualGrade extract admitted)
open StructuralTrace (Tag)

theorem rootTraceIso {e : StructuralMajorant.Expr} {fuel : Nat} {c : StructuralMajorant.Cost}
    {v : StructuralMajorant.Value} (he : StructuralMajorant.evaluate fuel e [] = some (c,v))
    (good : GoodCost c) (n : Nat) (ts : List Tag) :
    TraceDomain n (.root e) (.fixed 1 :: ts) ↔
    EagerTraceDomain n (.root e []) (.fixed 0 :: ts) := by
  have good' : GoodCost (.sum [.one,c]) := .sum (by
    intro d hd; simp at hd
    rcases hd with rfl|rfl
    · exact .one
    · exact good)
  rw [traceDomainIso (.root he) good' n]
  obtain ⟨receipt,hr⟩ := StructuralMajorant.compiledCostCertificate he
  constructor
  · rintro ⟨p,hp,ha⟩
    cases p with
    | nil => simp at hp
    | cons a p =>
      rcases a with ⟨tag,step⟩
      simp only [List.map_cons,List.cons.injEq] at hp
      obtain ⟨rfl,hp⟩ := hp
      by_cases zs : step=0
      · simp [StructuralTrace.checked,StructuralTrace.child,StructuralMajorant.certifiedChild,zs] at ha
        exact ⟨⟨.fixed 0,receipt⟩::p,by simp [hp],by simp [StructuralTrace.checked,StructuralTrace.child,StructuralMajorant.certifiedChild,hr,ha]⟩
      · simp [StructuralTrace.checked,StructuralTrace.child,StructuralMajorant.certifiedChild,zs] at ha
  · rintro ⟨p,hp,ha⟩
    cases p with
    | nil => simp at hp
    | cons a p =>
      rcases a with ⟨tag,step⟩
      simp only [List.map_cons,List.cons.injEq] at hp
      obtain ⟨rfl,hp⟩ := hp
      simp only [StructuralTrace.checked,StructuralTrace.child,StructuralMajorant.certifiedChild,ite_true] at ha
      cases e' : StructuralMajorant.certifiedCost step ⟨.eval e [],[]⟩ with
      | none => simp [e'] at ha
      | some d =>
        have eq := StructuralMajorant.certificateUnique hr e'
        subst step
        have eq := Option.some.inj (hr.symm.trans e')
        subst d
        simp [hr] at ha
        exact ⟨⟨.fixed 1,0⟩::p,by simp [hp],by simp [StructuralTrace.checked,StructuralTrace.child,StructuralMajorant.certifiedChild,ha]⟩

def rawCmp (a b : Label) (cross : Nat → Nat → Ordering) : Ordering :=
  match StructuralMajorant.pathCmp (OperatorCertificate.tokens (operator a)) (OperatorCertificate.tokens (operator b)) with
  | .lt => .lt
  | .gt => .gt
  | .eq =>
    match a,b with
    | .position lhs,.position rhs => StructuralTrace.pathCmp cross (erase lhs.path) (erase rhs.path)
    | .position _,.endpoint _ => .lt
    | .endpoint _,.position _ => .gt
    | .endpoint _,.endpoint _ => .eq

private theorem admittedAtCut {g h d w : Nat} {e : Cert}
    (hlegal : admitted (min g w) d e = true)
    (hh : actualGrade e ≤ h) : admitted (min h w) d e = true := by
  simp only [admitted,Bool.and_eq_true,decide_eq_true_eq] at hlegal ⊢
  have ha : actualGrade e ≤ min h w := Nat.le_min.mpr ⟨hh,Nat.le_trans hlegal.1.2 (Nat.min_le_right _ _)⟩
  exact ⟨⟨hlegal.1.1,ha⟩,(OperatorCertificate.gradeStable e _ _ hlegal.1.2 ha) ▸ hlegal.2⟩

theorem atCut {g h n : Nat} {a : Label} (hw : weight a ≤ h)
    (hl : legal g 0 a n = true) : legal h 0 a n = true := by
  have hg : actualGrade (operator a) ≤ h := Nat.le_trans (Nat.le_max_right _ _) hw
  cases a with
  | position tr =>
    simp only [legal,Bool.and_eq_true] at hl ⊢
    exact ⟨⟨admittedAtCut hl.1.1 hg,hl.1.2⟩,hl.2⟩
  | endpoint e =>
    simp only [legal,Bool.and_eq_true] at hl ⊢
    exact ⟨admittedAtCut hl.1 hg,hl.2⟩

def config : SingleBH.Config Label := ⟨weight,fun g a n => legal g 0 a n,rawCmp,fun hw hl => atCut hw hl⟩

theorem specEq : config.spec = spec := rfl

abbrev bounded := config.bounded
abbrev level := config.level
abbrev validMaster := config.validMaster
abbrev cutoff := config.cutoff
abbrev masterWF := config.masterWF
abbrev gradeAtCut := config.gradeAtCut

#print axioms rootTraceIso
#print axioms atCut
#print axioms specEq
end FiniteTrace.LazyFlat

namespace FiniteTrace.LazyFlat
open LazyMajorant
open StructuralTrace (Tag)

theorem childNumeric {n : Nat} {d e : CostD} {a : Mark}
    (h : child n d a = some e) : next d (tagIndex a.tag) a.receipt = some e := by
  rcases a with ⟨t,r⟩
  rw [lazyChildEq] at h
  split at h
  · exact h
  · contradiction

theorem traceCanonical {n : Nat} {c : CostD} {p q : Path} {r s : Receipt}
    (hp : check n c p r = true) (hq : check n c q s = true)
    (he : p.map Mark.tag=q.map Mark.tag) : p=q ∧ r=s := by
  induction p generalizing c q with
  | nil =>
    cases q with
    | nil => exact ⟨rfl,leafUnique hp hq⟩
    | cons _ _ => simp at he
  | cons a p ih =>
    cases q with
    | nil => simp at he
    | cons b q =>
      rcases a with ⟨ta,ra⟩
      rcases b with ⟨tb,rb⟩
      simp only [List.map_cons,List.cons.injEq] at he
      obtain ⟨eq,he⟩ := he
      subst tb
      cases ep : child n c ⟨ta,ra⟩ with
      | none => simp [check,ep] at hp
      | some d =>
        cases eq : child n c ⟨ta,rb⟩ with
        | none => simp [check,eq] at hq
        | some e =>
          obtain ⟨rfl,rfl⟩ := nextUnique (r := ra) (s := rb) (childNumeric ep) (childNumeric eq)
          simp only [check,ep] at hp hq
          obtain ⟨rfl,hr⟩ := ih hp hq he
          exact ⟨rfl,hr⟩

def supportTags (ts : List Tag) : List Nat :=
  ts.flatMap fun t => match t with | .fixed _ => [] | .indices l => l

def coversTags (n : Nat) (ts : List Tag) : Bool :=
  (List.range n).all fun i => (supportTags ts).contains i

theorem oldSupportTags (p : StructuralTrace.Path) :
    StructuralTrace.marksSupport p = supportTags (p.map StructuralTrace.Mark.tag) := by
  induction p with
  | nil => rfl
  | cons a p ih => simp [StructuralTrace.marksSupport,supportTags,List.flatMap_map] <;> rfl

theorem lazySupportTags (p : Path) :
    StructuralTrace.marksSupport (erase p) = supportTags (p.map Mark.tag) := by
  rw [oldSupportTags]
  simp [erase,List.map_map,Function.comp_def]

theorem coversOld (n : Nat) (p : StructuralTrace.Path) :
    StructuralTrace.covers n p = coversTags n (p.map StructuralTrace.Mark.tag) := by
  simp [StructuralTrace.covers,coversTags,oldSupportTags]

theorem coversLazy (n : Nat) (p : Path) :
    StructuralTrace.covers n (erase p) = coversTags n (p.map Mark.tag) := by
  simp [StructuralTrace.covers,coversTags,lazySupportTags]

theorem coversFixed (n i : Nat) (ts : List Tag) :
    coversTags n (.fixed i::ts) = coversTags n ts := rfl

theorem rootCoveredIso {e : StructuralMajorant.Expr} {fuel : Nat} {c : StructuralMajorant.Cost}
    {v : StructuralMajorant.Value} (he : StructuralMajorant.evaluate fuel e [] = some (c,v))
    (good : GoodCost c) (n : Nat) (ts : List Tag) :
    (∃ p r, (p : Path).map Mark.tag=.fixed 1::ts ∧
      check n (.root e) p r=true ∧ StructuralTrace.covers n (erase p)=true) ↔
    (∃ p : StructuralTrace.Path, p.map StructuralTrace.Mark.tag=.fixed 0::ts ∧
      StructuralTrace.checked n (.root e []) p=true ∧ StructuralTrace.covers n p=true) := by
  constructor
  · rintro ⟨p,r,hp,ha,hc⟩
    obtain ⟨q,hq,hq'⟩ := (rootTraceIso he good n ts).mp ⟨p,r,hp,ha⟩
    refine ⟨q,hq,hq',?_⟩
    rw [coversLazy,hp,coversFixed] at hc
    rwa [coversOld,hq,coversFixed]
  · rintro ⟨p,hp,ha,hc⟩
    obtain ⟨q,r,hq,hq'⟩ := (rootTraceIso he good n ts).mpr ⟨p,hp,ha⟩
    refine ⟨q,r,hq,hq',?_⟩
    rw [coversOld,hp,coversFixed] at hc
    rwa [coversLazy,hq,coversFixed]

#print axioms traceCanonical
#print axioms rootCoveredIso
end FiniteTrace.LazyFlat
