import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.CostNormalizedCompare
import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.CostFiniteRoster
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace FiniteTrace.LazyFlat
open Aperture.Bridge Aperture.Code Aperture.KB Aperture.Batch
open LazyMajorant StructuralMajorant OrdinalAnalysis
open FiniteTrace.OperatorCertificate
open ClassicalBuchholz.DecoratedWordNumeric
open ClassicalBuchholz.DecoratedWordNumeric.ModelSyntax
open FiniteOrderAnalysis.HenkinCostAccessibility (certSourceCode Accepted0)
open FiniteTrace.LazyNumeric
open Aperture.PRA (at1 at3)
noncomputable section

structure HostLinear (r : PR 3) (p : Nat) : Prop where
  irrefl : ∀ a,host3 r p a a≠1
  trans : ∀ a b c,host3 r p a b=1→host3 r p b c=1→host3 r p a c=1
  total : ∀ a b,host3 r p a b=1∨a=b∨host3 r p b a=1

abbrev hostOrder (r : PR 3) (p : Nat) (lin : HostLinear r p) : RelationalOrder where
  Carrier:=Nat
  lt:=fun a b=>host3 r p a b=1
  irrefl:=lin.irrefl
  trans:=lin.trans
  total:=fun a b=>by
    rcases lin.total a b with h|h|h
    · exact .inr (.inl h)
    · exact .inl h
    · exact .inr (.inr h)

variable {r : PR 3} {par g : Nat} {lin : HostLinear r par}
abbrev HLabel := CanonicalLabel (hostOrder r par lin) 0

theorem canonicalCrossGood (a b : CanonicalLabel (hostOrder r par lin) g) :
    CrossGood r par a.support b.support (a.cross b) := by
  have h:=supportCompareCorrect (listSupport a.support a.increasing) (listSupport b.support b.increasing)
  constructor
  · intro i j hi hj he
    have e := h.lt i j hi hj he
    change topLT (hostOrder r par lin).lt a.support[i]? b.support[j]? at e
    have eh1 : a.support[i]?=some (a.support[i]'hi) := List.getElem?_eq_getElem hi
    have eh2 : b.support[j]?=some (b.support[j]'hj) := List.getElem?_eq_getElem hj
    rw [eh1,eh2] at e
    unfold readSupport
    rw [eh1,eh2]
    exact e
  · intro i j hi hj he
    have e:=h.eq i j hi hj he
    change a.support[i]?=b.support[j]? at e
    exact congrArg (fun z : Option Nat=>z.getD 0) e

def labelPayload (p : CanonicalLabel (hostOrder r par lin) g) : Nat :=
  match p.label with
  | .endpoint _=>0
  | .position t=>normalizedPath p.support t.path

theorem acceptedLabel (p : CanonicalLabel (hostOrder r par lin) g) : (∃ a,infer g [] (operator p.label)=some a) := by
  have h:=p.toGrade.1.property
  have he : p.toGrade.1.val=operator p.label := by
    rw [←p.toGrade.operatorLabel,p.toGrade_label]
  rw [he] at h
  simp only [admitted,Bool.and_eq_true,decide_eq_true_eq] at h
  exact Option.isSome_iff_exists.mp h.2

theorem endpointValidHost (e : Nat) : at1 (rootValidPR e) 0=1 := by
  unfold rootValidPR at1
  simp only [Aperture.PRA.chooseE,condIf,Aperture.PRA.twoE,Aperture.PRA.oneE,Aperture.PRA.incE,mkPRE,
    List.map_cons,List.map_nil,numPRE,Aperture.PRA.Equations.proj,Aperture.PRA.push,Fin.cases_zero,Aperture.PRA.Equations.zero]
  have hg : decoratedFollowM (Aperture.PRA.S (rootCostM (Aperture.PRA.lit e))) (Aperture.PRA.Z:Nat)≠Aperture.PRA.Z := by
    rw [decoratedFollowNilM]
    exact Aperture.PRA.Equations.nz _
  change Aperture.PRA.at2 followPR (Aperture.PRA.S (nodeM 1 [Aperture.PRA.lit e])) (Aperture.PRA.at1 (mapAllPR eraseDecoratedPR) (0:Nat))≠Aperture.PRA.Z at hg
  rw [ite_eq_right hg];rfl

theorem labelPayloadValid (p : CanonicalLabel (hostOrder r par lin) g) :
    at1 (rootValidPR (certSourceCode (operator p.label))) (labelPayload p)=1 := by
  rcases p with ⟨l,xs,hs,h⟩
  cases l with
  | endpoint c=>exact endpointValidHost _
  | position t=>
    simp only [legal,Bool.and_eq_true] at h
    exact normalizedRootValid xs _ t.path t.last h.1.2

theorem rootNotEmpty {xs : List Nat} {e : Aperture.Pure.S} {p : Path} {r : Receipt}
    (h : check xs.length (.root (emit e)) p r=true) : normalizedPath xs p≠0 := by
  cases p with
  | nil=>simp [check,leaf] at h
  | cons a p=>simp [normalizedPath,pack]

theorem blockHost (r : PR 3) (p e a b : Nat)
    (ha : at1 (rootValidPR e) a=1) (hb : at1 (rootValidPR e) b=1) :
    host3 (costBlockPR e r) p a b=host3 (costHistoryPR r) p a b := by
  unfold host3 costBlockPR at3
  simp only [Aperture.PRA.chooseE,condIf,Aperture.PRA.oneE,Aperture.PRA.Equations.proj,Aperture.PRA.push,
    Fin.cases_zero,Fin.cases_succ,show (1:Fin 3)=Fin.succ 0 by rfl,
    show (2:Fin 3)=Fin.succ (Fin.succ 0) by rfl]
  rw [ha,hb]
  simp only [show (Aperture.PRA.Z:Nat)=0 from rfl,show (1:Nat)≠0 by decide,ite_false]

theorem labelSameOperatorStrict (a b : CanonicalLabel (hostOrder r par lin) g)
    (eq : operator a.label=operator b.label) (h : canonicalLT a b) :
    host3 (costBlockPR (certSourceCode (operator a.label)) r) par (labelPayload a) (labelPayload b)=1 := by
  have hb:=labelPayloadValid b
  rw [←eq] at hb
  rw [blockHost r par _ _ _ (labelPayloadValid a) hb]
  have hc:=canonicalCrossGood a b
  rcases a with ⟨x,xs,hxs,hx⟩
  rcases b with ⟨y,ys,hys,hy⟩
  change operator x=operator y at eq
  change cmp x y _=.lt at h
  simp only [cmp,weight,eq,StagedBH.natCmp_same,show pathCmp (tokens (operator y)) (tokens (operator y))=.eq from (pathCmpEq _ _).mpr rfl] at h
  cases x with
  | endpoint c=>cases y <;> contradiction
  | position t=>
    cases y with
    | endpoint c=>
      simp only [legal,Bool.and_eq_true] at hx
      change ModelSyntax.lex true (costMarkPR r) par (normalizedPath xs t.path) (Aperture.PRA.Z:Nat)=Aperture.PRA.O
      rw [ModelSyntax.lexZeroRight]
      exact ite_eq_left ⟨rfl,rootNotEmpty hx.1.2⟩
    | position u=>
      simp only [legal,Bool.and_eq_true] at hx hy
      change t.operator=u.operator at eq
      have proof := hx.1.2
      rw [eq] at proof
      exact normalizedPathStrict hc lin.irrefl proof hy.1.2 h

theorem labelOperatorCases (a b : CanonicalLabel (hostOrder r par lin) g) (h : canonicalLT a b) :
    operatorLT (operator a.label) (operator b.label) ∨ operator a.label=operator b.label := by
  unfold canonicalLT cmp at h
  have ha : weight a.label=certWeight (operator a.label) := rfl
  have hb : weight b.label=certWeight (operator b.label) := rfl
  rw [ha,hb] at h
  rcases Nat.lt_trichotomy (certWeight (operator a.label)) (certWeight (operator b.label)) with lt|eq|gt
  · exact .inl (.inl lt)
  · rw [eq,StagedBH.natCmp_same] at h
    cases e:pathCmp (tokens (operator a.label)) (tokens (operator b.label)) with
    | lt=>exact .inl (.inr ⟨eq,e⟩)
    | eq=>exact .inr (tokensInjective ((pathCmpEq _ _).mp e))
    | gt=>simp [e] at h
  · rw [StagedBH.natCmp_gt gt] at h
    contradiction

#print axioms labelSameOperatorStrict
end
end FiniteTrace.LazyFlat
