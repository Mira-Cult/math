import OrdinalAnalysisExamples.DiagonalTreeCodes
import OrdinalAnalysisExamples.ChronologicalReaderRank

/-! The same even-branch diagonalization in a genuine PR linear order
on all naturals. Invalid raw code n occupies exactly one initial
slot in block n. Every valid block has finitely many nodes. -/
set_option autoImplicit false
set_option warningAsError true
set_option linter.style.haveILetI false
namespace OrdinalProperties.Diagonal
open Ordinal Order
open Aperture Bridge Code Aperture.ComputabilityBridge

def active (A : Target) (r : Nat) : Bool := (r != 0) && rawTreeLegal A r
def blockKey (A : Target) (r : Nat) : Nat := bif active A r then rawBranch r else r
def depth (r : Nat) : Nat :=
  bif rawBranch r % 2 == 1 then payload r else ((rawList r).getD []).length

def linearBefore (A : Target) (x y : Nat) : Bool :=
  blockKey A x < blockKey A y ||
    ((blockKey A x == blockKey A y) &&
      bif active A x then active A y && (depth y < depth x) else active A y)

theorem activePR (A : Target) (lp : Primrec A.legal) (bp : Primrec₂ A.less) : Primrec (active A) :=
  Primrec.and.comp (Primrec.not.comp (Primrec.beq.comp Primrec.id (Primrec.const 0))) (rawTreeLegalPR A lp bp)

theorem blockKeyPR (A : Target) (lp : Primrec A.legal) (bp : Primrec₂ A.less) : Primrec (blockKey A) :=
  Primrec.cond (activePR A lp bp) branchPR Primrec.id

theorem depthPR : Primrec depth := by
  unfold depth
  exact Primrec.cond
    (Primrec.beq.comp (Primrec.nat_mod.comp branchPR (Primrec.const 2)) (Primrec.const 1))
    payloadPR (Primrec.list_length.comp (Primrec.option_getD_default.comp rawListPR))

theorem linearBeforePR (A : Target) (lp : Primrec A.legal) (bp : Primrec₂ A.less) :
    Primrec₂ (linearBefore A) := by
  unfold Primrec₂ linearBefore
  let x : Primrec (Prod.fst : Nat × Nat → Nat) := Primrec.fst
  let y : Primrec (Prod.snd : Nat × Nat → Nat) := Primrec.snd
  let kx := (blockKeyPR A lp bp).comp x
  let ky := (blockKeyPR A lp bp).comp y
  let ax := (activePR A lp bp).comp x
  let ay := (activePR A lp bp).comp y
  let ltP : Primrec₂ (fun a b : Nat => decide (a<b)) := Primrec.nat_lt.decide
  exact Primrec.or.comp (ltP.comp kx ky)
    (Primrec.and.comp (Primrec.beq.comp kx ky)
      (Primrec.cond ax (Primrec.and.comp ay (ltP.comp (depthPR.comp y) (depthPR.comp x))) ay))

/-- Equal-length legal even nodes in the same branch coincide. -/
theorem uniqueAtLength (A : Target) (e : Nat) (p q : List Nat)
    (hp : valid actualReceipts A encodeNode ⟨e,p⟩)
    (hq : valid actualReceipts A encodeNode ⟨e,q⟩)
    (same : p.length=q.length) : p=q := by
  induction p generalizing q with
  | nil => cases q <;> simp_all
  | cons i p ih =>
    cases q with
    | nil => simp at same
    | cons j q =>
      have ep : edge actualReceipts A encodeNode ⟨e,i::p⟩ ⟨e,p⟩ := ⟨i,rfl,hp⟩
      have eq : edge actualReceipts A encodeNode ⟨e,j::q⟩ ⟨e,q⟩ := ⟨j,rfl,hq⟩
      obtain ⟨_,_,_,_,vp,_,_,_,_⟩ := childResult actualReceipts A encodeNode ep
      obtain ⟨_,_,_,_,vq,_,_,_,_⟩ := childResult actualReceipts A encodeNode eq
      have samePQ : p=q := ih q (by simp [valid,vp]) (by simp [valid,vq]) (by simpa using same)
      subst q
      have sameNode := childUnique actualReceipts A encodeNode ep eq
      exact congrArg Node.packets sameNode

/-- Every legal packet node has a path of its length from the branch
root, so the branch's finite height is a bound on its raw depth. -/
inductive PathTo (E : Node → Node → Prop) : Node → Node → Nat → Prop
  | zero (x : Node) : PathTo E x x 0
  | next {x y z : Node} {n : Nat} : E y x → PathTo E y z n → PathTo E x z (n+1)

theorem PathTo.extend {E : Node → Node → Prop} {x y z : Node} {n : Nat}
    (h : PathTo E x y n) (edge : E z y) : PathTo E x z (n+1) := by
  induction h with
  | zero x => exact .next edge (.zero _)
  | next h _ ih => exact .next h (ih edge)

theorem PathTo.path {E : Node → Node → Prop} {x y : Node} {n : Nat}
    (h : PathTo E x y n) : Path E x n := by
  induction h with
  | zero => exact .zero _
  | next e _ ih => exact .next e ih

theorem branchPath (A : Target) (e : Nat) (p : List Nat)
    (ok : valid actualReceipts A encodeNode ⟨e,p⟩) :
    PathTo (edge actualReceipts A encodeNode) ⟨e,[]⟩ ⟨e,p⟩ p.length := by
  induction p with
  | nil => exact .zero _
  | cons i p ih =>
    have ed : edge actualReceipts A encodeNode ⟨e,i::p⟩ ⟨e,p⟩ := ⟨i,rfl,ok⟩
    obtain ⟨_,_,_,_,vp,_,_,_,_⟩ := childResult actualReceipts A encodeNode ed
    exact (ih (by simp [valid,vp])).extend ed

noncomputable def blockBound (A : Target) (b : Nat) : Nat :=
  if b%2=1 then b/2 else Classical.choose (finiteHeight actualReceipts A encodeNode ⟨b/2,[]⟩)

theorem boundDepth (A : Target) (r : Nat) (h : active A r = true) :
    depth r ≤ blockBound A (blockKey A r) := by
  simp only [active,Bool.and_eq_true,bne_iff_ne] at h
  have r0 := h.1
  have hr := h.2
  rw [show blockKey A r = rawBranch r from by simp [blockKey,active,r0,hr]]
  by_cases parity : rawBranch r % 2 = 1
  · simpa [rawTreeLegal,r0,parity,depth,blockBound] using hr
  · have hv : rawEvenLegal A r = true := by simpa [rawTreeLegal,r0,parity] using hr
    unfold rawEvenLegal at hv
    cases lp : rawList r with
    | none => simp [lp] at hv
    | some p =>
      have pp : (Encodable.encode p == payload r) && (checked actualReceipts A encodeNode (rawBranch r/2) p).isSome = true := by simpa [lp] using hv
      simp only [Bool.and_eq_true] at pp
      have ok : valid actualReceipts A encodeNode ⟨rawBranch r/2,p⟩ := pp.2
      have path := (branchPath A (rawBranch r/2) p ok).path
      have bound := Classical.choose_spec (finiteHeight actualReceipts A encodeNode ⟨rawBranch r/2,[]⟩) _ path
      simpa [depth,blockBound,parity,lp] using bound

theorem activeDepthInject (A : Target) {x y : Nat} (hx : active A x = true) (hy : active A y = true)
    (eq : rawBranch x = rawBranch y) (d : depth x = depth y) : x=y := by
  have hx' := hx; have hy' := hy
  simp only [active,Bool.and_eq_true,bne_iff_ne] at hx' hy'
  obtain ⟨x0,hx⟩ := hx'; obtain ⟨y0,hy⟩ := hy'
  have xpair := Nat.pair_unpair (x-1)
  have ypair := Nat.pair_unpair (y-1)
  change Nat.pair (rawBranch x) (payload x) = x-1 at xpair
  change Nat.pair (rawBranch y) (payload y) = y-1 at ypair
  have pe : payload x = payload y := by
    by_cases odd : rawBranch x%2=1
    · simpa [depth,← eq,odd] using d
    · have vx : rawEvenLegal A x=true := by simpa [rawTreeLegal,x0,odd] using hx
      have vy : rawEvenLegal A y=true := by simpa [rawTreeLegal,y0,← eq,odd] using hy
      unfold rawEvenLegal at vx vy
      cases ex : rawList x with
      | none => simp [ex] at vx
      | some p =>
        cases ey : rawList y with
        | none => simp [ey] at vy
        | some q =>
          simp [ex] at vx; simp [ey] at vy
          have dp : p.length=q.length := by simpa [depth,ex,ey,← eq,odd] using d
          have vp : valid actualReceipts A encodeNode ⟨rawBranch x/2,p⟩ := vx.2
          have vq : valid actualReceipts A encodeNode ⟨rawBranch x/2,q⟩ := by rw [eq]; exact vy.2
          have pq := uniqueAtLength A _ _ _ vp vq dp
          rw [pq] at vx
          exact vx.1.symm.trans vy.1
  rw [eq,pe,ypair] at xpair
  omega

noncomputable def slot (A : Target) (r : Nat) : Nat :=
  if active A r then blockBound A (blockKey A r)-depth r+1 else 0

noncomputable def start (A : Target) : Nat → Nat
  | 0 => 0
  | n+1 => start A n + blockBound A n + 2

noncomputable def position (A : Target) (r : Nat) : Nat := start A (blockKey A r) + slot A r

theorem startMono (A : Target) {m n : Nat} (le : m ≤ n) : start A m ≤ start A n := by
  induction le with
  | refl => omega
  | step n ih => rw [start]; omega

theorem slotBound (A : Target) (r : Nat) : slot A r ≤ blockBound A (blockKey A r)+1 := by
  unfold slot
  split <;> omega

theorem slotExact (A : Target) {x y : Nat} (eq : blockKey A x = blockKey A y) :
    (linearBefore A x y = true ↔ slot A x < slot A y) ∧
    (slot A x = slot A y → x=y) := by
  by_cases hx : active A x = true <;> by_cases hy : active A y = true
  · have bx := boundDepth A x hx
    have byy := boundDepth A y hy
    rw [eq] at bx
    have keys : rawBranch x = rawBranch y := by simpa [blockKey,hx,hy] using eq
    simp [linearBefore,slot,eq,hx,hy]
    constructor
    · omega
    · intro v
      exact activeDepthInject A hx hy keys (by omega)
  · have h : active A y = false := Bool.eq_false_iff.mpr hy
    simp [linearBefore,slot,eq,hx,h]
  · have h : active A x = false := Bool.eq_false_iff.mpr hx
    simp [linearBefore,slot,eq,h,hy]
  · have fx : active A x = false := Bool.eq_false_iff.mpr hx
    have fy : active A y = false := Bool.eq_false_iff.mpr hy
    have xy : x=y := by simpa [blockKey,fx,fy] using eq
    subst y
    simp [linearBefore,slot,fx]

theorem exactPosition (A : Target) (x y : Nat) :
    (linearBefore A x y = true ↔ position A x < position A y) ∧
    (position A x = position A y → x=y) := by
  have bounds (r : Nat) : start A (blockKey A r) ≤ position A r ∧
      position A r < start A (blockKey A r+1) := by
    have := slotBound A r
    unfold position
    rw [start]
    omega
  rcases Nat.lt_trichotomy (blockKey A x) (blockKey A y) with lt|eq|gt
  · have le := startMono A (show blockKey A x+1 ≤ blockKey A y by omega)
    have p := bounds x
    have q := bounds y
    simp [linearBefore,lt]
    omega
  · have se := slotExact A eq
    constructor
    · rw [se.1]
      unfold position
      rw [eq]
      omega
    · intro e
      apply se.2
      unfold position at e
      rw [eq] at e
      omega
  · have le := startMono A (show blockKey A y+1 ≤ blockKey A x by omega)
    have p := bounds x
    have q := bounds y
    have neq : blockKey A x ≠ blockKey A y := by omega
    have nlt : ¬blockKey A x < blockKey A y := by omega
    simp [linearBefore,neq,nlt]
    omega

def LinRel (A : Target) (x y : Nat) : Prop := linearBefore A x y = true

noncomputable def linearEmbedding (A : Target) : LinRel A ↪r ((· < ·) : Nat → Nat → Prop) :=
  ⟨⟨position A,(fun _ _ h => (exactPosition A _ _).2 h)⟩,
    fun {x y} => (exactPosition A x y).1.symm⟩

theorem linearWO (A : Target) : IsWellOrder Nat (LinRel A) :=
  (linearEmbedding A).isWellOrder

theorem linearType (A : Target) :
    letI := linearWO A
    type (LinRel A) = ω := by
  letI := linearWO A
  letI : IsWellOrder Nat (Reader.Rel (linearBefore A)) := linearWO A
  apply le_antisymm
  · exact (linearEmbedding A).ordinal_type_le.trans (by simp)
  · exact OrdinalProperties.Reader.typeInfinite (linearBefore A)

theorem noLinearEmbedding (A : Target) (f : Nat → Nat) (cf : Computable f)
    (legal : ∀ n, A.legal (f n)=true)
    (preserve : ∀ x y, linearBefore A x y=true → A.less (f x) (f y)=true) : False := by
  apply actualNoLabel A encodeNode f cf
  · exact fun x _ => legal (encodeNode x)
  · intro x y e
    obtain ⟨i,a,old,h,px,py,_,_,_⟩ := childResult actualReceipts A encodeNode e
    subst y
    apply preserve
    have avx : active A (encodeNode x)=true := by
      have ok : treeLegal A (.even x) := by simp [treeLegal,valid,px]
      unfold active
      simp only [bne_iff_ne,Bool.and_eq_true]
      exact ⟨(evenCodeParts x).2.2,(rawTreeLegalExact A (.even x)).mpr ok⟩
    have avy : active A (encodeNode ⟨x.program,i::x.packets⟩)=true := by
      have ok : treeLegal A (.even ⟨x.program,i::x.packets⟩) := by simp [treeLegal,valid,py]
      unfold active
      simp only [bne_iff_ne,Bool.and_eq_true]
      exact ⟨(evenCodeParts ⟨x.program,i::x.packets⟩).2.2,(rawTreeLegalExact A (.even ⟨x.program,i::x.packets⟩)).mpr ok⟩
    simp [linearBefore,blockKey,avx,avy,(evenCodeParts x).1,
      (evenCodeParts ⟨x.program,i::x.packets⟩).1,depth,evenCodeList]

theorem literalLinear (A : Target) (lp : Primrec A.legal) (bp : Primrec₂ A.less) :
    ∃ c : PR 2, ∀ x y, test c x y = (bif linearBefore A x y then 1 else 0) := by
  have p : Primrec₂ (fun x y => bif linearBefore A x y then 1 else 0) :=
    Primrec.cond (linearBeforePR A lp bp) (Primrec.const 1) (Primrec.const 0)
  exact literalPR₂ p

theorem codeInjective : Function.Injective treeCode := by
  intro x y eq
  have b := congrArg rawBranch eq
  have p := congrArg payload eq
  cases x with
  | root =>
    cases y with
    | root => rfl
    | even y => exact False.elim (evenNonzero y eq.symm)
    | odd e k => exact False.elim (oddNonzero e k eq.symm)
  | even x =>
    cases y with
    | root => simp_all
    | odd e k => simp at b; omega
    | even y =>
      rcases x with ⟨e,r⟩
      rcases y with ⟨f,s⟩
      simp at b p
      have ef : e=f := by omega
      subst f; subst s; rfl
  | odd e k =>
    cases y with
    | root => simp_all
    | even y => simp at b; omega
    | odd f l =>
      simp at b p
      have ef : e=f := by omega
      subst f; subst l; rfl

theorem rawTreeSurjective (A : Target) (r : Nat) (hr : rawTreeLegal A r = true) :
    ∃ x, treeLegal A x ∧ treeCode x=r := by
  by_cases r0 : r=0
  · subst r; exact ⟨.root,trivial,rfl⟩
  · have pair := Nat.pair_unpair (r-1)
    change Nat.pair (rawBranch r) (payload r)=r-1 at pair
    by_cases odd : rawBranch r % 2=1
    · let x := TreeNode.odd (rawBranch r/2) (payload r)
      have eq : treeCode x=r := by
        change Nat.pair (2*(rawBranch r/2)+1) (payload r)+1=r
        rw [show 2*(rawBranch r/2)+1=rawBranch r by omega,pair]
        omega
      exact ⟨x,(rawTreeLegalExact A x).mp (eq.symm ▸ hr),eq⟩
    · have hv : rawEvenLegal A r = true := by simpa [rawTreeLegal,r0,odd] using hr
      unfold rawEvenLegal at hv
      cases lp : rawList r with
      | none => simp [lp] at hv
      | some p =>
        simp [lp] at hv
        let x := TreeNode.even ⟨rawBranch r/2,p⟩
        have eq : treeCode x=r := by
          change Nat.pair (2*(rawBranch r/2)) (Encodable.encode p)+1=r
          rw [show 2*(rawBranch r/2)=rawBranch r by omega,hv.1,pair]
          omega
        exact ⟨x,(rawTreeLegalExact A x).mp (eq.symm ▸ hr),eq⟩

/-- Complete two obstructions for every actual computable target A. A
canonical PR copy is used internally; labels into A would compose with
its total recursive insertion to give forbidden labels into that copy. -/
theorem obstructionForAnyComputableTarget (A : Target) (lc : Computable A.legal)
    (bc : Computable₂ A.less) :
    ∃ B : Target,
      (∃ dom : PR 1, ∃ e : PR 2, (∀ x, unary dom (treeCode x)=1 ↔ treeLegal B x) ∧
        ∀ x y, test e (treeCode y) (treeCode x)=1 ↔ treeChild B y x) ∧
      (∀ r, rawTreeLegal B r=true → ∃ x, treeLegal B x ∧ treeCode x=r) ∧
      Function.Injective treeCode ∧
      ((treeWF B).apply TreeNode.root).rank = ω ∧
      (∀ f : Nat → Nat, Computable f →
        (∀ x, treeLegal B x → A.legal (f (treeCode x))=true) →
        (∀ x y, treeChild B y x → treeLegal B x → treeLegal B y →
          A.less (f (treeCode y)) (f (treeCode x))=true) → False) ∧
      (∃ c : PR 2, ∀ x y, test c x y = (bif linearBefore B x y then 1 else 0)) ∧
      @type Nat (LinRel B) (linearWO B) = ω ∧
      (∀ f : Nat → Nat, Computable f →
        (∀ n, A.legal (f n)=true) →
        (∀ x y, linearBefore B x y=true → A.less (f x) (f y)=true) → False) := by
  obtain ⟨T⟩ := RecursivePresentation.tableExists A lc bc
  let B := RecursivePresentation.PRCopy T
  have lp := RecursivePresentation.rawLegalPR T
  have bp := RecursivePresentation.rawLessPR T
  obtain ⟨ins,ic,ix,domains,cmp⟩ := RecursivePresentation.computableInsertion T
  refine ⟨B,literalTree B lp bp,rawTreeSurjective B,codeInjective,?_,?_,
    literalLinear B lp bp,linearType B,?_⟩
  · exact rootRank B
  · intro f cf legal drops
    apply noTreeLabel B (fun n => ins (f n)) (ic.comp cf)
    · intro x hx
      exact (domains _).mp (legal x hx)
    · intro x y ed hx hy
      exact cmp _ _ (legal y hy) (legal x hx) (drops x y ed hx hy)
  · intro f cf legal preserve
    apply noLinearEmbedding B (fun n => ins (f n)) (ic.comp cf)
    · exact fun n => (domains _).mp (legal n)
    · intro x y ed
      exact cmp _ _ (legal x) (legal y) (preserve x y ed)

#print axioms obstructionForAnyComputableTarget
#print axioms linearType
#print axioms noLinearEmbedding
end OrdinalProperties.Diagonal
