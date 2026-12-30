import OriginalSeedRecoder.Transport.NativePath
import OriginalSeedRecoder.Arithmetic.PRALinear

/-!
For any two positions of an accepted proof's numerical output, PRA
identifies strict comparison with the reverse of the index order.
No enumeration of a descending tail is hidden in a witness premise.
-/
namespace Aperture.PRA.Finite.Expr.Native
open Bridge Code Graded Graded.PrimitiveDescent DescentReview Object
open Aperture.PRA.Finite.Checker.Adapter
open Joint (yes readYes)
variable {M : Type} [Ops M] [Model M]

theorem reflectOrder (r : M → M → Prop) (q : ∀ i, QF (fun n => r n i))
    (irr : ∀ i, ¬ r i i) (trans : ∀ i j k, r i j → r j k → r i k)
    (step : ∀ i, r (S i) i) (n i : M) : r n i ↔ i <ₚ n := by
  have down : ∀ j k, j <ₚ k → r k j := by
    intro j
    refine Model.induction (fun k => j <ₚ k → r k j) (QF.imp (by pra_matrix) (q _)) ?_ ?_
    · intro b;exact False.elim (notLT _ (leTrans b (leZ j)))
    intro k ih h
    rcases ltOrEq (lePred h) with e|e
    · exact trans _ _ _ (step _) (ih e)
    subst k; exact step j
  refine ⟨?_,down i n⟩
  intro h
  rcases Linear.tri i n with e|l|g
  · subst n;exact False.elim (irr _ h)
  · exact l
  exact False.elim (irr _ (trans _ _ _ h (down _ _ g)))

def rev (u : Tm) :=
  let smaller := Fm.eq (.two (sub (.proj 0) (.proj 1)) (Tm.var 2).succ (.var 1)) .zero
  Fm.conj (.imp (yes u) smaller) (.imp smaller (yes u))

def bareEmbed (g : Nat) (q : PR 1) (f : PR 2) :=
  let t (n : Nat) := Tm.two f (.var n) (.var 0)
  Fm.imp (yes (.one q (.var 0))) (rev (.two (Levels.Widths.bare g) (t 1) (t 2)))

def bothEmbed (q k : PR 1) (f w : PR 2) :=
  let t (l : PR 2) (n : Nat) := Tm.two l (.var n) (.var 0)
  Fm.imp (yes (.one q (.var 0))) <| Fm.conj
    (rev (.three Encoded.cmp (.one k (.var 0)) (t f 1) (t f 2)))
    (rev (.two Wide.literal (t w 1) (t w 2)))

theorem readRev (u : Tm) (ν : Nat → M) :
    (rev u).holds ν ↔ (u.val ν = O ↔ ν 2 <ₚ ν 1) := by
  simp only [rev,Fm.holdsConj,Fm.holds,readYes,Tm.valTwo,Tm.valSucc,Tm.valZero,
    Tm.val,Joint.readLt,iff_iff_implies_and_implies]

theorem bareEmbedBy {g : Nat} {q : PR 1} {f : PR 2}
    (h : Derives Object.plain [] (bareMatrix g q f)) :
    Derives Object.plain [] (bareEmbed g q f) := by
  apply complete
  intro T o m a ν _
  simp only [bareEmbed,Fm.holds,readYes,readRev,Tm.valTwo,Tm.valOne,Tm.val]
  intro e
  let t (i : T) := at2 f i (ν 0)
  refine reflectOrder (fun i j => at2 (Levels.Widths.bare g) (t i) (t j) = O)
    (by intro i;unfold t;pra_matrix)
    (fun i => (Linear.bare g (t i) (t i) (t i)).1)
    (fun i j k => (Linear.bare g (t i) (t j) (t k)).2.1) ?_ _ _
  intro i
  let ρ := extend (ν 0) (extend i (fun _ => Z))
  exact (readBare _ _ _ ρ).mp (sound h a ρ (by intro p u;cases u)) e

theorem bothEmbedBy {q k : PR 1} {f w : PR 2}
    (h : Derives Object.plain [] (bothMatrix q k f w)) :
    Derives Object.plain [] (bothEmbed q k f w) := by
  apply complete
  intro T o m a ν _
  simp only [bothEmbed,Fm.holds,Fm.holdsConj,readYes,readRev,Tm.valThree,Tm.valTwo,Tm.valOne,Tm.val]
  intro e
  let t (i : T) := at2 f i (ν 0)
  let s (i : T) := at2 w i (ν 0)
  let g := at1 k (ν 0)
  have step (i : T) : PairStep g f w (ν 0) i := by
    let ρ := extend (ν 0) (extend i (fun _ => Z))
    exact (readBoth _ _ _ _ ρ).mp (sound h a ρ (by intro p u;cases u)) e
  exact ⟨reflectOrder (fun i j => at3 Encoded.cmp g (t i) (t j) = O)
      (by intro i;unfold t;pra_matrix)
      (fun i => (Linear.dynamic g (t i) (t i) (t i)).1)
      (fun i j l => (Linear.dynamic g (t i) (t j) (t l)).2.1)
      (fun i => (step i).1) _ _,
    reflectOrder (fun i j => at2 Wide.literal (s i) (s j) = O)
      (by intro i;unfold s;pra_matrix)
      (fun i => (Linear.literal (s i) (s i) (s i)).1)
      (fun i j l => (Linear.literal (s i) (s j) (s l)).2.1)
      (fun i => (step i).2) _ _⟩

#print axioms bareEmbedBy
#print axioms bothEmbedBy

open DescentReview.Native (falseSeq minLocal minWide)

def z2Embedding := bareEmbed 0 Q.fixed z2Chain
def z2Embedding01 := bareEmbed 0 (Q.fixedFor falseSeq) DescentReview.Raw.z2Chain01
def omegaEmbedding := bothEmbed Q.omega Scan.grade minLocal minWide
def omegaEmbedding01 :=
  bothEmbed (Q.omegaFor falseSeq) Scan.grade DescentReview.Raw.least01 DescentReview.Raw.union01
def levelEmbedding (g : Nat) :=
  bareEmbed g (Q.accepts (constant g) Walk.arg ⟨[],[]⟩)
    (Encoded.compose localChain (entryAt (constant g)))
def levelEmbedding01 (g : Nat) :=
  bareEmbed g (Q.accepts (constant g) Walk.arg falseSeq)
    (Encoded.compose DescentReview.Raw.local01 (entryAt (constant g)))

/-- The three matrices are universally read. The step needs just
    the proof and index; the other two may compare with any index. -/
structure Descent (step path image : Fm) : Prop where
  next : Derives Object.plain [] step
  valid : Derives Object.plain [] path
  order : Derives Object.plain [] image

def Results :=
  Descent z2Goal z2Valid z2Embedding ∧
  Descent z2Goal01 z2Valid01 z2Embedding01 ∧
  (∀ g, Descent (levelGoal g) (levelValid g) (levelEmbedding g)) ∧
  (∀ g, Descent (levelGoal01 g) (levelValid01 g) (levelEmbedding01 g)) ∧
  Descent omegaGoal omegaValid omegaEmbedding ∧
  Descent omegaGoal01 omegaValid01 omegaEmbedding01

theorem resultsBy {raw : PR 1} (h : Plain.Builds raw) : Results := by
  obtain ⟨a,b,c,d,e,f⟩ := unpaired h
  obtain ⟨u,v,w,x,y,z⟩ := validUnpaired h
  exact ⟨⟨a,u,bareEmbedBy a⟩,⟨b,v,bareEmbedBy b⟩,
    fun g => ⟨c g,w g,bareEmbedBy (c g)⟩,fun g => ⟨d g,x g,bareEmbedBy (d g)⟩,
    ⟨e,y,bothEmbedBy e⟩,⟨f,z,bothEmbedBy f⟩⟩

#print axioms resultsBy
end Aperture.PRA.Finite.Expr.Native
