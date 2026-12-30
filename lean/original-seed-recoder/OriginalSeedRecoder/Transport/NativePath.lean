import OriginalSeedRecoder.Transport.PortRoutes
import OriginalSeedRecoder.Transport.NativeWords

/-!
In plain PRA every generated word is legal and extends by exactly one
digit. This is separate from the two comparators (which admit invalid
words as an initial segment). The input is a proof code alone. Free
variables are the code, the stage and the index of a previously written
digit. In particular there is no externally supplied witness to validity.
-/
namespace Aperture.PRA.Finite.Expr.Native
open Bridge Code Graded Graded.PrimitiveDescent DescentReview Object
open Aperture.PRA.Finite.Checker.Adapter
open Joint (yes readYes)
variable {M : Type} [Ops M] [Model M]

/-- A stage's local word has one width header and n digits. The next
    word has the same width header and agrees on those n digits. -/
def prefixMatrix (f : PR 2) :=
  let n := Tm.var 1
  let i := Tm.var 2
  let d := Tm.two f n (.var 0)
  let d' := Tm.two f n.succ (.var 0)
  let t := Tm.one second d
  let t' := Tm.one second d'
  let index (x : Tm) := Tm.one (hd (.proj 0)) (.two (iterate tails) i x)
  Fm.conj (.eq (.one Rows.widthCode t) n) <|
    Fm.conj (.eq (.one first d) (.one first d')) <|
    Fm.imp (.eq (.two (sub (.proj 0) (.proj 1)) i.succ n) .zero)
      (.eq (index t) (index t'))

def barePath (g : Nat) (q : PR 1) (f : PR 2) :=
  Fm.imp (yes (.one q (.var 0)))
    (.conj (yes (.one (Wide.legalCode g) (Tm.two f (.var 1) (.var 0)).succ)) (prefixMatrix f))

def bothPath (q k : PR 1) (f w : PR 2) :=
  let d := Tm.two f (.var 1) (.var 0)
  let e := Tm.two w (.var 1) (.var 0)
  Fm.imp (yes (.one q (.var 0))) <|
    Fm.conj (yes (.one Wide.literalValid e)) <|
    Fm.conj (.eq (.one first e) (.one k (.var 0))) <|
    Fm.conj (.eq (.one second e) d.succ) (prefixMatrix f)

def PathAt (k : M) (f w : PR 2) (x n i : M) :=
  let e := at2 w n x
  let d := at2 f n x
  let d' := at2 f (S n) x
  at1 Wide.literalValid e = O ∧ F e = k ∧ G e = S d ∧ Rows.width (G d) = n ∧
    F d = F d' ∧ (i <ₚ n → Rows.slot i (G d) = Rows.slot i (G d'))

theorem readBothPath (q k : PR 1) (f w : PR 2) (ν : Nat → M) :
    (bothPath q k f w).holds ν ↔
      (at1 q (ν 0) = O → PathAt (at1 k (ν 0)) f w (ν 0) (ν 1) (ν 2)) := by
  simp only [bothPath,prefixMatrix,PathAt,Fm.holdsConj,Fm.holds,readYes,
    Tm.valTwo,Tm.valOne,Tm.valSucc,Tm.valZero,Tm.val,Joint.readHd,Joint.readLt]
  rfl

theorem barePathBy {q k : PR 1} {f w : PR 2} (h : Derives Object.plain [] (bothPath q k f w))
    (g : Nat) (hk : ∀ {T : Type} [Ops T] [Model T] (p : T), at1 k p = lit g) :
    Derives Object.plain [] (barePath g q f) := by
  apply complete
  intro T o m a ν u
  simp only [barePath,prefixMatrix,Fm.holdsConj,Fm.holds,readYes,Tm.valTwo,Tm.valOne,
    Tm.valSucc,Tm.valZero,Tm.val,Joint.readHd,Joint.readLt]
  intro e
  obtain ⟨valid,header,digits,width,constant,initial⟩ :=
    (readBothPath q k f w ν).mp (sound h a ν u) e
  rw [← Specialize.sameValid',← hk (ν 0),← header,← digits,Specialize.decode]
  exact ⟨valid,width,constant,initial⟩

theorem packedPath (h : Derives Object.plain [] legalMatrix) (x n i : M) (hp : at1 Q.uniform x = O) :
    PathAt (F x) localChain wideChain x n i := by
  have shape (t : M) :=
    (neutral.readWordShape (extend x (extend t (extend i (fun _ => Z))))).mp
      (sound h (M:=M) (fun _ a => False.elim a) _ (by intro q h;cases h)) hp
  obtain ⟨valid,header,digits,hold,width,initial⟩ := shape n
  obtain ⟨_,_,_,hold',_,initial'⟩ := shape (S n)
  refine ⟨valid,header,digits,width,hold.trans hold'.symm,fun ilt => ?_⟩
  exact (initial ilt).trans (initial' (leTrans ilt (leStep n))).symm

open DescentReview.Native (falseSeq minLocal minWide)

theorem rawPath (h : Derives Object.plain [] legalMatrix) (k : PR 1) :
    Derives Object.plain [] (bothPath (Q.accepts k Walk.arg ⟨[],[]⟩) k
      (Encoded.compose localChain (entryAt k)) (Encoded.compose wideChain (entryAt k))) := by
  apply complete
  intro T o m _ ν _
  rw [readBothPath]
  intro e
  have y := packedPath h _ (ν 1) (ν 2) ((pairAccept k ⟨[],[]⟩ _).mp e)
  have ke : F (at1 (entryAt k) (ν 0)) = at1 k (ν 0) := by rw [entryEval,fstPair]
  rw [ke] at y
  simp only [PathAt,composed]
  exact y

theorem rawPath01 (h : Derives Object.plain [] legalMatrix) (k : PR 1) :
    Derives Object.plain [] (bothPath (Q.accepts k Walk.arg falseSeq) k
      (Encoded.compose DescentReview.Raw.local01 (entryAt k))
      (Encoded.compose DescentReview.Raw.wide01 (entryAt k))) := by
  apply complete
  intro T o m _ ν _
  rw [readBothPath]
  intro e
  have y := packedPath h _ (ν 1) (ν 2) (closeFromStock _ ((pairAccept k falseSeq _).mp e))
  have ke : F (at1 DescentReview.Raw.close (at1 (entryAt k) (ν 0))) = at1 k (ν 0) := by
    rw [closeAt,fstPair,entryEval,fstPair]
  rw [ke] at y
  simp only [PathAt,localChain,wideChain,DescentReview.Raw.local01,DescentReview.Raw.wide01,
    DescentReview.Raw.run01,composed,viaAt] at y ⊢
  exact y

def z2Valid := barePath 0 Q.fixed z2Chain
def z2Valid01 := barePath 0 (Q.fixedFor falseSeq) DescentReview.Raw.z2Chain01
def omegaValid := bothPath Q.omega Scan.grade minLocal minWide
def omegaValid01 :=
  bothPath (Q.omegaFor falseSeq) Scan.grade DescentReview.Raw.least01 DescentReview.Raw.union01
def levelValid (g : Nat) :=
  barePath g (Q.accepts (constant g) Walk.arg ⟨[],[]⟩)
    (Encoded.compose localChain (entryAt (constant g)))
def levelValid01 (g : Nat) :=
  barePath g (Q.accepts (constant g) Walk.arg falseSeq)
    (Encoded.compose DescentReview.Raw.local01 (entryAt (constant g)))

theorem z2PathBy (h : Derives Object.plain [] legalMatrix) :
    Derives Object.plain [] z2Valid := by
  apply barePathBy (q:=Q.fixed) (k:=constant 0) (w:=Encoded.compose Encoded.allGrades z2Code)
    _ 0 (fun _ => constE ..)
  have p := rawPath h (constant 0)
  apply complete
  intro T o m a ν u
  have r := (readBothPath _ _ _ _ _).mp (sound p a ν u)
  rw [readBothPath]
  simp only [PathAt,composed,viaAt,localChain,wideChain,z2Code,z2Chain] at r ⊢
  exact r

theorem omegaPathBy01 (h : Derives Object.plain [] legalMatrix) :
    Derives Object.plain [] omegaValid01 := by
  have p := rawPath01 h Scan.grade
  apply complete
  intro T o m a ν u
  have r := (readBothPath _ _ _ _ _).mp (sound p a ν u)
  rw [omegaValid01,readBothPath]
  simp only [PathAt,composed,viaAt,DescentReview.Raw.local01,DescentReview.Raw.wide01,
    DescentReview.Raw.least01,DescentReview.Raw.union01,DescentReview.Raw.minSeed] at r ⊢
  exact r

theorem validUnpaired {raw : PR 1} (h : Plain.Builds raw) :
    Derives Object.plain [] z2Valid ∧ Derives Object.plain [] z2Valid01 ∧
    (∀ g, Derives Object.plain [] (levelValid g)) ∧
    (∀ g, Derives Object.plain [] (levelValid01 g)) ∧
    Derives Object.plain [] omegaValid ∧ Derives Object.plain [] omegaValid01 := by
  have a := legal h
  exact ⟨z2PathBy a,barePathBy (rawPath01 a (constant 0)) 0 (fun _ => constE ..),
    fun g => barePathBy (rawPath a (constant g)) g (fun _ => constE ..),
    fun g => barePathBy (rawPath01 a (constant g)) g (fun _ => constE ..),
    rawPath a Scan.grade,omegaPathBy01 a⟩

#print axioms packedPath
#print axioms validUnpaired
end Aperture.PRA.Finite.Expr.Native
