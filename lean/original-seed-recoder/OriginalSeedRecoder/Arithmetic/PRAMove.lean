import OriginalSeedRecoder.Arithmetic.PRAPool
import OriginalSeedRecoder.Arithmetic.PRAMap

/-!
The literal machine's captured-pool movement is a double reversal. This
is the connection between that implementation and pointwise movement
of each private/public/certificate row at its original index.
-/
namespace Aperture.PRA.Pool
open Bridge Exec Rows Graded

variable {M : Type} [Ops M] [Model M] {l m a i : M}

def transfer (d f : M) := guardBox d (lit (Graded.Code.link (.shift 1))) Z f

theorem dragOne (d w y : M) : at1 Wide.drag (pairN d (pairN w y)) =
    pairN d (pairN (tail w) (consN (transfer d (head w)) y)) := by
  unfold at1 Wide.drag Wide.slot transfer
  simp only [pra_eval,pra_exec,lit]

def body (d w n : M) := run Wide.drag n (pairN d (pairN w Z))
def acc (d w n : M) := G (G (body d w n))

theorem bodyShape (d w i : M) : body d w i = pairN d (pairN (drop i w) (acc d w i)) := by
  refine Model.induction (fun n => body d w n = pairN d (pairN (drop n w) (acc d w n)))
    (by pra_matrix) ?_ ?_ i
  · simp only [acc,body,runZ,dropZ,sndPair]
  · intro n ih
    have h : body d w (S n) = at1 Wide.drag (body d w n) := runS _ _ _
    rw [acc,h,ih,dragOne,sndPair,sndPair,dropS]

theorem accTabulates (d w : M) :
    Tabulates (acc d w) (fun i => transfer d (slot i w)) := by
  refine ⟨by pra_matrix,?_,?_⟩
  · simp only [acc,body,runZ,sndPair]
  · intro i
    rw [acc,show body d w (S i) = at1 Wide.drag (body d w i) from runS _ _ _,
      bodyShape,dragOne,sndPair,sndPair];rfl

omit [Model M] in
theorem moveE (d l : M) :
    movePool d l = pairN (F l) (Rows.complete (acc d (G l)) (F l)) := rfl

theorem moveLength (d l : M) : F (movePool d l) = F l := by rw [moveE,fstPair]
theorem moveWidth (d l : M) : width (G (movePool d l)) = F l := by
  rw [moveE,sndPair];exact (accTabulates _ _).completeWidth _

theorem moveSlot (d : M) (h : i <ₚ F l) :
    slot i (G (movePool d l)) = transfer d (slot i (G l)) := by
  rw [moveE,sndPair]; exact (accTabulates _ _).completeSlot h

def mappedRow (f : PR 2) : PR 2 :=
  Code.two f (Code.one Code.first (.proj 1))
    (access (.proj 0) (Code.one Code.second (.proj 1)))

def mapped (f : PR 2) : PR 2 :=
  Code.two (Rows.make (mappedRow f)) (Code.one widthCode (.proj 1))
    (Code.pair (.proj 0) (.proj 1))

theorem mappedE (f : PR 2) (d w : M) :
    at2 (mapped f) d w = at2 (Rows.make (mappedRow f)) (width w) (pairN d w) := by
  unfold at2 mapped;rw [twoE,oneE,pairE,Equations.proj,Equations.proj];rfl

theorem mappedWidth (f : PR 2) (d w : M) : width (at2 (mapped f) d w) = width w := by
  rw [mappedE,makeWidth]

theorem mappedSlot (f : PR 2) (d : M) (h : i <ₚ width a) :
    slot i (at2 (mapped f) d a) = at2 f d (slot i a) := by
  rw [mappedE,makeSlot _ _ h]
  unfold at2 mappedRow
  simp only [pra_eval,accessE] <;> rfl

variable {R T : M → M → M → Prop}

theorem Tracks.relabel (h : Tracks R l m a) (f : PR 2) (e : M)
    (act : ∀ x y z, R x y z → T x y (at2 f e z)) :
    Tracks T l m (at2 (mapped f) e a) := by
  refine ⟨h.pWidth,h.vWidth,?_,?_,?_⟩
  · rw [mappedWidth,h.pLength]
  · rw [mappedWidth,h.vLength]
  · intro i hi;rw [mappedWidth] at hi
    rw [mappedSlot _ _ hi]; exact act _ _ _ (h.slots i hi)

theorem Tracks.move (h : Tracks R l m a) (d : M) (f : PR 2) (e : M)
    (act : ∀ x y z, R x y z → T (transfer d x) (transfer d y) (at2 f e z)) :
    Tracks T (movePool d l) (movePool d m) (at2 (mapped f) e a) := by
  constructor
  · rw [moveWidth,moveLength]
  · rw [moveWidth,moveLength]
  · rw [moveLength,mappedWidth,h.pLength]
  · rw [moveLength,mappedWidth,h.vLength]
  · intro i hi;rw [mappedWidth] at hi
    rw [moveSlot d (l:=l) (by rw [h.pLength];exact hi),
      moveSlot d (l:=m) (by rw [h.vLength];exact hi),mappedSlot _ _ hi]
    exact act _ _ _ (h.slots i hi)

#print axioms moveSlot
#print axioms Tracks.move
end Aperture.PRA.Pool
