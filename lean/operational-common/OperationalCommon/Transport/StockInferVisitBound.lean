import GuardedSequentEditor.Occurrence.Envelope


/-! Source-side structural visit majorant, prior to receipt preparation.
The bound counts source constructors, not typed-runtime material rows. -/
namespace StockInferVisitBound
open Z3Source RichGentzen StockTheoryLeafEnvelope

def nodes : Pf → Nat
  | .wkL _ p | .wkR _ p | .ctrL p | .ctrR p | .unfocusL _ p | .unfocusR _ p |
    .negL p | .negR p | .impR p | .andL1 _ p | .andL2 _ p | .orR1 _ p | .orR2 _ p |
    .allL _ _ _ p | .allR _ _ _ p | .exL _ _ _ p | .exR _ _ _ p => 1+nodes p
  | .cut _ p q | .impL p q | .andR p q | .orL p q => 1+nodes p+nodes q
  | _ => 1

theorem positive (p : Pf) : 0 < nodes p := by cases p <;> simp [nodes] <;> omega

theorem moveSmaller {N M : Cursor} {a : Nat} (e : move N a = some M) :
    nodes M.proof < nodes N.proof := by
  obtain ⟨c,src,tar,p,scope⟩ := N
  cases a with
  | zero =>
    cases p <;> simp [move,moveWith,bind,Option.bind] at e
    all_goals first
      | (cases e; simp [nodes] <;> omega)
      | (split at e <;> (first | contradiction | (cases e; simp [nodes] <;> omega)))
  | succ a =>
    cases a with
    | zero =>
      cases p <;> simp [move,moveWith] at e <;> cases e <;> simp [nodes] <;> omega
    | succ b => cases p <;> simp [move,moveWith] at e

theorem foldSmaller {path : Site} {N M : Cursor} (ok : path.foldlM move N = some M) :
    nodes M.proof+path.length ≤ nodes N.proof := by
  induction path generalizing N with
  | nil =>
    have e : N=M := Option.some.inj ok
    subst M
    simp
  | cons a path ih =>
    rw [List.foldlM_cons] at ok
    cases eq : move N a with
    | none => simp [eq,bind,Option.bind] at ok
    | some A =>
      have tail : path.foldlM move A = some M := by simpa [eq,bind,Option.bind] using ok
      have h := ih tail
      have e := moveSmaller eq
      simp only [List.length_cons]
      omega

theorem seekSmaller {R : Root} {path : Site} {M : Cursor} (ok : seek R path = some M) :
    nodes M.proof+path.length ≤ nodes R.original := by
  unfold seek at ok
  cases eq : infer R.context R.original with
  | none => simp [eq,bind,Option.bind] at ok
  | some v =>
    have h : path.foldlM move ⟨R.context,[],[],R.original,[]⟩ = some M := by
      simpa [eq,bind,Option.bind] using ok
    exact foldSmaller h

/-- At most one recursive whole-subtree inference can be requested by a
move (only the true AllR/ExL cases); reserve does initial and leaf infer.
The successive nonempty subtree capacities decrease on each move. -/
def triangular (root : Nat) : Nat → Nat
  | 0 => root
  | n+1 => root+triangular (root-1) n

theorem coarse (root n : Nat) : triangular root n ≤ (n+1)*root := by
  induction n generalizing root with
  | zero => simp [triangular]
  | succ n ih =>
    have h := ih (root-1)
    have e := Nat.mul_le_mul_left (n+1) (Nat.sub_le (n := root) 1)
    change root+triangular (root-1) n ≤ (n+1+1)*root
    rw [Nat.add_mul,Nat.one_mul]
    rw [Nat.add_comm root]
    exact Nat.add_le_add_right (Nat.le_trans h e) root

#print axioms moveSmaller
#print axioms seekSmaller
#print axioms coarse
end StockInferVisitBound
