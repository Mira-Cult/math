import SourceProofTransport.Source.StockBucketOrderedFill

/-! Exact ascending checker replay on a per-cell syntactic certificate,
not an assumed results tape. No source computation or rank quote. -/
namespace StockRankRisingInventory
open Z3Source RichGentzen RichGentzen.Signed
open StockSealedRelationTermSelf StockTermRelationBuckets StockBucketOrderedFill StockBucketTinyProof

/-- All records in old remain pointer-identical after fresh insertion. -/
theorem lookupHold {u v : Nat} {d : List Done} {r : Request} {q : Tree} (other : u ≠ v) :
    lookup u (⟨⟨v,r⟩,q⟩::d) = lookup u d := by
  have n : v ≠ u := Ne.symm other
  simp [lookup,n]

/-- Symbolic typed output receipt of one admitted cell; the actual step
equation is a conclusion from direct local material/scoped Shape. -/
inductive Admitted (k rank : Nat) (D : List Done) : Cell → Prop where
  | ground {j : Job} {p : Tree} :
    rank = 0 → lookup j.id D = none → NatPremises k j.request p →
    Admitted k rank D ⟨j,.nat,[]⟩
  | higher {j : Job} {p : Sketch} {rs : List Request} {A B : Agenda} {ids : List Job} :
    j.request.sort.level = rank → rank ≠ 0 → lookup j.id D = none →
    Shape k rank j.request.roof p rs → well k j.request.roof = true →
    allocAll A rs = some (B,ids) → Picks k D A.next rs →
    Admitted k rank D ⟨j,.higher p,ids⟩

theorem admitStep {k rank : Nat} {D : List Done} {c : Cell} (h : Admitted k rank D c) :
    ∃ p, solveOne k rank D c = some (⟨c.owner,p⟩::D) ∧
      p.audit k c.owner.request.roof = true ∧ lookup c.owner.id (⟨c.owner,p⟩::D) = some ⟨c.owner,p⟩ := by
  cases h with
  | @ground j p eq fresh cert =>
    subst rank
    exact ⟨p,solveZeroCell cert fresh,cert.checked,by simp [lookup]⟩
  | @higher j sk rs A B ids tag nn fresh shape roof alloc picked =>
    obtain ⟨p,step,audit⟩ := solvePreparedHigher tag nn fresh shape roof alloc picked
    exact ⟨p,step,audit,by simp [lookup]⟩

/-- A static cursor used to carry the exact finite intermediate stores.
The store heads are certified by the local constructors; no transition
oracle beyond the base admissibility evidence and independent fill proof. -/
inductive Rows (k rank : Nat) : List Done → List Cell → List Done → Prop where
  | nil (D : List Done) : Rows k rank D [] D
  | cons {D E : List Done} {c : Cell} {cs : List Cell} {p : Tree} :
    Admitted k rank D c →
    solveOne k rank D c = some (⟨c.owner,p⟩::D) →
    Rows k rank (⟨c.owner,p⟩::D) cs E →
    Rows k rank D (c::cs) E

theorem Rows.exact {k rank : Nat} {D E : List Done} {cs : List Cell}
    (rs : Rows k rank D cs E) :
    cs.foldlM (solveOne k rank) D = some E ∧ E.length = D.length+cs.length := by
  induction rs with
  | nil D => exact ⟨rfl,(Nat.add_zero _).symm⟩
  | cons _ at' tail ih =>
    refine ⟨?_,?_⟩
    · rw [List.foldlM_cons]
      change (solveOne k rank _ _).bind _ = _
      rw [at',Option.bind_some,ih.1]
    · simp only [List.length_cons] at ih ⊢
      omega

inductive Tape (k : Nat) : Nat → List (List Cell) → List Done → List Done → Prop where
  | nil (rank : Nat) (D : List Done) : Tape k rank [] D D
  | cons {rank : Nat} {b : List Cell} {bs : List (List Cell)} {D E F : List Done} :
    Rows k rank D b E → Tape k (rank+1) bs E F → Tape k rank (b::bs) D F

theorem Tape.sound {k rank : Nat} {D F : List Done} {bs : List (List Cell)}
    (t : Tape k rank bs D F) :
    rising k bs rank D = some F ∧ F.length = D.length+(bs.map List.length).sum := by
  induction t with
  | nil rank D => exact ⟨rfl,(Nat.add_zero _).symm⟩
  | cons r _ ih =>
    have hr := r.exact
    refine ⟨?_,?_⟩
    · simp [rising,hr.1,ih.1]
    · simp only [List.map_cons,List.sum_cons] at *
      omega

end StockRankRisingInventory
