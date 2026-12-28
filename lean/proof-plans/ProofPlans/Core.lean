import Init

/-! A finite backward proof plan. Rule packets compute local premises; successful
    compilation retains the exact local constructor. Only holes become obligations. -/
namespace ProofPlans
universe u v
variable {G : Type u} (P : G → Type v)

/-- A checked local inference packet, not a global proof search oracle. -/
inductive Ticket (g : G) where
  | close (proof : P g)
  | unary (a : G) (emit : P a → P g)
  | binary (a b : G) (emit : P a → P b → P g)

inductive Recipe (R : Type) where
  | hole
  | close (r : R)
  | unary (r : R) (child : Recipe R)
  | binary (r : R) (left right : Recipe R)
  deriving Repr

/-- Every internal node bears a verified local constructor. -/
inductive Plan : G → Type (max u v) where
  | hole (g : G) : Plan g
  | close {g : G} (proof : P g) : Plan g
  | unary {g a : G} (child : Plan a) (emit : P a → P g) : Plan g
  | binary {g a b : G} (left : Plan a) (right : Plan b) (emit : P a → P b → P g) : Plan g

/-- Deterministic traversal, including rejection of a wrong rule shape. -/
def compile {R : Type} (rule : (g : G) → R → Option (Ticket P g)) :
    (g : G) → Recipe R → Option (Plan P g)
  | g, .hole => some (.hole g)
  | g, .close r =>
      match rule g r with
      | some (.close proof) => some (.close proof)
      | _ => none
  | g, .unary r child =>
      match rule g r with
      | some (.unary a emit) => (compile rule a child).map (fun p => .unary p emit)
      | _ => none
  | g, .binary r left right =>
      match rule g r with
      | some (.binary a b emit) => do
          let l ← compile rule a left
          let r ← compile rule b right
          pure (.binary l r emit)
      | _ => none

/-- Order of proof obligations is the actual depth-first order of holes. -/
def Plan.obligations {g : G} : Plan P g → List G
  | .hole g => [g]
  | .close _ => []
  | .unary c _ => c.obligations
  | .binary a b _ => a.obligations ++ b.obligations

/-- The supplied proofs are indexed by the computed goals, not raw untyped values. -/
def Evidence : List G → Type v
  | [] => PUnit
  | g :: gs => P g × Evidence gs

def Evidence.split (xs ys : List G) : Evidence P (xs ++ ys) →
    Evidence P xs × Evidence P ys :=
  match xs with
  | [] => fun e => (PUnit.unit, e)
  | _ :: rest => fun e =>
      let s := Evidence.split rest ys e.2
      ((e.1, s.1), s.2)

/-- Sound assembly: only the exact computed obligations need proofs. -/
def Plan.assemble {g : G} (p : Plan P g) : Evidence P (p.obligations) → P g :=
  match p with
  | .hole _ => fun e => e.1
  | .close proof => fun _ => proof
  | .unary c emit => fun e => emit (c.assemble e)
  | .binary a b emit => fun e =>
      let s := Evidence.split P a.obligations b.obligations e
      emit (a.assemble s.1) (b.assemble s.2)

end ProofPlans
