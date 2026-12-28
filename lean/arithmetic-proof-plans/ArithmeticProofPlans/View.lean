import ArithmeticProofPlans.Source

/-! Original proof constructor metadata and checked local backward/forward
correspondence. These are local source views, not nominal cursor transport. -/
namespace ProofPlans.Source
open Z3Source

def Action.ofPf : Pf → Action
  | .id _ => .id
  | .botL => .botL
  | .wkL .. => .wkL
  | .wkR .. => .wkR
  | .ctrL _ => .ctrL
  | .ctrR _ => .ctrR
  | .unfocusL k _ => .unfocusL k
  | .unfocusR k _ => .unfocusR k
  | .cut a .. => .cut a
  | .negL _ => .negL
  | .negR _ => .negR
  | .impL .. => .impL
  | .impR _ => .impR
  | .andL1 .. => .andL1
  | .andL2 .. => .andL2
  | .andR .. => .andR
  | .orL .. => .orL
  | .orR1 .. => .orR1
  | .orR2 .. => .orR2
  | .allL _ _ w _ => .allL w
  | .allR .. => .allR
  | .exR _ _ w _ => .exR w
  | .exL .. => .exL
  | .comp s a => .comp s a
  | .ext s => .ext s
  | .ind a => .ind a
  | .eqRefl s t => .eqRefl s t
  | .eqSubst s t u a => .eqSubst s t u a
  | .pa ax => .pa ax

/-- Computed local goals in original arm order. -/
def Ticket.goals {g : Goal} : ProofPlans.Ticket Checked g → List Goal
  | .close _ => []
  | .unary a _ => [a]
  | .binary a b _ => [a,b]

def localGoals (g : Goal) (p : Pf) : Option (List Goal) :=
  (rule g (Action.ofPf p)).map Ticket.goals


/-- Actual immediate proof children; the backward rule packet computes their
    goals and scopes separately. No nominal transport is performed here. -/
def children : Pf → List Pf
  | .wkL _ p | .wkR _ p | .ctrL p | .ctrR p | .unfocusL _ p | .unfocusR _ p
  | .negL p | .negR p | .impR p | .andL1 _ p | .andL2 _ p
  | .orR1 _ p | .orR2 _ p | .allL _ _ _ p | .allR _ _ _ p
  | .exR _ _ _ p | .exL _ _ _ p => [p]
  | .cut _ p q | .impL p q | .andR p q | .orL p q => [p,q]
  | _ => []

/-- A checked local receipt: the generated immediate obligations are witnessed
    by the literal original children, and assembly recovers the original Pf. -/
structure View {g : Goal} (original : Checked g) where
  plan : Plan Checked g
  supplied : Evidence Checked plan.obligations
  same : (Plan.assemble Checked plan supplied).val = original.val

def inspect {g : Goal} (original : Checked g) : Option (View original) :=
  match rule g (Action.ofPf original.val), children original.val with
  | some (.close proof), [] =>
      if h : proof.val = original.val then
        some ⟨.close proof,PUnit.unit,h⟩
      else none
  | some (.unary a emit), [p] =>
      if hp : infer a.ctx p = some a.seq then
        let checked : Checked a := ⟨p,hp⟩
        if h : (emit checked).val = original.val then
          some ⟨.unary (.hole a) emit, (checked,PUnit.unit), h⟩
        else none
      else none
  | some (.binary a b emit), [p,q] =>
      if hp : infer a.ctx p = some a.seq then
        if hq : infer b.ctx q = some b.seq then
          let left : Checked a := ⟨p,hp⟩
          let right : Checked b := ⟨q,hq⟩
          if h : (emit left right).val = original.val then
            some ⟨.binary (.hole a) (.hole b) emit, (left,right,PUnit.unit), h⟩
          else none
        else none
      else none
  | _, _ => none

theorem viewSound {g : Goal} {p : Checked g} (v : View p) :
    infer g.ctx (Plan.assemble Checked v.plan v.supplied).val = some g.seq ∧
    (Plan.assemble Checked v.plan v.supplied).val = p.val :=
  ⟨assembled _ _, v.same⟩

#print axioms viewSound
end ProofPlans.Source
