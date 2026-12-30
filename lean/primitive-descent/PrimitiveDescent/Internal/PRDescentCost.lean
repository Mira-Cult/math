import PrimitiveDescent.Internal.PRDescentHeight
namespace Aperture.Graded.PrimitiveDescent.Syntax
open Types Source Z3Source

def leftTop (c : Ctx) (p : Pf) : Fm :=
  match infer c p with
  | some q => q.ant.head?.getD .bot
  | none => .bot

/-- A finite structural scan of the proof. No witness values are needed
    to know the reserve. Only the head formulas used by a case are charged. -/
def cost : Ctx → Pf → Nat
  | _,.id a => depth a
  | _,.botL => 0
  | c,.wkL _ p | c,.wkR _ p | c,.ctrL p | c,.ctrR p
  | c,.unfocusL _ p | c,.unfocusR _ p | c,.negL p => cost c p
  | c,.cut a p q => max (depth a) (max (cost c p) (cost c q))
  | c,.negR p => max (depth (leftTop c p)) (cost c p)
  | c,.impL p q => max (max (depth (rightTop c p)) (depth (leftTop c q)))
      (max (cost c p) (cost c q))
  | c,.impR p => max (max (depth (leftTop c p)) (depth (rightTop c p))) (cost c p)
  | c,.andL1 b p | c,.andL2 b p => max (max (depth (leftTop c p)) (depth b)) (cost c p)
  | c,.andR p q => max (max (depth (rightTop c p)) (depth (rightTop c q)))
      (max (cost c p) (cost c q))
  | c,.orL p q => max (max (depth (leftTop c p)) (depth (leftTop c q)))
      (max (cost c p) (cost c q))
  | c,.orR1 b p | c,.orR2 b p => max (max (depth (rightTop c p)) (depth b)) (cost c p)
  | c,.allL s a _ p | c,.exR s a _ p => max (qH s (depth a)) (cost c p)
  | c,.allR s a _ p | c,.exL s a _ p => max (qH s (depth a)) (cost (c.push s) p)
  | _,.comp s a | _,.eqSubst s _ _ a => max (eH s) (depth a)
  | _,.ext s => eH (.set s)
  | _,.ind a => depth a
  | _,.eqRefl s _ => eH s
  | _,.pa _ => 0

def reserve (g : Nat) (p : Pf) := cost (Ctx.empty (g+2)) p + 16

#print axioms reserve
end Aperture.Graded.PrimitiveDescent.Syntax