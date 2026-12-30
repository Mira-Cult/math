
import SourceProofTransport.Lazy.StockLazyUnifiedRigidCompile

set_option warningAsError true

namespace Aperture.Tier.RigidLazyCompiler
open Aperture.Tier.GentzenTypedECompositional.OnlineQuote.Higher (Code Route)
open Aperture.Pure.Oracle (E)

inductive QuietCode : E → Prop where
  | ret (i : Nat) : QuietCode (.ret i)
  | zero : QuietCode .zero
  | call (i j : Nat) : QuietCode (.call i j)
  | lam {body : E} : QuietCode body → QuietCode (.lam body)
  | bind {x y : E} : QuietCode x → QuietCode y → QuietCode (.bind x y)

theorem quietTransport {G D : List Ty} {e : E} {a : Ty}
    (d : HCode G e a) (r : Route G D) (q : QuietCode e) :
    QuietCode (d.transport r).1 := by
  induction d generalizing D with
  | ret => exact .ret _
  | zero => exact .zero
  | call => exact .call _ _
  | lam p ih =>
    cases q with | lam h => exact .lam (ih _ h)
  | bind m p ih jh =>
    cases q with | bind h t => exact .bind (ih _ h) (jh _ t)
  | _ => cases q

theorem quietRehost {G D : List Ty} {a : Ty} (p : Term G a) (r : Route G D)
    (q : QuietCode p.1) : QuietCode (p.rehost r).1 :=
  quietTransport p.2 r q

theorem quietEmission {R : StockTheoryLeafEnvelope.Root} {k : Nat} {hk : 1 < k}
    {F : StockIndexedCutTree.Frame} {p : SCode R k F} {v : Body F}
    (run : Emits hk p v) : QuietCode v.1 := by
  induction run with
  | thin m _ _ ih => exact quietRehost _ (pull m) ih
  | cut _ _ _ _ ih jh => exact .bind (.lam ih) jh
  | andR q _ _ _ ih jh =>
    exact .bind (.bind (.lam ih) (.bind (.lam (quietRehost _ _ jh)) (.lam (.bind (.call _ _) (.call _ _))))) (.call _ _)
  | andL q _ _ ih =>
    exact .bind (.lam (.bind (.lam (.lam (quietRehost _ _ ih))) (.call _ _))) (.call _ _)
  | notT _ _ _ ih => exact .bind (.lam (.bind (.lam (.call _ _)) (.call _ _))) ih
  | notF m _ _ ih => exact quietRehost _ (aliasNotF m) ih
  | identHead => exact .call _ _
  | identRule => exact .call _ _
  | bot => exact .bind (.lam (.ret _)) (.call _ _)

-- Reading static sorts and sizes (not evaluating E).
def TyDepth : Ty → Nat
  | .arr a b => max (TyDepth a) (TyDepth b)+1
  | .all _ a => TyDepth a+1
  | .app _ _ a => TyDepth a+1
  | _ => 1

def syntaxDepth {G : List Ty} {e : E} {a : Ty} : HCode G e a → Nat
  | .lam p => max (TyDepth a) (syntaxDepth p)
  | .bind x y => max (syntaxDepth x) (syntaxDepth y)
  | .call (a:=arg) _ _ => max (TyDepth a) (TyDepth (.arr arg a))
  | .recN (a:=ans) _ _ _ => TyDepth (.arr .ground (.arr ans ans))
  | _ => TyDepth a

def syntaxLength : E → Nat
  | .lam p => syntaxLength p+1
  | .bind x y => syntaxLength x+syntaxLength y+1
  | _ => 1

def inferredDepth {F : StockIndexedCutTree.Frame} (p : Body F) : Nat :=
  max ((layout F).foldl (fun n a => max n (TyDepth a)) 0) (syntaxDepth p.2)

#print axioms quietEmission
end Aperture.Tier.RigidLazyCompiler
