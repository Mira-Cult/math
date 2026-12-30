import SourceProofTransport.Lazy.StockLazyUnifiedRigidCompile
import StockLazyUnifiedGeneratedE

set_option warningAsError true

namespace Aperture.Tier.RigidLazyCompiler
open RichGentzen.Signed StockIndexedCutTree
open Aperture.Pure (extend)
open Aperture.Pure.Oracle (Data)
open Aperture.Descent (Stream)
open Aperture.Tier.GentzenTypedECompositional.OnlineQuote (Actual Mark)

abbrev Env := Aperture.Pure.Oracle.Env

theorem cutActual {F : Frame} {a : Form} {l r : Role} {g : Stream}
    (L : Body (⟨l,neg a⟩::F)) (R : Body (⟨r,pos a⟩::F))
    (ρ : Env) {v : Data} {p : List Mark}
    (tail : Actual g (.run R.1 (extend (.clos L.1 ρ) ρ)) v p) :
    Actual g (.run (cut L R).1 ρ) v (.tick::.tick::p) :=
  Actual.bind Actual.lam tail

def rightBody {F : Frame} {a b : Form} {r : Role}
    (R : Body (⟨r,neg b⟩::F)) : Term (N (V b)::P (V a)::layout F) :=
  R.rehost ((weaken (layout F) _).push _)

def pairFields {F : Frame} {a b : Form} {l r : Role}
    (L : Body (⟨l,neg a⟩::F)) (R : Body (⟨r,neg b⟩::F)) (ρ : Env) : Env :=
  let once := extend (.clos L.1 ρ) ρ
  extend (.clos (rightBody (a:=a) R).1 once) once

theorem andRActual {F : Frame} {a b : Form} {src l r : Role} {g : Stream}
    (q : Read F src (neg (.conj a b))) (L : Body (⟨l,neg a⟩::F)) (R : Body (⟨r,neg b⟩::F))
    (ρ : Env) {v : Data} {p : List Mark}
    (tail : Actual g (.invoke (ρ q.slot) (.clos (Source.AndIntro.pairBody 1 0) (pairFields L R ρ))) v p) :
    Actual g (.run (andR q L R).1 ρ) v (List.replicate 7 Mark.tick ++ p) := by
  refine Actual.bind (x:=.clos (Source.AndIntro.pairBody 1 0) (pairFields L R ρ))
    (p:=List.replicate 5 Mark.tick) (q:=.tick::p) ?_ ?_
  · exact Actual.bind Actual.lam (Actual.bind Actual.lam Actual.lam)
  · exact Actual.call tail

def openedBody {F : Frame} {a b : Form} {l r : Role}
    (K : Body (⟨l,pos a⟩::⟨r,pos b⟩::F)) : Term (P (V b)::P (V a)::Pair (V a) (V b)::layout F) :=
  K.rehost (swapPush (layout F) _ _ _)

theorem andLActual {F : Frame} {a b : Form} {src l r : Role} {g : Stream}
    (q : Read F src (pos (.conj a b))) (K : Body (⟨l,pos a⟩::⟨r,pos b⟩::F))
    (ρ : Env) {v : Data} {p : List Mark}
    (tail : Actual g (.invoke (ρ q.slot)
      (.clos (Source.AndIntro.openBoth 0 (openedBody K).1) ρ)) v p) :
    Actual g (.run (andL q K).1 ρ) v (List.replicate 3 Mark.tick ++ p) := by
  refine Actual.bind (x:=.clos (Source.AndIntro.openBoth 0 (openedBody K).1) ρ) (p:=[.tick]) (q:=.tick::p) ?_ ?_
  · exact Actual.lam
  · exact Actual.call tail

theorem idActual {F : Frame} {a : Form} {l r : Role} {g : Stream}
    (p : Read F l (pos a)) (q : Read F r (neg a)) (ρ : Env) {v : Data} {t : List Mark}
    (tail : Actual g (.invoke (ρ p.slot) (ρ q.slot)) v t) :
    Actual g (.run (ident p q).1 ρ) v (.tick::t) := .call tail

/-- Lexical negOut is a quiet CPS lambda; it never asks the Oracle or
manufactures a dual role. The older positive code is captured untouched. -/
theorem notTActual {F : Frame} {a : Form} {src r : Role} {g : Stream}
    (q : Read F src (pos (.neg a))) (K : Body (⟨r,neg a⟩::F)) (ρ : Env)
    {v : Data} {p : List Mark}
    (tail : Actual g (.run K.1
      (extend (.clos (.bind (.lam (.call 0 1)) (.call (q.slot+2) 0)) ρ) ρ)) v p) :
    Actual g (.run (notT q K).1 ρ) v (.tick::.tick::p) :=
  Actual.bind Actual.lam tail

#print axioms cutActual
#print axioms andRActual
#print axioms andLActual
#print axioms notTActual
end Aperture.Tier.RigidLazyCompiler
