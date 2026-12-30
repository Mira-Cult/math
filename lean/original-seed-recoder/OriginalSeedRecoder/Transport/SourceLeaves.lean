import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.SourceTwin
import OriginalSeedRecoder.Transport.SourceAtomPermit

/-! The remaining straight-line leaf table, and the resulting unconditional
    synthesis theorem for the set-congruence program. -/
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss)
open BoolCode (both either)
variable {M : Type} [Ops M] [Model M]

namespace Relay
open View (arr neg double conj disj quant equal interp tm lookup wkScope Normal depth)
open Checker (bin substM underM)
open Exec (ltLit less large small)



def plant (t a v n f r b z w : M) :=
  let k := F a
  let x := F (G a)
  let y := G (G a)
  eqv t (lit 1) (eqPacket b z f r k x y w)
    (eqv t (lit 2) (memPacket v b z n f r k x y w) w)

def leafTable : PR 1 := restore (plant (F (F sym)) (G (F sym))) (G sym)

declare_model_quote qSourceplant for plant [t, a, v, n, f, r, b, z, w]

theorem leafAt (t a p : M) :
    at1 leafTable (pairN (pairN t a) p) = restore (plant t a) p := by
  simp only [leafTable,restore,omega_quote,fstPair,sndPair]

theorem sameLeaf (t a : M) {p q : M} (h : Co p q) :
    at1 leafTable (pairN (pairN t a) p) = at1 leafTable (pairN (pairN t a) q) := by
  obtain ⟨v,n,f,r,b,z,w,rfl⟩ := bagAll p
  obtain ⟨v',n',f',r',b',z',w',rfl⟩ := bagAll q
  obtain ⟨rfl,rfl,rfl,rfl,rfl,⟨u,e⟩,rfl⟩ := coBag.mp h
  simp only [leafAt,restored,plant,eqPacket,memPacket,u,e]

theorem leafValid : BaseCase leafTable M := by
  intro v d c n f r b z w t a e
  rw [leafAt,restored]
  obtain ⟨u,x,y,rfl⟩ : ∃ u x y, a = pairN u (pairN x y) :=
    ⟨F a,F (G a),G (G a),by rw [pair_decode,pair_decode]⟩
  rcases Cursor.tri e with rfl|rfl|rfl
  · simp (config:={decide:=true}) only [plant,eqvLit,ite_false]
    exact baseT
  · simp only [plant,eqvHit _ _ rfl,fstPair,sndPair]
    exact atomicEq
  · simp (config:={decide:=true}) only [plant,eqvLit,ite_true,ite_false,fstPair,sndPair]
    exact atomicMem

theorem synthesis (v d c n f r b z x w : M) :
    Permit v d c n f r b z x w (make leafTable v n f r b z x w) :=
  certify leafValid v d c n f r b z x w

#print axioms leafValid
#print axioms synthesis
end Relay
end Aperture.PRA.Finite.Expr.Plain
