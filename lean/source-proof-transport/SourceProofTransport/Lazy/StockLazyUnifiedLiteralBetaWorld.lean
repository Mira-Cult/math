import SourceProofTransport.Lazy.StockLazyUnifiedLiteralArithFund

set_option warningAsError true

namespace StockLazyUnifiedFront.ScopeCredit
open RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyUnifiedCell StockLazyUnifiedCommand StockLazyUnifiedPlay
open StockReadyMath (Zig rootBeta betaSeed)
open ScopedSem (Objects Stack eval visible)

variable {R : Root} {k : Nat} {hk : 1 < k}

theorem world_betaT {s : Nat} {a t : E} {C F : Frame} {r z : Role}
    (code : Code R k F) (h : Read F r (pos (.ap (.abs s a) t)))
    (P : Code R k (⟨z,pos (E.plug t 0 a)⟩::F)) (g : Env (Code R k) k C F)
    (world : OccurrenceEnv hk g) (actual : revealHead hk code = .rule (.betaT s a t z h P))
    (child : ∀ alias : Occurrence (.castP (betaSeed (s:=s) (a:=a) (t:=t)) (g.read h)) hk,
      alias.candidate = (world.read h).candidate →
      OccurrenceEnv hk (.cons (r:=⟨z,pos (E.plug t 0 a)⟩)
        (.castP (betaSeed (s:=s) (a:=a) (t:=t)) (g.read h)) g) →
      accessible hk (.exec P (.cons (.castP (betaSeed (s:=s) (a:=a) (t:=t)) (g.read h)) g))) :
    accessible hk (.exec code g) := by
  let alias := (world.read h).castP (betaSeed (s:=s) (a:=a) (t:=t))
  apply accessible_go hk (y:=.exec P (.cons (.castP (betaSeed (s:=s) (a:=a) (t:=t)) (g.read h)) g))
  · rw [next,actual]; rfl
  · exact child alias rfl (.cons alias world)

theorem world_betaF {s : Nat} {a t : E} {C F : Frame} {r z : Role}
    (code : Code R k F) (h : Read F r (neg (.ap (.abs s a) t)))
    (P : Code R k (⟨z,neg (E.plug t 0 a)⟩::F)) (g : Env (Code R k) k C F)
    (world : OccurrenceEnv hk g) (actual : revealHead hk code = .rule (.betaF s a t z h P))
    (child : ∀ alias : Occurrence (.castN (betaSeed (s:=s) (a:=a) (t:=t)) (g.read h)) hk,
      alias.candidate = (world.read h).candidate →
      OccurrenceEnv hk (.cons (r:=⟨z,neg (E.plug t 0 a)⟩)
        (.castN (betaSeed (s:=s) (a:=a) (t:=t)) (g.read h)) g) →
      accessible hk (.exec P (.cons (.castN (betaSeed (s:=s) (a:=a) (t:=t)) (g.read h)) g))) :
    accessible hk (.exec code g) := by
  let alias := (world.read h).castN (betaSeed (s:=s) (a:=a) (t:=t))
  apply accessible_go hk (y:=.exec P (.cons (.castN (betaSeed (s:=s) (a:=a) (t:=t)) (g.read h)) g))
  · rw [next,actual]; rfl
  · exact child alias rfl (.cons alias world)

/- The two typed source roles have one actual old lexical symbol,
but different lawful captured compiler substitutions for that symbol.
Any profile keyed by the unpainted formula alone would conflate them. -/
namespace ScopedControl

def authored : E := .ap (.p 1 0) .zero
def absent : E := .abs 0 .bot
def equality : E := .abs 0 (.eq .zero .zero)
def off : StockScopeReady.Binding 2 := StockScopeReady.Binding.actual (s:=1) 0 absent (by decide)
def on : StockScopeReady.Binding 2 := StockScopeReady.Binding.actual (s:=1) 0 equality (by decide)

theorem future_named_reads_not_interchangeable (R : Root) :
    let hk : 1 < 2 := by decide
    let M := orientedAlgebra R 2 hk
    let ρ := ScopedSem.free M
    let σ : ScopedSem.Stack (CoreTests R 2) := ScopedSem.padding
    (eval M (ScopedSem.pullNames M ρ [off]) σ authored).2 ≠
      (eval M (ScopedSem.pullNames M ρ [on]) σ authored).2 := by
  intro hk M ρ σ same
  have w : (E.zero).kind 2 [] = some (.obj 0) := by decide
  let edge : PCore (Code R 2) 2 [] (.eq .zero .zero) := .line (.refl .zero w)
  have invalid : False := by
    have good : ((eval M (ScopedSem.pullNames M ρ [on]) σ authored).2).admits edge := True.intro
    rw [← same] at good
    exact good
  exact invalid

end ScopedControl

#print axioms world_betaT
#print axioms world_betaF
#print axioms ScopedControl.future_named_reads_not_interchangeable
end StockLazyUnifiedFront.ScopeCredit

