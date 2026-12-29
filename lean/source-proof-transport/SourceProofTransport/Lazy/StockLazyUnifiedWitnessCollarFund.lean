import SourceProofTransport.Lazy.StockLazyUnifiedOriginalWitnessQuote

set_option warningAsError true

namespace StockLazyUnifiedFront.ScopeCredit
open RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyUnifiedCell StockLazyUnifiedCommand
open StockLazyUnifiedGuardPublish (GuardBody)

variable {R : Root} {k : Nat} {hk : 1 < k}

/-- Common real suffix of AllL/ExR: consume the selected instantiated
positive negation, then the actual AndF binds a different receiver to
each field. The left field uses precisely its source-issued guard
packet, exact mount, and live capture. -/
theorem selected_guard_fork_fund {C F Fg : Frame} {G B : E} {i pairRole leftRole rightRole : Role}
    (A : Bases R k G) (Bf : Bases R k B)
    (code : Code R k F) (h : Read F i (pos (.neg (.conj G B))))
    (fork : Code R k (⟨pairRole,neg (.conj G B)⟩::F))
    (L : Code R k (⟨leftRole,neg G⟩::⟨pairRole,neg (.conj G B)⟩::F))
    (T : Code R k (⟨rightRole,neg B⟩::⟨pairRole,neg (.conj G B)⟩::F))
    (guard : Guard R k Fg)
    (mount : Mount k Fg (⟨leftRole,neg G⟩::⟨pairRole,neg (.conj G B)⟩::F))
    (g : Env (Code R k) k C F)
    (actual0 : revealHead hk code = .rule (.notT (.conj G B) pairRole h fork))
    (actual1 : revealHead hk fork = .rule (.andF G B leftRole rightRole ⟨0,rfl⟩ L T))
    (actualGuard : revealHead hk L = .guard guard mount)
    (held : Pos (hk:=hk) (notBases (hk:=hk) (andBases (hk:=hk) A Bf)) (g.read h))
    (guardMaterialIH : ∀ {D : Frame} (w : Future C D) (q : CCell R k D (neg G)),
      Neg (hk:=hk) A q → ∀ b : GuardBody guard,
      (∃ p : Tree, b.body.erase = StockLogicalBase.embed p ∧
        guardMaterialPreview guard.aperture.source = some (StockNumberProfileCore.cost p)) →
      let tail := Env.cons (r:=⟨pairRole,neg (.conj G B)⟩) (.negOut (g.read h)) g
      accessible hk (b.resume mount (.cons q (w.env tail))))
    (originalBodyIH : ∀ {D : Frame} (w : Future C D) (q : CCell R k D (neg B)),
      Neg (hk:=hk) Bf q →
      let tail := Env.cons (r:=⟨pairRole,neg (.conj G B)⟩) (.negOut (g.read h)) g
      accessible hk (.exec T (.cons q (w.env tail)))) :
    accessible hk (.exec code g) := by
  apply notT_head_fund (andBases (hk:=hk) A Bf) code h fork g actual0 held
  intro qOK
  let tail := Env.cons (r:=⟨pairRole,neg (.conj G B)⟩) (.negOut (g.read h)) g
  change accessible hk (.exec fork tail)
  apply andF_head_fund A Bf fork ⟨0,rfl⟩ L T tail actual1 qOK
  · intro C' w q good
    exact guarded_leaf_fund L guard mount (.cons q (w.env tail)) actualGuard (guardMaterialIH w q good)
  · exact originalBodyIH

/-- AllL's right field retains the right receiver, extracts actual
positive B by NotF, and projects the selected source child. -/
theorem allL_right_fund {C F D : Frame} {B : E} {n p : Role}
    (Y : Bases R k B) (T : Code R k (⟨n,neg (.neg B)⟩::F))
    (tail : Code R k (⟨p,pos B⟩::⟨n,neg (.neg B)⟩::F))
    (sourceChild : Code R k D) (map : ThinMap (⟨p,pos B⟩::⟨n,neg (.neg B)⟩::F) D)
    (g : Env (Code R k) k C F) (q : CCell R k C (neg (.neg B)))
    (actual0 : revealHead hk T = .rule (.notF B p ⟨0,rfl⟩ tail))
    (actual1 : revealHead hk tail = .rule (.thin map sourceChild))
    (guarded : Neg (hk:=hk) (notBases (hk:=hk) Y) q)
    (childIH : Pos (hk:=hk) Y (.posOut q) →
      let localEnv := Env.cons (r:=⟨p,pos B⟩) (.posOut q) (Env.cons (r:=⟨n,neg (.neg B)⟩) q g)
      accessible hk (.exec sourceChild (localEnv.pull map))) :
    accessible hk (.exec T (.cons q g)) := by
  apply notF_head_fund Y T ⟨0,rfl⟩ tail (.cons q g) actual0 guarded
  intro current
  exact actual_thin_fund tail _ map sourceChild actual1 (childIH current)

/-- The ExR opening NotF constructs the actual positive universal
from the original current negative continuation, not a same-formula
provider selected out of the old capture. -/
theorem exR_opening_fund {C F : Frame} {s : Nat} {a : E} {r l : Role}
    (X : InstanceTests (badOrderedPole R k hk) s a)
    (code : Code R k F) (use : Read F r (neg (.neg (.all s a))))
    (body : Code R k (⟨l,pos (.all s a)⟩::F))
    (g : Env (Code R k) k C F)
    (actual : revealHead hk code = .rule (.notF (.all s a) l use body))
    (held : Neg (hk:=hk) (notBases (hk:=hk) (forallBases X)) (g.read use))
    (rest : ForallPos X (.posOut (g.read use)) →
      accessible hk (.exec body (.cons (.posOut (g.read use)) g))) :
    accessible hk (.exec code g) :=
  notF_head_fund (forallBases X) code use body g actual held rest

#print axioms selected_guard_fork_fund
#print axioms allL_right_fund
#print axioms exR_opening_fund
end StockLazyUnifiedFront.ScopeCredit

