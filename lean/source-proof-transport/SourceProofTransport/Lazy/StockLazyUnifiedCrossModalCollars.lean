import SourceProofTransport.Lazy.StockLazyUnifiedSeedWorld

set_option warningAsError true

namespace StockLazyUnifiedFront.ScopeCredit
open RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyUnifiedCell StockLazyUnifiedCommand 
open StockLazyUnifiedGuardPublish (GuardBody)

variable {R : Root} {k : Nat} {hk : 1 < k}

/-- The actual three inner sleeves of the original AllR, after its
eigen family has been instantiated. These are propositions on the
selected typed heads, so a painted/scoped code is admissible with
its genuine reveal equations; a literal unpainted Code equality is
neither assumed nor manufactured. -/
theorem cross_allR_inner_fund {C F D : Frame} {G B : E} {rg rb rp rq rs : Role}
    (X : CoreTests R k) (Y : CoreTests R k)
    (letK0 : Code R k (⟨rq,neg (.neg (.conj G (.neg B)))⟩::F))
    (letK1 : Code R k (⟨rp,pos (.conj G (.neg B))⟩::⟨rq,neg (.neg (.conj G (.neg B)))⟩::F))
    (letK2 : Code R k (⟨rg,pos G⟩::⟨rs,pos (.neg B)⟩::⟨rp,pos (.conj G (.neg B))⟩::
      ⟨rq,neg (.neg (.conj G (.neg B)))⟩::F))
    {E0 : Frame} (letK3 : Code R k (⟨rb,neg B⟩::E0))
    (frame : E0 = ⟨rg,pos G⟩::⟨rs,pos (.neg B)⟩::⟨rp,pos (.conj G (.neg B))⟩::
      ⟨rq,neg (.neg (.conj G (.neg B)))⟩::F)
    (project : ThinMap (⟨rb,neg B⟩::E0) D) (sourceChild : Code R k D)
    (g : Env (Code R k) k C F) (q : CCell R k C (neg (.neg (.conj G (.neg B)))))
    (actual0 : revealHead hk letK0 = .rule (.notF (.conj G (.neg B)) rp ⟨0,rfl⟩ letK1))
    (actual1 : revealHead hk letK1 = .rule (.andT G (.neg B) rg rs ⟨0,rfl⟩ letK2))
    (actual2 : revealHead hk letK2 = .rule (.notT B rb ⟨1,rfl⟩ (frame ▸ letK3)))
    (actual3 : revealHead hk letK3 = .rule (.thin project sourceChild))
    (qOK : CrossNeg (hk:=hk) (crossNot (hk:=hk) (crossAnd (hk:=hk) X (crossNot (hk:=hk) Y))) q)
    (childIH : ∀ {D' : Frame} (w : Future C D') (guard : CCell R k D' (pos G))
      (body : CCell R k D' (pos (.neg B))),
      CrossPos (hk:=hk) X guard → CrossNeg (hk:=hk) Y (.negOut body) →
      let saved := Env.cons (r:=⟨rp,pos (.conj G (.neg B))⟩) (.posOut q)
        (Env.cons (r:=⟨rq,neg (.neg (.conj G (.neg B)))⟩) q g)
      let frame : Env (Code R k) k D' E0 := frame.symm ▸ Env.cons guard (Env.cons body (w.env saved))
      let incoming := Env.cons (r:=⟨rb,neg B⟩) (.negOut body) frame
      accessible hk (.exec sourceChild (incoming.pull project))) :
    accessible hk (.exec letK0 (.cons q g)) := by
  cases frame
  let saved := Env.cons (r:=⟨rp,pos (.conj G (.neg B))⟩) (.posOut q)
        (Env.cons (r:=⟨rq,neg (.neg (.conj G (.neg B)))⟩) q g)
  apply cross_notF_fund (crossAnd (hk:=hk) X (crossNot (hk:=hk) Y))
    letK0 ⟨0,rfl⟩ letK1 (.cons q g) actual0 qOK
  intro headOK
  change accessible hk (.exec letK1 saved)
  apply cross_andT_fund X (crossNot (hk:=hk) Y) letK1 ⟨0,rfl⟩ letK2 saved actual1 headOK
  intro C' w guard body gOK bOK
  let split := Env.cons (r:=⟨rg,pos G⟩) guard (Env.cons (r:=⟨rs,pos (.neg B)⟩) body (w.env saved))
  change accessible hk (.exec letK2 split)
  apply cross_notT_fund Y letK2 ⟨1,rfl⟩ letK3 split actual2 bOK
  intro nOK
  apply actual_thin_fund letK3 (.cons (.negOut body) split) project sourceChild actual3
  exact childIH w guard body gOK nOK

/-- The actual two inner sleeves of original ExL. The material guard
and the positive matrix proof enter their two original child slots,
followed by the exact captured suffix and projection into that child. -/
theorem cross_exL_inner_fund {C F D : Frame} {G B : E} {rg rb rp rq : Role}
    (X : CoreTests R k) (Y : CoreTests R k)
    (K0 : Code R k (⟨rq,neg (.neg (.conj G B))⟩::F))
    (K1 : Code R k (⟨rp,pos (.conj G B)⟩::⟨rq,neg (.neg (.conj G B))⟩::F))
    (K2 : Code R k (⟨rg,pos G⟩::⟨rb,pos B⟩::⟨rp,pos (.conj G B)⟩::
      ⟨rq,neg (.neg (.conj G B))⟩::F))
    (map : ThinMap (⟨rg,pos G⟩::⟨rb,pos B⟩::⟨rp,pos (.conj G B)⟩::
      ⟨rq,neg (.neg (.conj G B))⟩::F) D) (sourceChild : Code R k D)
    (g : Env (Code R k) k C F) (q : CCell R k C (neg (.neg (.conj G B))))
    (actual0 : revealHead hk K0 = .rule (.notF (.conj G B) rp ⟨0,rfl⟩ K1))
    (actual1 : revealHead hk K1 = .rule (.andT G B rg rb ⟨0,rfl⟩ K2))
    (actual2 : revealHead hk K2 = .rule (.thin map sourceChild))
    (qOK : CrossNeg (hk:=hk) (crossNot (hk:=hk) (crossAnd (hk:=hk) X Y)) q)
    (childIH : ∀ {D' : Frame} (w : Future C D') (guard : CCell R k D' (pos G))
      (body : CCell R k D' (pos B)),
      CrossPos (hk:=hk) X guard → CrossPos (hk:=hk) Y body →
      let saved := Env.cons (r:=⟨rp,pos (.conj G B)⟩) (.posOut q)
        (Env.cons (r:=⟨rq,neg (.neg (.conj G B))⟩) q g)
      accessible hk (.exec sourceChild ((Env.cons guard (Env.cons body (w.env saved))).pull map))) :
    accessible hk (.exec K0 (.cons q g)) := by
  let saved := Env.cons (r:=⟨rp,pos (.conj G B)⟩) (.posOut q)
        (Env.cons (r:=⟨rq,neg (.neg (.conj G B))⟩) q g)
  apply cross_notF_fund (crossAnd (hk:=hk) X Y) K0 ⟨0,rfl⟩ K1 (.cons q g) actual0 qOK
  intro h
  change accessible hk (.exec K1 saved)
  apply cross_andT_fund X Y K1 ⟨0,rfl⟩ K2 saved actual1 h
  intro C' w guard body gOK bOK
  exact actual_thin_fund K2 _ map sourceChild actual2 (childIH w guard body gOK bOK)


/-- Original guarded fork consumes the actual positioned
positive negation, then the actual AndF binds a different receiver to
each field. The left field uses precisely its source-issued guard
packet, exact mount, and live capture. -/
theorem cross_selected_guard_fork_fund {C F Fg : Frame} {G B : E} {i pairRole leftRole rightRole : Role}
    (A : CoreTests R k) (Bf : CoreTests R k)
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
    (held : CrossPos (hk:=hk) (crossNot (hk:=hk) (crossAnd (hk:=hk) A Bf)) (g.read h))
    (guardMaterialIH : ∀ {D : Frame} (w : Future C D) (q : CCell R k D (neg G)),
      CrossNeg (hk:=hk) A q → ∀ b : GuardBody guard,
      (∃ p : Tree, b.body.erase = StockLogicalBase.embed p ∧
        guardMaterialPreview guard.aperture.source = some (StockNumberProfileCore.cost p)) →
      let tail := Env.cons (r:=⟨pairRole,neg (.conj G B)⟩) (.negOut (g.read h)) g
      accessible hk (b.resume mount (.cons q (w.env tail))))
    (originalBodyIH : ∀ {D : Frame} (w : Future C D) (q : CCell R k D (neg B)),
      CrossNeg (hk:=hk) Bf q →
      let tail := Env.cons (r:=⟨pairRole,neg (.conj G B)⟩) (.negOut (g.read h)) g
      accessible hk (.exec T (.cons q (w.env tail)))) :
    accessible hk (.exec code g) := by
  apply cross_notT_fund (crossAnd (hk:=hk) A Bf) code h fork g actual0 held
  intro qOK
  let tail := Env.cons (r:=⟨pairRole,neg (.conj G B)⟩) (.negOut (g.read h)) g
  change accessible hk (.exec fork tail)
  apply cross_andF_fund A Bf fork ⟨0,rfl⟩ L T tail actual1 qOK
  · intro C' w q good
    exact guarded_leaf_fund L guard mount (.cons q (w.env tail)) actualGuard (guardMaterialIH w q good)
  · exact originalBodyIH

/-- AllL's right field retains the right receiver, extracts actual
positive B by NotF, and projects the selected source child. -/
theorem cross_allL_right_fund {C F D : Frame} {B : E} {n p : Role}
    (Y : CoreTests R k) (T : Code R k (⟨n,neg (.neg B)⟩::F))
    (tail : Code R k (⟨p,pos B⟩::⟨n,neg (.neg B)⟩::F))
    (sourceChild : Code R k D) (map : ThinMap (⟨p,pos B⟩::⟨n,neg (.neg B)⟩::F) D)
    (g : Env (Code R k) k C F) (q : CCell R k C (neg (.neg B)))
    (actual0 : revealHead hk T = .rule (.notF B p ⟨0,rfl⟩ tail))
    (actual1 : revealHead hk tail = .rule (.thin map sourceChild))
    (guarded : CrossNeg (hk:=hk) (crossNot (hk:=hk) Y) q)
    (childIH : CrossPos (hk:=hk) Y (.posOut q) →
      let localEnv := Env.cons (r:=⟨p,pos B⟩) (.posOut q) (Env.cons (r:=⟨n,neg (.neg B)⟩) q g)
      accessible hk (.exec sourceChild (localEnv.pull map))) :
    accessible hk (.exec T (.cons q g)) := by
  apply cross_notF_fund Y T ⟨0,rfl⟩ tail (.cons q g) actual0 guarded
  intro current
  exact actual_thin_fund tail _ map sourceChild actual1 (childIH current)

/-- The ExR opening NotF constructs the actual positive universal
from the original current negative continuation, not a same-formula
provider selected out of the old capture. -/
theorem cross_exR_opening_fund {C F : Frame} {s : Nat} {a : E} {r l : Role}
    (X : ActualInstances R k s)
    (code : Code R k F) (use : Read F r (neg (.neg (.all s a))))
    (body : Code R k (⟨l,pos (.all s a)⟩::F))
    (g : Env (Code R k) k C F)
    (actual : revealHead hk code = .rule (.notF (.all s a) l use body))
    (held : CrossNeg (hk:=hk) (crossNot (hk:=hk) (selectedAlls (hk:=hk) X)) (g.read use))
    (rest : CrossPos (hk:=hk) (selectedAlls (hk:=hk) X) (.posOut (g.read use)) →
      accessible hk (.exec body (.cons (.posOut (g.read use)) g))) :
    accessible hk (.exec code g) :=
  cross_notF_fund (selectedAlls (hk:=hk) X) code use body g actual held rest


#print axioms cross_allR_inner_fund
#print axioms cross_exL_inner_fund
#print axioms cross_allL_right_fund
#print axioms cross_exR_opening_fund
#print axioms cross_selected_guard_fork_fund
end StockLazyUnifiedFront.ScopeCredit

