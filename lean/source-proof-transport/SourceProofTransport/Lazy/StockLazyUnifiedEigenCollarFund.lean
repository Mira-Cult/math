import SourceProofTransport.Lazy.StockLazyUnifiedPropositionalPole

set_option warningAsError true

namespace StockLazyUnifiedFront.ScopeCredit
open RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyUnifiedCell StockLazyUnifiedCommand

variable {R : Root} {k : Nat} {hk : 1 < k}

theorem actual_thin_fund {C F D : Frame} (code : Code R k F) (g : Env (Code R k) k C F)
    (map : ThinMap F D) (sourceChild : Code R k D)
    (chosen : revealHead hk code = .rule (.thin map sourceChild))
    (childIH : accessible hk (.exec sourceChild (g.pull map))) :
    accessible hk (.exec code g) := by
  apply accessible_go hk (y:=.exec sourceChild (g.pull map))
  · rw [next,chosen]; rfl
  · exact childIH

/-- The actual three inner sleeves of the original AllR, after its
eigen family has been instantiated. These are propositions on the
selected typed heads, so a painted/scoped code is admissible with
its genuine reveal equations; a literal unpainted Code equality is
neither assumed nor manufactured. -/
theorem allR_inner_fund {C F D : Frame} {G B : E} {rg rb rp rq rs : Role}
    (X : Bases R k G) (Y : Bases R k B)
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
    (qOK : Neg (hk:=hk) (notBases (hk:=hk) (andBases (hk:=hk) X (notBases (hk:=hk) Y))) q)
    (childIH : ∀ {D' : Frame} (w : Future C D') (guard : CCell R k D' (pos G))
      (body : CCell R k D' (pos (.neg B))),
      Pos (hk:=hk) X guard → Neg (hk:=hk) Y (.negOut body) →
      let saved := Env.cons (r:=⟨rp,pos (.conj G (.neg B))⟩) (.posOut q)
        (Env.cons (r:=⟨rq,neg (.neg (.conj G (.neg B)))⟩) q g)
      let frame : Env (Code R k) k D' E0 := frame.symm ▸ Env.cons guard (Env.cons body (w.env saved))
      let incoming := Env.cons (r:=⟨rb,neg B⟩) (.negOut body) frame
      accessible hk (.exec sourceChild (incoming.pull project))) :
    accessible hk (.exec letK0 (.cons q g)) := by
  cases frame
  let saved := Env.cons (r:=⟨rp,pos (.conj G (.neg B))⟩) (.posOut q)
        (Env.cons (r:=⟨rq,neg (.neg (.conj G (.neg B)))⟩) q g)
  apply notF_head_fund (andBases (hk:=hk) X (notBases (hk:=hk) Y))
    letK0 ⟨0,rfl⟩ letK1 (.cons q g) actual0 qOK
  intro headOK
  change accessible hk (.exec letK1 saved)
  apply andT_head_fund X (notBases (hk:=hk) Y) letK1 ⟨0,rfl⟩ letK2 saved actual1 headOK
  intro C' w guard body gOK bOK
  let split := Env.cons (r:=⟨rg,pos G⟩) guard (Env.cons (r:=⟨rs,pos (.neg B)⟩) body (w.env saved))
  change accessible hk (.exec letK2 split)
  apply notT_head_fund Y letK2 ⟨1,rfl⟩ letK3 split actual2 bOK
  intro nOK
  apply actual_thin_fund letK3 (.cons (.negOut body) split) project sourceChild actual3
  exact childIH w guard body gOK nOK

/-- The actual two inner sleeves of original ExL. The material guard
and the positive matrix proof enter their two original child slots,
followed by the exact captured suffix and projection into that child. -/
theorem exL_inner_fund {C F D : Frame} {G B : E} {rg rb rp rq : Role}
    (X : Bases R k G) (Y : Bases R k B)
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
    (qOK : Neg (hk:=hk) (notBases (hk:=hk) (andBases (hk:=hk) X Y)) q)
    (childIH : ∀ {D' : Frame} (w : Future C D') (guard : CCell R k D' (pos G))
      (body : CCell R k D' (pos B)),
      Pos (hk:=hk) X guard → Pos (hk:=hk) Y body →
      let saved := Env.cons (r:=⟨rp,pos (.conj G B)⟩) (.posOut q)
        (Env.cons (r:=⟨rq,neg (.neg (.conj G B))⟩) q g)
      accessible hk (.exec sourceChild ((Env.cons guard (Env.cons body (w.env saved))).pull map))) :
    accessible hk (.exec K0 (.cons q g)) := by
  let saved := Env.cons (r:=⟨rp,pos (.conj G B)⟩) (.posOut q)
        (Env.cons (r:=⟨rq,neg (.neg (.conj G B))⟩) q g)
  apply notF_head_fund (andBases (hk:=hk) X Y) K0 ⟨0,rfl⟩ K1 (.cons q g) actual0 qOK
  intro h
  change accessible hk (.exec K1 saved)
  apply andT_head_fund X Y K1 ⟨0,rfl⟩ K2 saved actual1 h
  intro C' w guard body gOK bOK
  exact actual_thin_fund K2 _ map sourceChild actual2 (childIH w guard body gOK bOK)

#print axioms allR_inner_fund
#print axioms exL_inner_fund
end StockLazyUnifiedFront.ScopeCredit

