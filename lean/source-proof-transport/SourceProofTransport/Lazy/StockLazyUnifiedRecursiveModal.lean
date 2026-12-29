import SourceProofTransport.Lazy.StockLazyUnifiedStructuralFund

set_option warningAsError true

namespace StockLazyUnifiedFront.ScopeCredit
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyShellLocal (Handle)
open StockLazyUnifiedCell StockLazyUnifiedCommand

variable {R : Root} {k : Nat} {hk : 1 < k}

theorem recursive_scoped_call (parent : FundamentalTask R k hk)
    {C F D : Frame} (h : Handle R k F) (mount : Mount k F D)
    (g : Env (Code R k) k C D) (world : OccurrenceEnv hk g)
    (authorLayer : parent.index.1 = 1)
    (smaller : StockLogicalBase.sourceHeight h.source.cursor.proof < parent.index.2)
    (ih : StructuralIH parent) :
    accessible hk (.exec (mount.install (.authored h)) g) := by
  apply ih (.scoped h mount g world)
  unfold FundamentalTask.below
  change Prod.Lex Nat.lt Nat.lt (1,StockLogicalBase.sourceHeight h.source.cursor.proof)
    (parent.index.1,parent.index.2)
  rw [authorLayer]
  exact .right _ smaller

/-- Eigen ExL, after the actual selected rank-independent syntax
instantiation. G/B enter independently at fixed new lexical rows;
every old capture comes via the single inherited world. -/
theorem scoped_exL_recursive
    {A C F J D : Frame} {G B : E} {rg rb rp rq : Role}
    (original : Handle R k A) (old : Env (Code R k) k C A) (ow : OccurrenceEnv hk old)
    {s : SortTy} {matrix : Fm} {side : Seq} {raw : Pf}
    (shape : original.source.cursor.proof = .exL s matrix side raw)
    (child : Handle R k J) (body : child.source.cursor.proof = raw) (mount : Mount k J D)
    (X Y : CoreTests R k)
    (K0 : Code R k (⟨rq,neg (.neg (.conj G B))⟩::F))
    (K1 : Code R k (⟨rp,pos (.conj G B)⟩::⟨rq,neg (.neg (.conj G B))⟩::F))
    (K2 : Code R k (⟨rg,pos G⟩::⟨rb,pos B⟩::⟨rp,pos (.conj G B)⟩::
      ⟨rq,neg (.neg (.conj G B))⟩::F))
    (map : ThinMap (⟨rg,pos G⟩::⟨rb,pos B⟩::⟨rp,pos (.conj G B)⟩::
      ⟨rq,neg (.neg (.conj G B))⟩::F) D)
    (g : Env (Code R k) k C F) (world : OccurrenceEnv hk g) (q : CCell R k C (neg (.neg (.conj G B))))
    (actual0 : revealHead hk K0 = .rule (.notF (.conj G B) rp ⟨0,rfl⟩ K1))
    (actual1 : revealHead hk K1 = .rule (.andT G B rg rb ⟨0,rfl⟩ K2))
    (actual2 : revealHead hk K2 = .rule (.thin map (mount.install (.authored child))))
    (qOK : CrossNeg (hk:=hk) (crossNot (hk:=hk) (crossAnd (hk:=hk) X Y)) q)
    (ih : StructuralIH (.original original old ow)) :
    accessible hk (.exec K0 (.cons q g)) := by
  apply cross_exL_inner_fund X Y K0 K1 K2 map _ g q actual0 actual1 actual2 qOK
  intro D' u guard matrix goodG goodB
  let negSeed : Occurrence q hk := ⟨crossNot (hk:=hk) (crossAnd (hk:=hk) X Y),qOK⟩
  let posSeed : Occurrence (.posOut q) hk := ⟨crossAnd (hk:=hk) X Y,cross_notF_candidate qOK⟩
  let inherited := (OccurrenceEnv.cons (r:=⟨rp,pos (.conj G B)⟩) posSeed
    (.cons (r:=⟨rq,neg (.neg (.conj G B))⟩) negSeed world)).future u
  let actualWorld := OccurrenceEnv.cons (r:=⟨rg,pos G⟩) ⟨X,goodG⟩
    (.cons (r:=⟨rb,pos B⟩) ⟨Y,goodB⟩ inherited)
  apply recursive_scoped_call (.original original old ow) child mount _ (actualWorld.pull map) rfl _ ih
  change StockLogicalBase.sourceHeight child.source.cursor.proof < StockLogicalBase.sourceHeight original.source.cursor.proof
  rw [body,shape]
  exact Nat.lt_succ_self _

/-- The right arm of original AllL is the exact newly returned
positive B. Recursion enters only its genuine authored child after
the exact scoped compiler projection. -/
theorem scoped_allL_right_recursive
    {A C F J D : Frame} {B : E} {n p : Role}
    (original : Handle R k A) (old : Env (Code R k) k C A) (ow : OccurrenceEnv hk old)
    {s : SortTy} {matrix : Fm} {w : Tm} {raw : Pf}
    (shape : original.source.cursor.proof = .allL s matrix w raw)
    (child : Handle R k J) (body : child.source.cursor.proof = raw) (mount : Mount k J D)
    (Y : CoreTests R k) (T : Code R k (⟨n,neg (.neg B)⟩::F))
    (tail : Code R k (⟨p,pos B⟩::⟨n,neg (.neg B)⟩::F))
    (map : ThinMap (⟨p,pos B⟩::⟨n,neg (.neg B)⟩::F) D)
    (g : Env (Code R k) k C F) (world : OccurrenceEnv hk g) (q : CCell R k C (neg (.neg B)))
    (actual0 : revealHead hk T = .rule (.notF B p ⟨0,rfl⟩ tail))
    (actual1 : revealHead hk tail = .rule (.thin map (mount.install (.authored child))))
    (guarded : CrossNeg (hk:=hk) (crossNot (hk:=hk) Y) q)
    (ih : StructuralIH (.original original old ow)) :
    accessible hk (.exec T (.cons q g)) := by
  apply cross_allL_right_fund Y T tail _ map g q actual0 actual1 guarded
  intro current
  let actualWorld := OccurrenceEnv.cons (r:=⟨p,pos B⟩) ⟨Y,current⟩
    (.cons (r:=⟨n,neg (.neg B)⟩) ⟨crossNot (hk:=hk) Y,guarded⟩ world)
  apply recursive_scoped_call (.original original old ow) child mount _ (actualWorld.pull map) rfl _ ih
  change StockLogicalBase.sourceHeight child.source.cursor.proof < StockLogicalBase.sourceHeight original.source.cursor.proof
  rw [body,shape]
  exact Nat.lt_succ_self _

/-- AllR's exact authored child receives both the selected good guard
and the newly oriented negative body. No old same-print slot is used. -/
theorem scoped_allR_recursive
    {A C F J D : Frame} {G B : E} {rg rb rp rq rs : Role}
    (original : Handle R k A) (old : Env (Code R k) k C A) (ow : OccurrenceEnv hk old)
    {s : SortTy} {matrix : Fm} {side : Seq} {raw : Pf}
    (shape : original.source.cursor.proof = .allR s matrix side raw)
    (child : Handle R k J) (body : child.source.cursor.proof = raw) (mount : Mount k J D)
    (X Y : CoreTests R k)
    (K0 : Code R k (⟨rq,neg (.neg (.conj G (.neg B)))⟩::F))
    (K1 : Code R k (⟨rp,pos (.conj G (.neg B))⟩::⟨rq,neg (.neg (.conj G (.neg B)))⟩::F))
    (K2 : Code R k (⟨rg,pos G⟩::⟨rs,pos (.neg B)⟩::⟨rp,pos (.conj G (.neg B))⟩::
      ⟨rq,neg (.neg (.conj G (.neg B)))⟩::F))
    (K3 : Code R k (⟨rb,neg B⟩::⟨rg,pos G⟩::⟨rs,pos (.neg B)⟩::⟨rp,pos (.conj G (.neg B))⟩::
      ⟨rq,neg (.neg (.conj G (.neg B)))⟩::F))
    (map : ThinMap (⟨rb,neg B⟩::⟨rg,pos G⟩::⟨rs,pos (.neg B)⟩::⟨rp,pos (.conj G (.neg B))⟩::
      ⟨rq,neg (.neg (.conj G (.neg B)))⟩::F) D)
    (g : Env (Code R k) k C F) (world : OccurrenceEnv hk g) (q : CCell R k C (neg (.neg (.conj G (.neg B)))))
    (actual0 : revealHead hk K0 = .rule (.notF (.conj G (.neg B)) rp ⟨0,rfl⟩ K1))
    (actual1 : revealHead hk K1 = .rule (.andT G (.neg B) rg rs ⟨0,rfl⟩ K2))
    (actual2 : revealHead hk K2 = .rule (.notT B rb ⟨1,rfl⟩ K3))
    (actual3 : revealHead hk K3 = .rule (.thin map (mount.install (.authored child))))
    (qOK : CrossNeg (hk:=hk) (crossNot (hk:=hk) (crossAnd (hk:=hk) X (crossNot (hk:=hk) Y))) q)
    (ih : StructuralIH (.original original old ow)) :
    accessible hk (.exec K0 (.cons q g)) := by
  let notY := crossNot (hk:=hk) Y
  let XY := crossAnd (hk:=hk) X notY
  let negSeed : Occurrence q hk := ⟨crossNot (hk:=hk) XY,qOK⟩
  let oldQ := Env.cons (r:=⟨rq,neg (.neg (.conj G (.neg B)))⟩) q g
  let oldWorld := OccurrenceEnv.cons (r:=⟨rq,neg (.neg (.conj G (.neg B)))⟩) negSeed world
  apply world_notF XY K0 ⟨0,rfl⟩ K1 oldQ oldWorld actual0 (Included.refl _)
  intro _onPair
  let pairEnv := Env.cons (r:=⟨rp,pos (.conj G (.neg B))⟩) (.posOut q) oldQ
  -- Track the precise newly inserted product test instead of
  -- interpreting an opaque OccurrenceEnv argument as if it proved it.
  let knownPair : Occurrence (.posOut q) hk := ⟨XY,cross_notF_candidate qOK⟩
  let exactPairWorld := OccurrenceEnv.cons (r:=⟨rp,pos (.conj G (.neg B))⟩) knownPair oldWorld
  apply world_andT X notY K1 ⟨0,rfl⟩ K2 pairEnv exactPairWorld actual1 (Included.refl _)
  intro D' u guard matrix guardOcc matrixOcc _gotGuard gotMatrix _prefix
  let scopedCapture := Env.cons (r:=⟨rg,pos G⟩) guard
    (Env.cons (r:=⟨rs,pos (.neg B)⟩) matrix (u.env pairEnv))
  -- Build the actual intermediate world once from the exact pair
  -- children, keeping the predecessor positive wrapper in its own row.
  let scopeW := OccurrenceEnv.cons (r:=⟨rg,pos G⟩) guardOcc
    (.cons (r:=⟨rs,pos (.neg B)⟩) matrixOcc (exactPairWorld.future u))
  have current : Included (scopeW.read (r:=rs) (m:=pos (.neg B)) ⟨1,rfl⟩).candidate notY := by
    change Included matrixOcc.candidate notY
    rw [gotMatrix]
    exact Included.refl _
  apply world_notT Y K2 ⟨1,rfl⟩ K3 scopedCapture scopeW actual2 current
  intro inherited
  apply actual_thin_world K3 map _ _ inherited actual3
  intro prepared
  apply recursive_scoped_call (.original original old ow) child mount _ prepared rfl _ ih
  change StockLogicalBase.sourceHeight child.source.cursor.proof < StockLogicalBase.sourceHeight original.source.cursor.proof
  rw [body,shape]
  exact Nat.lt_succ_self _

/-- ExR's original body is the right arm of the guarded fork, after
the newly bound exact negative instance, not the guard proof body. -/
theorem scoped_exR_right_recursive
    {A C F J D : Frame} {B : E} {r : Role}
    (original : Handle R k A) (old : Env (Code R k) k C A) (ow : OccurrenceEnv hk old)
    {s : SortTy} {matrix : Fm} {w : Tm} {raw : Pf}
    (shape : original.source.cursor.proof = .exR s matrix w raw)
    (child : Handle R k J) (body : child.source.cursor.proof = raw) (mount : Mount k J D)
    (Y : CoreTests R k) (T : Code R k (⟨r,neg B⟩::F))
    (map : ThinMap (⟨r,neg B⟩::F) D)
    (g : Env (Code R k) k C F) (world : OccurrenceEnv hk g) (q : CCell R k C (neg B))
    (actual : revealHead hk T = .rule (.thin map (mount.install (.authored child))))
    (held : CrossNeg (hk:=hk) Y q) (ih : StructuralIH (.original original old ow)) :
    accessible hk (.exec T (.cons q g)) := by
  let extended := OccurrenceEnv.cons (r:=⟨r,neg B⟩) ⟨Y,held⟩ world
  apply actual_thin_world T map _ _ extended actual
  intro prepared
  apply recursive_scoped_call (.original original old ow) child mount _ prepared rfl _ ih
  change StockLogicalBase.sourceHeight child.source.cursor.proof < StockLogicalBase.sourceHeight original.source.cursor.proof
  rw [body,shape]
  exact Nat.lt_succ_self _

#print axioms scoped_allR_recursive
#print axioms scoped_exR_right_recursive

#print axioms recursive_scoped_call
#print axioms scoped_exL_recursive
#print axioms scoped_allL_right_recursive
end StockLazyUnifiedFront.ScopeCredit

