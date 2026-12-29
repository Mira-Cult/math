import SourceProofTransport.Source.StockSourceGuardTotal
import SourceProofTransport.Lazy.StockLazyLogicalPlan
set_option autoImplicit false
namespace StockSourceGuardTotal
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root Cursor Binder nominal)
open StockLazyShellLocal StockLazyLogicalPlan StockLogicalInput23
open StockNominalShells (G G0 B exBody)

theorem canonicalGuard {E0 : E} (h : StockGroundTarget.ClosedAt 0 E0) (s : SortTy) :
    G s E0 = E.guard s E0 := by
  change (StockGroundTarget.plugAction E0 h).act 0 (E.guard s (.slot 0)) = _
  rw [StockGroundTarget.mapGuard]
  rfl

theorem scopeFrameNames (c : Cursor) : StockAuthoredNumberReady.sealNames (scopeFrame c) := by
  have eq : (c.binders.map (fun (b : Binder) =>
    (⟨b.issuer,b.sort,b.nominal⟩ : Eigen))).map
      (fun (x : Eigen) => (⟨x.issuer,x.sort,x.label⟩ : Binder)) = c.binders := by
    simp [List.map_map,Function.comp_def]
  unfold StockAuthoredNumberReady.sealNames scopeFrame
  rw [eq]

theorem objectClosed (c : Cursor) (w : Tm) :
    StockGroundTarget.ClosedAt 0 (obj (scopeFrame c).names w) := by
  apply StockGroundSource.groundObj
  intro s i
  obtain ⟨j,h⟩ := nominalP c.binders s i
  change StockGroundTarget.ClosedAt 0 (nominal c.binders s i)
  rw [h]
  trivial

structure OriginalGuard (c : Cursor) (src : Site) (q : Seq) (packet : StockLogicalInput23.GuardRequest) where
  sort : SortTy
  body : Fm
  witness : Tm
  mode : WitnessRule
  sub : Site
  X : Br
  exact : packet = own (scopeFrame c) c.ctx mode src sub q sort body witness X
  allowed : c.ctx.allows sort = true
  admitted : witness.has c.ctx sort = true

theorem witnessAll {c : Ctx} {s : SortTy} {a : Fm} {w : Tm} {p : Pf} {q : Seq}
    (h : infer c (.allL s a w p) = some q) :
    c.allows s = true ∧ w.has c s = true := by
  simp only [infer] at h
  split at h
  · rename_i ok
    exact ⟨(Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1,(Bool.and_eq_true_iff.mp ok).2⟩
  · contradiction

theorem witnessEx {c : Ctx} {s : SortTy} {a : Fm} {w : Tm} {p : Pf} {q : Seq}
    (h : infer c (.exR s a w p) = some q) :
    c.allows s = true ∧ w.has c s = true := by
  simp only [infer] at h
  split at h
  · rename_i ok
    exact ⟨(Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1,(Bool.and_eq_true_iff.mp ok).2⟩
  · contradiction

theorem originalGuardRecipe {c : Cursor} {src : Site} {q : Seq} {xs : List StockCanonicalArc.Wanted}
    {req : StockLogicalInput23.GuardRequest}
    (check : infer c.ctx c.proof = some q)
    (actual : recipeChoices c src = some (xs,some req)) : Nonempty (OriginalGuard c src q req) := by
  rcases c with ⟨ctx,p,d,proof,bs⟩
  cases proof <;> try solve
    | simp [recipeChoices,Option.bind_eq_bind,Option.bind_eq_some_iff] at actual
  case allL s a w pf =>
    let C : Cursor := ⟨ctx,p,d,.allL s a w pf,bs⟩
    let F := scopeFrame C
    have permit := witnessAll check
    have gEq : G s (obj F.names w) = E.guard s (obj F.names w) := canonicalGuard (objectClosed C w) s
    cases h : infer ctx pf with
    | none => simp [recipeChoices,StockCanonicalArcAll.specializes,check,h] at actual
    | some child =>
      let negK := E.conj (E.guard s (obj F.names w)) (.neg (B (form (enter F.names s) a) (obj F.names w)))
      have W : req = own F ctx .allL src [0,0,0] q s a w [neg negK,pos (.neg negK)] := by
        have mapped := congrArg (Option.map Prod.snd) actual
        simpa [recipeChoices,StockCanonicalArcAll.specializes,check,h,own,numRequest,gEq,F,C,negK] using mapped.symm
      exact ⟨⟨s,a,w,.allL,[0,0,0],_,W,permit.1,permit.2⟩⟩
  case exR s a w pf =>
    let C : Cursor := ⟨ctx,p,d,.exR s a w pf,bs⟩
    let F := scopeFrame C
    have permit := witnessEx check
    have gEq : G s (obj F.names w) = E.guard s (obj F.names w) := canonicalGuard (objectClosed C w) s
    cases h : infer ctx pf with
    | none => simp [recipeChoices,StockCanonicalArcAll.specializes,check,h] at actual
    | some child =>
      let U := E.all s.level (.neg (exBody s (form (enter F.names s) a)))
      let J := E.conj (E.guard s (obj F.names w)) (B (form (enter F.names s) a) (obj F.names w))
      have W : req = own F ctx .exR src [0,0,0,0] q s a w [neg J,pos (.neg J),pos U] := by
        have mapped := congrArg (Option.map Prod.snd) actual
        simpa [recipeChoices,StockCanonicalArcAll.specializes,check,h,own,numRequest,gEq,F,C,U,J] using mapped.symm
      exact ⟨⟨s,a,w,.exR,[0,0,0,0],_,W,permit.1,permit.2⟩⟩

theorem atAperture {R : Root} {k : Nat} {F : StockIndexedCutTree.Frame} {u : Handle R k F}
    {h : SealedHead R k F u} (Gd : GuardAperture R k F u h)
    (hk : 1 < k) (typed : well k (bracket Gd.D) = true) :
    ∃ basis T, h.serveGuard Gd.source K = some (basis,T) ∧
      T.check Gd.source.context.length Gd.source.goal = true := by
  have tracked := h.actual
  rw [Gd.original] at tracked
  obtain ⟨m⟩ := originalGuardRecipe u.source.checked tracked
  have roo : well u.source.cursor.ctx.length Gd.source.goal = true := by
    rw [u.height,←Gd.exactRoof]
    exact typed
  rw [m.exact] at roo
  obtain ⟨basis,T,res,pass⟩ := provided (scopeFrame u.source.cursor) u.source.cursor.ctx m.mode
    u.source.path m.sub u.source.header m.sort m.body m.witness m.X
    (scopeFrameNames _) (u.height.symm ▸ hk) m.allowed m.admitted roo
  refine ⟨basis,T,?_,?_⟩
  · have belongs : h.admitGuard Gd.source = true := by simp [SealedHead.admitGuard,Gd.original]
    unfold SealedHead.serveGuard
    rw [belongs,m.exact]
    exact res
  · simpa only [m.exact,own,numRequest] using pass


theorem provide_variable_exact {kit : NatKit} {r : StockLogicalInput23.GuardRequest}
    {key : GuardKey} {i : Nat} {T : CutTree}
    (provided : provideGuard kit r = some (.variable key i,T)) :
    r.goal[i]? = some (pos r.negative) ∧
    T = StockLogicalBase.embed (StockCanonicalSpec.identity r.negative r.goal) ∧
    variableKey r.witness = some key ∧
    ∃ j, keyIndex key (guardKeys r.context) = some j ∧ i = r.prefixLen+j := by
  cases hk : variableKey r.witness with
  | none =>
    by_cases e : r.sort = .nat
    · cases out : kit r with
      | none => simp [provideGuard,hk,e,out] at provided
      | some tree =>
        by_cases ck : tree.check r.context.length r.goal = true <;>
          simp [provideGuard,hk,e,out,ck] at provided
    · simp [provideGuard,hk,e] at provided
  | some q =>
    cases ix : keyIndex q (guardKeys r.context) with
    | none => simp [provideGuard,hk,ix] at provided
    | some j =>
      have cond : q.sort = r.sort ∧ r.goal[r.prefixLen+j]? = some (pos r.negative) := by
        by_cases yes : q.sort = r.sort ∧ r.goal[r.prefixLen+j]? = some (pos r.negative)
        · exact yes
        · simp [provideGuard,hk,ix,yes] at provided
      let literal := StockLogicalBase.embed (StockCanonicalSpec.identity r.negative r.goal)
      have chk : literal.check r.context.length r.goal = true := by
        by_cases yes : literal.check r.context.length r.goal = true
        · exact yes
        · have noEq : (StockLogicalBase.embed (StockCanonicalSpec.identity r.negative r.goal)).check r.context.length r.goal ≠ true := yes
          simp [provideGuard,hk,ix,cond,noEq] at provided
      have e : (GuardBasis.variable q (r.prefixLen+j),literal) = (.variable key i,T) := by
        apply Option.some.inj
        simp only [provideGuard,hk,ix,Option.bind_eq_bind,Option.bind,ite_eq_left cond] at provided
        have c : (StockLogicalBase.embed (StockCanonicalSpec.identity r.negative r.goal)).check r.context.length r.goal = true := chk
        rwa [ite_eq_left c] at provided
      have left : GuardBasis.variable q (r.prefixLen+j) = .variable key i := congrArg Prod.fst e
      cases left
      exact ⟨cond.2,(congrArg Prod.snd e).symm,rfl,j,ix,rfl⟩

theorem actualVariableExact {R : Root} {k : Nat} {F : StockIndexedCutTree.Frame} {u : Handle R k F}
    {h : SealedHead R k F u} (Gd : GuardAperture R k F u h) {key : GuardKey} {i : Nat} {T : CutTree}
    (provided : h.serveGuard Gd.source K = some (.variable key i,T)) :
    (bracket Gd.D)[0]? = some (neg Gd.source.negative) ∧
    (bracket Gd.D)[i]? = some (pos Gd.source.negative) ∧
    T = StockLogicalBase.embed (StockCanonicalSpec.identity Gd.source.negative (bracket Gd.D)) := by
  have tracked := h.actual
  rw [Gd.original] at tracked
  obtain ⟨m⟩ := originalGuardRecipe u.source.checked tracked
  have raw : provideGuard K Gd.source = some (.variable key i,T) := by
    simpa [SealedHead.serveGuard,SealedHead.admitGuard,Gd.original] using provided
  obtain ⟨p,t,_,_⟩ := provide_variable_exact raw
  rw [Gd.exactRoof]
  exact ⟨by rw [m.exact]; rfl,p,t⟩

#print axioms actualVariableExact

#print axioms originalGuardRecipe
#print axioms atAperture
end StockSourceGuardTotal
