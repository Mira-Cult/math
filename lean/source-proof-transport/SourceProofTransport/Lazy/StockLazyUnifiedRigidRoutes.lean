
import SourceProofTransport.Lazy.StockLazyUnifiedRigidRibbon
import SourceProofTransport.Lazy.StockLazyUnifiedLogicalTotal

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Aperture.Tier.RigidLazyCompiler
open Z3Source
open StockTheoryLeafEnvelope (Root)
open StockIndexedCutTree
open StockLazyShellLocal (Handle)
open StockLazyLogicalPlan (recipeChoices)
open StockCanonicalArc (Wanted)
open StockLazyUnifiedPreparation
open StockLazyUnifiedFront (Code selectPlan generatedHead fromPlan selectedHead revealHead)

def UnarySource : Pf → Pf → Prop
  | .negL q,p | .negR q,p | .andL1 _ q,p | .andL2 _ q,p |
      .impR q,p | .orR1 _ q,p | .orR2 _ q,p => q = p
  | _,_ => False

def ForkSource : Pf → Pf → Pf → Prop
  | .impL l r,P,Q | .orL l r,P,Q => l = P ∧ r = Q
  | _,_,_ => False

theorem unaryRecipeOrigin {R : Root} {k : Nat} {F : Frame} (u : Handle R k F)
    (p : Pf) (own : UnarySource u.source.cursor.proof p) {W : Wanted}
    (recipe : recipeChoices u.source.cursor u.source.path = some ([W],none)) :
    W.authoredChild = p ∧ RigidUnary W.reads ∧ W.reads.length ≤ 3 := by
  have parent := u.source.checked
  cases child : infer u.source.cursor.ctx p
  all_goals cases source : u.source.cursor.proof <;>
    simp only [source,UnarySource] at own <;> try contradiction
  all_goals subst p
  all_goals rw [source] at parent
  all_goals simp only [recipeChoices,source,StockCanonicalArcAll.logical,StockCanonicalArc.orInjectRecipe,
      parent,child,Option.bind_eq_bind,Option.bind_none,Option.bind_some,pure] at recipe
  all_goals try contradiction
  case none.orR1 | none.orR2 =>
    cases atHead : u.source.header.suc.head? <;> simp only [atHead,Option.bind_none,Option.bind_some] at recipe
    · contradiction
    · rename_i head
      cases head <;> simp only [Option.bind_none,Option.bind_some] at recipe <;> contradiction
  case some.negL | some.andL1 | some.andL2 =>
    cases atHead : u.source.header.ant.head? <;>
      simp only [atHead,Option.bind_none,Option.bind_some] at recipe
    · contradiction
    · rename_i head
      cases head <;> (try simp only [Option.bind_none,Option.bind_some] at recipe) <;> try contradiction

      all_goals
        have val := congrArg Prod.fst (Option.some.inj recipe)
        have eq := List.singleton_inj.mp val
        subst W
        refine ⟨rfl,?_,?_⟩
        · repeat' first | trivial | apply RigidUnary.nil | (apply RigidUnary.cons <;> try trivial)
        · simp [StockCanonicalArc.wantPlain]
  case some.negR | some.impR | some.orR1 | some.orR2 =>
    cases atHead : u.source.header.suc.head? <;>
      simp only [atHead,Option.bind_none,Option.bind_some] at recipe
    · contradiction
    · rename_i head
      cases head <;> (try simp only [Option.bind_none,Option.bind_some] at recipe) <;> try contradiction

      all_goals
        have val := congrArg Prod.fst (Option.some.inj recipe)
        have eq := List.singleton_inj.mp val
        subst W
        refine ⟨rfl,?_,?_⟩
        · repeat' first | trivial | apply RigidUnary.nil | (apply RigidUnary.cons <;> try trivial)
        · simp [StockCanonicalArc.wantPlain]


theorem binaryRecipeOrigin {R : Root} {k : Nat} {F : Frame} (u : Handle R k F)
    (l r : Pf) (own : ForkSource u.source.cursor.proof l r) {W K : Wanted}
    (recipe : recipeChoices u.source.cursor u.source.path = some ([W,K],none)) :
    W.authoredChild = l ∧ K.authoredChild = r ∧ RigidJoin W.reads K.reads ∧
      max W.reads.length K.reads.length ≤ 3 := by
  have parent := u.source.checked
  cases source : u.source.cursor.proof <;>
    simp only [source,ForkSource] at own <;> try contradiction
  all_goals
    obtain ⟨le,re⟩ := own
    subst l
    subst r
    rw [source] at parent
  all_goals
    rename_i l r
    cases lc : infer u.source.cursor.ctx l <;> cases rc : infer u.source.cursor.ctx r <;>
      simp only [recipeChoices,source,StockCanonicalArcAll.logical,parent,lc,rc,
        Option.bind_eq_bind,Option.bind_none,Option.bind_some,pure] at recipe
  all_goals try contradiction
  all_goals
    cases atHead : u.source.header.ant.head? <;>
      simp only [atHead,Option.bind_none,Option.bind_some] at recipe
    · contradiction
    · rename_i head
      cases head <;> (try simp only [Option.bind_none,Option.bind_some] at recipe) <;> try contradiction
      all_goals
        have val := congrArg Prod.fst (Option.some.inj recipe)
        have two := List.cons.inj val
        have two' := List.singleton_inj.mp two.2
        have one := two.1
        subst W
        subst K
        simp only [StockCanonicalArc.wantPlain,Bool.false_eq_true,ite_true,ite_false]
        refine ⟨trivial,trivial,.shared trivial (.fork ?_ ?_),?_⟩
        · repeat' first | trivial | apply RigidUnary.nil | (apply RigidUnary.cons <;> try trivial)
        · repeat' first | trivial | apply RigidUnary.nil | (apply RigidUnary.cons <;> try trivial)
        · change 3 ≤ 3; exact Nat.le_refl 3

#print axioms binaryRecipeOrigin

theorem sealedRigidUnary {R : Root} {k : Nat} {F : Frame} {u : Handle R k F}
    {Good : ∀ {D : Frame}, Handle R k D → Prop}
    (p : StockLazyLogicalPlan.SealedHead R k F u) (x : Wanted) (arcs : p.arcs = [x])
    (closed : p.guard = none) (reads : RigidUnary x.reads)
    (body : ∀ {D : Frame} (v : Handle R k D), v.source.cursor.proof = x.authoredChild → Good v) :
    ∃ c, fromPlan p = some c ∧ Ribbon Good c (1+x.reads.length) := by
  rcases p with ⟨xs,asked,issued,roster⟩
  change xs = [x] at arcs
  change asked = none at closed
  subst xs
  subst asked
  cases roster with
  | cons a rest =>
    cases rest
    exact rigidUnary a.trace reads (.view a.view (body _ a.child))

theorem sealedRigidBinary {R : Root} {k : Nat} {F : Frame} {u : Handle R k F}
    {Good : ∀ {D : Frame}, Handle R k D → Prop}
    (p : StockLazyLogicalPlan.SealedHead R k F u) (x y : Wanted) (arcs : p.arcs = [x,y])
    (reads : RigidJoin x.reads y.reads)
    (bodyL : ∀ {D : Frame} (v : Handle R k D), v.source.cursor.proof = x.authoredChild → Good v)
    (bodyR : ∀ {D : Frame} (v : Handle R k D), v.source.cursor.proof = y.authoredChild → Good v) :
    ∃ c, fromPlan p = some c ∧ Ribbon Good c (max x.reads.length y.reads.length+1) := by
  rcases p with ⟨xs,asked,issued,roster⟩
  change xs = [x,y] at arcs
  subst xs
  cases roster with
  | cons a rest =>
    cases rest with
    | cons b tail =>
      cases tail
      exact rigidJoined a.trace b.trace (.view a.view) (.view b.view)
        (.view _ (bodyL _ a.child)) (.view _ (bodyR _ b.child)) reads

theorem atRibbon {R : Root} {k : Nat} {F : Frame} (hk : 1 < k) {u : Handle R k F}
    {Good : ∀ {D : Frame}, Handle R k D → Prop}
    (p : StockLazyLogicalPlan.SealedHead R k F u)
    (route : StockLazyUnifiedFront.requiresRecipe u.source.cursor.proof = true)
    (actual : StockLazyLogicalPlan.prepare u = some p)
    {c : SCode R k F} {depth m : Nat}
    (done : fromPlan p = some c) (r : Ribbon Good c depth)
    (kids : ∀ {D : Frame} (h : Handle R k D), Good h → ∀ i, m ≤ i → Uses hk i (.authored h)) :
    ∀ i, m+depth ≤ i → Uses hk i (.authored u) := by
  have prepared : selectPlan u = some (revealHead hk c) := by
    simp [selectPlan,actual,done,r.hasHead hk,Option.bind_eq_bind]
  have eq : revealHead hk (.authored u) = revealHead hk c := by
    cases r <;> exact selectedHead hk u route _ prepared
  intro i hi
  rw [sameHeadUses hk _ _ eq]
  exact ribbonUses hk r kids i hi


theorem authoredUnaryUses {R : Root} {k : Nat} {F : Frame} (hk : 1 < k)
    (u : Handle R k F) (p : Pf) (child : UnarySource u.source.cursor.proof p)
    {x : Wanted} (want : recipeChoices u.source.cursor u.source.path = some ([x],none))
    (geometry : Nonempty (Geometry u x)) {m i : Nat} (enough : m+4 ≤ i)
    (kids : ∀ {D : Frame} (h : Handle R k D), h.source.cursor.proof = p →
      ∀ j, m ≤ j → Uses hk j (.authored h)) :
    Uses hk i (.authored u) := by
  obtain ⟨source,steps,len⟩ := unaryRecipeOrigin u p child want
  obtain ⟨plan,actual,arcs,asked⟩ := prepareTotal u want (by
    intro w mem
    have eq := List.mem_singleton.mp mem
    subst w
    exact geometry)
  let G {D : Frame} (h : Handle R k D) := h.source.cursor.proof = p
  obtain ⟨c,ready,roster⟩ := sealedRigidUnary (Good:=@G) plan x arcs asked steps
    (fun _ h => h.trans source)
  have route : StockLazyUnifiedFront.requiresRecipe u.source.cursor.proof = true := by
    cases eq : u.source.cursor.proof <;> simp_all [UnarySource,StockLazyUnifiedFront.requiresRecipe]
  exact atRibbon hk plan route actual ready roster kids i (by omega)

theorem authoredBinaryUses {R : Root} {k : Nat} {F : Frame} (hk : 1 < k)
    (u : Handle R k F) (l r : Pf) (child : ForkSource u.source.cursor.proof l r)
    {x y : Wanted} (want : recipeChoices u.source.cursor u.source.path = some ([x,y],none))
    (geoL : Nonempty (Geometry u x)) (geoR : Nonempty (Geometry u y)) {m i : Nat} (enough : m+4 ≤ i)
    (kids : ∀ {D : Frame} (h : Handle R k D), (h.source.cursor.proof = l ∨ h.source.cursor.proof = r) →
      ∀ j, m ≤ j → Uses hk j (.authored h)) :
    Uses hk i (.authored u) := by
  obtain ⟨sourceL,sourceR,steps,len⟩ := binaryRecipeOrigin u l r child want
  obtain ⟨plan,actual,arcs,_⟩ := prepareTotal u want (by
    intro w mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact geoL
    · exact geoR)
  let G {D : Frame} (h : Handle R k D) := h.source.cursor.proof = l ∨ h.source.cursor.proof = r
  obtain ⟨c,ready,roster⟩ := sealedRigidBinary (Good:=@G) plan x y arcs steps
    (fun _ h => .inl (h.trans sourceL)) (fun _ h => .inr (h.trans sourceR))
  have route : StockLazyUnifiedFront.requiresRecipe u.source.cursor.proof = true := by
    cases eq : u.source.cursor.proof <;> simp_all [ForkSource,StockLazyUnifiedFront.requiresRecipe]
  exact atRibbon hk plan route actual ready roster kids i (by omega)

#print axioms authoredUnaryUses
#print axioms authoredBinaryUses
#print axioms atRibbon
#print axioms unaryRecipeOrigin
end Aperture.Tier.RigidLazyCompiler
