import SourceProofTransport.Lazy.StockLazyUnifiedFront

set_option warningAsError true

namespace StockLazyUnifiedPreparation
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root Cursor nominal moveWith)
open StockLazyShellLocal
open StockLazyLogicalPlan (Walk Port checkWalk makeRows resolvedPort chooseRoute
  Route attachChild scopeFrame)
open StockCanonicalArc (Hop Op RowsAt Wanted incidence)

def FocusOK (B : Br) (h : Hop) : Prop :=
  match h.principal,h.op.principal with
  | none,none => True
  | some i,some m => B[i]? = some m
  | _,_ => False

theorem totalFocus {F : Frame} {h : Hop} (ok : FocusOK (bracket F) h) :
    ∃ t : Port F h, resolvedPort F h = some t := by
  unfold resolvedPort
  split
  · exact ⟨_,rfl⟩
  · rename_i n m i p
    have hit : (bracket F)[n]? = some m := by simpa only [FocusOK,i,p] using ok
    split
    · rename_i q
      simp [bracket,q] at hit
    · rename_i row q
      have same : row.sign = m := by simpa [bracket,q] using hit
      split
      · exact ⟨_,rfl⟩
      · rename_i bad
        exact False.elim (bad same)
  · cases i : h.principal <;> cases p : h.op.principal <;> simp_all [FocusOK]

/-- Shape is a local roster over the uncoloured, ordered frame. Its
proof neither opens a source child nor calls a material provider. -/
inductive WalkOK (k : Nat) : Br → List Hop → Br → Prop where
  | done {B : Br} : WalkOK k B [] B
  | step {B D : Br} {h : Hop} {tail : List Hop} :
      FocusOK B h → h.op.localOK k B = true →
      WalkOK k (StockLazyLogicalPlan.Op.added h.op ++ B) tail D →
      WalkOK k B (h::tail) D

theorem totalWalk {k : Nat} {site : Site} {tag : Nat} {F : Frame} {ops : List Hop}
    {out : Br} (ok : WalkOK k (bracket F) ops out) :
    ∃ z : (D : Frame) × Walk k site tag F ops D,
      checkWalk k site tag F ops = some z ∧ bracket z.1 = out := by
  generalize fq : bracket F = B at ok
  induction ok generalizing F tag with
  | done =>
    exact ⟨⟨F,.done⟩,rfl,fq⟩
  | @step B out h tail foc localOK endOK ih =>
    have foc0 := totalFocus (fq.symm ▸ foc)
    obtain ⟨p,found⟩ := foc0
    have local0 : h.op.localOK k (bracket F) = true := fq.symm ▸ localOK
    let N := makeRows site F tag (StockLazyLogicalPlan.Op.added h.op) ++ F
    have grow : bracket N = StockLazyLogicalPlan.Op.added h.op ++ B := by
      rw [bracketApp,StockLazyLogicalPlan.makeRows_bracket,fq]
    obtain ⟨⟨D,v⟩,path,roof⟩ := ih (F:=N) (tag:=tag+1) grow
    refine ⟨⟨D,.more ⟨p,local0⟩ v⟩,?_,roof⟩
    unfold checkWalk
    have path' : checkWalk k site (tag+1)
        (makeRows site F tag (StockLazyLogicalPlan.Op.added h.op) ++ F) tail = some ⟨D,v⟩ := path
    simp only [found,Option.bind_eq_bind,Option.bind_some,local0,dite_true,path',pure]

theorem totalPull {F : Frame} {is : List Nat} {B : Br} (rows : RowsAt (bracket F) is B) :
    ∃ z : (D : Frame) × ThinMap F D, chooseRoute F is = some z ∧ bracket z.1 = B := by
  induction rows with
  | nil => exact ⟨⟨[],.nil⟩,rfl,rfl⟩
  | @cons i is a B hit rest ih =>
    cases hi : F[i]? with
    | none => simp [bracket,hi] at hit
    | some row =>
      have rs : row.sign = a := by simpa [bracket,hi] using hit
      obtain ⟨⟨D,mp⟩,done,roof⟩ := ih
      refine ⟨⟨row::D,.cons ⟨i,hi⟩ mp⟩,?_,?_⟩
      · unfold chooseRoute
        split
        · rename_i empty
          rw [hi] at empty
          contradiction
        · rename_i other fromF
          have equality : other = row := Option.some.inj (fromF.symm.trans hi)
          cases equality
          simp only [done,Option.bind_eq_bind,Option.bind_some,pure]
      · change row.sign :: bracket D = a :: B
        rw [rs]
        exact congrArg (a::·) roof

structure Geometry {R : Root} {k : Nat} {F : Frame} (h : Handle R k F) (W : Wanted) where
  walk : WalkOK k (bracket F) W.reads (W.arc.formArc.added ++ bracket F)
  child : Cursor
  move : moveWith (fun _ => some h.source.header) h.source.cursor W.arc.formArc.arm = some child
  target : child.targetPath = h.source.cursor.targetPath ++ W.arc.formArc.thinPath ++ [0]
  source : child.proof = W.authoredChild
  scope : (scopeFrame child).scope = W.inner.scope
  checked : infer child.ctx child.proof = some W.innerQ
  size : child.ctx.length = k
  slots : List Nat
  occurs : incidence h.source.cursor.ctx h.source.header W.arc = some slots
  rows : RowsAt (W.arc.formArc.added ++ bracket F) slots
    (StockNominalShells.bracket (nominal child.binders) child.ctx W.innerQ)
  wellRows : well k (StockNominalShells.bracket (nominal child.binders) child.ctx W.innerQ) = true

theorem attachTotal {R : Root} {k : Nat} {F : Frame} (h : Handle R k F) (W : Wanted)
    (geo : Geometry h W) : ∃ r, attachChild h W = some r := by
  obtain ⟨⟨D,tr⟩,path,roof⟩ := totalWalk (site:=h.source.path) (tag:=0) geo.walk
  have rows := roof.symm ▸ geo.rows
  obtain ⟨⟨E,mp⟩,pick,chosen⟩ := totalPull rows
  have good : well k (bracket E) = true := chosen.symm ▸ geo.wellRows
  unfold attachChild
  simp only [path,Option.bind_eq_bind,Option.bind_some]
  change ∃ r, (if _ : bracket D = W.arc.formArc.added ++ bracket F then _ else _) = some r
  rw [dite_eq_left roof]
  split
  · rename_i empty
    rw [geo.occurs] at empty
    contradiction
  · rename_i ids listed
    have equal : ids = geo.slots := Option.some.inj (listed.symm.trans geo.occurs)
    cases equal
    split
    · rename_i empty
      rw [pick] at empty
      contradiction
    · rename_i pair got
      have equal : pair = ⟨E,mp⟩ := Option.some.inj (got.symm.trans pick)
      cases equal
      split
      · rename_i empty
        rw [geo.move] at empty
        contradiction
      · rename_i c moved
        have equal : c = geo.child := Option.some.inj (moved.symm.trans geo.move)
        cases equal
        simp only [dite_eq_left geo.target,dite_eq_left geo.source,dite_eq_left geo.scope,
          dite_eq_left geo.checked,dite_eq_left chosen,dite_eq_left geo.size,dite_eq_left good]
        exact ⟨_,rfl⟩

#print axioms totalFocus
#print axioms totalWalk
#print axioms totalPull
#print axioms attachTotal
end StockLazyUnifiedPreparation
