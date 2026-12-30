import StockSponsorPRADelayedMatrixOldCell
/-!
**Search terms** · induction | EqSubst | Rep.seek | first matching key | guard and slot selection
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
namespace StockSponsor.PRA.Delayed.Covariance
open Aperture.Bridge (PR)
open Aperture.PRA
open Anchored (mapAtM mapAt_length mapAt_lookup)
open StockModelOrderedCat (size size_cons size_zero)
open StockIndexedUnifiedPRScaffold (lookupPR)
open StockIndexedUnifiedPRRawPaintRows (mapVec)
open Static (Rep Pack code)
open Z3Source (SortTy Ctx)
open StockNatMatrixCov (GuardCell)
open Numeric (readName read_eval getD_val)
variable {M : Type} [Ops M] [Model M]
variable {X A B : Type} {u : X → Nat} {l : X → Static.Scope} {r : X → RichGentzen.Br}
variable {c : X → Ctx} {n : X → Nat}
attribute [local instance] Classical.propDecidable

open Linked (Keeps)
variable {gs : X → List GuardCell}

open Numeric
open RichGentzen (E)
open Roster (Visible)
variable {m n' : X → E} {t : X → SortTy}

def firstCell (x y D : M) :=
  pairN (basis x (size D ⊖ₚ lit 2)) (pairN (basis y (size D)) (lnHypM x y))

theorem first_ok (x y C : M) :
    CellOK (unpack x y C) x y (firstCell x y (unpack x y C)) := by
  let D := unpack x y C
  have e : memM (sPosM (eEqM x y)) D = O := memM_cons_tail (Closing.inside ..)
  simp only [CellOK,BasisOK,firstCell,basis,fstPair,sndPair]
  exact ⟨⟨trivial,.inl rfl,memM_cons_tail (memM_cons_tail (Closing.inside ..))⟩,
    ⟨trivial,.inl rfl,Closing.inside ..⟩,lineCheck_hyp e⟩

theorem low_cells (p : Rep u l) (q : Rep u c) (g : Rep u r) (x : Rep u m)
    (y : Rep u n') (z : M) :
    let D := unpack (at1 x.out.pr z) (at1 y.out.pr z) (at1 g.out.pr z)
    cells (at1 (low p q g x y).out.pr z) =
      consN (firstCell (at1 x.out.pr z) (at1 y.out.pr z) D)
        (at1 (p.Matrix_rosterCells q g).out.pr z) := by
  intro D
  let d := x.Provider_unpack y g
  let b := (x.StockNatMatrixCov_selfBasis (d.length.diff (Rep.K 2))).Cell_mk
    (y.StockNatMatrixCov_selfBasis d.length) (x.Line_hyp y)
  let a := b.cons (p.Matrix_rosterCells q g)
  have cell : cells (at1 (low p q g x y).out.pr z) = at1 a.out.pr z := by
    unfold low Rep.Matrix_change
    simp only [id,Rep.View_mk,cells]
    erw [Rep_pair_M,sndPair,Rep_pair_M,sndPair,Rep_pair_M,sndPair,Rep_pair_M,fstPair]
  rw [cell]
  let l := x.pair (x.pair ((d.length.diff (Rep.K 2)).pair x.Line_refl))
  let r := y.pair (y.pair (d.length.pair y.Line_refl))
  unfold a
  rw [Rep_cons_M]
  refine congrArg (fun t => consN t (at1 (p.Matrix_rosterCells q g).out.pr z)) ?_
  change at1 (l.pair (r.pair (x.Line_hyp y))).out.pr z = _
  simp only [l,r,d,Rep_pair_M,Rep.Line_refl,args1_M,diff_rep,length_at,unpack_val,
    Rep.Line_hyp,args2_M,Rep_K_M]
  rfl

theorem high_flag (p : Rep u l) (q : Rep u c) (h : Rep u t)
    (x : Rep u m) (y : Rep u n') (z : M) :
    F (at1 (high p q h x y).out.pr z) = O := by
  simp only [high,Rep.Matrix_beginSet,id,Rep.View_mk,Rep_pair_M,fstPair,Rep.Bool_true,Calc_K_M,lit_one]

def HasGuards (b c C : M) := ∀ s i, Visible c s i →
  memM (sPosM (Numeric.guard s (readName b s i))) C = O

theorem source_guards (s a b f c d : M) (src : Source 27 (rule s a b f) c d) :
    HasGuards d c (initial s a b f c d) := by
  intro t i fit
  have eq := (actual s a b f c d src.1 src.2.2.1).1
  unfold result at eq
  have stack := surface _ _ _ Z Z _ _ eq
  obtain ⟨bound,read⟩ := Roster.guard_hit (rule s a b f) c d t i fit
  obtain ⟨lt,e⟩ := stack.2.2.1 _ bound
  have mem := Anchored.original_membership lt
  rw [e,read] at mem
  exact mem

theorem initial_low (p : Rep u l) (q : Rep u c) (g : Rep u r) (x : Rep u m)
    (y : Rep u n') (z s i : M)
    (ok : HasGuards (at1 p.out.pr z) (at1 q.out.pr z) (at1 g.out.pr z))
    (fit : Visible (context (at1 q.out.pr z) Z) s i) :
    Low (at1 (low p q g x y).out.pr z)
      (unpack (at1 x.out.pr z) (at1 y.out.pr z) (at1 g.out.pr z)) s i := by
  intro _
  obtain ⟨l,r⟩ := low_views p q g x y z
  unfold lhs rhs
  constructor
  · intro zero
    subst s
    rw [low_cells p q g x y z,low,l,r]
    by_cases e : i = Z
    · rw [e,valAtM_cons_Z,held,held,Numeric.read_head,Numeric.read_head,size_cons]
      exact ⟨leSucc (leZ _),first_ok ..⟩
    rw [← pos e] at fit ⊢
    have old := Roster.older _ _ _ fit
    obtain ⟨k,h⟩ := roster_at p q g z _ old
    rw [size_cons,roster_size,valAtM_cons_S,h,held,held,Numeric.read_tail,Numeric.read_tail]
    refine ⟨leSucc old.2,self_ok _ ?_⟩
    iterate 4 apply memM_cons_tail
    have mem := ok _ _ old
    rwa [Numeric.guard,condZ] at mem
  intro nz
  rw [low,l,r,held,held,read_skip _ _ _ _ _ (Ne.symm nz),read_skip _ _ _ _ _ (Ne.symm nz)]
  refine ⟨rfl,?_⟩
  iterate 4 apply memM_cons_tail
  exact ok _ _ (Roster.inherited _ _ _ _ fit (Ne.symm nz))

theorem choose_low (p : Rep u l) (q : Rep u c) (h : Rep u t) (g : Rep u r)
    (x : Rep u m) (y : Rep u n') (z s i : M)
    (ok : HasGuards (at1 p.out.pr z) (at1 q.out.pr z) (at1 g.out.pr z))
    (fit : Visible (context (at1 q.out.pr z) (at1 h.out.pr z)) s i) :
    Low (choose p q h g x y z)
      (frame (at1 h.out.pr z) (at1 x.out.pr z) (at1 y.out.pr z) (at1 g.out.pr z)) s i := by
  unfold choose frame
  by_cases e : at1 h.out.pr z = Z
  · rw [ite_eq_left e,ite_eq_left e]
    rw [e] at fit
    exact initial_low _ _ _ _ _ _ _ _ ok fit
  rw [ite_eq_right e]
  intro bad
  rw [high_flag] at bad
  exact False.elim (oneNeZero bad)

open StockModelSourceGrammar (Parsed)

theorem low_start (s a b f c d : M) (src : Source 27 (rule s a b f) c d)
    (t i : M) (fit : Visible (context c s) t i) :
    Low (viewAt (requestAt (rule s a b f) c d))
      (frame s (term a d) (term b d) (initial s a b f c d)) t i := by
  have aux {X : Type} {u : X → Nat} {l : X → Static.Scope} {c' : X → Ctx} {s' : X → SortTy}
      {g : X → RichGentzen.Br} {m n' : X → E}
      (p : Rep u l) (q : Rep u c') (h : Rep u s') (r : Rep u g)
      (x : Rep u m) (y : Rep u n') (z : M)
      (eq : at1 p.out.pr z = d ∧ at1 q.out.pr z = c ∧ at1 h.out.pr z = s ∧
        at1 r.out.pr z = initial s a b f c d ∧ at1 x.out.pr z = term a d ∧ at1 y.out.pr z = term b d) :
      Low (choose p q h r x y z) (frame s (term a d) (term b d) (initial s a b f c d)) t i := by
    obtain ⟨e1,e2,e3,e4,e5,e6⟩ := eq
    have start := choose_low p q h r x y z t i
    rw [e1,e2,e3,e4,e5,e6] at start
    exact start (source_guards _ _ _ _ _ _ src) fit
  unfold viewAt
  apply aux
  simp only [Rep.Request_target,Rep.Request_context,Rep.Scope_trace,Rep_first_M,Rep_second_M,
    Rep.requestFields,Rep_extract_M,Rep_ofInput_M,requestAt,reqM,fstPair,sndPair,rule,
    fieldM_node4_1,fieldM_node4_2,fieldM_node4_3,term_eval,initial,and_self]

theorem low_inventory : Inventory (Low (M:=M)) where
  test := low_test
  start _ _ _ _ _ _ _ _ _ src _ ht _ hi := low_start _ _ _ _ _ _ src _ _ ⟨ht,hi⟩
  push _ _ _ _ _ h k := low_push h k
  flip f _ _ _ _ h := low_flip f h
  here _ _ _ _ _ h := low_here _ h
  later _ _ _ _ _ _ _ _ h := low_later _ _ _ h

#print axioms low_inventory
end StockSponsor.PRA.Delayed.Covariance
