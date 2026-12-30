import StockSponsorPRADelayedMatrixHighData
/-!
**Search terms** · EqSubst | Rep.seek | first matching key | set slot initialization | flatMap | ordered keys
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


theorem choose_high (p : Rep u l) (q : Rep u c) (h : Rep u t) (g : Rep u r)
    (x : Rep u m) (y : Rep u n') (z s i : M)
    (ok : HasGuards (at1 p.out.pr z) (at1 q.out.pr z) (at1 g.out.pr z))
    (issued : memM (sPosM (eqAt (at1 h.out.pr z) (at1 x.out.pr z) (at1 y.out.pr z)))
      (at1 g.out.pr z) = O)
    (fit : Visible (context (at1 q.out.pr z) (at1 h.out.pr z)) s i) :
    High (choose p q h g x y z)
      (frame (at1 h.out.pr z) (at1 x.out.pr z) (at1 y.out.pr z) (at1 g.out.pr z)) s i := by
  unfold choose frame
  by_cases e : at1 h.out.pr z = Z
  · rw [ite_eq_left e]; intro bad; exact False.elim (bad (low_mode ..))
  rw [ite_eq_right e,ite_eq_right e]
  let j := Aperture.PRA.P (at1 h.out.pr z)
  have eq : at1 h.out.pr z = S j := (pos e).symm
  rw [eq] at fit issued
  obtain ⟨l,r⟩ := high_views p q h x y z j eq
  obtain ⟨n,b⟩ := high_data p q h x y z j eq
  intro _
  unfold lhs rhs
  rw [n,b,high,l,r]
  constructor
  · intro u
    subst s
    have old := Roster.inherited _ _ _ _ fit (Equations.nz _)
    rw [held,held,read_skip _ _ _ _ _ (Equations.nz _),read_skip _ _ _ _ _ (Equations.nz _)]
    obtain ⟨lt,a⟩ := values_at p q z i old
    exact ⟨rfl,lt,a,ok _ _ old⟩
  intro nz
  have below := SetRefl.below_val _ _ _ eq
  by_cases u : S j = s
  · subst s
    by_cases v : i = Z
    · rw [v,held,held,Numeric.read_head,Numeric.read_head]
      simp only [desc,found,seek_cons,key,fstPair,sndPair,ite_true,predS]
      exact ⟨Equations.nz _,direct issued⟩
    rw [← pos v] at fit ⊢
    have h' := prior_set p q h.Static_below z j (S j) _ (at1 x.out.pr z) (at1 y.out.pr z)
      _ below nz (Roster.older _ _ _ fit) ok
    rw [ite_eq_left rfl] at h'
    rw [held,held,Numeric.read_tail,Numeric.read_tail]
    exact h'
  rw [held,held,read_skip _ _ _ _ _ u,read_skip _ _ _ _ _ u]
  have h' := prior_set p q h.Static_below z j s i (at1 x.out.pr z) (at1 y.out.pr z)
    _ below nz (Roster.inherited _ _ _ _ fit u) ok
  rw [ite_eq_right u] at h'
  exact h'

open StockModelSourceGrammar (Parsed)

theorem high_start (s a b f c d : M) (pa : Parsed .term a) (pb : Parsed .term b)
    (pf : Parsed .formula f) (src : Source 27 (rule s a b f) c d)
    (t i : M) (fit : Visible (context c s) t i) :
    High (viewAt (requestAt (rule s a b f) c d))
      (frame s (term a d) (term b d) (initial s a b f c d)) t i := by
  have aux {X : Type} {u : X → Nat} {l : X → Static.Scope} {c' : X → Ctx} {s' : X → SortTy}
      {g : X → RichGentzen.Br} {m n' : X → E}
      (p : Rep u l) (q : Rep u c') (h : Rep u s') (r : Rep u g)
      (x : Rep u m) (y : Rep u n') (z : M)
      (eq : at1 p.out.pr z = d ∧ at1 q.out.pr z = c ∧ at1 h.out.pr z = s ∧
        at1 r.out.pr z = initial s a b f c d ∧ at1 x.out.pr z = term a d ∧ at1 y.out.pr z = term b d) :
      High (choose p q h r x y z) (frame s (term a d) (term b d) (initial s a b f c d)) t i := by
    obtain ⟨e1,e2,e3,e4,e5,e6⟩ := eq
    have start := choose_high p q h r x y z t i
    rw [e1,e2,e3,e4,e5,e6] at start
    exact start (source_guards _ _ _ _ _ _ src) (owns _ _ _ _ _ _ pa pb pf src).2.1 fit
  unfold viewAt
  apply aux
  simp only [Rep.Request_target,Rep.Request_context,Rep.Scope_trace,Rep_first_M,Rep_second_M,
    Rep.requestFields,Rep_extract_M,Rep_ofInput_M,requestAt,reqM,fstPair,sndPair,rule,
    fieldM_node4_1,fieldM_node4_2,fieldM_node4_3,term_eval,initial,and_self]

theorem high_inventory : Inventory (High (M:=M)) where
  test := high_test
  start _ _ _ _ _ _ pa pb pf src _ ht _ hi := high_start _ _ _ _ _ _ pa pb pf src _ _ ⟨ht,hi⟩
  push _ _ _ _ _ h k := high_push h k
  flip f _ _ _ _ h := high_flip f h
  here _ _ _ _ _ h := high_here _ h
  later _ _ _ _ _ _ _ _ h := high_later _ _ _ h

#print axioms high_inventory
end StockSponsor.PRA.Delayed.Covariance
