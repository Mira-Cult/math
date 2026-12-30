import StockSponsorPRADelayedMatrixStored
/-!
**Search terms** · EqSubst | QF invariant | stored scope entries | stable operand lookup
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
namespace StockSponsor.PRA.Delayed.Covariance
open Aperture.PRA
open StockD4NominalSourceLegal (nominalScope cons_iff)
open StockModelOrderedCat (size size_cons size_zero)
open StockPairRaw (cons_eta)
open Numeric
variable {M : Type} [Ops M] [Model M]

def Clean (v : M) := Stored (lscope v) ∧ Stored (rscope v)
def Scopes (w : M) := Clean (V w)

theorem scopes_qf : QF (Scopes (M:=M)) :=
  .conj (qfAt stored_qf l_term) (qfAt stored_qf r_term)

theorem clean_job (f v C : M) : Scopes (job f v C) ↔ Clean v := by
  rw [Scopes,V,job,sndPair,fstPair]

theorem clean_reads (f v C : M) (h : Scopes (job f v C)) :
    StableScope (lscope v) ∧ StableScope (rscope v) := by
  rw [clean_job] at h
  exact ⟨fun s i => stored_read _ s i h.1,fun s i => stored_read _ s i h.2⟩

theorem clean_reverse (f v C : M) (h : Clean v) : Clean (reverse f v C) := by
  simp only [Clean,reverse,rev,view,lscope,rscope,fstPair,sndPair]
  exact ⟨h.2,h.1⟩

theorem clean_extend (v s C H i : M) (h : Clean v) :
    Clean (extend v s (issued s C) H i) := by
  have st : Stable (issued s C) := ⟨safe_p ..,lift_p ..⟩
  simp only [Clean,extend,view,lscope,rscope,fstPair,sndPair,stored_cons]
  exact ⟨⟨st,h.1⟩,st,h.2⟩

theorem scopes_seed : Seed (Scopes (M:=M)) := by
  intro s a b f c d pa pb _ src _
  rw [clean_job]
  let C := initial s a b f c d
  change Clean (viewAt (pairN (reqM d c C) (rule s a b f)))
  obtain ⟨l,r⟩ := starts s a b f c d C
  rw [Clean,l,r,stored_cons,stored_cons]
  have hd := src.2.2.2.2
  exact ⟨⟨stable_term _ _ pa hd,stored_nominal d hd⟩,stable_term _ _ pb hd,stored_nominal d hd⟩

structure Preserved (I : M → Prop) : Prop where
  qf : QF I
  seed : Seed I
  neg : ∀ f v C, I (job (node1M 3 f) v C) → I (negJob f v C)
  imp : ∀ f g v C, I (job (node2M 4 f g) v C) → I (impLeft f g v C) ∧ I (impRight f g v C)
  conj : ∀ f g v C, I (job (node2M 5 f g) v C) → I (conjLeft f g v C) ∧ I (conjRight f g v C)
  disj : ∀ f g v C, I (job (node2M 6 f g) v C) → I (disjLeft f g v C) ∧ I (disjRight f g v C)
  all : ∀ s f v C, I (job (node2M 7 s f) v C) → I (allJob s f v C)
  ex : ∀ s f v C, I (job (node2M 8 s f) v C) → I (exJob s f v C)

/-- Every recursive call preserves the scope part of the invariant.
The two atomic tests still require the positional data and source typing. -/
theorem scope_rules : Preserved (Scopes (M:=M)) where
  qf := scopes_qf
  seed := scopes_seed
  neg f v C h := by
    rw [negJob,clean_job]
    exact clean_reverse _ _ _ ((clean_job ..).mp h)
  imp f g v C h := by
    rw [impLeft,impRight,clean_job,clean_job]
    rw [clean_job] at h
    exact ⟨clean_reverse _ _ _ h,h⟩
  conj f g v C h := by
    rw [conjLeft,conjRight,clean_job,clean_job]
    rw [clean_job] at h
    exact ⟨h,h⟩
  disj f g v C h := by
    rw [disjLeft,disjRight,clean_job,clean_job]
    rw [clean_job] at h
    exact ⟨h,h⟩
  all s f v C h := by
    simp only [allJob,clean_job]
    exact clean_extend _ _ _ _ _ ((clean_job ..).mp h)
  ex s f v C h := by
    simp only [exJob,clean_job]
    exact clean_extend _ _ _ _ _ ((clean_job ..).mp h)

omit [Model M] in
theorem Preserved.both {I J : M → Prop} (h : Preserved I) (k : Preserved J) :
    Preserved (fun w => I w ∧ J w) where
  qf := .conj h.qf k.qf
  seed s a b f c d x y z t u := ⟨h.seed s a b f c d x y z t u,k.seed s a b f c d x y z t u⟩
  neg a v C r := ⟨h.neg a v C r.1,k.neg a v C r.2⟩
  imp a b v C r := by
    obtain ⟨l,m⟩ := h.imp a b v C r.1
    obtain ⟨n,p⟩ := k.imp a b v C r.2
    exact ⟨⟨l,n⟩,m,p⟩
  conj a b v C r := by
    obtain ⟨l,m⟩ := h.conj a b v C r.1
    obtain ⟨n,p⟩ := k.conj a b v C r.2
    exact ⟨⟨l,n⟩,m,p⟩
  disj a b v C r := by
    obtain ⟨l,m⟩ := h.disj a b v C r.1
    obtain ⟨n,p⟩ := k.disj a b v C r.2
    exact ⟨⟨l,n⟩,m,p⟩
  all s a v C r := ⟨h.all s a v C r.1,k.all s a v C r.2⟩
  ex s a v C r := ⟨h.ex s a v C r.1,k.ex s a v C r.2⟩

theorem Preserved.check {I : M → Prop} (h : Preserved I)
    (eq : Atomic (fun w => Scopes w ∧ I w) 1)
    (mem : Atomic (fun w => Scopes w ∧ I w) 2) :
    TreeSound (M:=M) 27 Static.Provider.make4.out.pr := by
  have k := scope_rules.both h
  exact substitution ⟨k.qf,fun f v C r => clean_reads f v C r.1,eq,mem,
    k.neg,k.imp,k.conj,k.disj,k.all,k.ex⟩ k.seed

#print axioms Preserved.check
#print axioms scopes_seed
#print axioms scope_rules
end StockSponsor.PRA.Delayed.Covariance
