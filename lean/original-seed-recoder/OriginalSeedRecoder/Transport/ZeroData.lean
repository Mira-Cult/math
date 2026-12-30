import OriginalSeedRecoder.Transport.ZeroRow
import OriginalSeedRecoder.Transport.OmegaChannels
namespace Aperture.PRA.Finite.Expr.Data
open Bridge Code Rows
open BoolCode (both either lt test no)
variable {M : Type} [Ops M] [Model M]

variable {K : Channels} {W : PR 1} {γ d x y t c l r a b p q g : M}

theorem Holds.proj (v : Holds K W γ d x y t c) : px c = x ∧ py c = y ∧ ty c = t := by
  obtain ⟨h,e,k,_⟩ := holdsIff.mp v
  exact ⟨h,e,k⟩
theorem Entries.proj (v : Entries K W γ d x y t c) : px c = x ∧ py c = y ∧ ty c = t := by
  obtain ⟨h,e,k,_⟩ := entriesIff.mp v
  exact ⟨h,e,k⟩
theorem Holds.val (v : Holds K W γ d x y t c) : Val K W γ d c :=
  (holdsIff.mp v).2.2.2
theorem Entries.env (v : Entries K W γ d x y t c) : Env K W γ d c :=
  (entriesIff.mp v).2.2.2
theorem Val.holds (v : Val K W γ d c) : Holds K W γ d (px c) (py c) (ty c) c :=
  holdsIff.mpr ⟨rfl,rfl,rfl,v⟩
theorem Env.entries (v : Env K W γ d c) : Entries K W γ d (px c) (py c) (ty c) c :=
  entriesIff.mpr ⟨rfl,rfl,rfl,v⟩

theorem nonempty (h : okN K W γ d c = O) : c ≠ Z := by
  intro e
  rw [okN,e,Recursor.leaf,show (recData K W).base = Z from rfl,zeroSym] at h
  exact Equations.nz _ h.symm

theorem valueAt (K : Channels) (W : PR 1) (γ d x y t m l r : M) :
    Holds K W γ d x y t (row Z x y t m l r) ↔
      (valid t ∧ height t ≤ₚ d ∧ t ≠ bot) ∧
        ValClaim K W γ d x y t (kOf m) (aOf m) (bOf m) (iOf m) (qOf m) l
          (Val K W γ d l) (Env K W γ d l) := by
  rw [holdsIff,Val,okN,row,Recursor.fork]
  dsimp only [recData]
  rw [lastE]
  simp only [last,px,py,ty,aux,mode,omega_quote,sym,tagTree,loTree,hiTree,
    dOf,namesOf,typesOf,ticketOf,outOf,scope,fstPair,sndPair,condZ,
    eq_self,true_and,permittedIff,valTestIff,BoolCode.both_iff,BoolCode.test_iff]
  rfl

theorem entriesAt (K : Channels) (W : PR 1) (γ d x y t m l r : M) :
    Entries K W γ d x y t (row O x y t m l r) ↔
      EnvClaim x y t m l r (Val K W γ d l) (Env K W γ d r) := by
  rw [entriesIff,Env,okN,row,Recursor.fork]
  dsimp only [recData]
  rw [lastE]
  simp only [last,px,py,ty,aux,mode,omega_quote,sym,tagTree,loTree,hiTree,
    dOf,namesOf,typesOf,ticketOf,outOf,scope,fstPair,sndPair,condNZ (show (O : M) ≠ Z from Equations.nz _),
    eq_self,true_and,envTestIff,BoolCode.both_iff,BoolCode.test_iff]
  rfl

theorem Holds.view (v : Holds K W γ d x y t c) :
    (valid t ∧ height t ≤ₚ d ∧ t ≠ bot) ∧
      ValClaim K W γ d x y t (kOf (aux c)) (aOf (aux c)) (bOf (aux c)) (iOf (aux c)) (qOf (aux c))
        (lo c) (Val K W γ d (lo c)) (Env K W γ d (lo c)) := by
  have e := rowDecode (nonempty v.val.2)
  rw [v.proj.1,v.proj.2.1,v.proj.2.2,v.val.1] at e
  exact (valueAt ..).mp (e.symm ▸ v : Holds K W γ d x y t (row Z x y t (aux c) (lo c) (hi c)))

theorem Holds.bound (v : Holds K W γ d x y t c) : height t ≤ₚ d := v.view.1.2.1
theorem Holds.validType (v : Holds K W γ d x y t c) : valid t := v.view.1.1
theorem Holds.nonBot (v : Holds K W γ d x y t c) : t ≠ bot := v.view.1.2.2

theorem Entries.view (v : Entries K W γ d x y t c) :
    (x = Z ∧ y = Z ∧ t = Z) ∨
    (x = Exec.prepend (px (lo c)) (px (hi c)) ∧ y = Exec.prepend (py (lo c)) (py (hi c)) ∧
      t = consN (ty (lo c)) (ty (hi c)) ∧
      Holds K W γ d (px (lo c)) (py (lo c)) (ty (lo c)) (lo c) ∧
      Entries K W γ d (px (hi c)) (py (hi c)) (ty (hi c)) (hi c)) := by
  have e := rowDecode (nonempty v.env.2)
  rw [v.proj.1,v.proj.2.1,v.proj.2.2,v.env.1] at e
  have h : Entries K W γ d x y t (row O x y t (aux c) (lo c) (hi c)) := by rw [e];exact v
  rcases (entriesAt ..).mp h with ⟨_,z⟩ | ⟨_,u,w,k,n,m⟩
  · exact .inl z
  · exact .inr ⟨u,w,k,n.holds,m.entries⟩

theorem Entries.nil (K : Channels) (W : PR 1) (γ d : M) : Entries K W γ d Z Z Z nilCert :=
  (entriesAt ..).mpr (.inl ⟨rfl,rfl,rfl,rfl⟩)

theorem Entries.cons (v : Holds K W γ d x y t l) (e : Entries K W γ d p q g r) :
    Entries K W γ d (Exec.prepend x p) (Exec.prepend y q) (consN t g) (consCert l r) := by
  obtain ⟨rfl,rfl,rfl,v'⟩ := holdsIff.mp v
  obtain ⟨rfl,rfl,rfl,e'⟩ := entriesIff.mp e
  exact (entriesAt ..).mpr (.inr ⟨rfl,rfl,rfl,rfl,v',e'⟩)

theorem Holds.guard {h m r u : M} (b : h ≤ₚ d) (v : moving h m r t u)
    (s : Holds actual W γ d x y t c) :
    Holds actual W γ d (Exec.guardBox h m r x) (Exec.guardBox h m r y) u (guardCert h m r u c) := by
  have a := movingOutput v
  have n : u ≠ bot := by
    intro j;rw [j] at v
    exact s.nonBot (movingIntoRigid v)
  obtain ⟨rfl,rfl,rfl,w⟩ := holdsIff.mp s
  refine (valueAt ..).mpr ⟨⟨a.1,leTrans a.2 b,n⟩,?_⟩
  simp only [kOf,aOf,bOf,iOf,qOf,mark,fstPair,sndPair]
  exact .inr (.inr (.inr (.inr (.inl ⟨rfl,w,rfl,rfl,b,actualMoves.mpr v⟩))))

#print axioms Holds.guard
#print axioms Entries.view
end Aperture.PRA.Finite.Expr.Data
