import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.ZeroData
namespace Aperture.PRA.Finite.Expr.Data
open Bridge Code Rows
open BoolCode (both either lt test no)
variable {M : Type} [Ops M] [Model M]

variable {γ d x y t c l r a b p q g h m i z w : M}

theorem rigidArrow (j a b : M) : rigid j ≠ arrow a b := by
  intro e
  have q := congrArg (fun x => F (head x)) e
  simp only [rigid,arrow,tagTree,tagAt,fstPair] at q
  exact (by decide : (3:Nat) ≠ 1) (Exec.litInjective _ _ q)
theorem rigidUni (j a : M) : rigid j ≠ uni a := by
  intro e
  have q := congrArg (fun x => F (head x)) e
  simp only [rigid,uni,tagTree,tagAt,fstPair] at q
  exact (by decide : (3:Nat) ≠ 1) (Exec.litInjective _ _ q)
theorem rigidTag (j c i a : M) : rigid j ≠ tagged c i a := by
  intro e
  have q := congrArg (fun x => F (head x)) e
  simp only [rigid,tagged,tagTree,tagAt,fstPair] at q
  exact (by decide : (3:Nat) ≠ 4) (Exec.litInjective _ _ q)
theorem tagArrow (c i a b k : M) : tagged c i a ≠ arrow b k := by
  intro e
  have q := congrArg (fun x => F (head x)) e
  simp only [tagged,arrow,tagTree,tagAt,fstPair] at q
  exact (by decide : (4:Nat) ≠ 1) (Exec.litInjective _ _ q)
theorem tagUni (c i a b : M) : tagged c i a ≠ uni b := by
  intro e
  have q := congrArg (fun x => F (head x)) e
  simp only [tagged,uni,tagTree,tagAt,fstPair] at q
  exact (by decide : (4:Nat) ≠ 1) (Exec.litInjective _ _ q)
theorem arrowUni (a b i : M) : arrow a b ≠ uni i := by
  intro e
  have q := congrArg (fun x => G (head x)) e
  simp only [uni,arrow,tagTree,tagAt,sndPair] at q
  exact Equations.nz _ q.symm

theorem Holds.dot (γ d : M) : Holds actual W γ d Exec.dot Exec.dot token tokenCert := by
  refine (valueAt ..).mpr ⟨⟨mobileRigid ..,?_,?_⟩,?_⟩
  · rw [token,heightRigid];exact leZ _
  · intro e
    have v := congrArg (fun x => data (lo x)) e
    simp only [token,bot,rigid,loTree,dataNumber] at v
    exact Equations.nz _ v
  · simp only [kOf,aOf,bOf,iOf,qOf,mark,fstPair,sndPair]
    exact .inl ⟨rfl,rfl,rfl,rfl⟩

theorem Holds.tag (c z : M) (v : Holds actual W γ d x y t l)
    (k : read a t) (u : Exec.Saved x) (w : Exec.Saved y) :
    Holds actual W γ d (Exec.tagged c z x) (Exec.tagged c z y)
      (tagged c z a) (tagCert c z a l) := by
  obtain ⟨rfl,rfl,rfl,v'⟩ := holdsIff.mp v
  refine (valueAt ..).mpr ⟨⟨(mobileTagged ..).mpr (.inr (Equations.nz _)),?_,Ne.symm (rigidTag (number Z) c z a)⟩,?_⟩
  · rw [heightTagged];exact leZ _
  · simp only [kOf,aOf,bOf,iOf,qOf,mark,fstPair,sndPair]
    exact .inr (.inl ⟨rfl,v',rfl,rfl,rfl,k,u,w⟩)

theorem Holds.closA (env : Entries actual W γ d x y g l) (body : BodyOK W γ p)
    (ne : Neat g) (va : valid a) (vb : valid b) (ha : height a <ₚ d) (hb : height b <ₚ d)
    (pr : Typed actual d (consN O Z) (consN a (weak g)) p b q) :
    Holds actual W γ d (closure p x) (closure (F p) y) (arrow a b) (funCert p a b q l) := by
  obtain ⟨rfl,rfl,rfl,e⟩ := entriesIff.mp env
  refine (valueAt ..).mpr ⟨⟨(mobileArrow ..).mpr ⟨va,vb⟩,?_,Ne.symm (rigidArrow (number Z) a b)⟩,?_⟩
  · rw [heightArrow];exact supLt.mpr ⟨ha,hb⟩
  · simp only [kOf,aOf,bOf,iOf,qOf,mark,fstPair,sndPair]
    exact .inr (.inr (.inl ⟨rfl,e,rfl,rfl,rfl,ne,pr,body⟩))

theorem Holds.closU (env : Entries actual W γ d x y g l) (body : BodyOK W γ p)
    (ne : Neat g) (mo : Movable g) (va : valid a) (ha : height a <ₚ d)
    (pr : Typed actual d (consN Z Z) (lift (weak g)) p a q) :
    Holds actual W γ d (closure p x) (closure (F p) y) (uni a) (nameCert p a q l) := by
  obtain ⟨rfl,rfl,rfl,e⟩ := entriesIff.mp env
  refine (valueAt ..).mpr ⟨⟨(mobileUni ..).mpr va,?_,Ne.symm (rigidUni (number Z) a)⟩,?_⟩
  · rw [heightUni];exact ha
  · simp only [kOf,aOf,bOf,iOf,qOf,mark,fstPair,sndPair]
    exact .inr (.inr (.inr (.inl ⟨rfl,e,rfl,rfl,rfl,ne,mo,pr,body⟩)))

def protectedCert (d c : M) := guardCert d (Exec.shift Z) Z (ty c) c
theorem Holds.install (v : Holds actual W γ d x y t c) :
    Holds actual W γ d (Exec.protect d x) (Exec.protect d y) t (protectedCert d c) := by
  rw [Exec.protectEq,Exec.protectEq,protectedCert,v.proj.2.2]
  exact Holds.guard (leR d) (movingId v.validType v.bound Z) v


declare_model_quote qZProtectedCert for protectedCert [a, b] unfolding [protectedCert, Exec.shift]



theorem arrEq {w : M} (j : wt w = lit 2) : w = arrTicket (F w) (F (wd w)) (G (wd w)) := by
  rw [arrTicket,pair_decode,← j,wt,wd,pair_decode,pair_decode]
theorem boxEq {w : M} (j : wt w = lit 3) : w = boxTicket (F w) (wd w) := by
  rw [boxTicket,← j,wt,wd,pair_decode,pair_decode]

theorem arrowOut {u : M} (j : wt w = lit 2) (v : card d w z r t u) :
    u = arrow (lo u) (hi u) := by
  rw [arrEq j] at v
  exact ((cardArr ..).mp v).2.2.2.2.1
theorem boxOut {u : M} (j : wt w = lit 3) (v : card d w z r t u) :
    u = uni (lo u) := by
  rw [boxEq j] at v
  exact ((cardBox ..).mp v).2.2.2.1

theorem Holds.wrapA {u : M} (j : wt w = lit 2) (v : Holds actual W γ d x y t l)
    (wr : card d w z r t u) (ok : WireOK W γ w) :
    Holds actual W γ d (wrappedA (F (wd w)) (G (wd w)) z r x)
      (wrappedA (P (F w)) (P (F w)) z r y) u (arrCert w z r u l) := by
  have bound := cardBound wr
  obtain ⟨rfl,rfl,rfl,k⟩ := holdsIff.mp v
  refine (valueAt ..).mpr ⟨⟨bound.2.1,bound.2.2.2,?_⟩,?_⟩
  · rw [arrowOut j wr]
    exact Ne.symm (rigidArrow (number Z) _ _)
  · simp only [kOf,aOf,bOf,iOf,qOf,mark,fstPair,sndPair]
    exact .inr (.inr (.inr (.inr (.inr (.inl ⟨rfl,k,rfl,rfl,j,actualWires.mpr wr,ok⟩)))))

theorem Holds.wrapU {u : M} (j : wt w = lit 3) (v : Holds actual W γ d x y t l)
    (wr : card d w z r t u) (ok : WireOK W γ w) :
    Holds actual W γ d (wrappedU (wd w) z r x)
      (wrappedU (P (F w)) z r y) u (uniCert w z r u l) := by
  have bound := cardBound wr
  obtain ⟨rfl,rfl,rfl,k⟩ := holdsIff.mp v
  refine (valueAt ..).mpr ⟨⟨bound.2.1,bound.2.2.2,?_⟩,?_⟩
  · rw [boxOut j wr]
    exact Ne.symm (rigidUni (number Z) _)
  · simp only [kOf,aOf,bOf,iOf,qOf,mark,fstPair,sndPair]
    exact .inr (.inr (.inr (.inr (.inr (.inr ⟨rfl,k,rfl,rfl,j,actualWires.mpr wr,ok⟩)))))

#print axioms Holds.closU
#print axioms Holds.install
#print axioms Holds.wrapA
end Aperture.PRA.Finite.Expr.Data
