import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.ZeroBox

/-! The cached atom of a tagged value is justified by the actual
subcertificate below all guards. The traversal for recovering it
is primitive recursive on the certificate, not an unbounded search. -/
namespace Aperture.PRA.Finite.Expr.Data
open Bridge Code Rows
open BoolCode (both either lt test no)
variable {M : Type} [Ops M] [Model M]

open Exec (eqv eqvHit eqvMiss)

def kind (c : M) := kOf (aux c)
def below (u : M) := eqv (kind (F (F u))) (lit 4) (F (G u)) (lo (F (F u)))
def unwrap : Recursor := ⟨Z,Z,Z,below sym⟩
def payload (c : M) := unwrap.go c Z
def atomN (x c z t : M) := both (test (G x) (Exec.summary c z t)) (savedN t)
theorem atomN_iff (x c z t : M) : atomN x c z t = O ↔ Exec.Atom x c z t := by
  simp only [atomN,Exec.Atom,BoolCode.both_iff,BoolCode.test_iff,saved_iff]


declare_model_quote qZPayload for payload [a]

declare_model_quote qZAtomN for atomN [a, b, c, d]

declare_model_quote qZKind for kind [a]


variable {γ d x y t c l r a b p q g h m i z w : M}
theorem payloadEq (v : c ≠ Z) :
    payload c = eqv (kind c) (lit 4) (payload (lo c)) (lo c) := by
  have j := unwrap.fork (head c) (lo c) (hi c) Z
  rw [tree_decode v] at j
  rw [payload,j]
  simp only [unwrap,below,sym,omega_quote,fstPair,sndPair]
  rfl

theorem tagInj {c i a e z b : M} (w : tagged c i a = tagged e z b) :
    c = e ∧ i = z ∧ a = b := by
  have x := congrArg colour w
  have y := congrArg age w
  have q := congrArg lo w
  rw [colourTag,colourTag] at x
  rw [ageTag,ageTag] at y
  rw [tagged,tagged,loTree,loTree] at q
  exact ⟨x,y,q⟩

def taggedAt (γ d c b z a : M) :=
  let l := payload c
  Exec.Atom (px c) b z (px l) ∧ Exec.Atom (py c) b z (py l) ∧
    read a (ty l) ∧ Val actual W γ d l

def payloadTest (γ d c : M) :=
  let t := ty c
  let b := colour t
  let z := age t
  let a := lo t
  let l := payload c
  either (no ((instanceOf actual W).holdN γ d (px c) (py c) (tagged b z a) c))
    (both (atomN (px c) b z (px l)) (both (atomN (py c) b z (py l))
      (both (readN a (ty l)) (both (test (mode l) Z) (okN actual W γ d l)))))

theorem ptest {γ d c : M} : payloadTest γ d c = O ↔
    (Holds actual W γ d (px c) (py c) (tagged (colour (ty c)) (age (ty c)) (lo (ty c))) c →
    taggedAt γ d c (colour (ty c)) (age (ty c)) (lo (ty c))) := by
  simp only [payloadTest,BoolCode.either_iff,BoolCode.no_iff,BoolCode.both_iff,BoolCode.test_iff,
    atomN_iff,read_iff,Val,taggedAt,Holds,Runtime.Holds]
  exact ⟨fun e h => e.resolve_left (fun n => n h),fun e =>
    Classical.or_iff_not_imp_left.mpr (fun k => e (Classical.byContradiction k))⟩

theorem ptestAt (ok : payloadTest γ d c = O)
    (v : Holds actual W γ d x y (tagged b z a) c) :
    taggedAt γ d c b z a := by
  have h := ptest.mp ok
  rw [v.proj.2.2,colourTag,ageTag,v.proj.1,v.proj.2.1] at h
  have l : lo (tagged b z a) = a := loTree ..
  rw [l] at h
  exact h v

theorem atomStep (v : Holds actual W γ d (px c) (py c) (tagged b z a) c)
    (prev : payloadTest γ d (lo c) = O) : taggedAt γ d c b z a := by
  have u := payloadEq (nonempty v.val.2)
  rcases v.view.2 with ⟨_,_,_,e⟩ | ⟨j,m,k,n,p,q,e,f⟩ | ⟨_,_,_,_,e,_⟩ |
      ⟨_,_,_,_,e,_⟩ | ⟨j,m,k,n,_,h⟩ | ⟨_,_,_,_,j,h,_⟩ | ⟨_,_,_,_,j,h,_⟩
  · exact False.elim (rigidTag _ _ _ _ e.symm)
  · have g := tagInj p
    rw [← g.1,← g.2.1] at k n
    rw [← g.2.2] at q
    rw [kind,j,eqvMiss _ _ (fun p => (by decide : (1:Nat) ≠ 4) (Exec.litInjective _ _ p))] at u
    unfold taggedAt
    dsimp only
    rw [u,k,n]
    exact ⟨Exec.Atom.tagged _ _ e,Exec.Atom.tagged _ _ f,q,m⟩
  · exact False.elim (tagArrow _ _ _ _ _ e)
  · exact False.elim (tagUni _ _ _ _ e)
  · obtain ⟨eq,lifted⟩ := movingIntoTag (actualMoves.mp h)
    have s := m.holds
    rw [eq] at s
    obtain ⟨d1,d2,d3,d4⟩ := ptestAt prev s
    rw [kind,j,eqvHit _ _ rfl] at u
    unfold taggedAt;dsimp only
    rw [u,k,n]
    exact ⟨d1.guard _ (linkedToGuard lifted),d2.guard _ (linkedToGuard lifted),d3,d4⟩
  · exact False.elim (tagArrow _ _ _ _ _ (arrowOut j (actualWires.mp h)))
  · exact False.elim (tagUni _ _ _ _ (boxOut j (actualWires.mp h)))

theorem payloadChecked (γ d c : M) : payloadTest γ d c = O := by
  suffices q : ∀ z e : M, payloadTest (F e) (G e) z = O by
    simpa only [fstPair,sndPair] using q c (pairN γ d)
  intro z e
  refine byNodes (fun z e => payloadTest (F e) (G e) z = O)
    ⟨payloadTest (F (G sym)) (G (G sym)) (F sym),?_⟩ (fun _ u => u) (fun _ u => u)
    (by cert_matrix) (by cert_matrix) ?_ ?_ z e
  · intro y;simp only [payloadTest,okN,sym,omega_quote]
  · intro u;apply ptest.mpr
    intro v;exact False.elim (nonempty v.val.2 rfl)
  · intro n l r j hl _
    apply ptest.mpr
    intro v;apply atomStep v
    rw [loTree];exact hl

theorem Holds.atomic (e : Holds actual W γ d x y (tagged b z a) c)
    (k : read a t) :
    Exec.Atom x b z (px (payload c)) ∧ Exec.Atom y b z (py (payload c)) ∧
      Holds actual W γ d (px (payload c)) (py (payload c)) t (payload c) := by
  obtain ⟨u,v,h,l⟩ := ptestAt (payloadChecked ..) e
  rw [e.proj.1] at u
  rw [e.proj.2.1] at v
  have eq := h.2.trans k.2.symm
  exact ⟨u,v,eq ▸ l.holds⟩

#print axioms Holds.atomic
end Aperture.PRA.Finite.Expr.Data
