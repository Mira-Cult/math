import GradedClocks.Realization.ParametricKappa

/-! The outside port is used both at the terminal and at a numerical
request. Preserve both uses through every binder and close the build
proof by induction on the given typing derivation. -/
namespace Aperture.Graded.ParametricLive
open Aperture.Graded.Raw
open Aperture.Graded.ParametricRealize (ModeRuntime modeErase ModeProg Runtime Demand At Arr All Closed Wraps Maps Cast Saved Payload Slot)
open Aperture.Tier (Ty Obj Rename lift under bump rename lower raised localCut operand argOperand inst)
open Aperture.Tier.Factor (Cut)
open Aperture.Tier.Scan (ht)

variable {ι : Type} {g d i R j k c z : Nat} {b : ModeRuntime ι g d} {m n : Link} {a u v : Ty}
  {A B C D : Demand ι g} {G H L : Store ι g} {S T U : View ι g k}
open Aperture.Pure (extend)
open Aperture.Tier (Deriv)
open Aperture.Tier.Factor (P run beta factor kappa mark)
open Aperture.Tier.Scan (Req height)
open Aperture.Graded.ParametricRealize (Num Ground Admin gate atomWrap selfWrap terminal Shows)
open Aperture.Graded.ParametricRealize.Mode (Builds variableOK lamOK feedOK genOK openOK)
variable {Γ : List Ty} {ρ : Pure.Env} {l : List (Box ι (Stencil g))} {r : Nat → Nat}
  {t : Pure.T} {f : P}

def AskAt (b : ModeRuntime ι g d) (G : Store ι g) (y : Box ι (Stencil g)) :=
  ∀ n x, Arr b.toRuntime (Num b.toRuntime) (interp b.toRuntime .ground G) n x →
    Admin b.toRuntime x (.call y) (interp b.toRuntime .ground G (.q n))

theorem numDuo (m : Link) : Duo m 3 (Num b.toRuntime) (Num b.toRuntime) := by
  apply duoAll (i:=2)
  intro X
  have k : Duo (.lift none m) 0 (ParametricRealize.X X) (ParametricRealize.X X) :=
    duoAtom (here _ _) (by simp)
  exact Duo.arr (Duo.arr k k) (Duo.arr k k)

theorem askMap (key : Key m 0 G.root H.root) (le : 5 ≤ d)
    {y : Box ι (Stencil g)} (p : AskAt b G y) :
    AskAt b H (.guard d m false y) := by
  cases d with
  | zero => omega
  | succ d =>
    have q : Duo m 0 (interp b.toRuntime .ground G) (interp b.toRuntime .ground H) := duoAtom key (by simp)
    intro n x hx k t post
    apply Shows.privateStep rfl
    have f := Duo.arr (b:=b.toRuntime) (numDuo (b:=b) m) q (s:=d) (by omega)
    apply p n _ (f.2 _ _ hx) (.transport d m false::k) t
    intro v hv
    exact .privateStep rfl (post _ ((q (Nat.zero_le d)).1 _ _ hv))

theorem askWrap (le : 5 ≤ d) {y : Box ι (Stencil g)} (g : AskAt b G y) :
    AskAt b G (wrap d y) :=
  askMap (m := .shift 0) (by simp [Key,Link.get]) le g

structure Outside (b : ModeRuntime ι g d) (G : Store ι g) (l : List (Box ι (Stencil g))) (i : Nat) : Prop where
  live : ∃ y, l[i]? = some y ∧ interp b.toRuntime .ground G .z y ∧ AskAt b G y

theorem Outside.next {m : Nat} (v : Key (.shift 1) 0 G.root H.root) (le : 5 ≤ d) (h : Outside b G l m) :
    Outside b H (ParametricRealize.raised d l) m := by
  obtain ⟨y,eq,z,ask⟩ := h.live
  exact ⟨_,by simp [ParametricRealize.raised,eq],(duoAtom (A:=Payload b.toRuntime) v (by simp) (s:=d) (Nat.zero_le _)).1 _ _ z,
    askMap v le ask⟩

theorem Outside.begin (b : ModeRuntime ι g d) (G : Store ι g) (e : G.root = 0) (le : 5 ≤ d) :
    Outside b G [wrap d .dot] 0 := by
  have eq : interp b.toRuntime .ground G = ParametricRealize.Ground b.toRuntime := by rw [interp,e]; rfl
  refine ⟨_,rfl,?_,askWrap le ?_⟩
  · rw [eq]; exact selfWrap (A := ParametricRealize.Ground b.toRuntime) atomWrap (Nat.zero_le _) terminal
  · unfold AskAt
    rw [eq]
    intro n f hf k t post
    exact .privateStep rfl (post _ (selfWrap (A := ParametricRealize.Ground b.toRuntime) atomWrap (Nat.zero_le _)
      (gate (by omega) hf)))

theorem emitQ (le : 5 ≤ d) (h : Outside b G l i)
    {p : ModeProg g} {m : Pure.T} (g : Builds b l p (Arr b.toRuntime (Num b.toRuntime) (interp b.toRuntime .ground G) m)) :
    Builds b l (.feed (.var i) p) (interp b.toRuntime .ground G (.q m)) := by
  obtain ⟨v,ev,_,av⟩ := h.live
  intro plan matchP x k t post
  obtain ⟨c,e,sel,mc,me⟩ := b.feedSel matchP
  apply Shows.privateStep rfl
  simp only [step,Runtime.rules,sel]
  apply variableOK (b:=b) (Q := AskAt b G) ev av c mc
  intro y hy
  apply Shows.privateStep rfl
  apply g e me
  intro u hu
  exact askWrap le hy _ _ hu k t post

theorem numeral (G : Store ι g) : interp b.toRuntime Tier.N G = Num b.toRuntime := by
  simp only [Tier.N,interp,plus,bind0,atRole,Nat.add_zero]; rfl

theorem Outside.bind (h : Outside b G l i) (v : Box ι (Stencil g)) : Outside b G (v::l) (i+1) :=
  ⟨h.live⟩

theorem Outside.gen (h : Outside b G l i) (le : 5 ≤ d) (s : Valid 0 G)
    (k : Nat) (Y : ObjAt ι g k) : Outside b (plus G k Y) (ParametricRealize.raised d l) i :=
  Outside.next (s.shift 1).root le h

def Fits (b : ModeRuntime ι g d) (G : Store ι g) (Γ : List Ty) (ρ : Pure.Env)
    (l : List (Box ι (Stencil g))) (r : Nat → Nat) :=
  ∀ {i : Nat} {u : Ty}, Γ[i]? = some u → ht u ≤ d →
    ∃ y, l[r i]? = some y ∧ interp b.toRuntime u G (ρ i) y

theorem Fits.bind (h : Fits b G Γ ρ l r) {v} (e : interp b.toRuntime u G t v) :
    Fits b G (u::Γ) (extend t ρ) (v::l) (Pure.liftRen r) := by
  intro i a g le
  cases i with
  | zero =>
    have eq : u = a := Option.some.inj g
    exact ⟨v,rfl,eq ▸ e⟩
  | succ i => exact h (i := i) g le

theorem Fits.gen (h : Fits b G Γ ρ l r) (s : Valid 0 G) (k : Nat) (Y : ObjAt ι g k) :
    Fits b (plus G k Y) (Γ.map (rename (bump k))) ρ (ParametricRealize.raised d l) r := by
  intro i a g le
  rw [List.getElem?_map] at g
  cases eq : Γ[i]? with
  | none => simp [eq] at g
  | some u =>
    rw [eq] at g
    have f : rename (bump k) u = a := Option.some.inj g
    subst a
    rw [Tier.Scan.ht_rename] at le
    rw [plus,alongInterp u (bumped _ _ _)]
    obtain ⟨y,ey,hy⟩ := h eq le
    exact ⟨_,by simp [ParametricRealize.raised,ey],(interpDuo (b:=b.toRuntime) u (s.shift 1) (s:=d) le).1 _ _ hy⟩

def specP (j : Nat) (a u : Ty) (f : P) :=
  P.app (kappa j a u false) (.seal f (mark j 0 u))

theorem buildSpec (s : Valid 0 G) (le : 3*R+6 ≤ d) (q : Req R j 0 a u)
    (ok : (specP j a u f).color ≤ g)
    (h : ∀ e, Builds b l (modeErase r i f e) (interp b.toRuntime (.all j u) G (run ρ f))) :
    Builds b l (modeErase r i (specP j a u f) ok) (interp b.toRuntime (inst j 0 a u) G (run ρ (specP j a u f))) := by
  obtain ⟨x,y,t⟩ := q.bounds
  have p := s.grow (Nat.zero_le R)
  have raw := (natural (b:=b.toRuntime) j a s).grow (j:=R) (by omega)
  have hc : Matches [] ρ l r := by intro i A e; simp at e
  have flow : Flow d (g:=g) (ι:=ι) (fun _ => []) := fun _ => Moves.nil
  have map := (hereditary (b:=b) le flow s q).1
  have src := interpReady (b:=b.toRuntime) u (p.bind raw)
  have dst := interpReady (b:=b.toRuntime) (inst j 0 a u) s
  have ca := cast u (passage (b:=b.toRuntime) p raw)
  have num := Nat.max_le.mp ok
  apply feedOK src.wrap dst.wrap (by omega) (map num.1 hc i)
  apply openOK (ParametricRealize.stable (interpReady (b:=b.toRuntime) (.all j u) s).wrap (by rw [ht]; omega))
    (h (Nat.max_le.mp num.2).1) (save raw)
  exact (ca.moves (by omega) (by omega) (Nat.max_le.mp num.2).2).1

/-- Unused entries need not be short. A read supplies its own height bound. -/
theorem runOpen (e : Deriv Γ t u) (width : 3*R+6 ≤ d) (small : height e ≤ R)
    (s : Valid 0 G) (h : Fits b G Γ ρ l r) (out : Outside b G l i) :
    ∀ ok, Builds b l (modeErase r i (factor e) ok) (interp b.toRuntime u G (run ρ (factor e))) := by
  have big : 5 ≤ d := by omega
  have le := Nat.le_trans (Tier.Scan.resultLe e) small
  induction e generalizing G ρ l r i with
  | @var Γ j u e =>
    intro ok
    obtain ⟨y,eq,g⟩ := h e (by omega)
    exact variableOK eq g
  | @lam Γ t a u D ih =>
    intro ok
    rw [ht] at le
    rw [height] at small
    apply lamOK (interpReady a s).wrap (interpReady u s).wrap (by omega)
    intro t v hv plan hm y k s' post
    exact ih (by omega) s (Fits.bind h hv) (out.bind v) (by omega) ok plan hm y k s'
      (fun z hz => post _ ((interpReady _ s).closed (beta _ _ _) hz))
  | @app Γ f x a u D E ih jh =>
    intro ok
    rw [height] at small
    have e := Tier.Scan.resultLe D
    rw [ht] at e
    exact feedOK (interpReady a s).wrap (interpReady u s).wrap (by omega)
      (ih (by omega) s h out (by rw [ht]; omega) (Nat.max_le.mp ok).1)
      (jh (by omega) s h out (by omega) (Nat.max_le.mp ok).2)
  | z =>
    intro ok
    obtain ⟨v,eq,hv,_⟩ := out.live
    exact variableOK eq hv
  | q D ih =>
    intro ok
    have e := ih small s h out (Nat.le_trans (Tier.Scan.resultLe D) small) ok
    rw [interp,numeral] at e
    exact emitQ big out e
  | @gen Γ j t a D ih =>
    intro ok
    rw [ht] at le
    rw [height] at small
    exact genOK (F:=fun Y => interp b.toRuntime a (plus G j Y))
      (fun Y => (interpReady _ (s.plus _ Y)).wrap) (by omega)
      fun Y => ih (by omega) (s.plus _ Y) (Fits.gen h s _ Y) (out.gen big s _ Y) (by omega) ok
  | @spec Γ t j u a D ih =>
    intro ok
    have q := Tier.Scan.spec small
    rw [height] at small
    exact buildSpec (f:=factor D) s width q ok (ih (by omega) s h out
      (Nat.le_trans (Tier.Scan.resultLe D) (by omega)))

def seed (b : ModeRuntime ι g d) : Store ι g :=
  let X : ParametricRealize.Slot ι g := ⟨Payload b.toRuntime,ParametricRealize.payloadClosed⟩
  ⟨0,fun k _ => atRole k 0 (match k with | 0 => X | _+1 => fun _ => X)⟩

theorem seedValid (b : ModeRuntime ι g d) : Valid 0 (seed b) := ⟨fun _ _ => atNatural _ _ _⟩

/-- Exact adequacy for any checked mode realization of the original
typed factor tree. The runtime's local mode receipts ensure every
reentry uses an aligned captured pool. -/
theorem closed (e : Deriv [] t .ground) (width : 3*height e+6 ≤ d)
    (b : ModeRuntime ι g d) (hc : (factor e).color≤g) :
    Builds b [wrap d .dot]
      (modeErase id 0 (factor e) hc)
      (ParametricRealize.Ground b.toRuntime (Tier.Factor.label (factor e))) := by
  have q := runOpen (b:=b) (r:=id) (ρ:=Pure.T.var) e width (Nat.le_refl _) (seedValid b)
    (by intro i u h; simp at h) (Outside.begin b _ rfl (by omega)) hc
  rw [run,Pure.subId] at q
  exact q

theorem realizes (e : Deriv [] t .ground) (width : 3*height e+6 ≤ d)
    (b : ModeRuntime ι g d) (hc : (factor e).color≤g)
    (hm : b.fitsMode (b.root 0) (modeErase id 0 (factor e) hc) 1)
    {tree : Tree Nat} (obs : Pure.Sees t tree) :
    ParametricRealize.Shows b.toRuntime start tree :=
  ParametricRealize.Mode.launch (closed e width b hc) hm ((Tier.Factor.exactTree e tree).mp obs)

#print axioms realizes
end Aperture.Graded.ParametricLive
