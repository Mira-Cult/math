import GradedClocks.Internal.ApertureTierKappa

/-! The outside port is used both at the terminal and at a numerical
request. Preserve both uses through every binder and close the build
proof by induction on the given typing derivation. -/
namespace Aperture.Graded.Live
open Aperture.Graded.Raw
open Aperture.Graded.Realize (Demand At Arr All Closed Wraps Maps Cast Saved Payload Slot)
open Aperture.Tier (Ty Obj Rename lift under bump rename lower raised localCut operand argOperand inst)
open Aperture.Tier.Factor (Cut)
open Aperture.Tier.Scan (ht)

variable {g d i R j k c z : Nat} {b : Body g d} {m n : Link} {a u v : Ty}
  {A B C D : Demand g d} {G H L : Store g d} {S T U : View g d k}
open Aperture.Pure (extend)
open Aperture.Tier (Deriv)
open Aperture.Tier.Factor (P erase run beta factor kappa mark)
open Aperture.Tier.Scan (Req height)
open Aperture.Graded.Realize (Builds Num Ground Admin gate atomWrap selfWrap terminal
  variableOK lamOK feedOK genOK Root Shows)
variable {Γ : List Ty} {ρ : Pure.Env} {l : List (Value g d)} {r : Nat → Nat}
  {t : Pure.T} {f : P}

def AskAt (b : Body g d) (G : Store g d) (y : Value g d) :=
  ∀ n x, Arr b (Num b) (interp b .ground G) n x →
    Admin b x (.call y) (interp b .ground G (.q n))

theorem numDuo (m : Link) : Duo m 3 (Num b) (Num b) := by
  apply duoAll (i:=2)
  intro X
  have k : Duo (.lift none m) 0 (Realize.X X) (Realize.X X) :=
    duoAtom (here _ _) (by simp)
  exact Duo.arr (Duo.arr k k) (Duo.arr k k)

theorem askMap (key : Key m 0 G.root H.root) (le : 5 ≤ d)
    {y : Value g d} (p : AskAt b G y) :
    AskAt b H (.guard d m false y) := by
  cases d with
  | zero => omega
  | succ d =>
    have q : Duo m 0 (interp b .ground G) (interp b .ground H) := duoAtom key (by simp)
    intro n x hx k t post
    apply Shows.privateStep rfl
    have f := Duo.arr (b:=b) (numDuo (b:=b) m) q (s:=d) (by omega)
    apply p n _ (f.2 _ _ hx) (.transport d m false::k) t
    intro v hv
    exact .privateStep rfl (post _ ((q (Nat.zero_le d)).1 _ _ hv))

theorem askWrap (le : 5 ≤ d) {y : Value g d} (g : AskAt b G y) :
    AskAt b G (wrap d y) :=
  askMap (m := .shift 0) (by simp [Key,Link.get]) le g

structure Outside (b : Body g d) (G : Store g d) (l : List (Value g d)) (i : Nat) : Prop where
  live : ∃ y, l[i]? = some y ∧ interp b .ground G .z y ∧ AskAt b G y

theorem Outside.next {m : Nat} (v : Key (.shift 1) 0 G.root H.root) (le : 5 ≤ d) (h : Outside b G l m) :
    Outside b H (Realize.raised d l) m := by
  obtain ⟨y,eq,z,ask⟩ := h.live
  exact ⟨_,by simp [Realize.raised,eq],(duoAtom (A:=Payload b) v (by simp) (s:=d) (Nat.zero_le _)).1 _ _ z,
    askMap v le ask⟩

theorem Outside.begin (b : Body g d) (G : Store g d) (e : G.root = 0) (le : 5 ≤ d) :
    Outside b G [wrap d .dot] 0 := by
  have eq : interp b .ground G = Realize.Ground b := by rw [interp,e]; rfl
  refine ⟨_,rfl,?_,askWrap le ?_⟩
  · rw [eq]; exact selfWrap (A := Realize.Ground b) atomWrap (Nat.zero_le _) terminal
  · unfold AskAt
    rw [eq]
    intro n f hf k t post
    exact .privateStep rfl (post _ (selfWrap (A := Realize.Ground b) atomWrap (Nat.zero_le _)
      (gate (by omega) hf)))

theorem emitQ (le : 5 ≤ d) (h : Outside b G l i)
    {p : Prog g} {m : Pure.T} (g : Builds b l p (Arr b (Num b) (interp b .ground G) m)) :
    Builds b l (.feed (.var i) p) (interp b .ground G (.q m)) := by
  obtain ⟨v,ev,_,av⟩ := h.live
  intro n hp w x k t post
  apply Shows.privateStep rfl
  simp only [step,rules,select]
  apply variableOK (Q := AskAt b G) ev av
  intro y hy
  apply Shows.privateStep rfl
  apply g
  intro u hu
  exact askWrap le hy _ _ hu k t post

theorem numeral (G : Store g d) : interp b Tier.N G = Num b := by
  simp only [Tier.N,interp,plus,bind0,atRole,Nat.add_zero]; rfl

theorem Outside.bind (h : Outside b G l i) (v : Value g d) : Outside b G (v::l) (i+1) :=
  ⟨h.live⟩

theorem Outside.gen (h : Outside b G l i) (le : 5 ≤ d) (s : Valid 0 G)
    (k : Nat) (Y : ObjAt g d k) : Outside b (plus G k Y) (Realize.raised d l) i :=
  Outside.next (s.shift 1).root le h

def Fits (b : Body g d) (G : Store g d) (Γ : List Ty) (ρ : Pure.Env)
    (l : List (Value g d)) (r : Nat → Nat) :=
  ∀ {i : Nat} {u : Ty}, Γ[i]? = some u → ht u ≤ d →
    ∃ y, l[r i]? = some y ∧ interp b u G (ρ i) y

theorem Fits.bind (h : Fits b G Γ ρ l r) {v} (e : interp b u G t v) :
    Fits b G (u::Γ) (extend t ρ) (v::l) (Pure.liftRen r) := by
  intro i a g le
  cases i with
  | zero =>
    have eq : u = a := Option.some.inj g
    exact ⟨v,rfl,eq ▸ e⟩
  | succ i => exact h (i := i) g le

theorem Fits.gen (h : Fits b G Γ ρ l r) (s : Valid 0 G) (k : Nat) (Y : ObjAt g d k) :
    Fits b (plus G k Y) (Γ.map (rename (bump k))) ρ (Realize.raised d l) r := by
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
    exact ⟨_,by simp [Realize.raised,ey],(interpDuo (b:=b) u (s.shift 1) (s:=d) le).1 _ _ hy⟩

def specP (j : Nat) (a u : Ty) (f : P) :=
  P.app (kappa j a u false) (.seal f (mark j 0 u))

theorem buildSpec (s : Valid 0 G) (le : 3*R+6 ≤ d) (q : Req R j 0 a u)
    (ok : (specP j a u f).color ≤ g)
    (h : ∀ e, Builds b l (erase r i f e) (interp b (.all j u) G (run ρ f))) :
    Builds b l (erase r i (specP j a u f) ok) (interp b (inst j 0 a u) G (run ρ (specP j a u f))) := by
  obtain ⟨x,y,t⟩ := q.bounds
  have p := s.grow (Nat.zero_le R)
  have raw := (natural (b:=b) j a s).grow (j:=R) (by omega)
  have hc : Matches [] ρ l r := by intro i A e; simp at e
  have flow : Flow (g:=g) (d:=d) (fun _ => []) := fun _ => Moves.nil
  have map := (hereditary (b:=b) le flow s q).1
  have src := interpReady (b:=b) u (p.bind raw)
  have dst := interpReady (b:=b) (inst j 0 a u) s
  have ca := cast u (passage (b:=b) p raw)
  have num := Nat.max_le.mp ok
  apply feedOK src.wrap dst.wrap (by omega) (map num.1 hc i)
  apply Realize.openOK (Realize.stable (interpReady (b:=b) (.all j u) s).wrap (by rw [ht]; omega))
    (h (Nat.max_le.mp num.2).1) (save raw)
  exact (ca.moves (by omega) (by omega) (Nat.max_le.mp num.2).2).1

/-- Unused entries need not be short. A read supplies its own height bound. -/
theorem runOpen (e : Deriv Γ t u) (width : 3*R+6 ≤ d) (small : height e ≤ R)
    (s : Valid 0 G) (h : Fits b G Γ ρ l r) (out : Outside b G l i) :
    ∀ ok, Builds b l (erase r i (factor e) ok) (interp b u G (run ρ (factor e))) := by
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
    intro t v hv n p w y k s' post
    exact ih (by omega) s (Fits.bind h hv) (out.bind v) (by omega) ok n p w y k s'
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
    exact genOK (F:=fun Y => interp b a (plus G j Y))
      (fun Y => (interpReady _ (s.plus _ Y)).wrap) (by omega)
      fun Y => ih (by omega) (s.plus _ Y) (Fits.gen h s _ Y) (out.gen big s _ Y) (by omega) ok
  | @spec Γ t j u a D ih =>
    intro ok
    have q := Tier.Scan.spec small
    rw [height] at small
    exact buildSpec (f:=factor D) s width q ok (ih (by omega) s h out
      (Nat.le_trans (Tier.Scan.resultLe D) (by omega)))

def seed (b : Body g d) : Store g d :=
  let X : Realize.Slot g d := ⟨Payload b,Realize.payloadClosed⟩
  ⟨0,fun k _ => atRole k 0 (match k with | 0 => X | _+1 => fun _ => X)⟩

theorem seedValid (b : Body g d) : Valid 0 (seed b) := ⟨fun _ _ => atNatural _ _ _⟩

theorem closed (e : Deriv [] t .ground) (width : 3*height e+6 ≤ d)
    (b : Body (Tier.Factor.used e) d) (eq : b.p = Tier.Factor.program e) :
    Root b (Tier.Factor.label (factor e)) := by
  have q := runOpen (b:=b) (r:=id) (ρ:=Pure.T.var) e width (Nat.le_refl _) (seedValid b)
    (by intro i u h; simp at h) (Outside.begin b _ rfl (by omega)) (Tier.Factor.factorColor e)
  rw [run,Pure.subId] at q
  unfold Root
  rw [eq]
  exact q

end Aperture.Graded.Live
