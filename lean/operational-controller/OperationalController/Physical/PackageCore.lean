import OperationalController.Physical.PilotCore
/-! Exact finite source abstraction and response proof constructor. -/
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen
def Input.HasCut {k : Nat} (i : Input k) :=
  ∃ a l r, i.root.original = Z3Source.Pf.cut a l r
end StockSponsor.Live.Gentzen
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen.Package
open Z3Source
open StockIndexedSourceScopedRoute (lookupScope)
open WOEditor.Pivot renaming count → cutsIn
variable {c : Ctx} {p : Pf} {Γ Δ : List Fm} {k : Nat}

def oppose (Γ : List Fm) : List Fm → List Fm
  | [] => Γ
  | a::w => oppose (.neg a::Γ) w

def slide : List Fm → Pf → Pf
  | [], p => p
  | _::w, p => slide w (.negL p)

theorem slid (v : infer c p = some ⟨Γ,Δ⟩) :
    infer c (slide Δ p) = some ⟨oppose Γ Δ,[]⟩ := by
  induction Δ generalizing p Γ with
  | nil => exact v
  | cons a w ih => exact ih (p:=.negL p) (Γ:=.neg a::Γ) (by rw [infer,v])

def curry : List Fm → Fm → Fm
  | [], b => b
  | a::w, b => curry w (.imp a b)

def introAll : List Fm → Pf → Pf
  | [], p => p
  | _::w, p => introAll w (.impR p)

theorem introduced {b : Fm} (v : infer c p = some ⟨Γ,[b]⟩) :
    infer c (introAll Γ p) = some ⟨[],[curry Γ b]⟩ := by
  induction Γ generalizing p b with
  | nil => exact v
  | cons a w ih => exact ih (p:=.impR p) (b:=.imp a b) (by rw [infer,v])

def spine (i : Input k) := oppose i.sequent.ant i.sequent.suc
def body (i : Input k) := curry (spine i) .bot
def proof (i : Input k) := introAll (spine i) (.wkR .bot (slide i.sequent.suc i.root.original))

theorem checked (i : Input k) :
    infer i.root.context (proof i) = some ⟨[],[body i]⟩ := by
  apply introduced
  rw [infer,slid (Γ:=i.sequent.ant) (Δ:=i.sequent.suc) i.ok]
  rfl

def path : List Fm → List Nat
  | [] => []
  | _::w => path w ++ [0]

theorem outer (c : Ctx) (w : List Fm) (p : Pf) :
    lookupScope ⟨c,introAll w p⟩ (path w) = some (c,p) := by
  induction w generalizing p with
  | nil => rfl
  | cons _ w ih => rw [introAll,path,Replug.app (ih _)]; rfl

theorem inner (c : Ctx) (w : List Fm) (p : Pf) :
    lookupScope ⟨c,slide w p⟩ (path w) = some (c,p) := by
  induction w generalizing p with
  | nil => rfl
  | cons _ w ih => rw [slide,path,Replug.app (ih _)]; rfl

def route (i : Input k) := path (spine i) ++ 0::path i.sequent.suc

theorem original (i : Input k) (c : Ctx) :
    lookupScope ⟨c,proof i⟩ (route i) = some (c,i.root.original) := by
  rw [proof,route,Replug.app (outer ..)]
  exact inner ..

theorem cost (P : Fm → Bool) (i : Input k) :
    cutsIn P (proof i) = cutsIn P i.root.original := by
  have w (l : List Fm) (p : Pf) : cutsIn P (introAll l p) = cutsIn P p ∧
      cutsIn P (slide l p) = cutsIn P p := by
    induction l generalizing p with
    | nil => exact ⟨rfl,rfl⟩
    | cons _ l ih => exact ⟨(ih (.impR p)).1,(ih (.negL p)).2⟩
  rw [proof,(w _ _).1,cutsIn,(w _ _).2]

#print axioms checked
#print axioms original
#print axioms cost
end StockSponsor.Live.Gentzen.Package

set_option autoImplicit false
namespace StockSponsor.Live.Gentzen.Package
open Z3Source
open Z3Source.Diagram.Ren (Sound idMap)
open StockIndexedSourceScopedRoute (lookupScope)
variable {k : Nat} {c : Ctx} {p : Pf} {a : Fm}

theorem extra (c : Ctx) (t : SortTy) : Sound c (c.push t) idMap := by
  refine ⟨(Ctx.push_length _ _).symm,?_⟩
  intro u h j v
  change j < (c.push t).depth u
  rw [Diagram.depth h]
  unfold under
  split <;> omega

def scope (i : Input k) := i.root.context.push .real

theorem len (i : Input k) : (scope i).length = k :=
  (Ctx.push_length _ _).trans i.len

theorem high (i : Input k) : (scope i).allows .nat = true := by
  have h := i.level
  rw [Ctx.allows,len]
  exact decide_eq_true (show 0 < k by omega)

theorem embedding (i : Input k) : Sound (WOEditor.context k) (scope i) idMap := by
  refine Use.space (len i) ?_
  have h : i.root.context.allows .real = true := by
    rw [Ctx.allows,i.len]
    exact decide_eq_true i.level
  rw [scope,Diagram.depth h]
  simp [under]

def abstractNat (a : Fm) (p : Pf) := Pf.allR .nat a ⟨[],[]⟩ p

theorem abstracted (e : c.allows .nat = true)
    (h : infer (c.push .nat) p = some ⟨[],[a]⟩) :
    infer c (abstractNat a p) = some ⟨[],[.all .nat a]⟩ := by
  have w : a.wf (c.push .nat) = true := by
    have v := OpenWf.checked h
    simpa only [Z3Source.Seq.wf,List.all_nil,List.all_cons,Bool.and_true,Bool.true_and] using v
  rw [abstractNat,infer,h]
  simp only [e,w,Z3Source.Seq.wf,List.all_nil,Bool.and_self,↓reduceIte,Z3Source.Seq.lift,
    List.map_nil]

def family (i : Input k) : Fm := .all .nat (.all .nat (body i))
def lemmaAt (i : Input k) := abstractNat (.all .nat (body i)) (abstractNat (body i) (proof i))

theorem proved (i : Input k) : infer (scope i) (lemmaAt i) = some ⟨[],[family i]⟩ := by
  apply abstracted (high i)
  apply abstracted (by rw [Ctx.allows_push]; exact high i)
  exact WOEditor.Room.grow (extra _ .nat) (WOEditor.Room.grow (extra _ .nat)
    (WOEditor.Room.grow (extra _ .real) (checked i)))

theorem proper (i : Input k) : (family i).wf (scope i) = true := by
  have h := OpenWf.checked (proved i)
  simpa only [Z3Source.Seq.wf,List.all_nil,List.all_cons,Bool.and_true,Bool.true_and] using h

theorem inside (i : Input k) :
    lookupScope ⟨scope i,lemmaAt i⟩ (0::0::route i) =
      some (((scope i).push .nat).push .nat,i.root.original) := original ..

#print axioms proved
#print axioms proper
#print axioms inside
end StockSponsor.Live.Gentzen.Package

set_option autoImplicit false
namespace StockSponsor.Live.Gentzen.Package
open Z3Source
open Aperture.Names (numeral)
open WOEditor (entry)
open WOEditor.Cursor (cell instantiateAt cellOK)
open StockIndexedSourceScopedRoute (lookupScope)
open WOEditor.Pivot renaming count → cutsIn
variable {k : Nat} {c : Ctx} {p : Pf} {a : Fm}
  {Γ Δ : List Fm}

def num (x : Nat) := Tm.num (numeral x)
def atIndex (i : Input k) (j : Nat) := (body i).subst .nat 1 (.num ((numeral j).lift 0))
def atReply (i : Input k) (j x : Nat) := (atIndex i j).subst .nat 0 (num x)
def question (i : Input k) (j : Nat) := Fm.and (WOEditor.Cursor.cell j) (atIndex i j)
def claim (i : Input k) (j : Nat) := Fm.ex .nat (question i j)

theorem witness (i : Input k) (j : Nat) : (num j).has (scope i) .nat = true :=
  WOEditor.Room.term (embedding i) (WOEditor.witnessOK i.level _)

theorem indexed (i : Input k) (j : Nat) :
    (Fm.all .nat (atIndex i j)).wf (scope i) = true := by
  have v := proper i
  rw [family,Fm.wf,Bool.and_eq_true] at v
  exact Diagram.sub_fm v.2 v.1 (witness i j) (Nat.zero_le _)

theorem instanceWF (i : Input k) (j x : Nat) :
    (atReply i j x).wf (scope i) = true := by
  have v := indexed i j
  rw [Fm.wf,Bool.and_eq_true] at v
  exact Diagram.sub_fm v.2 v.1 (witness i x) (Nat.zero_le _)

theorem demand (i : Input k) (j : Nat) : (claim i j).wf (scope i) = true := by
  have v := indexed i j
  have w := WOEditor.Room.formula (embedding i) (cellOK i.level j)
  simp only [claim,question,Fm.wf,Bool.and_eq_true] at v w ⊢
  exact ⟨v.1,w.2,v.2⟩

theorem allLeft (v : (Fm.all .nat a).wf c = true) {x : Nat} (e : (num x).has c .nat = true)
    (h : infer c p = some ⟨a.subst .nat 0 (num x)::Γ,Δ⟩) :
    infer c (.allL .nat a (num x) p) = some ⟨.all .nat a::Γ,Δ⟩ := by
  rw [Fm.wf,Bool.and_eq_true] at v
  simp only [infer,v.1,v.2,e,h,Bool.and_self,↓reduceIte]

def present (i : Input k) (j x : Nat) :=
  Pf.exR .nat (question i j) (num x)
    (.andR (.wkL (atReply i j x) (.id (entry j x)))
      (.unfocusL 1 (.wkL (entry j x) (.id (atReply i j x)))))

theorem presented (i : Input k) (j x : Nat) :
    infer (scope i) (present i j x) =
      some ⟨[atReply i j x,entry j x],[claim i j]⟩ := by
  have h : (question i j).subst .nat 0 (num x) = .and (entry j x) (atReply i j x) :=
    congrArg (fun b => Fm.and b (atReply i j x)) (instantiateAt j x)
  have w := demand i j
  rw [claim,Fm.wf,Bool.and_eq_true] at w
  have t := WOEditor.Room.formula (embedding i) (WOEditor.entryOK i.level j x)
  simp only [present,claim,infer,w.1,w.2,witness i,instanceWF i,t,h,insertAt?,
    Option.map_some,decide_true,Bool.and_self,↓reduceIte]

def specialize (i : Input k) (j x : Nat) :=
  Pf.allL .nat (.all .nat (body i)) (num j)
    (.allL .nat (atIndex i j) (num x) (present i j x))

theorem specialized (i : Input k) (j x : Nat) :
    infer (scope i) (specialize i j x) =
      some ⟨[family i,entry j x],[claim i j]⟩ :=
  allLeft (proper i) (witness i j)
    (allLeft (indexed i j) (witness i x) (presented i j x))

def respond (i : Input k) (j x : Nat) : Input k :=
  ⟨i.level,⟨scope i,Splice.mix (family i) [] [entry j x] [claim i j]
    (lemmaAt i) (specialize i j x)⟩,len i,⟨[entry j x],[claim i j]⟩,
    Splice.inferred (proved i) (specialized i j x)⟩

theorem rootCut (i : Input k) (j x : Nat) : (respond i j x).HasCut :=
  ⟨family i,_,specialize i j x,rfl⟩

theorem source (i : Input k) (j x : Nat) :
    lookupScope (respond i j x).root (0::0::0::0::0::0::route i) =
      some (((scope i).push .nat).push .nat,i.root.original) := inside i

theorem charge (P : Fm → Bool) (i : Input k) (j x : Nat) :
    cutsIn P (respond i j x).root.original =
      (if P (family i) then 0 else 1) + cutsIn P i.root.original := by
  simp only [respond,Splice.mix,Splice.before,Splice.right,Splice.after,
    lemmaAt,abstractNat,specialize,present,cutsIn,cost,Nat.add_zero]

#print axioms respond
#print axioms rootCut
#print axioms source
#print axioms charge

#print axioms indexed
#print axioms demand
#print axioms specialized
end StockSponsor.Live.Gentzen.Package
