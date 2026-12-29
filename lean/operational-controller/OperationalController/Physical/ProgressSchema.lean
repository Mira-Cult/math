import OperationalController.Physical.BareDisplayCore
import ArithmeticSemantics.Diagram.Reverse
/-! Exact original finite induction consumer and progress invariant. -/
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen.Schema
open Z3Source
variable {a b d : Fm} {c : Ctx} {p : Pf} {Γ Δ : List Fm}

def two (a b d : Fm) (p : Pf) := Pf.allR .nat d ⟨[.all .nat a,.all .nat b],[]⟩
  (.allL .nat (a.lift .nat 1) (.num (.var 0))
    (.unfocusL 1 (.allL .nat (b.lift .nat 1) (.num (.var 0)) (.unfocusL 1 p))))

theorem swap (u : infer c p = some ⟨a::b::Γ,Δ⟩) :
    infer c (.unfocusL 1 p) = some ⟨b::a::Γ,Δ⟩ := by
  rw [infer,u]; rfl

theorem variableOK (g : c.allows .nat = true) :
    (Tm.num (.var 0)).has (c.push .nat) .nat = true := by
  simp [Tm.has,Tm.wf,Tm.ty,NumTm.wf,Ctx.allows_push,g,Diagram.depth g,under]

theorem raise (g : c.allows .nat = true)
    (h : infer (c.push .nat) p = some ⟨a::Γ,Δ⟩) :
    infer (c.push .nat) (.allL .nat (a.lift .nat 1) (.num (.var 0)) p) =
      some ⟨.all .nat (a.lift .nat 1)::Γ,Δ⟩ := by
  have w := OpenWf.checked h
  simp only [Z3Source.Seq.wf,List.all_cons,Bool.and_eq_true] at w
  have e := variableOK g
  have y : (a.lift .nat 1).subst .nat 0 (.num (.var 0)) = a :=
    Diagram.Ren.cancel a .nat 0
  simp only [infer,Ctx.allows_push,g,Diagram.lift_fm w.1.1,e,Bool.and_self,h,y,↓reduceIte]

theorem paired (g : c.allows .nat = true)
    (h : infer (c.push .nat) p = some ⟨[a,b],[d]⟩) :
    infer c (two a b d p) = some ⟨[.all .nat a,.all .nat b],[.all .nat d]⟩ := by
  have w := OpenWf.checked h
  simp only [Z3Source.Seq.wf,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true] at w
  have e := raise g (swap (raise g (swap h)))
  rw [two,infer,e]
  simp only [g,w.1.1,w.1.2,w.2,Z3Source.Seq.wf,List.all_cons,List.all_nil,Bool.and_self,
    Fm.wf,↓reduceIte,Z3Source.Seq.lift,List.map_cons,List.map_nil,Fm.lift,under,
    ↓reduceIte,Nat.zero_add]

def join (a b d : Fm) (w : Tm) := Pf.exL .nat a
  ⟨[.all .nat b],[.ex .nat (.and a d)]⟩
  (.unfocusL 1 (.allL .nat (b.lift .nat 1) w
    (.unfocusL 1 (.exR .nat ((Fm.and a d).lift .nat 1) (.num (.var 0))
      (.andR (.unfocusL 1 (.wkL d (.id a))) (.wkL a (.id d)))))))

theorem showPair (g : c.allows .nat = true)
    (v : a.wf (c.push .nat) = true) (y : d.wf (c.push .nat) = true) :
    infer (c.push .nat) (.exR .nat ((Fm.and a d).lift .nat 1) (.num (.var 0))
      (.andR (.unfocusL 1 (.wkL d (.id a))) (.wkL a (.id d)))) =
      some ⟨[a,d],[.ex .nat ((Fm.and a d).lift .nat 1)]⟩ := by
  have x : (Fm.and a d).wf (c.push .nat) = true := by rw [Fm.wf,v,y]; rfl
  have z : ((Fm.and a d).lift .nat 1).subst .nat 0 (.num (.var 0)) = .and a d :=
    Diagram.Ren.cancel _ .nat 0
  simp only [infer,Ctx.allows_push,g,Diagram.lift_fm x,variableOK g,v,y,insertAt?,
    Option.map_some,z,Bool.and_self,decide_true,↓reduceIte]

theorem joined (g : c.allows .nat = true)
    (v : a.wf (c.push .nat) = true) (u : b.wf (c.push .nat) = true)
    (y : d.wf (c.push .nat) = true) {w : Tm} (e : w.has (c.push .nat) .nat = true)
    (f : (b.lift .nat 1).subst .nat 0 w = d) :
    infer c (join a b d w) = some ⟨[.ex .nat a,.all .nat b],[.ex .nat (.and a d)]⟩ := by
  have t := swap (showPair g v y)
  have h : infer (c.push .nat) (.allL .nat (b.lift .nat 1) w
      (.unfocusL 1 (.exR .nat ((Fm.and a d).lift .nat 1) (.num (.var 0))
        (.andR (.unfocusL 1 (.wkL d (.id a))) (.wkL a (.id d)))))) =
      some ⟨[.all .nat (b.lift .nat 1),a],[.ex .nat ((Fm.and a d).lift .nat 1)]⟩ := by
    rw [infer,t]
    simp only [Ctx.allows_push,g,Diagram.lift_fm u,e,f,Bool.and_self,↓reduceIte]
  rw [join,infer,swap h]
  simp only [g,v,u,y,Z3Source.Seq.wf,List.all_cons,List.all_nil,Bool.and_self,
    Fm.wf,↓reduceIte,Z3Source.Seq.lift,List.map_cons,List.map_nil,Fm.lift,under,
    ↓reduceIte,Nat.zero_add]

#print axioms showPair
#print axioms joined

#print axioms raise
#print axioms paired
end StockSponsor.Live.Gentzen.Schema

set_option autoImplicit false
namespace StockSponsor.Live.Gentzen.Schema
open Z3Source
variable {c : Ctx} {a b d : Fm} {p : Pf} {Γ : List Fm}

def mp (a b : Fm) := Pf.impL (.unfocusR 1 (.wkR b (.id a))) (.unfocusL 1 (.wkL a (.id b)))

theorem applied (u : a.wf c = true) (v : b.wf c = true) :
    infer c (mp a b) = some ⟨[.imp a b,a],[b]⟩ := by
  simp only [mp,infer,u,v,insertAt?,Option.map_some,decide_true,Bool.and_self,↓reduceIte]

def modus (a b : Fm) (Γ : List Fm) (p : Pf) :=
  Splice.mix (.imp a b) Γ [a] [b] p (mp a b)

theorem used (h : infer c p = some ⟨Γ,[.imp a b]⟩) :
    infer c (modus a b Γ p) = some ⟨a::Γ,[b]⟩ := by
  have v := OpenWf.checked h
  simp only [Z3Source.Seq.wf,List.all_cons,List.all_nil,Bool.and_true,Fm.wf,
    Bool.and_eq_true] at v
  exact Splice.inferred h (applied v.2.1 v.2.2)

def base (d : Fm) := d.subst .nat 0 (.num .zero)
def next (d : Fm) := Fm.imp d d.substSucc
def rule (d : Fm) := Fm.all .nat (next d)
def all (d : Fm) := Fm.all .nat d

def byInduction (d : Fm) :=
  modus (rule d) (all d) [base d]
    (modus (base d) (.imp (rule d) (all d)) [] (.ind d))

theorem inductiveStep (g : c.allows .nat = true) (w : d.wf (c.push .nat) = true) :
    infer c (byInduction d) = some ⟨[rule d,base d],[all d]⟩ := by
  apply used
  apply used
  simp only [infer,g,w,Bool.and_self,↓reduceIte]
  rfl

def transition (a d : Fm) := all (.imp a (next d))

def steps (a d : Fm) :=
  two (.imp a (next d)) a (next d) (mp a (next d))

theorem stepped (g : c.allows .nat = true)
    (w : d.wf (c.push .nat) = true) (u : a.wf (c.push .nat) = true) :
    infer c (steps a d) = some ⟨[transition a d,all a],[rule d]⟩ := by
  have h := OpenWf.checked (inductiveStep g w)
  simp only [Z3Source.Seq.wf,List.all_cons,rule,Fm.wf,Bool.and_eq_true] at h
  exact paired g (applied u h.1.1.2)

def accumulate (a d : Fm) :=
  Splice.mix (rule d) [transition a d,all a] [base d] [all d] (steps a d) (byInduction d)

theorem accumulated (g : c.allows .nat = true)
    (w : d.wf (c.push .nat) = true) (u : a.wf (c.push .nat) = true) :
    infer c (accumulate a d) =
      some ⟨[base d,transition a d,all a],[all d]⟩ :=
  Splice.inferred (stepped g w u) (inductiveStep g w)

#print axioms applied
#print axioms used
#print axioms inductiveStep
#print axioms stepped
#print axioms accumulated
end StockSponsor.Live.Gentzen.Schema

set_option autoImplicit false
namespace StockSponsor.Live.Gentzen.Cover
open Z3Source
open Aperture.Bridge (graph)
open WOEditor (packet graphBody unique)
open Package (scope lemmaAt claim)
variable {k : Nat}

def cell := graph (.var 1) (.var 0)
def duty (i : Input k) := Fm.ex .nat (.and cell (Package.body i))

theorem instanceEq (i : Input k) (j : Nat) :
    (duty i).subst .nat 0 (Package.num j) = claim i j := rfl

theorem due (i : Input k) : (Package.body i).wf (((scope i).push .nat).push .nat) = true := by
  have w := Package.proper i
  simp only [Package.family,Fm.wf,Bool.and_eq_true] at w
  exact w.2.2

theorem packetWF (i : Input k) : packet.wf (scope i) = true :=
  WOEditor.Room.formula (Package.embedding i) (WOEditor.packetOK i.level)

theorem cellWF (i : Input k) : cell.wf (((scope i).push .nat).push .nat) = true := by
  have w := packetWF i
  simp only [packet,graphBody,Fm.wf,Bool.and_eq_true] at w
  exact w.1.2.2

theorem dutyWF (i : Input k) : (duty i).wf ((scope i).push .nat) = true := by
  simp only [duty,Fm.wf,Ctx.allows_push,Package.high,cellWF,due,Bool.and_self]

def distribute (i : Input k) := Schema.two graphBody (.all .nat (Package.body i)) (duty i)
  (Schema.join cell (Package.body i) (Package.body i) (.num (.var 0)))

theorem distributed (i : Input k) :
    infer (scope i) (distribute i) =
      some ⟨[.all .nat graphBody,Package.family i],[.all .nat (duty i)]⟩ := by
  have g : ((scope i).push .nat).allows .nat = true := by
    rw [Ctx.allows_push,Package.high]
  exact Schema.paired (Package.high i) (Schema.joined g (cellWF i) (due i) (due i)
    (Schema.variableOK g) (Diagram.Ren.cancel _ .nat 0))

def usingPacket (i : Input k) :=
  Pf.unfocusL 1 (.andL1 unique (distribute i))

theorem prepared (i : Input k) :
    infer (scope i) (usingPacket i) = some ⟨[Package.family i,packet],[.all .nat (duty i)]⟩ := by
  have v := packetWF i
  rw [packet,Fm.wf,Bool.and_eq_true] at v
  apply Schema.swap
  rw [infer,distributed,v.2]
  rfl

def supply (i : Input k) :=
  Splice.mix (Package.family i) [] [packet] [.all .nat (duty i)] (lemmaAt i) (usingPacket i)

theorem supplied (i : Input k) :
    infer (scope i) (supply i) = some ⟨[packet],[.all .nat (duty i)]⟩ :=
  Splice.inferred (Package.proved i) (prepared i)

#print axioms instanceEq
#print axioms dutyWF
#print axioms distributed
#print axioms supplied
end StockSponsor.Live.Gentzen.Cover

set_option autoImplicit false
namespace StockSponsor.Live.Gentzen.Cover
open Z3Source
open WOEditor (packet)
open Package (scope)
variable {k : Nat} {a b d e : Fm} {p : Pf} {c : Ctx}

def space (i : Input k) := (scope i).push .real
def index (i : Input k) := (scope i).depth .real
def mark (i : Input k) (n : NumTm) := Fm.memN n (index i)
def invariant (i : Input k) := mark i (.var 0)
def seed (i : Input k) := Schema.base (invariant i)
def step (i : Input k) := Schema.transition (duty i) (invariant i)
def front (i : Input k) := [seed i,step i]
def complete (i : Input k) := Schema.all (invariant i)

theorem length (i : Input k) : (space i).length = k :=
  (Ctx.push_length _ _).trans (Package.len i)

theorem real (i : Input k) : (scope i).allows .real = true := by
  rw [Ctx.allows,Package.len]
  exact decide_eq_true i.level

theorem positive (i : Input k) : 0 < index i := by
  have e : i.root.context.allows .real = true := by
    rw [Ctx.allows,i.len]
    exact decide_eq_true i.level
  rw [index,scope,Diagram.depth e]
  simp [under]

theorem free (i : Input k) : index i < (space i).depth .real := by
  rw [space,Diagram.depth (real i)]
  simp [index,under]

theorem nat (i : Input k) : (space i).allows .nat = true := by
  rw [space,Ctx.allows_push,Package.high]

theorem markWF {i : Input k} {t : NumTm} (v : (Tm.num t).has ((space i).push .nat) .nat = true) :
    (mark i t).wf ((space i).push .nat) = true := by
  have r : (space i).allows .real = true := by rw [space,Ctx.allows_push,real]
  have b : (Tm.setVar .nat (index i)).has ((space i).push .nat) .real = true := by
    simp only [Tm.has,Tm.ty,Tm.wf,Diagram.depth r,Ctx.allows_push,decide_true]
    change ((space i).allows .real && decide (index i < (space i).depth .real) && true) = true
    rw [r,decide_eq_true (free i)]
    rfl
  exact (Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr
    ⟨(Ctx.allows_push _ _ _).trans r,v⟩,b⟩

theorem invariantWF (i : Input k) : (invariant i).wf ((space i).push .nat) = true :=
  markWF (Schema.variableOK (nat i))

theorem promoted (i : Input k) :
    infer (space i) (supply i) = some ⟨[packet],[.all .nat (duty i)]⟩ :=
  WOEditor.Room.grow (Package.extra _ _) (supplied i)

theorem dutyAt (i : Input k) : (duty i).wf ((space i).push .nat) = true := by
  have w := OpenWf.checked (promoted i)
  simp only [Z3Source.Seq.wf,List.all_cons,Fm.wf,Bool.and_eq_true] at w
  exact w.2.1.2

def rotate (p : Pf) := Pf.unfocusL 2 (.unfocusL 2 p)

theorem rotated (w : infer c p = some ⟨[a,b,d],[e]⟩) :
    infer c (rotate p) = some ⟨[d,a,b],[e]⟩ := by
  rw [rotate,infer,infer,w]
  rfl

def advance (i : Input k) :=
  Splice.mix (.all .nat (duty i)) [packet] (front i) [complete i] (supply i)
    (rotate (Schema.accumulate (duty i) (invariant i)))

theorem advanced (i : Input k) :
    infer (space i) (advance i) = some ⟨front i ++ [packet],[complete i]⟩ :=
  Splice.inferred (promoted i)
    (rotated (Schema.accumulated (nat i) (invariantWF i) (dutyAt i)))

#print axioms positive
#print axioms free
#print axioms markWF
#print axioms advanced
end StockSponsor.Live.Gentzen.Cover
