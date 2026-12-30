import SourceProofTransport.Calculus.GentzenOrdinalStableGeneral

namespace Aperture.Tier.GentzenTypedECompositional.OnlineQuote.Effective
open Aperture.Pure.Oracle (E Data Job)
open Aperture.Pure (extend)
open Aperture.Descent (Stream)
open Aperture.Tier.Native.Ask (Check)
open Aperture.Tier (Ty)

abbrev N := Ty.ground
abbrev O := Ty.arr N N
abbrev Loop := Ty.arr N (Ty.arr N N)
abbrev Own (z : Data) := Burst.Same z

/-- Finite syntax, not a host-side family of arbitrary plans. Reply
bodies and step bodies are single original subterms. Fin n makes
every numeric input a lexically selected ground source cell. -/
inductive Script : Nat → Type where
  | ret {n} : Script n
  | zero {n} : Script (n+1) → Script n
  | succ {n} : Fin n → Script (n+1) → Script n
  | read {n} : Fin n → Script (n+1) → Script n
  | seq {n} : Script n → Script n → Script n
  | iter {n} : Fin n → Script (n+1) → Script n
  | readIter {n} : Fin n → Script (n+1) → Script n

structure Frame (n : Nat) (Γ : List Ty) where
  kept : Nat
  oracle : Nat
  num : Fin n → Nat
  keptAt : Γ[kept]? = some N
  oracleAt : Γ[oracle]? = some O
  numAt : ∀ i, Γ[num i]? = some N

def Frame.bump {n Γ} (f : Frame n Γ) (a : Ty) : Frame n (a::Γ) where
  kept := f.kept+1
  oracle := f.oracle+1
  num i := f.num i+1
  keptAt := f.keptAt
  oracleAt := f.oracleAt
  numAt := f.numAt

def Frame.numHead {n Γ} (f : Frame n Γ) : Frame (n+1) (N::Γ) where
  kept := f.kept+1
  oracle := f.oracle+1
  num := Fin.cases 0 (fun i => f.num i+1)
  keptAt := f.keptAt
  oracleAt := f.oracleAt
  numAt := fun i => Fin.cases rfl f.numAt i

def Frame.advance {n Γ} (f : Frame n Γ) : Frame (n+1) (N::N::Γ) :=
  { f.numHead.bump N with kept := 0, keptAt := rfl }

def Script.code : {n : Nat} → Script n → {Γ : List Ty} → Frame n Γ → E
  | _,.ret,_,f => .ret f.kept
  | _,.zero p,_,f => .bind .zero (p.code f.numHead)
  | _,.succ i p,_,f => .bind (.succ (f.num i)) (p.code f.numHead)
  | _,.read i p,_,f => .bind (.call f.oracle (f.num i)) (p.code f.numHead)
  | _,.seq p q,_,f => .bind (p.code f) (q.code (f.bump N))
  | _,.iter i body,_,f =>
    .bind (.lam (.lam (body.code f.advance))) (.recN (f.kept+1) 0 (f.num i+1))
  | _,.readIter i body,_,f =>
    .bind (.lam (.lam (body.code f.advance)))
      (.bind (.call (f.oracle+1) (f.num i+1)) (.recN (f.kept+2) 1 0))

def Script.typed {g : Nat} : {n : Nat} → (script : Script n) → {Γ : List Ty} → (f : Frame n Γ) →
    Check g Γ (script.code f) N
  | _,.ret,_,f => .ret f.keptAt
  | _,.zero p,_,f => .bind .zero (p.typed f.numHead)
  | _,.succ i p,_,f => .bind (.succ (f.numAt i)) (p.typed f.numHead)
  | _,.read i p,_,f => .bind (.call (a:=N) f.oracleAt (f.numAt i)) (p.typed f.numHead)
  | _,.seq p q,_,f => .bind (p.typed f) (q.typed (f.bump N))
  | _,.iter i body,_,f => .bind (.lam (.lam (body.typed f.advance)))
    (.recN (f.keptAt) rfl (f.numAt i))
  | _,.readIter i body,_,f => .bind (.lam (.lam (body.typed f.advance)))
    (.bind (.call (a:=N) f.oracleAt (f.numAt i)) (.recN (f.keptAt) rfl rfl))

def knownPush {n : Nat} (ν : Fin n → Nat) (i : Nat) : Fin (n+1) → Nat :=
  Fin.cases i ν

structure Ready {n Γ} (f : Frame n Γ) (ρ : Env) (z : Data) (ν : Fin n → Nat) : Prop where
  keptNow : ρ f.kept = z
  oracleNow : ρ f.oracle = .oracle
  numNow : ∀ i, ρ (f.num i) = .num (ν i)

theorem Ready.shift {n Γ f ρ z ν} (r : Ready (n:=n) (Γ:=Γ) f ρ z ν) (a : Ty) (x : Data) :
    Ready (f.bump a) (extend x ρ) z ν := ⟨r.keptNow,r.oracleNow,r.numNow⟩

theorem Ready.withNumber {n Γ f ρ z ν} (r : Ready (n:=n) (Γ:=Γ) f ρ z ν)
    (x : Data) (i : Nat) (e : x = .num i) :
    Ready f.numHead (extend x ρ) z (knownPush ν i) :=
  ⟨r.keptNow,r.oracleNow,fun j => Fin.cases e r.numNow j⟩

theorem Ready.advance {n Γ f ρ z ν} (r : Ready (n:=n) (Γ:=Γ) f ρ z ν)
    (i : Nat) (x : Data) (eq : x = z) :
    Ready f.advance (extend x (extend (.num i) ρ)) z (knownPush ν i) :=
  ⟨eq,r.oracleNow,(r.withNumber (.num i) i rfl).numNow⟩

abbrev exactNumber (n : Nat) : Data → Type := fun x => PLift (x = .num n)

/-- Source-directed finite shape inference. This constructs the actual
Plan for the chosen source job, not just an ordinal assigned to a
caller-provided Plan. Only per-world literal data and the original
lexical oracle are premises; no arbitrary receiver functions. -/
def Script.quote : {n : Nat} → (script : Script n) → {Γ : List Ty} → (f : Frame n Γ) →
    (ρ : Env) → (z : Data) → (ν : Fin n → Nat) → Ready f ρ z ν →
    Online (.run (script.code f) ρ) (Own z)
  | _,.ret,_,f,ρ,z,_,ok =>
    Online.value ⟨ok.keptNow⟩ (fun _ => .ret)
  | _,.zero p,_,f,ρ,z,ν,ok =>
    (Online.value (P:=exactNumber 0) ⟨rfl⟩ (fun _ => .zero)).bindE
      (fun x hx => p.quote f.numHead (extend x ρ) z (knownPush ν 0) (ok.withNumber x 0 hx.down))
  | _,.succ i p,_,f,ρ,z,ν,ok =>
    (Online.value (P:=exactNumber (ν i+1)) ⟨rfl⟩ (fun _ => .succ (ok.numNow i))).bindE
      (fun x hx => p.quote f.numHead (extend x ρ) z (knownPush ν (ν i+1))
        (ok.withNumber x (ν i+1) hx.down))
  | _,.read i p,_,f,ρ,z,ν,ok =>
    (Burst.readCall (ρ:=ρ) (s:=f.oracle) (l:=f.num i) (i:=ν i) ok.oracleNow (ok.numNow i)).bindE
      (fun x seen => p.quote f.numHead (extend x ρ) z (knownPush ν seen.1)
        (ok.withNumber x seen.1 seen.2))
  | _,.seq p q,_,f,ρ,z,ν,ok =>
    (p.quote f ρ z ν ok).bindE (fun x _ => q.quote (f.bump N) (extend x ρ) z ν (ok.shift N x))
  | _,.iter i p,_,f,ρ,z,ν,ok => by
    let b := p.code f.advance
    let held : Data := .clos (.lam b) ρ
    have step : ∀ t, Online (.invoke held (.num t)) (fun x => Invω (Own z) (Own z) x) := by
      intro t
      apply Burst.twice (proof := fun _ => show Actual _
        (.invoke held (.num t)) (.clos b (extend (.num t) ρ)) [.tick,.tick] from .beta .lam)
      intro x hx
      exact (p.quote f.advance (extend x (extend (.num t) ρ)) z (knownPush ν t)
        (ok.advance t x hx.down)).parent (Actual.beta (b:=b) (x:=x))
    let formation := Online.value (P:=Burst.Same held) ⟨rfl⟩
      (fun _ => show Actual _ (.run (.lam (.lam b)) ρ) held [.tick] from .lam)
    exact formation.bindE (fun old actual =>
      ((Online.iterate (P:=Own z) (z:=ρ f.kept) (h:=held) ⟨ok.keptNow⟩ step (ν i)).parent
        (Actual.recN (ρ:=extend held ρ) (i:=f.kept+1) (j:=0) (l:=f.num i+1) (ok.numNow i))).reindex
          (congrArg (fun y => Job.run (.recN (f.kept+1) 0 (f.num i+1)) (extend y ρ)) actual.down.symm))
  | _,.readIter i p,_,f,ρ,z,ν,ok => by
    let b := p.code f.advance
    let held : Data := .clos (.lam b) ρ
    have step : ∀ t, Online (.invoke held (.num t)) (fun x => Invω (Own z) (Own z) x) := by
      intro t
      apply Burst.twice (proof := fun _ => show Actual _
        (.invoke held (.num t)) (.clos b (extend (.num t) ρ)) [.tick,.tick] from .beta .lam)
      intro x hx
      exact (p.quote f.advance (extend x (extend (.num t) ρ)) z (knownPush ν t)
        (ok.advance t x hx.down)).parent (Actual.beta (b:=b) (x:=x))
    let formation := Online.value (P:=Burst.Same held) ⟨rfl⟩
      (fun _ => show Actual _ (.run (.lam (.lam b)) ρ) held [.tick] from .lam)
    exact formation.bindE (fun old actual => by
      let σ := extend old ρ
      have io : σ (f.oracle+1) = .oracle := ok.oracleNow
      have addr : σ (f.num i+1) = .num (ν i) := ok.numNow i
      exact (Burst.readCall (ρ:=σ) io addr).bindE (fun val seen =>
        ((Online.iterate (P:=Own z) (z:=ρ f.kept) (h:=held) ⟨ok.keptNow⟩ step seen.1).reindex
          (congrArg (fun s => Job.iter (ρ f.kept) s seen.1) actual.down.symm)).parent
          (Actual.recN (ρ:=extend val σ) (i:=f.kept+2) (j:=1) (l:=0) seen.2)))

def unaryFrame : Frame 1 [N,O] where
  kept := 0
  oracle := 1
  num _ := 0
  keptAt := rfl
  oracleAt := rfl
  numAt _ := rfl

/-- A structural *family* of source-authored callbacks with the
same fixed scoped proof result. Type and receipt arise from its
grammar, not from a host function assigned to the original receiver. -/
def Script.asReceiver (p : Script 1) (ρ : Env) (o : ρ 0 = .oracle) :
    Invω (Own (.num 0)) (Own (.num 0)) (.clos (p.code unaryFrame) ρ) := by
  intro x hx
  have ready : Ready unaryFrame (extend x ρ) (.num 0) (fun _ => 0) :=
    ⟨hx.down,o,fun _ => hx.down⟩
  exact (p.quote unaryFrame (extend x ρ) (.num 0) (fun _ => 0) ready).parent
    (Actual.beta (b:=p.code unaryFrame) (x:=x))

def burst : Script 1 :=
  .readIter 0 (.succ 0 (.read 0 (.iter 0 .ret)))

theorem exact_burst_shape : burst.code unaryFrame = Burst.body := rfl

def stableProgram (p : Script 1) : E :=
  .bind (.lam (p.code unaryFrame))
    (.bind (StableBurst.realizeE StableBurst.frame) (.call 0 1))

def stableProgramTyped (p : Script 1) : Check 0 [O] (stableProgram p) N :=
  .bind (.lam (p.typed unaryFrame)) (.bind
    (Source.realizeTyped
      (Source.stable Source.numeric StableBurst.c StableBurst.goal (by decide +kernel))
      StableBurst.src StableBurst.frame .nil .nil).typing (.call (a:=O) rfl rfl))

def stableProgramQuote (p : Script 1) :
    Online (.run (stableProgram p) Aperture.Pure.Oracle.initial) (Own (.num 0)) := by
  let ρ := Aperture.Pure.Oracle.initial
  let received := Online.value (p.asReceiver ρ rfl) (fun _ => .lam)
  exact received.bindE (fun receiver r => StableBurst.withObserver StableBurst.frame
    (extend receiver ρ) 0 (Own (.num 0)) r)

theorem exact_stable_burst : stableProgram burst = StableBurst.program := rfl

#print axioms stableProgramQuote
#print axioms exact_stable_burst
#print axioms Script.typed
#print axioms Script.quote
#print axioms Script.asReceiver
#print axioms exact_burst_shape
end Aperture.Tier.GentzenTypedECompositional.OnlineQuote.Effective
