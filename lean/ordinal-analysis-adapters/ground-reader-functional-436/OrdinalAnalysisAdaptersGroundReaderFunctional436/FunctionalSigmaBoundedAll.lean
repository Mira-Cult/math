import OrdinalAnalysisAdaptersGroundReaderFunctional436.FunctionalPackedTable
/-! Bounded universal of a positive numerical-receipt formula.
A complete finite table, not an unbounded witness function, encodes
all required child receipts. Failed tables select their first failed
row and present its original functional challenge. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace Ground.Elementary.Functional
open L2Logic.L2

abbrev bAllBody (x : Nat) (t : NumTerm) (p : Form) := Form.imp (.lt (.var x) t) p
abbrev bAllForm (x : Nat) (t : NumTerm) (p : Form) := Form.all0 x (bAllBody x t p)

def bAllRow {Γ p} (x : Nat) (t : NumTerm) (s : Pack Γ (shape (bAllForm x t p)).witness)
    (n : Term Γ .nat) : Pack Γ (shape p).witness :=
  impOut (p:=.lt (.var x) t)
    (Pack.call [.nat] (shape (bAllBody x t p)).witness s (Pack.one n)) .nil

def bAllRowV {p} (x : Nat) (t : NumTerm) (s : Values (shape (bAllForm x t p)).witness)
    (n : Nat) : Values (shape p).witness :=
  impOutV (p:=.lt (.var x) t)
    (Values.call [.nat] (shape (bAllBody x t p)).witness s (.cons n .nil)) .nil

theorem bAllRowExact {Γ p} (x : Nat) (t : NumTerm) (s : Pack Γ (shape (bAllForm x t p)).witness)
    (i : Term Γ .nat) (f : Nat→Nat) (ρ : DEnv Γ) :
    (bAllRow x t s i).den f ρ=bAllRowV x t (s.den f ρ) (i.den f ρ) := by
  unfold bAllRow bAllRowV
  erw [impOutExact,Pack.den_call]
  rfl

def bAllAnswers {Γ p} (d : SigmaBridge (.nat::Γ) p) (x : Nat) (t : NumTerm)
    (s : Pack Γ (shape (bAllForm x t p)).witness) : Term Γ FTy :=
  let r : Ren Γ (.nat::Γ):=fun {_} i=>.there i
  .lam (extractAt (d.rename r.under) (.var .here) (bAllRow x t (s.rename r) (.var .here)))

theorem bAllAnswersExact {Γ p} (d : SigmaBridge (.nat::Γ) p) (x : Nat) (t : NumTerm)
    (s : Pack Γ (shape (bAllForm x t p)).witness) (f : Nat→Nat) (ρ : DEnv Γ) (i : Nat) :
    (bAllAnswers d x t s).den f ρ i=d.answer f (extendD ρ i) (bAllRowV x t (s.den f ρ) i) := by
  let r : Ren Γ (.nat::Γ):=fun {_} j=>.there j
  let δ : DEnv (.nat::Γ):=extendD ρ i
  change (extractAt (d.rename r.under) (.var .here) (bAllRow x t (s.rename r) (.var .here))).den f δ=_
  rw [extractAtExact,bAllRowExact,Pack.rename_den r s f ρ δ (fun {_} _=>rfl)]
  change (d.rename r.under).answer f (extendD δ i) (bAllRowV x t (s.den f ρ) i)=_
  unfold SigmaBridge.answer
  rw [(d.rename_exact r.under f (extendD ρ i) (extendD δ i) (by intro A j; cases j <;> rfl)).2.1]

def bAllCheck {Γ p} (d : SigmaBridge (.nat::Γ) p) (N k : Term Γ .nat) : Term Γ FTy :=
  let r : Ren Γ (.nat::Γ):=fun {_} i=>.there i
  let i : Term (.nat::Γ) .nat:=.var .here
  let row:=rowAt (d.rename r.under) i
  .lam (.app row.test (lookupCode (k.rename r) (N.rename r) i))

theorem bAllCheckExact {Γ p} (d : SigmaBridge (.nat::Γ) p) (N k : Term Γ .nat)
    (f : Nat→Nat) (ρ : DEnv Γ) (n : Nat) :
    (bAllCheck d N k).den f ρ n=
      d.test.den f (extendD ρ n) (tableLookup (k.den f ρ) (N.den f ρ) n) := by
  let r : Ren Γ (.nat::Γ):=fun {_} j=>.there j
  let δ : DEnv (.nat::Γ):=extendD ρ n
  let i : Term (.nat::Γ) .nat:=.var .here
  change (rowAt (d.rename r.under) i).test.den f δ ((lookupCode (k.rename r) (N.rename r) i).den f δ)=_
  rw [(rowAtExact (d.rename r.under) i f δ).1,lookupCodeExact,
    Term.rename_den r k f ρ δ (fun {_} _=>rfl),Term.rename_den r N f ρ δ (fun {_} _=>rfl)]
  change (d.rename r.under).test.den f (extendD δ n) (tableLookup (k.den f ρ) (N.den f ρ) n)=_
  rw [(d.rename_exact r.under f (extendD ρ n) (extendD δ n) (by intro A j; cases j <;> rfl)).1]

def bAllTest {Γ p} (d : SigmaBridge (.nat::Γ) p) (N : Term Γ .nat) : Term Γ FTy :=
  let r : Ren Γ (.nat::Γ):=fun {_} i=>.there i
  .lam (scan (N.rename r) (bAllCheck (d.rename r.under) (N.rename r) (.var .here)))

def bAllExtract {Γ p} (d : SigmaBridge (.nat::Γ) p) (N : Term Γ .nat) (x : Nat) (t : NumTerm) :
    Term Γ (arrows (shape (bAllForm x t p)).witness .nat) :=
  let W:=(shape (bAllForm x t p)).witness
  let r : Ren Γ (bindCtx W Γ):=liftRen W Γ
  Term.abstract W Γ (tableCode (N.rename r) (bAllAnswers (d.rename r.under) x t (Pack.args W Γ)))

def bAllRejectAt {Γ p} (d : SigmaBridge (.nat::Γ) p) (N : Term Γ .nat) (x : Nat) (t : NumTerm)
    (s : Pack Γ (shape (bAllForm x t p)).witness) : Pack Γ (shape (bAllForm x t p)).counter :=
  let k:=tableCode N (bAllAnswers d x t s)
  let i:=failedIndex N (bAllCheck d N k)
  .cons i (challengeAt (p:=p) d i (bAllRow x t s i))

def bAllCounter {Γ p} (d : SigmaBridge (.nat::Γ) p) (N : Term Γ .nat) (x : Nat) (t : NumTerm) :
    Pack Γ ((shape (bAllForm x t p)).counter.map (arrows (shape (bAllForm x t p)).witness)) :=
  let W:=(shape (bAllForm x t p)).witness
  let r : Ren Γ (bindCtx W Γ):=liftRen W Γ
  Pack.abstract W Γ (bAllRejectAt (d.rename r.under) (N.rename r) x t (Pack.args W Γ))

def bAllSynth {Γ p} (d : SigmaBridge (.nat::Γ) p) (N : Term Γ .nat) (x : Nat) (t : NumTerm) :
    Pack Γ ((shape (bAllForm x t p)).witness.map (arrows [.nat])) :=
  let r : Ren Γ (.nat::.nat::Γ):=fun {_} i=>.there (.there i)
  let i : Term (.nat::.nat::Γ) .nat:=.var .here
  let k : Term (.nat::.nat::Γ) .nat:=.var (.there .here)
  let w:=synthAt (d.rename r.under) i (lookupCode k (N.rename r) i)
  Pack.abstract [.nat] Γ (Pack.abstract [.nat] (.nat::Γ)
    ((Pack.abstract [] (.nat::.nat::Γ) w).append .nil))

def SigmaBridge.bAll {Γ p} (d : SigmaBridge (.nat::Γ) p) (N : Term Γ .nat) (x : Nat) (t : NumTerm) :
    SigmaBridge Γ (bAllForm x t p) :=
  ⟨bAllTest d N,bAllExtract d N x t,bAllCounter d N x t,bAllSynth d N x t⟩

#print axioms SigmaBridge.bAll
#print axioms bAllCheckExact
end Ground.Elementary.Functional
