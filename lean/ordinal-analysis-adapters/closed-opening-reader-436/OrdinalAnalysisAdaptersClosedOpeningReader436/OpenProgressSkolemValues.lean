import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressSkolemStrategy
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
namespace ParameterFreeReaders.Buchholz.ID.OpenProgress.Skolem
open Aperture.Bridge Aperture.Code Aperture.PRA UniformHenkin PRSource
open Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
noncomputable section
variable {R : Nat→Nat→Prop} {base : Nat→List Nat→Bool} {B : Bank}
variable (parity : GraphParity base) (s : Seed B (thresholdTruth R base 1))
local notation "M" => ModelNumber parity s
local notation "HE" => eqGraphParity (R:=R) parity
local notation "ES" => eqGraphSymbol
local instance instOpsOpenProgressSkolemValues : Ops M := modelOps parity s
local instance instModelOpenProgressSkolemValues : Model M := modelPRA parity s
local notation "D" => s.Definable ES HE
local notation "T" => ModelExpr parity s
open Classical

def ifExpr {n : Nat} (P : (Fin n→M)→Prop) (dP : D P) (f g : T n) : T n where
  value xs:=if P xs then f.value xs else g.value xs
  graph := ((dP.reindex Fin.succ).conj f.graph).disj
    ((dP.reindex Fin.succ).neg.conj g.graph) |>.congr (fun xs=>by
      by_cases h:P (xs ∘ Fin.succ) <;> simp [h])

def firstExpr : T 1 := ModelExpr.one first (ModelExpr.arg 0)
def secondExpr : T 1 := ModelExpr.one second (ModelExpr.arg 0)
def bitExpr (Y : M→Prop) (dY : D (fun xs : Fin 1→M=>Y (xs 0))) : T 1 :=
  ifExpr parity s (fun xs=>Y (xs 0)) dY (ModelExpr.param Aperture.PRA.O) (ModelExpr.param Z)

def witnessExpr : List (Witness parity s)→T 1
  | []=>ModelExpr.param Z
  | w::ws =>
    let a := firstExpr parity s
    let b : T 1 := ModelExpr.param (lit w.position)
    ifExpr parity s (fun xs=>a.value xs=b.value xs) (a.eq b)
      (compose1 parity s w.expr (secondExpr parity s)) (witnessExpr ws)

def assignmentExpr (Y : M→Prop) (dY : D (fun xs : Fin 1→M=>Y (xs 0)))
    (ws : List (Witness parity s)) : T 1 :=
  let a := firstExpr parity s
  let z : T 1 := ModelExpr.param Z
  ifExpr parity s (fun xs=>a.value xs=z.value xs) (a.eq z)
    (compose1 parity s (bitExpr parity s Y dY) (secondExpr parity s)) (witnessExpr parity s ws)

def assigned (Y : M→Prop) (dY : D (fun xs : Fin 1→M=>Y (xs 0)))
    (ws : List (Witness parity s)) (a : M) : M :=
  (assignmentExpr parity s Y dY ws).value (fun _=>a)

theorem firstRead (a : M) : (firstExpr parity s).value (fun _=>a)=Aperture.PRA.Packed.F a := rfl
theorem secondRead (a : M) : (secondExpr parity s).value (fun _=>a)=Aperture.PRA.Packed.G a := rfl

theorem bitAssigned (Y : M→Prop) (dY : D (fun xs : Fin 1→M=>Y (xs 0)))
    (ws : List (Witness parity s)) (a : M) :
    assigned parity s Y dY ws (pairN Z a)=if Y a then Aperture.PRA.O else Z := by
  unfold assigned assignmentExpr
  simp only [ifExpr,firstRead,ModelExpr.param,fstPair,ite_eq_left,compose1,bitExpr,secondRead,sndPair]

theorem witnessAssignedAux (ws : List (Witness parity s)) (w : Witness parity s)
    (h : w∈ws) (nd : (ws.map Witness.position).Nodup) (a : M) :
    (witnessExpr parity s ws).value (fun _=>pairN (lit w.position) a)=w.expr.value (fun _=>a) := by
  induction ws with
  | nil=>simp at h
  | cons v vs ih=>
    have nd' := List.nodup_cons.mp nd
    simp only [witnessExpr,ifExpr,firstRead,ModelExpr.param,fstPair,compose1,secondRead,sndPair]
    rcases List.mem_cons.mp h with he|hm
    · subst v
      simp
    · have hne : (lit w.position : M)≠lit v.position := by
        intro he
        have he' := litInjective _ _ he
        exact nd'.1 (List.mem_map.mpr ⟨w,hm,he'⟩)
      rw [ite_eq_right hne]
      exact ih hm nd'.2

theorem witnessAssigned (Y : M→Prop) (dY : D (fun xs : Fin 1→M=>Y (xs 0)))
    (ws : List (Witness parity s)) (w : Witness parity s)
    (h : w∈ws) (nd : (ws.map Witness.position).Nodup) (pos : 0<w.position) (a : M) :
    assigned parity s Y dY ws (pairN (lit w.position) a)=w.expr.value (fun _=>a) := by
  unfold assigned assignmentExpr
  simp only [ifExpr,firstRead,ModelExpr.param,fstPair]
  have hne : (lit w.position : M)≠Z := by
    intro h
    have e := litInjective w.position 0 h
    omega
  rw [ite_eq_right hne]
  exact witnessAssignedAux parity s ws w h nd a

/-- Total definable graph of the full (unbounded) assignment, from which
arbitrary internal finite prefixes can be collected. -/
def assignedDef (Y : M→Prop) (dY : D (fun xs : Fin 1→M=>Y (xs 0)))
    (ws : List (Witness parity s)) : D (fun xs : Fin 2→M=>xs 1=assigned parity s Y dY ws (xs 0)) :=
  ((assignmentExpr parity s Y dY ws).graph.reindex (Fin.cases 1 (fun _=>0) : Fin 2→Fin 2)).congr
    (fun _=>Iff.rfl)

#print axioms bitAssigned
#print axioms witnessAssigned
#print axioms assignedDef
end
end ParameterFreeReaders.Buchholz.ID.OpenProgress.Skolem
