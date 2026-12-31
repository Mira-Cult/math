import OrdinalAnalysisAdaptersOrbitPositionsTyped436.PackageRepresentation
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping
open NativeLongAsk.ParametricPR.Typed (cn)
variable {g : Nat} {Δ : List Kind} {Γ : List Ty} {A : Ty}

abbrev Hidden := M (.var 1) (.var 0)
abbrev HiddenCtx (Γ : List Ty) := Hidden::((Γ.map (fun a => a.ren (·+1))).map (fun a => a.ren (·+1)))

theorem hiddenP : Graded g (.star::.star::Δ) (.var 1) .star := .var rfl (allowedStar _)
theorem hiddenA : Graded g (.star::.star::Δ) (.var 0) .star := .var rfl (allowedStar _)

def hiddenM : Tm g (.star::.star::Δ) (HiddenCtx Γ) Hidden := Tm.var 0 rfl (MG hiddenP hiddenA)
def hiddenFields : Package g (.star::.star::Δ) (HiddenCtx Γ) (.var 1) (.var 0) := Package.unpack hiddenM hiddenP hiddenA

def underHidden (t : Tm g Δ Γ A) : Tm g (.star::.star::Δ) (HiddenCtx Γ) (A.ren (·+2)) :=
  (((t.weakType .star).weakType .star).weak Hidden).cast (by rw [Ty.ren_comp])

def zeroW : Tm g Δ Γ W := wAbstract (hiddenFields.vec.app hiddenFields.zero)

def childTag (u : Tm g Δ Γ U) : Tm g Δ Γ CN :=
  uUnpack u (receiverAbs hiddenFields.tag) (cnGraded _ _)
def childIndex (u : Tm g Δ Γ U) (b : Tm g Δ Γ CN) : Tm g Δ Γ J :=
  uUnpack u (receiverAbs (hiddenFields.index.app (underHidden b))) (JG _ _)
def childSeed (u : Tm g Δ Γ U) (b : Tm g Δ Γ CN) : Tm g Δ Γ L :=
  uUnpack u (receiverAbs ((liftPackage hiddenM hiddenP hiddenA).app (hiddenFields.seed.app (underHidden b)))) (LG _ _)
def childExtract (u : Tm g Δ Γ U) (b : Tm g Δ Γ CN) (p : Tm g Δ Γ PL) : Tm g Δ Γ L := by
  let y : Tm g (.star::.star::Δ) (HiddenCtx Γ) CN := underHidden b
  let w := (plBank (underHidden p)).app y
  let q := wApply w hiddenM hiddenP hiddenA
  exact uUnpack u (receiverAbs ((liftPackage hiddenM hiddenP hiddenA).app ((hiddenFields.extract.app y).app q))) (LG _ _)

def childHighIdentity (u : Tm g Δ Γ U) : Tm g Δ Γ L := by
  let cb : Tm g Δ Γ (.arr W L) := by
    let v : Tm g Δ (W::Γ) W := Tm.var 0 rfl (WG _ _)
    let b := (childTag u).weak W
    let c := u.weak W
    let r : Tm g (.star::.star::Δ) (HiddenCtx (W::Γ)) L :=
      (liftPackage hiddenM hiddenP hiddenA).app
        ((hiddenFields.extract.app (underHidden b)).app (wApply (underHidden v) hiddenM hiddenP hiddenA))
    exact Tm.lam (WG _ _) (uUnpack c (receiverAbs r) (LG _ _))
  exact lHigh (childTag u) cb

def vectorAt (x : Tm g Δ Γ L) : Tm g Δ Γ PL :=
  plPair (Tm.lam (cnGraded _ _) (copyCoordinate (x.weak CN) (Tm.var 0 rfl (cnGraded _ _)))) x

def vectorFn : Tm g Δ Γ (.arr L PL) := Tm.lam (LG _ _) (vectorAt (Tm.var 0 rfl (LG _ _)))

/-- The high constructor with the exact one-coordinate bank on the
local domain; the callback is delayed in its lexical lambda. -/
def nodeHigh (b : Tm g Δ Γ CN) (h : Tm g Δ Γ (.arr PL L)) : Tm g Δ Γ L := by
  let WΓ := W::Γ
  let v : Tm g Δ WΓ W := Tm.var 0 rfl (WG _ _)
  let bank : Tm g Δ WΓ (.arr CN W) := Tm.lam (cnGraded _ _)
    (chooseNumeral (numericEqualZero (((b.weak W).weak CN)) (Tm.var 0 rfl (cnGraded _ _)))
      (v.weak CN) zeroW (WG _ _))
  exact lHigh b (Tm.lam (WG _ _) ((h.weak W).app (plPair bank lZero)))

def nodeHighFn : Tm g Δ Γ (arrows [CN,.arr PL L] L) :=
  let h := Graded.arr (PLG g Δ) (LG g Δ)
  Tm.lam (cnGraded _ _) (Tm.lam h (nodeHigh (Tm.var 1 rfl (cnGraded _ _)) (Tm.var 0 rfl h)))

/-- Convert a global W-valued callback to the requested local PL
callback, using the designated smaller child as in the paper. -/
def localizeHigh {R : Ty} (u : Tm g Δ Γ U) (b : Tm g Δ Γ CN)
    (f : Tm g Δ Γ (.arr W R)) (hr : Graded g Δ R .star) : Tm g Δ Γ (.arr PL R) := by
  let p : Tm g Δ (PL::Γ) PL := Tm.var 0 rfl (PLG _ _)
  let y := underHidden (b.weak PL)
  let q := wApply ((plBank (underHidden p)).app y) hiddenM hiddenP hiddenA
  let w := packCoordinate hiddenM hiddenP hiddenA q y
  let r := (underHidden (f.weak PL)).app w
  exact Tm.lam (PLG _ _) (uUnpack (u.weak PL) (receiverAbs r) hr)

#print axioms zeroW
#print axioms childExtract
#print axioms childHighIdentity
#print axioms vectorAt
#print axioms nodeHigh
#print axioms localizeHigh
end NativeLongAsk.IterativeCollapseTerms
