import OrdinalAnalysisAdaptersClosedOpeningReader436.BoardReaderBinderCapture
import GradedClocks.ClosedOpening.Numerical.Period
set_option autoImplicit false
namespace Aperture.Graded.Port.DirectReader
open ParameterFreeReaders Checked
open Aperture.Graded

abbrev Template (q : Plan) := Checked (context q) (valueType q.goal)
abbrev Builder (m d : Nat) := (q : Plan) → q.valid m d → Template q

def fallback {q : Plan} {m d : Nat} (h : q.valid m d) : Template q :=
 defaultVal q.goal q.depth (validFits h) _ (canonicalDefaults h)

def bindBranch {q : Plan} {m d : Nat} (h : q.valid m d) (rec : Builder m d) : Template q :=
 match e : q.goal with
 | .arr a b =>
   if hr : (q.lambda a b).valid m d then
     let hg : (Form.arr a b).fits q.depth := e ▸ validFits h
     let ha := ((Bool.and_eq_true _ _).mp hg).1
     let hb := ((Bool.and_eq_true _ _).mp hg).2
     castType (congrArg valueType e.symm) (bindArrow a b q.depth ha hb (rec (q.lambda a b) hr))
   else fallback h
 | .closed b =>
   if hr : (q.enter b).valid m d then
     let hb : b.fits 1 := (show (Form.closed b).fits q.depth from e ▸ validFits h)
     let body := invoke (rec (q.enter b) hr) (contextPF hr) (raisedCapture h b)
     castType (congrArg valueType e.symm) (bindClosed b q.depth hb body)
   else fallback h
 | .fold b =>
   if hr : (q.store b).valid m d then
     let hf : (Form.fold b).fits q.depth := e ▸ validFits h
     let hb := ((Bool.and_eq_true _ _).mp hf).1
     let hp := ((Bool.and_eq_true _ _).mp hf).2
     let body := invoke (rec (q.store b) hr) (contextPF hr) (frozenCapture h b)
     castType (congrArg valueType e.symm) (bindFold b q.depth hb hp body)
   else fallback h
 | _ => fallback h

def feedBranch {q : Plan} {m d : Nat} (h : q.valid m d) (rec : Builder m d) (D : Form) : Template q :=
 if hd : (q.child D).valid m d then
   if hf : (q.child (.arr D q.goal)).valid m d then
     feedTerm q.goal D q.depth (validFits h) (validFits hd) (rec _ hf) (rec _ hd)
   else fallback h
 else fallback h

def sealBranch {q : Plan} {m d : Nat} (h : q.valid m d) (rec : Builder m d) (F D : Form) : Template q :=
 if hd : D.fits q.depth then
   if hf : (q.child F).valid m d then
     let dd := defaultVal D q.depth hd _ (canonicalDefaults h)
     match F with
     | .closed b =>
       if he : q.goal=Form.plug D b then
         let hb : b.fits 1 := validFits hf
         let hp : (Form.plug D b).fits q.depth := he ▸ validFits h
         let f : Checked (context q) (valueType (.closed b)) := rec _ hf
         castType (congrArg valueType he.symm) (sealClosed b D q.depth hb hd hp f dd)
       else fallback h
     | .fold b =>
       if he : q.goal=Form.plug D b then
         let hb' : (Form.fold b).fits q.depth := validFits hf
         let hb := ((Bool.and_eq_true _ _).mp hb').1
         let bp := ((Bool.and_eq_true _ _).mp hb').2
         let hp : (Form.plug D b).fits q.depth := he ▸ validFits h
         let f : Checked (context q) (valueType (.fold b)) := rec _ hf
         castType (congrArg valueType he.symm) (sealFold b D q.depth hb bp hd hp f dd)
       else fallback h
     | _ => fallback h
   else fallback h
 else fallback h

theorem plugSelf (B : Form) (h : B.fits 1) : Form.plug (.slot 0) B=B := by
 induction B with
 | slot i =>
   have hi : i<1 := of_decide_eq_true h
   have e : i=0 := by omega
   subst i; rfl
 | arr a b ia ib =>
   obtain ⟨ha,hb⟩:= (Bool.and_eq_true _ _).mp h
   simp [Form.plug,ia ha,ib hb]
 | _ => rfl

def replayOpened {Γ : List Ty} (b : Form) (z : Nat) (hz : 0<z)
    (hb : b.fits 1) (hp : b.fits z)
    (F : Form) (hf : F.fits z) (eq : valueType F=.all (.arr X (valueType b)))
    (f : Checked Γ (valueType F)) (dd : Checked Γ X) : Checked Γ (valueType b) :=
 let F' := valueType F
 let pf := valueTypePF F z hf
 let guarded := app (appendEnv (pad F z hf) _) (top pf)
 let e := plugSelf b hb
 let opened := openingTerm b (.slot 0) z hb (decide_eq_true hz) (e.symm ▸ hp) (castType eq guarded) (dd.weaken F')
 let body := tick (letIn (castType (congrArg valueType e) opened)
    (tick (app (appendEnv (pad b z hp) _) (top (valueTypePF b z hp)))))
 letIn f body

def replayBranch {q : Plan} {m d : Nat} (h : q.valid m d) (rec : Builder m d) (F : Form) : Template q :=
 if hz : 0<q.depth then
   if hf : (q.child F).valid m d then
     let dd := canonicalDefaults h ⟨0,hz⟩
     match F with
     | .closed b =>
       if he : q.goal=b then
         let hb : b.fits 1 := validFits hf
         let hp : b.fits q.depth := he ▸ validFits h
         castType (congrArg valueType he.symm) (replayOpened b q.depth hz hb hp (.closed b) (validFits hf) rfl (rec _ hf) dd)
       else fallback h
     | .fold b =>
       if he : q.goal=b then
         let hb' : (Form.fold b).fits q.depth := validFits hf
         let hb := ((Bool.and_eq_true _ _).mp hb').1
         let hp : b.fits q.depth := he ▸ validFits h
         castType (congrArg valueType he.symm) (replayOpened b q.depth hz hb hp (.fold b) (validFits hf) rfl (rec _ hf) dd)
       else fallback h
     | _ => fallback h
   else fallback h
 else fallback h

/-- This tests the actual decorated Build decision, with its exact
finite digit decoder. The displayed child term type is independently
checked, so even an impossible malformed action yields a typed term. -/
def compileDigit {q : Plan} {m d : Nat} (h : q.valid m d)
    (rec : Builder m d) (a : Nat) : Template q :=
 match q.build m d q.pool.length a with
 | none => fallback h
 | some (.pick i) => ((canonicalPool h).pick i q.goal).getD (fallback h)
 | some (.bind _) => bindBranch h rec
 | some (.feed _ r) => feedBranch h rec r.goal
 | some (.seal r _) =>
   let x := (Form.get d (d+1) (a/5)).2
   let D := (Form.get d (d+1) x).1
   sealBranch h rec r.goal D
 | some (.replay r) => replayBranch h rec r.goal

/-- Real closed term synthesis; fuel+1 covers all reachable child
plans. This is a finite branch menu at each plan, not a roster of
arbitrary typed scripts. -/
def compile (m d : Nat) : Nat → Builder m d
 | 0 => fun _q h=>fallback h
 | n+1 => fun _q h=>
   chooseMenu ((List.range (Numerical.period d)).map (compileDigit h (compile m d n))) (fallback h)

theorem initialValid (m d p : Nat) (h : p≤d) : (Plan.initial p).valid m d := by
 simp [Plan.initial,Plan.valid,Form.check,Form.fits,Form.level,Form.heightCode,Entry.check,h]

def launchBranch (m d p : Nat) : Checked [] .nat :=
 if h : p≤d then
   let hv := initialValid m d p h
   let init := compile m d (p+1) (Plan.initial p) hv
   let args : Args [] (context (Plan.initial p)) := .cons portGround (.cons portRequest .nil)
   let ground := invoke init (contextPF hv) args
   letIn ground (observe (top (valueTypePF .out 0 (by decide))))
 else tick (num 0)

def boardReader (m d : Nat) : Checked [] .nat :=
 chooseMenu ((List.range (d+1)).map (launchBranch m d)) (tick (num 0))

theorem boardReaderTyped (m d : Nat) : Typed [] (boardReader m d).term .nat :=
 (boardReader m d).typed

#print axioms bindBranch
#print axioms feedBranch
#print axioms sealBranch
#print axioms replayBranch
#print axioms compile
#print axioms boardReaderTyped
end Aperture.Graded.Port.DirectReader
