import OrdinalAnalysisAdaptersClosedOpeningReader436.BoardCaptureInvoke
import OrdinalAnalysisAdaptersClosedOpeningReader436.BoardReaderCompile
import OrdinalAnalysisAdaptersClosedOpeningReader436.BoardReaderMenuFacts
set_option autoImplicit false
namespace Aperture.Graded.Port.DirectReader
open Aperture.Graded ParameterFreeReaders Checked
def sealClosedDir {Γ : List Ty} (B D : Form) (z : Nat)
    (hb : B.fits 1) (hd : D.fits z) (hp : (Form.plug D B).fits z)
    (f : Checked Γ (valueType (.closed B))) (dd : Checked Γ (valueType D)) :
    Checked Γ (valueType (Form.plug D B)) :=
 let pf := valueTypePF (.closed B) z hb
 let F := valueType (.closed B)
 let guarded := app (appendEnv (pad (.closed B) z hb) _) (top pf)
 let opened := openingTerm B D z hb hd hp guarded (dd.weaken F)
 let body := tick (app (appendEnv (wireTermDir (markedShape D B) false z hp) _) opened)
 letIn f body

def sealFoldDir {Γ : List Ty} (B D : Form) (z : Nat)
    (hb : B.fits 1) (hpB : B.plain) (hd : D.fits z) (hp : (Form.plug D B).fits z)
    (f : Checked Γ (valueType (.fold B))) (dd : Checked Γ (valueType D)) :
    Checked Γ (valueType (Form.plug D B)) :=
 let hf : (Form.fold B).fits z := by simp [Form.fits,hb,hpB]
 let pf := valueTypePF (.fold B) z hf
 let F := valueType (.fold B)
 let guarded := app (appendEnv (pad (.fold B) z hf) _) (top pf)
 let opened := openingTerm B D z hb hd hp guarded (dd.weaken F)
 let body := tick (app (appendEnv (wireTermDir (markedShape D B) false z hp) _) opened)
 letIn f body

def sealBranchDir {q : Plan} {m d : Nat} (h : q.valid m d) (rec : Builder m d) (F D : Form) : Template q :=
 if hd : D.fits q.depth then
   if hf : (q.child F).valid m d then
     let dd := defaultVal D q.depth hd _ (canonicalDefaults h)
     match F with
     | .closed b =>
       if he : q.goal=Form.plug D b then
         let hb : b.fits 1 := validFits hf
         let hp : (Form.plug D b).fits q.depth := he ▸ validFits h
         let f : Checked (context q) (valueType (.closed b)) := rec _ hf
         castType (congrArg valueType he.symm) (sealClosedDir b D q.depth hb hd hp f dd)
       else fallback h
     | .fold b =>
       if he : q.goal=Form.plug D b then
         let hb' : (Form.fold b).fits q.depth := validFits hf
         let hb := ((Bool.and_eq_true _ _).mp hb').1
         let bp := ((Bool.and_eq_true _ _).mp hb').2
         let hp : (Form.plug D b).fits q.depth := he ▸ validFits h
         let f : Checked (context q) (valueType (.fold b)) := rec _ hf
         castType (congrArg valueType he.symm) (sealFoldDir b D q.depth hb bp hd hp f dd)
       else fallback h
     | _ => fallback h
   else fallback h
 else fallback h

def compileDigitDir {q : Plan} {m d : Nat} (h : q.valid m d)
    (rec : Builder m d) (a : Nat) : Template q :=
 match q.build m d q.pool.length a with
 | none => fallback h
 | some (.pick i) => ((canonicalPool h).pick i q.goal).getD (fallback h)
 | some (.bind _) => bindBranch h rec
 | some (.feed _ r) => feedBranch h rec r.goal
 | some (.seal r _) =>
   let x := (Form.get d (d+1) (a/5)).2
   let D := (Form.get d (d+1) x).1
   sealBranchDir h rec r.goal D
 | some (.replay r) => replayBranch h rec r.goal

/-- Real closed term synthesis; fuel+1 covers all reachable child
plans. This is a finite branch menu at each plan, not a roster of
arbitrary typed scripts. -/
def compileDir (m d : Nat) : Nat → Builder m d
 | 0 => fun _q h=>fallback h
 | n+1 => fun _q h=>
   chooseMenu ((List.range (Numerical.period d)).map (compileDigitDir h (compileDir m d n))) (fallback h)

def launchBranchDir (m d p : Nat) : Checked [] .nat :=
 if h : p≤d then
   let hv := initialValid m d p h
   let init := compileDir m d (p+1) (Plan.initial p) hv
   let args : Args [] (context (Plan.initial p)) := .cons portGround (.cons portRequest .nil)
   let ground := invoke init (contextPF hv) args
   letIn ground (observe (top (valueTypePF .out 0 (by decide))))
 else tick (num 0)

def boardReaderDir (m d : Nat) : Checked [] .nat :=
 chooseMenu ((List.range (d+1)).map (launchBranchDir m d)) (tick (num 0))

theorem boardReaderDirTyped (m d : Nat) : Typed [] (boardReaderDir m d).term .nat :=
 (boardReaderDir m d).typed

#print axioms boardReaderDirTyped
end Aperture.Graded.Port.DirectReader
