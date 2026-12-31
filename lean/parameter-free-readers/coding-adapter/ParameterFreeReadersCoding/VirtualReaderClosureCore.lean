import ParameterFreeReadersCoding.ConfigClosureRule
import ParameterFreeReadersCoding.CandidateSourceStep
import ParameterFreeReadersCoding.CandidateBaseCases
import ParameterFreeReadersCoding.CandidateDraw
import ParameterFreeReadersCoding.GuardedGraphSource
import ParameterFreeReadersCoding.AppSourceTransitions
import ParameterFreeReadersCoding.PolySourceTransitions
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace ParameterFreeReaders.Buchholz.ID.Candidates.Closure
open _root_.ParameterFreeReaders.Buchholz.ID.Candidates

section
open _root_.ParameterFreeReaders.Buchholz.ID.ND (mergeDisj)
variable {B : Bank} {truth : Nat→List Nat→Bool}
def backwardGraph (i step src dst : Nat) (as bs : List NTerm)
    (hB : ConfigClosureRule B truth i step) (hi : i<B.operators.length)
    (h : ∀ env c d l, truth src (as.map (NTerm.eval env)++[c])=true →
      truth step [d,c,l]=true → truth dst (bs.map (NTerm.eval env)++[d])=true) :
    StandardProof B truth [(graphOK i dst bs).neg,graphOK i src as] := by
  refine .weaken ?_ (StandardProof.all [(graphOK i dst bs).neg]
    (.disj (.arith src ((as.map (NTerm.rename Nat.succ))++[.var 0]) false) (.row i (.var 0) true)) ?_)
  · simp [Sequent.Sub,graphOK]
  · change StandardProof B truth (.disj (.arith src ((as.map (NTerm.rename Nat.succ))++[.var 0]) false)
      (.row i (.var 0) true)::[((graphOK i dst bs).neg).rename Nat.succ])
    apply mergeDisj
    apply hB
    apply StandardProof.all _ _
    apply StandardProof.all _ _
    apply mergeDisj
    let sh (xs : List NTerm) := xs.map (NTerm.rename (fun n=>n+3))
    have he : ∀ xs : List NTerm, ((xs.map (NTerm.rename Nat.succ)).map (NTerm.rename Nat.succ)).map (NTerm.rename Nat.succ)=sh xs := by
      intro xs
      simp only [sh,List.map_map]
      congr 1
      funext t
      simp only [Function.comp_def,NTerm.rename_comp]
    simp only [List.map_cons,List.map_nil,Formula.neg_rename,graphOK_shift,Formula.rename,List.map_append]
    -- graphOK_shift consumes the three successively added binders.
    simp only [NTerm.rename,he]
    let P := Formula.row i (.var 0) true
    let S := Formula.arith step [.var 0,.var 2,.var 1] false
    let R := Formula.arith src (sh as++[.var 2]) false
    change StandardProof B truth [P,S,R,(graphOK i dst (sh bs)).neg]
    let Γ : Sequent := [P,S,R]
    have e : StandardProof B truth ((graphOK i dst (sh bs)).neg::Γ) := by
      rw [graphBad]
      apply StandardProof.ex _ _ (.var 0)
      rw [graphBadBodyAt]
      apply StandardProof.conj
      · let D := Formula.arith dst (sh bs++[.var 0]) true
        have d : StandardProof B truth [D,S,R] := by
          apply StandardProof.arithmeticClause
          · intro q hq; simp at hq; rcases hq with rfl|rfl|rfl <;> trivial
          · intro e
            have hmap (xs : List NTerm) : (sh xs).map (NTerm.eval e)=xs.map (NTerm.eval (fun n=>e (n+3))) := by
              simp only [sh,List.map_map]
              congr 1
              funext t
              exact NTerm.evalRename t (fun n=>n+3) e
            by_cases hs : truth step [e 0,e 2,e 1]=true
            · by_cases hr : truth src (as.map (NTerm.eval (fun n=>e (n+3)))++[e 2])=true
              · refine ⟨dst,sh bs++[.var 0],true,by simp [D],?_⟩
                rw [List.map_append,hmap]
                exact h _ _ _ _ hr hs
              · refine ⟨src,sh as++[.var 2],false,by simp [R],?_⟩
                rw [List.map_append,hmap]
                cases er:truth src (as.map (NTerm.eval (fun n=>e (n+3)))++[e 2]) <;> simp_all [NTerm.eval]
            · refine ⟨step,[.var 0,.var 2,.var 1],false,by simp [S],?_⟩
              change truth step [e 0,e 2,e 1]=false
              cases er:truth step [e 0,e 2,e 1] <;> simp_all
        exact .weaken (by simp [Sequent.Sub,D,Γ]) d
      · exact .weaken (by simp [Sequent.Sub,P,Γ,Formula.neg]) (.identity P.neg)
    exact .weaken (by simp [Sequent.Sub,Γ]) e
end


section
open ParameterFreeReaders.Numeric Aperture.Bridge Aperture.KB
open _root_.ParameterFreeReaders.Buchholz.ID.ND (mergeDisj)
variable {B : Bank} {truth : Nat→List Nat→Bool}
def terminalGraph (i step src : Nat) (as : List NTerm)
    (hB : ConfigClosureRule B truth i step) (hi : i<B.operators.length)
    (h : ∀ env c d l, truth src (as.map (NTerm.eval env)++[c])=true → truth step [d,c,l]≠true) :
    StandardProof B truth [graphOK i src as] := by
  unfold graphOK
  apply StandardProof.all [] _
  apply mergeDisj
  apply hB
  apply StandardProof.all _ _
  apply StandardProof.all _ _
  apply mergeDisj
  let sh := as.map (NTerm.rename (fun n=>n+3))
  have he : ((as.map (NTerm.rename Nat.succ)).map (NTerm.rename Nat.succ)).map (NTerm.rename Nat.succ)=sh := by
    simp only [sh,List.map_map]
    congr 1
    funext t
    simp only [Function.comp_def,NTerm.rename_comp]
  simp only [List.map_cons,List.map_nil,Formula.rename,List.map_append,NTerm.rename,he]
  let P := Formula.row i (.var 0) true
  let S := Formula.arith step [.var 0,.var 2,.var 1] false
  let R := Formula.arith src (sh++[.var 2]) false
  change StandardProof B truth [P,S,R]
  have d : StandardProof B truth [S,R] := by
    apply StandardProof.arithmeticClause
    · intro q hq; simp at hq; rcases hq with rfl|rfl <;> trivial
    · intro env
      have hmap : sh.map (NTerm.eval env)=as.map (NTerm.eval (fun n=>env (n+3))) := by
        simp only [sh,List.map_map]
        congr 1
        funext t
        exact NTerm.evalRename t (fun n=>n+3) env
      by_cases hr : truth src (as.map (NTerm.eval (fun n=>env (n+3)))++[env 2])=true
      · refine ⟨step,[.var 0,.var 2,.var 1],false,by simp [S],?_⟩
        change truth step [env 0,env 2,env 1]=false
        cases hs:truth step [env 0,env 2,env 1] with
        | false=>rfl
        | true=>exact False.elim (h _ _ _ _ hr hs)
      · refine ⟨src,sh++[.var 2],false,by simp [R],?_⟩
        rw [List.map_append,hmap]
        cases er:truth src (as.map (NTerm.eval (fun n=>env (n+3)))++[env 2]) <;> simp_all [NTerm.eval]
  exact .weaken (by simp [Sequent.Sub]) d
def terminalDone (history : PR 2) (p : PR 3) (i : Nat)
    (hB : ConfigClosureRule B (runtimeTruth history p) i stepSymbol) (hi : i<B.operators.length) (v : NTerm) :
    StandardProof B (runtimeTruth history p) [retOK (codedRuntimeSymbols i) v (.num (pack [0]))] := by
  change StandardProof B (runtimeTruth history p) [graphOK i 7 [v,.num (pack [0])]]
  apply terminalGraph i stepSymbol 7 _ hB hi
  intro env c d l h1 h2
  change runtimeTruth history p 7 [v.eval env,pack [0],c]=true at h1
  rw [truthRet] at h1
  rw [truthStep,h1,terminalRaw] at h2
  omega
def numeralBack (history : PR 2) (p : PR 3) (i n : Nat)
    (hB : ConfigClosureRule B (runtimeTruth history p) i stepSymbol) (hi : i<B.operators.length) (e k : NTerm) :
    StandardProof B (runtimeTruth history p)
      [(retOK (codedRuntimeSymbols i) (.num (pack [0,n])) k).neg,
       evalOK (codedRuntimeSymbols i) (.num (pack [1,n])) e k] := by
  change StandardProof B (runtimeTruth history p)
    [(graphOK i 7 [.num (pack [0,n]),k]).neg,graphOK i 11 [.num (pack [1,n]),e,k]]
  apply backwardGraph i stepSymbol 11 7 _ _ hB hi
  intro env c d l h1 h2
  change runtimeTruth history p 11 [pack [1,n],e.eval env,k.eval env,c]=true at h1
  change runtimeTruth history p 7 [pack [0,n],k.eval env,d]=true
  rw [truthEval] at h1
  rw [truthStep,h1,numeralEvalRaw] at h2
  apply (truthRet _ _ _ _ _).mpr
  split at h2 <;> omega
end


section
open ParameterFreeReaders.Numeric Aperture.Bridge Aperture.KB
open PRSource (graphAtom graphSymbol prGraphTotal bindGraphClosed GraphParity)
open _root_.ParameterFreeReaders.Buchholz.ID.ND (mergeDisj)
variable {B : Bank}
def drawBackGraph (history : PR 2) (p : PR 3) (i : Nat)
    (hB : ConfigClosureRule B (runtimeTruth history p) i stepSymbol) (hi : i<B.operators.length) (e k : NTerm) :
    StandardProof B (runtimeTruth history p)
      [(graphOK i 21 [k]).neg,evalOK (codedRuntimeSymbols i) (.num (pack [6])) e k] := by
  change StandardProof B (runtimeTruth history p)
    [(graphOK i 21 [k]).neg,graphOK i 11 [.num (pack [6]),e,k]]
  apply backwardGraph i stepSymbol 11 21 _ _ hB hi
  intro env c d l h1 h2
  change runtimeTruth history p 11 [pack [6],e.eval env,k.eval env,c]=true at h1
  change runtimeTruth history p 21 [k.eval env,d]=true
  rw [truthEval] at h1
  rw [truthStep,h1,drawEvalRaw] at h2
  have hd : d=pack [1,pack [0,l],k.eval env] := by omega
  rw [truthNumReturn,hd]
  simp [unpack_pack]
def drawFundamental (history : PR 2) (p : PR 3) (i : Nat)
    (hB : ConfigClosureRule B (runtimeTruth history p) i stepSymbol) (hi : i<B.operators.length)
    (e k : NTerm) : StandardProof B (runtimeTruth history p)
      [(goodNatAt i k).neg,evalOK (codedRuntimeSymbols i) (.num (pack [6])) e k] := by
  apply StandardProof.cut _ (graphOK i 21 [k])
  · exact .weaken (by simp [Sequent.Sub]) (goodToNumReturn history p i k)
  · exact .weaken (by simp [Sequent.Sub]) (drawBackGraph history p i hB hi e k)
end


section
open ParameterFreeReaders.Buchholz.ID.ND (mergeDisj)
variable {B : Bank} {truth : Nat→List Nat→Bool}
def backwardGraphGuarded (i step src dst : Nat) (as bs : List NTerm) (gs : List Guard)
    (hB : ConfigClosureRule B truth i step) (hi : i<B.operators.length)
    (h : ∀ env c d l, (∀ g∈gs,g.holds truth env) → truth src (as.map (NTerm.eval env)++[c])=true →
      truth step [d,c,l]=true → truth dst (bs.map (NTerm.eval env)++[d])=true) :
    StandardProof B truth ((graphOK i dst bs).neg::graphOK i src as::gs.map Guard.falseLit) := by
  refine .weaken ?_ (StandardProof.all ((graphOK i dst bs).neg::gs.map Guard.falseLit)
    (.disj (.arith src ((as.map (NTerm.rename Nat.succ))++[.var 0]) false) (.row i (.var 0) true)) ?_)
  · simp only [Sequent.Sub,List.mem_cons,graphOK]; grind
  · apply mergeDisj
    apply hB
    apply StandardProof.all _ _
    apply StandardProof.all _ _
    apply mergeDisj
    let sh (xs : List NTerm) := xs.map (NTerm.rename (fun n=>n+3))
    have he : ∀ xs : List NTerm, ((xs.map (NTerm.rename Nat.succ)).map (NTerm.rename Nat.succ)).map (NTerm.rename Nat.succ)=sh xs := by
      intro xs
      simp only [sh,List.map_map]
      congr 1
      funext t
      simp only [Function.comp_def,NTerm.rename_comp]
    simp only [List.map_cons,Formula.neg_rename,graphOK_shift,Formula.rename,List.map_append,NTerm.rename,he]
    rw [Guard.shiftFalse3]
    let P := Formula.row i (.var 0) true
    let S := Formula.arith step [.var 0,.var 2,.var 1] false
    let R := Formula.arith src (sh as++[.var 2]) false
    let gs' := (gs.map (fun g=>g.shift 3)).map Guard.falseLit
    change StandardProof B truth (P::S::R::(graphOK i dst (sh bs)).neg::gs')
    let Γ : Sequent := P::S::R::gs'
    have e : StandardProof B truth ((graphOK i dst (sh bs)).neg::Γ) := by
      rw [graphBad]
      apply StandardProof.ex _ _ (.var 0)
      rw [graphBadBodyAt]
      apply StandardProof.conj
      · let D := Formula.arith dst (sh bs++[.var 0]) true
        have d : StandardProof B truth (D::S::R::gs') := by
          apply StandardProof.arithmeticClause
          · intro q hq
            simp only [List.mem_cons] at hq
            rcases hq with rfl|rfl|rfl|hq
            · trivial
            · trivial
            · trivial
            · obtain ⟨g,hg,rfl⟩:=List.mem_map.mp hq
              trivial
          · intro e
            have hmap (xs : List NTerm) : (sh xs).map (NTerm.eval e)=xs.map (NTerm.eval (fun n=>e (n+3))) := by
              simp only [sh,List.map_map]
              congr 1
              funext t
              exact NTerm.evalRename t (fun n=>n+3) e
            by_cases hg : ∀ g∈gs,g.holds truth (fun n=>e (n+3))
            · by_cases hs : truth step [e 0,e 2,e 1]=true
              · by_cases hr : truth src (as.map (NTerm.eval (fun n=>e (n+3)))++[e 2])=true
                · refine ⟨dst,sh bs++[.var 0],true,by exact List.mem_cons_self,?_⟩
                  rw [List.map_append,hmap]
                  exact h _ _ _ _ hg hr hs
                · refine ⟨src,sh as++[.var 2],false,by exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),?_⟩
                  rw [List.map_append,hmap]
                  cases er:truth src (as.map (NTerm.eval (fun n=>e (n+3)))++[e 2]) <;> simp_all [NTerm.eval]
              · refine ⟨step,[.var 0,.var 2,.var 1],false,by exact List.mem_cons_of_mem _ List.mem_cons_self,?_⟩
                change truth step [e 0,e 2,e 1]=false
                cases er:truth step [e 0,e 2,e 1] <;> simp_all
            · classical
              have hfail : ∃ g∈gs,¬g.holds truth (fun n=>e (n+3)) := by
                by_cases hno : ∃ g∈gs,¬g.holds truth (fun n=>e (n+3))
                · exact hno
                · exact False.elim (hg (fun g hm=>Classical.byContradiction (fun hn=>hno ⟨g,hm,hn⟩)))
              obtain ⟨g,hm,hbad⟩:=hfail
              let g' := g.shift 3
              have hm' : g'.falseLit∈gs' := List.mem_map.mpr ⟨g',List.mem_map.mpr ⟨g,hm,rfl⟩,rfl⟩
              have hn' : ¬g'.holds truth e := fun hyes=>hbad ((Guard.shiftHold _ _ _ _).mp hyes)
              refine ⟨g'.symbol,g'.args,!g'.sign,?_,?_⟩
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm'))
              · unfold Guard.holds at hn'
                cases hb:g'.sign <;> cases er:truth g'.symbol (g'.args.map (NTerm.eval e)) <;> simp [hb,er] at hn' ⊢
        exact .weaken (by simp only [Sequent.Sub,List.mem_cons,D,Γ]; grind) d
      · exact .weaken (by simp only [Sequent.Sub,List.mem_cons,List.not_mem_nil,or_false,P,Γ,Formula.neg]; grind) (.identity P.neg)
    exact .weaken (by simp only [Sequent.Sub,List.mem_cons,Γ]; grind) e
end


section
open ParameterFreeReaders.Numeric Aperture.Bridge Aperture.KB
open PRSource (graphAtom graphSymbol)
variable {B : Bank}
def appEvalBack (history : PR 2) (p : PR 3) (i f x : Nat)
    (hB : ConfigClosureRule B (runtimeTruth history p) i stepSymbol) (hi : i<B.operators.length) (e k q : NTerm) :
    StandardProof B (runtimeTruth history p)
      [(evalOK (codedRuntimeSymbols i) (.num f) e q).neg,
       evalOK (codedRuntimeSymbols i) (.num (pack [3,f,x])) e k,
       (graphAtom argFramePR [.num x,e,k] q).neg] := by
  change StandardProof B (runtimeTruth history p)
    ((graphOK i 11 [.num f,e,q]).neg::graphOK i 11 [.num (pack [3,f,x]),e,k]::
      [graphGuard argFramePR [.num x,e,k] q].map Guard.falseLit)
  apply backwardGraphGuarded i stepSymbol 11 11 _ _ _ hB hi
  intro env c d l hg h1 h2
  have hq := (argFrameGuardExact history p (.num x) e k q env).mp (hg _ List.mem_cons_self)
  change q.eval env=pack [1,x,e.eval env,k.eval env] at hq
  change runtimeTruth history p 11 [pack [3,f,x],e.eval env,k.eval env,c]=true at h1
  change runtimeTruth history p 11 [f,e.eval env,q.eval env,d]=true
  rw [truthEval] at h1
  rw [truthStep,h1,appEvalRaw] at h2
  apply (truthEval _ _ _ _ _ _).mpr
  rw [hq]
  split at h2 <;> omega
def appArgBack (history : PR 2) (p : PR 3) (i x : Nat)
    (hB : ConfigClosureRule B (runtimeTruth history p) i stepSymbol) (hi : i<B.operators.length) (v e k q b : NTerm) :
    StandardProof B (runtimeTruth history p)
      [(evalOK (codedRuntimeSymbols i) (.num x) e b).neg,retOK (codedRuntimeSymbols i) v q,
       (graphAtom argFramePR [.num x,e,k] q).neg,(graphAtom fnFramePR [v,k] b).neg] := by
  change StandardProof B (runtimeTruth history p)
    ((graphOK i 11 [.num x,e,b]).neg::graphOK i 7 [v,q]::
      [graphGuard argFramePR [.num x,e,k] q,graphGuard fnFramePR [v,k] b].map Guard.falseLit)
  apply backwardGraphGuarded i stepSymbol 7 11 _ _ _ hB hi
  intro env c d l hg h1 h2
  have hq := (argFrameGuardExact history p (.num x) e k q env).mp (hg _ List.mem_cons_self)
  have hb := (fnFrameGuardExact history p v k b env).mp (hg _ (List.mem_cons_of_mem _ List.mem_cons_self))
  change runtimeTruth history p 7 [v.eval env,q.eval env,c]=true at h1
  change runtimeTruth history p 11 [x,e.eval env,b.eval env,d]=true
  rw [truthRet,hq] at h1
  change c=pack [1,v.eval env,pack [1,x,e.eval env,k.eval env]] at h1
  rw [truthStep,h1,appArgRaw] at h2
  apply (truthEval _ _ _ _ _ _).mpr
  rw [hb]
  split at h2 <;> omega
def appFnBack (history : PR 2) (p : PR 3) (i : Nat)
    (hB : ConfigClosureRule B (runtimeTruth history p) i stepSymbol) (hi : i<B.operators.length) (v a k b : NTerm) :
    StandardProof B (runtimeTruth history p)
      [(callOK (codedRuntimeSymbols i) v a k).neg,retOK (codedRuntimeSymbols i) a b,
       (graphAtom fnFramePR [v,k] b).neg] := by
  change StandardProof B (runtimeTruth history p)
    ((graphOK i 9 [v,a,k]).neg::graphOK i 7 [a,b]::[graphGuard fnFramePR [v,k] b].map Guard.falseLit)
  apply backwardGraphGuarded i stepSymbol 7 9 _ _ _ hB hi
  intro env c d l hg h1 h2
  have hb := (fnFrameGuardExact history p v k b env).mp (hg _ List.mem_cons_self)
  change runtimeTruth history p 7 [a.eval env,b.eval env,c]=true at h1
  change runtimeTruth history p 9 [v.eval env,a.eval env,k.eval env,d]=true
  rw [truthRet,hb] at h1
  rw [truthStep,h1,appFnRaw] at h2
  apply (truthCall _ _ _ _ _ _).mpr
  split at h2 <;> omega
end


section
open ParameterFreeReaders.Numeric Aperture.Bridge Aperture.KB
open PRSource (graphAtom graphSymbol)
variable {B : Bank}
def genEvalBack (history : PR 2) (p : PR 3) (i t : Nat)
    (hB : ConfigClosureRule B (runtimeTruth history p) i stepSymbol) (hi : i<B.operators.length) (e k v : NTerm) :
    StandardProof B (runtimeTruth history p)
      [(retOK (codedRuntimeSymbols i) v k).neg,evalOK (codedRuntimeSymbols i) (.num (pack [4,t])) e k,
       (graphAtom polyValuePR [.num t,e] v).neg] := by
  change StandardProof B (runtimeTruth history p)
    ((graphOK i 7 [v,k]).neg::graphOK i 11 [.num (pack [4,t]),e,k]::[graphGuard polyValuePR [.num t,e] v].map Guard.falseLit)
  apply backwardGraphGuarded i stepSymbol 11 7 _ _ _ hB hi
  intro env c d l hg h1 h2
  have hv := (polyValueGuardExact history p t e v env).mp (hg _ List.mem_cons_self)
  change runtimeTruth history p 11 [pack [4,t],e.eval env,k.eval env,c]=true at h1
  change runtimeTruth history p 7 [v.eval env,k.eval env,d]=true
  rw [truthEval] at h1
  rw [truthStep,h1,genEvalRaw] at h2
  apply (truthRet _ _ _ _ _).mpr
  rw [hv]
  split at h2 <;> omega
def specEvalBack (history : PR 2) (p : PR 3) (i t : Nat)
    (hB : ConfigClosureRule B (runtimeTruth history p) i stepSymbol) (hi : i<B.operators.length) (e k q : NTerm) :
    StandardProof B (runtimeTruth history p)
      [(evalOK (codedRuntimeSymbols i) (.num t) e q).neg,evalOK (codedRuntimeSymbols i) (.num (pack [5,t])) e k,
       (graphAtom openFramePR [k] q).neg] := by
  change StandardProof B (runtimeTruth history p)
    ((graphOK i 11 [.num t,e,q]).neg::graphOK i 11 [.num (pack [5,t]),e,k]::[graphGuard openFramePR [k] q].map Guard.falseLit)
  apply backwardGraphGuarded i stepSymbol 11 11 _ _ _ hB hi
  intro env c d l hg h1 h2
  have hq := (openFrameGuardExact history p k q env).mp (hg _ List.mem_cons_self)
  change runtimeTruth history p 11 [pack [5,t],e.eval env,k.eval env,c]=true at h1
  change runtimeTruth history p 11 [t,e.eval env,q.eval env,d]=true
  rw [truthEval] at h1
  rw [truthStep,h1,specEvalRaw] at h2
  apply (truthEval _ _ _ _ _ _).mpr
  rw [hq]
  split at h2 <;> omega
def openReturnBack (history : PR 2) (p : PR 3) (i : Nat)
    (hB : ConfigClosureRule B (runtimeTruth history p) i stepSymbol) (hi : i<B.operators.length) (v k q : NTerm) :
    StandardProof B (runtimeTruth history p)
      [(openOK (codedRuntimeSymbols i) v k).neg,retOK (codedRuntimeSymbols i) v q,
       (graphAtom openFramePR [k] q).neg] := by
  change StandardProof B (runtimeTruth history p)
    ((graphOK i 13 [v,k]).neg::graphOK i 7 [v,q]::[graphGuard openFramePR [k] q].map Guard.falseLit)
  apply backwardGraphGuarded i stepSymbol 7 13 _ _ _ hB hi
  intro env c d l hg h1 h2
  have hq := (openFrameGuardExact history p k q env).mp (hg _ List.mem_cons_self)
  change runtimeTruth history p 7 [v.eval env,q.eval env,c]=true at h1
  change runtimeTruth history p 13 [v.eval env,k.eval env,d]=true
  rw [truthRet,hq] at h1
  rw [truthStep,h1,openReturnRaw] at h2
  apply (truthOpen _ _ _ _ _).mpr
  split at h2 <;> omega
end

end ParameterFreeReaders.Buchholz.ID.Candidates.Closure
