import NativeReceiptMacroProof
namespace NativeLongAsk.ReceiptProofPlan.Numeric
open NativeLongAsk NativeLazyReceipt NativeLazyReceipt.ReceiptPairing
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false

/-- Fixed finite syntax sorts; all are old numeric-receipt tree
    decoders. No new source proof system or semantic validity
    predicate is encoded by this parser. -/
inductive SynSort where
 | kind | ty | term | step | label | source | sources | macro
 deriving DecidableEq, Repr, Inhabited

def SynSort.idx : SynSort→Nat
 | .kind=>0 | .ty=>1 | .term=>2 | .step=>3 | .label=>4 | .source=>5 | .sources=>6 | .macro=>7

def synSorts : List SynSort := [.kind,.ty,.term,.step,.label,.source,.sources,.macro]

def syntaxValid (s : SynSort) (t : Tree) : Bool := match s with
 | .kind=>(decKind t).isSome | .ty=>(decTy t).isSome | .term=>(decTerm t).isSome
 | .step=>(decStep t).isSome | .label=>(decLabel t).isSome | .source=>(decSource t).isSome
 | .sources=>(decSources t).isSome | .macro=>(decMacro t).isSome
inductive SynPat where
 | atom (n : Nat)
 | anyAtom
 | fork (a b : SynPat)
 | ref (s : SynSort)
 deriving Repr,Inhabited

def chainPat : List SynPat→Nat→SynPat
 | [],t=>.atom t
 | a::as,t=>.fork a (chainPat as t)

def synPatterns : SynSort→List SynPat
 | .kind=>[.atom 0,chainPat [.ref .kind,.ref .kind] 1]
 | .ty=>[chainPat [.anyAtom] 0,chainPat [.ref .ty,.ref .ty] 1,chainPat [.ref .kind,.ref .ty] 2,
    chainPat [.ref .kind,.ref .ty] 3,chainPat [.ref .ty,.ref .ty] 4]
 | .term=>[chainPat [.anyAtom] 0,chainPat [.ref .ty,.ref .term] 1,chainPat [.ref .term,.ref .term] 2,
    chainPat [.ref .kind,.ref .term] 3,chainPat [.ref .term,.ref .ty] 4,chainPat [.ref .term] 5]
 | .step=>[.atom 0,.atom 1,chainPat [.anyAtom] 2,chainPat [.ref .step] 3,chainPat [.ref .step] 4,
    chainPat [.ref .step] 5,chainPat [.ref .step] 6]
 | .label=>[.atom 0,chainPat [.anyAtom] 1]
 | .source=>[chainPat [.ref .term,.ref .term,.ref .label,.ref .step] 0]
 | .sources=>[.atom 0,chainPat [.ref .source,.ref .sources] 1]
 | .macro=>[chainPat [.ref .source,.ref .sources] 0]

def SynPat.match (p : SynPat) (t : Tree) : Bool := match p,t with
 | .atom k,.atom n=>decide (k=n)
 | .anyAtom,.atom _=>true
 | .fork a b,.fork x y=>a.match x && b.match y
 | .ref s,t=>syntaxValid s t
 | _,_=>false

def syntaxPatternValid (s : SynSort) (t : Tree) : Bool := (synPatterns s).any (fun p=>p.match t)

/-- Every sort reference is below a fork in a real constructor
    pattern. This is the exact prior-table recursion guard for
    the arbitrary raw numeral parser. -/
def SynPat.rootRef : SynPat→Bool | .ref _=>true | _=>false

theorem patternRootSafe (s : SynSort) (p : SynPat) (h:p∈synPatterns s) : p.rootRef=false := by
  cases s <;> simp [synPatterns,chainPat] at h <;> repeat
    first | (subst p; rfl) | (rcases h with h|h)

@[simp] theorem someMap1 {A B : Type} (a : Option A) (f : A→B) :
    (do let x←a; pure (f x) : Option B).isSome=a.isSome := by cases a <;> rfl
@[simp] theorem someMap2 {A B C : Type} (a : Option A) (b : Option B) (f : A→B→C) :
    (do let x←a; let y←b; pure (f x y) : Option C).isSome=(a.isSome && b.isSome) := by cases a <;> cases b <;> rfl
@[simp] theorem someMap3 {A B C D : Type} (a : Option A) (b : Option B) (c : Option C) (f : A→B→C→D) :
    (do let x←a; let y←b; let z←c; pure (f x y z) : Option D).isSome=(a.isSome && b.isSome && c.isSome) := by cases a <;> cases b <;> cases c <;> rfl
@[simp] theorem someMap4 {A B C D E : Type} (a : Option A) (b : Option B) (c : Option C) (d : Option D) (f : A→B→C→D→E) :
    (do let x←a; let y←b; let z←c; let w←d; pure (f x y z w) : Option E).isSome=(a.isSome && b.isSome && c.isSome && d.isSome) := by cases a <;> cases b <;> cases c <;> cases d <;> rfl
@[simp] theorem someMap7 {A B C D E F H I : Type} (a:Option A) (b:Option B) (c:Option C) (d:Option D) (e:Option E) (f:Option F) (g:Option H) (k:A→B→C→D→E→F→H→I) :
    (do let x←a; let y←b; let z←c; let w←d; let t←e; let p←f; let q←g; pure (k x y z w t p q) : Option I).isSome=
      (a.isSome && b.isSome && c.isSome && d.isSome && e.isSome && f.isSome && g.isSome) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> cases g <;> rfl

/-- Exact original decoder clauses as finite binary tree grammar.
    Proof below is intentionally separate from arithmetic table
    correctness. Only actual tagged right-chain shapes need
    inspection; a Ref is opaque actual old decoder validity. -/
@[simp] theorem anyAtom_match (t : Tree) : SynPat.match .anyAtom t=(decNat t).isSome := by cases t <;> rfl


@[simp] theorem someBind1 {A B : Type} (a : Option A) (f : A→B) :
    (a.bind fun x => some (f x)).isSome=a.isSome := by cases a <;> rfl
@[simp] theorem someBind2 {A B C : Type} (a : Option A) (b : Option B) (f : A→B→C) :
    (a.bind fun x => b.bind fun y => some (f x y)).isSome=(a.isSome && b.isSome) := by cases a <;> cases b <;> rfl
@[simp] theorem someBind4 {A B C D E : Type} (a : Option A) (b : Option B) (c : Option C) (d : Option D) (f : A→B→C→D→E) :
    (a.bind fun w => b.bind fun x => c.bind fun y => d.bind fun z => some (f w x y z)).isSome=(a.isSome && b.isSome && c.isSome && d.isSome) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem patternExact (s : SynSort) (t : Tree) :
    syntaxPatternValid s t=syntaxValid s t := by
  cases t
  case atom n =>
    rcases n with _ | _ | _ | _ | _ | _ | _ | n <;> (cases s <;> simp [syntaxPatternValid,synPatterns,chainPat,SynPat.match,syntaxValid,decKind,decTy,decTerm,decStep,decLabel,decSource,decSources,decMacro,decNat,Bool.and_assoc,Bool.or_assoc])
  case fork a b =>
    cases b
    case atom n =>
      rcases n with _ | _ | _ | _ | _ | _ | _ | n <;> (cases s <;> simp [syntaxPatternValid,synPatterns,chainPat,SynPat.match,syntaxValid,decKind,decTy,decTerm,decStep,decLabel,decSource,decSources,decMacro,decNat,Bool.and_assoc,Bool.or_assoc])
    case fork b c =>
      cases c
      case atom n =>
        rcases n with _ | _ | _ | _ | _ | _ | _ | n <;> (cases s <;> simp [syntaxPatternValid,synPatterns,chainPat,SynPat.match,syntaxValid,decKind,decTy,decTerm,decStep,decLabel,decSource,decSources,decMacro,decNat,Bool.and_assoc,Bool.or_assoc])
      case fork c d =>
        cases d
        case atom n =>
          rcases n with _ | _ | _ | _ | _ | _ | _ | n <;> (cases s <;> simp [syntaxPatternValid,synPatterns,chainPat,SynPat.match,syntaxValid,decKind,decTy,decTerm,decStep,decLabel,decSource,decSources,decMacro,decNat,Bool.and_assoc,Bool.or_assoc])
        case fork d e =>
          cases e
          case atom n =>
            rcases n with _ | _ | _ | _ | _ | _ | _ | n <;> (cases s <;> simp [syntaxPatternValid,synPatterns,chainPat,SynPat.match,syntaxValid,decKind,decTy,decTerm,decStep,decLabel,decSource,decSources,decMacro,decNat,Bool.and_assoc,Bool.or_assoc])
          case fork e f => (cases s <;> simp [syntaxPatternValid,synPatterns,chainPat,SynPat.match,syntaxValid,decKind,decTy,decTerm,decStep,decLabel,decSource,decSources,decMacro,decNat,Bool.and_assoc,Bool.or_assoc])
end NativeLongAsk.ReceiptProofPlan.Numeric



namespace NativeLongAsk.ReceiptProofPlan.Numeric
open NativeLongAsk Aperture.Bridge Aperture.Code NativeLazyReceipt.ReceiptPairing
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

def anyPR {k} : List (PR k) → PR k
  | [] => .zero
  | a::as => chooseZero a (anyPR as) (numeralPR 1)

theorem anyPR_true {k} (xs : Fin k→Nat) (ps : List (PR k))
    (hb : ∀ p∈ps, p.eval xs=0 ∨ p.eval xs=1) :
    (anyPR ps).eval xs=1 ↔ ∃ p∈ps,p.eval xs=1 := by
  induction ps with
  | nil => simp [anyPR,PR.eval]
  | cons a as ih =>
    rw [anyPR,runChoose]
    rcases hb a (by simp) with h|h
    · rw [h,ite_eq_left rfl,ih (fun p hp=>hb p (by simp [hp]))]
      simp [h]
    · simp [h,runNumeral]

def rowCodeSyntax (n : Nat) : Nat :=
  Aperture.KB.pack (synSorts.map (fun s => bCode (syntaxValid s (treeDecode n))))

def SynPat.compile {k} (tab i x : PR k) : SynPat→PR k
  | .atom n => eqBit x (numeralPR (2*n))
  | .anyAtom => eqBit (one parityPR x) .zero
  | .ref s => wordAt (lookupPR tab i x) (numeralPR s.idx)
  | .fork a b => chooseZero (one parityPR x) .zero
      (andPR (a.compile tab i (one leftPR x)) (b.compile tab i (one rightPR x)))

theorem syntaxRowSlot (s : SynSort) (n : Nat) :
    wordLookup (rowCodeSyntax n) s.idx = bCode (syntaxValid s (treeDecode n)) := by
  cases s <;> simp [wordLookup,rowCodeSyntax,synSorts,SynSort.idx,Aperture.KB.unpack_pack]

theorem tree_fork_child_lt (a b : Tree) :
    treeCode a < treeCode (.fork a b) ∧ treeCode b < treeCode (.fork a b) := by
  have h := diagPair_sum (treeCode (.fork a b)/2)
  have e : treeCode (.fork a b)/2=NativeLazyReceipt.ReceiptPairing.triangle (treeCode a+treeCode b)+treeCode a := by
    simp only [treeCode]; omega
  rw [e,diagCode] at h
  constructor <;> simp only [treeCode] <;> omega

theorem SynPat.compile_exact {k} (p : SynPat) (tab i x : PR k) (xs : Fin k→Nat)
    (t : Tree) (ht : x.eval xs=treeCode t)
    (he : tab.eval xs=Aperture.KB.pack (prior rowCodeSyntax (i.eval xs)))
    (hlt : treeCode t ≤ i.eval xs)
    (hr : p.rootRef=true → treeCode t < i.eval xs) :
    (p.compile tab i x).eval xs=bCode (p.match t) := by
  induction p generalizing x t with
  | atom n =>
    cases t with
    | atom v =>
      simp [SynPat.compile,eqBit,runEq,runNumeral,ht,treeCode,SynPat.match,bCode,PR.eval]
      by_cases e : n=v <;> simp_all <;> omega
    | fork a b =>
      simp [SynPat.compile,eqBit,runEq,runNumeral,ht,treeCode,SynPat.match,bCode,PR.eval]
      omega
  | anyAtom =>
    cases t <;> simp [SynPat.compile,eqBit,runEq,runNumeral,runOne,parityPR_correct,ht,treeCode,SynPat.match,bCode,PR.eval]
  | ref s =>
    have hlt' : x.eval xs < i.eval xs := by rw [ht]; exact hr rfl
    rw [SynPat.compile,wordAt_correct,lookupPR_prior _ _ _ _ _ he hlt',runNumeral,ht,
      syntaxRowSlot,tree_roundtrip]
    rfl
  | fork a b iha ihb =>
    cases t with
    | atom n =>
      simp [SynPat.compile,runChoose,runOne,parityPR_correct,ht,treeCode,SynPat.match,bCode,PR.eval]
    | fork l r =>
      have hl : (one leftPR x).eval xs=treeCode l := by
        rw [runOne,ht,treeCode_fork,(forkPR_children _ _).2.1]
      have hh : (one rightPR x).eval xs=treeCode r := by
        rw [runOne,ht,treeCode_fork,(forkPR_children _ _).2.2]
      have h := tree_fork_child_lt l r
      have ea := iha (one leftPR x) l hl (by omega) (fun _=>by omega)
      have eb := ihb (one rightPR x) r hh (by omega) (fun _=>by omega)
      simp only [SynPat.compile,runChoose,runOne,parityPR_correct,ht,treeCode,
        show (2*(NativeLazyReceipt.ReceiptPairing.triangle (treeCode l+treeCode r)+treeCode l)+1)%2=1 by omega,
        Nat.one_ne_zero,ite_false]
      rw [andPR,runEq,ea,eb,runNumeral]
      cases ha:a.match l <;> cases hb:b.match r <;> simp [ha,hb,SynPat.match,bCode,PR.eval]

def flagAt {k} (tab i : PR k) (s : SynSort) : PR k :=
  anyPR ((synPatterns s).map (fun p=>p.compile tab i i))

theorem flagAt_exact {k} (tab i : PR k) (s : SynSort) (xs : Fin k→Nat)
    (he : tab.eval xs=Aperture.KB.pack (prior rowCodeSyntax (i.eval xs))) :
    (flagAt tab i s).eval xs=bCode (syntaxValid s (treeDecode (i.eval xs))) := by
  have eq (p : SynPat) (hp : p∈synPatterns s) :
      (p.compile tab i i).eval xs=bCode (p.match (treeDecode (i.eval xs))) := by
    apply SynPat.compile_exact p tab i i xs (treeDecode (i.eval xs)) (treeDecode_inverse _).symm he (by rw [treeDecode_inverse]; exact Nat.le_refl _)
    intro h
    rw [patternRootSafe _ _ hp] at h
    contradiction
  have h := anyPR_true xs ((synPatterns s).map (fun p=>p.compile tab i i)) (by
    intro p hp
    obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hp
    rw [eq a ha]
    cases a.match (treeDecode (i.eval xs)) <;> simp [bCode])
  have hs : (flagAt tab i s).eval xs=1 ↔ syntaxPatternValid s (treeDecode (i.eval xs))=true := by
    unfold flagAt
    rw [h]
    simp only [List.mem_map]
    constructor
    · rintro ⟨w,⟨p,hp,rfl⟩,hw⟩
      rw [eq p hp] at hw
      exact List.any_eq_true.mpr ⟨p,hp,(bCode_true _).mp hw⟩
    · intro hh
      obtain ⟨p,hp,hv⟩:=List.any_eq_true.mp hh
      exact ⟨_,⟨p,hp,rfl⟩,by rw [eq p hp,hv];rfl⟩
  have hb : (flagAt tab i s).eval xs=0 ∨ (flagAt tab i s).eval xs=1 := by
    unfold flagAt
    generalize (synPatterns s).map (fun p=>p.compile tab i i)=ps
    induction ps with
    | nil=>exact .inl rfl
    | cons p ps ih =>
      rw [anyPR,runChoose]
      by_cases hz : p.eval xs=0
      · simp [hz,ih]
      · simp [hz,runNumeral]
  rw [patternExact] at hs
  cases e:syntaxValid s (treeDecode (i.eval xs)) with
  | false =>
    rcases hb with h|h
    · exact h
    · exact False.elim (by have hh:=hs.mp h;rw [e] at hh; contradiction)
  | true=> exact hs.mpr e

def syntaxStep : PR 2 :=
  inc (pair (packPR (synSorts.map (flagAt (.proj 0) (.proj 1)))) (.proj 0))
def syntaxTable : PR 1 := .recN .zero syntaxStep

theorem syntaxTable_exact (n : Nat) :
    unary syntaxTable n=Aperture.KB.pack (prior rowCodeSyntax n) := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    change syntaxStep.eval (cons (unary syntaxTable n) (cons n Fin.elim0))=_
    rw [syntaxStep,runInc,runPair,packPR_run]
    have h0 : (PR.proj (0:Fin 2)).eval (cons (unary syntaxTable n) (cons n Fin.elim0))=unary syntaxTable n:=rfl
    rw [h0,ih]
    change Aperture.Batch.encode (Aperture.KB.pack _) (Aperture.KB.pack (prior rowCodeSyntax n)) + 1 = _
    simp only [List.map_map,prior,Aperture.KB.pack]
    congr 3
    apply List.map_congr_left
    intro s _
    exact flagAt_exact _ _ s _ rfl

def syntaxFlagPR (s : SynSort) : PR 1 :=
  wordAt (hd (one syntaxTable (inc (.proj 0)))) (numeralPR s.idx)
theorem actualSyntaxFlagExact (s : SynSort) (n : Nat) :
    unary (syntaxFlagPR s) n=1 ↔ syntaxValid s (treeDecode n)=true := by
  unfold unary syntaxFlagPR
  rw [wordAt_correct,runHd,runOne,runInc,runNumeral]
  change wordLookup (Aperture.Batch.decode (unary syntaxTable (n+1)-1)).1 s.idx=1 ↔ _
  rw [syntaxTable_exact]
  simp only [prior,Aperture.KB.pack,Nat.add_sub_cancel,Aperture.Batch.decoded]
  rw [syntaxRowSlot]
  exact bCode_true _

#print axioms actualSyntaxFlagExact
end NativeLongAsk.ReceiptProofPlan.Numeric
