import NativeQueryComputability.RawSyntaxTasks
import ArithmeticCodingMathlib.ComputableListFold


/-! Composition rules for the raw native CPS compiler: arbitrary
numeric-input type/term fields can be assembled by total recursive
functions, in the exact historical syntax coding. -/
namespace NativeQuery.NativeRawChurchComputable
open NativeLongAsk (Term Ty CN levelKind)
open NativeQuery.NativeRawChurchBuilders NativeQuery.NativeRawShifts NativeQuery.NativeSyntaxPrimcodable
open NativeQuery.NativeChurchBuilders NativeQuery.NativeTypedBuilders NativeQuery.AddressedTypeTranslation
open scoped NativeQuery.NativeSyntaxPrimcodable
variable {α : Type} [Primcodable α]
set_option maxHeartbeats 40000

private theorem lamC {a : α→Ty} {t : α→Term} (ha : Computable a) (ht : Computable t) :
    Computable (fun x=>Term.lam (a x) (t x)) := termLamPR.to_comp.comp ha ht
private theorem appC {f t : α→Term} (hf : Computable f) (ht : Computable t) :
    Computable (fun x=>Term.app (f x) (t x)) := termAppPR.to_comp.comp hf ht
private theorem genC {k : α→NativeLongAsk.Kind} {t : α→Term} (hk : Computable k) (ht : Computable t) :
    Computable (fun x=>Term.gen (k x) (t x)) := termGenPR.to_comp.comp hk ht
private theorem specC {f : α→Term} {a : α→Ty} (hf : Computable f) (ha : Computable a) :
    Computable (fun x=>Term.spec (f x) (a x)) := termSpecPR.to_comp.comp hf ha
private theorem arrC {a b : α→Ty} (ha : Computable a) (hb : Computable b) :
    Computable (fun x=>Ty.arr (a x) (b x)) := arrPR.to_comp.comp ha hb
private theorem allC {a : α→Ty} (ha : Computable a) :
    Computable (fun x=>Ty.all .star (a x)) := allPR.to_comp.comp (Computable.const NativeLongAsk.Kind.star) ha
private theorem wC {t : α→Term} (ht : Computable t) :
    Computable (fun x=>weaken (t x)) := weakenComputable.comp ht
private theorem twC {t : α→Term} (ht : Computable t) :
    Computable (fun x=>tyWeaken (t x)) := tyWeakenComputable.comp ht
private theorem trC {a : α→Ty} (ha : Computable a) :
    Computable (fun x=>(a x).ren (·+1)) := tyRenComputable.comp ha
private theorem kC (x : Term) : Computable (fun _ : α=>x) := Computable.const x
private theorem tC (x : Ty) : Computable (fun _ : α=>x) := Computable.const x
private theorem cC {a : α→Ty} (ha : Computable a) : Computable (fun x=>C (a x)) :=
  arrC ha (tC (.arr CN CN))
private theorem mC {a : α→Ty} (ha : Computable a) : Computable (fun x=>M (a x)) :=
  arrC (tC CN) (arrC (cC ha) (tC CN))
private theorem pC {a b : α→Ty} (ha : Computable a) (hb : Computable b) : Computable (fun x=>PairType (a x) (b x)) :=
  allC (arrC (arrC (trC ha) (arrC (trC hb) (tC X))) (tC X))

theorem etaComp {a : α→Ty} {t : α→Term} (ha : Computable a) (ht : Computable t) :
    Computable (fun x=>etaRaw (a x) (t x)) := by
  exact lamC (tC CN) (lamC (cC ha) (appC (appC (kC (v 0)) (wC (wC ht))) (kC (v 1))))

theorem bindComp {a b : α→Ty} {m f : α→Term} (ha : Computable a) (hb : Computable b)
    (hm : Computable m) (hf : Computable f) :
    Computable (fun x=>bindRaw (a x) (b x) (m x) (f x)) := by
  exact lamC (tC CN) (lamC (cC hb) (appC (appC (wC (wC hm)) (kC (v 1)))
    (lamC ha (lamC (tC CN) (appC (appC (appC (wC (wC (wC (wC hf)))) (kC (v 1))) (kC (v 0))) (kC (v 2)))))))

theorem iterComp {a : α→Ty} {n f z : α→Term} (ha : Computable a)
    (hn : Computable n) (hf : Computable f) (hz : Computable z) :
    Computable (fun x=>iterRaw (a x) (n x) (f x) (z x)) := by
  exact appC (appC (specC hn ha) hf) hz

theorem succComp {n : α→Term} (hn : Computable n) :
    Computable (fun x=>succRaw (n x)) := by
  exact genC (Computable.const NativeLongAsk.Kind.star) (lamC (tC fX) (lamC (tC X)
    (appC (kC (v 1)) (iterComp (tC X) (wC (wC (twC hn))) (kC (v 1)) (kC (v 0))))))

theorem pairComp {a b : α→Ty} {u w : α→Term} (ha : Computable a) (hb : Computable b)
    (hu : Computable u) (hw : Computable w) :
    Computable (fun x=>mkPairRaw (a x) (b x) (u x) (w x)) := by
  exact genC (Computable.const NativeLongAsk.Kind.star) (lamC (arrC (trC ha) (arrC (trC hb) (tC X)))
    (appC (appC (kC (v 0)) (wC (twC hu))) (wC (twC hw))))

theorem fstComp {a b : α→Ty} {p : α→Term} (ha : Computable a) (hb : Computable b)
    (hp : Computable p) : Computable (fun x=>fstRaw (a x) (b x) (p x)) := by
  exact appC (specC hp ha) (lamC ha (lamC hb (kC (v 1))))

theorem sndComp {a b : α→Ty} {p : α→Term} (ha : Computable a) (hb : Computable b)
    (hp : Computable p) : Computable (fun x=>sndRaw (a x) (b x) (p x)) := by
  exact appC (specC hp hb) (lamC ha (lamC hb (kC (v 0))))

theorem recComp {a : α→Ty} {z h n : α→Term} (ha : Computable a)
    (hz : Computable z) (hh : Computable h) (hn : Computable n) :
    Computable (fun x=>recRaw (a x) (z x) (h x) (n x)) := by
  have hM := mC ha
  have hP := pC (tC CN) hM
  have hix := fstComp (tC CN) hM (kC (v 0))
  have hm := sndComp (tC CN) hM (kC (v 0))
  have hs := pairComp (tC CN) hM (succComp hix)
    (bindComp ha ha hm (lamC ha
      (bindComp (arrC ha hM) ha (appC (wC (wC hh)) (wC hix))
        (lamC (arrC ha hM) (appC (kC (v 0)) (kC (v 1)))))))
  exact sndComp (tC CN) hM (iterComp hP hn (lamC hP hs)
    (pairComp (tC CN) hM (kC (NativeLongAsk.numeral 0)) (etaComp ha hz)))

#print axioms recComp
#print axioms pairComp
#print axioms bindComp
end NativeQuery.NativeRawChurchComputable


/-! A finite instruction machine for the raw CPS recipe. Its state and
program use only ordinary primitive-recursive coded products/lists; no
dependent typing proofs are encoded or searched for by this assembly. -/
namespace NativeQuery.NativeRecipeAssembly
open NativeLongAsk (Term Ty CN levelKind)
open NativeQuery.NativeCPSRecipe NativeQuery.NativeRawChurchBuilders NativeQuery.NativeRawChurchComputable
open NativeQuery.AddressedTypeTranslation NativeQuery.NativeSyntaxPrimcodable
open scoped NativeQuery.NativeSyntaxPrimcodable
abbrev Instruction := Nat × Ty × Ty × Nat × Nat × Nat
abbrev Stack := List (Term × Term)
def dummy : Term × Term := (v 0,v 0)
def inst (tag : Nat) (a b : Ty := CN) (i j k : Nat := 0) : Instruction := (tag,a,b,i,j,k)
def packed (r : RawOutput) : Term × Term := (r.computation,r.value)
def etaPair (a : Ty) (v : Term) : Term × Term := (etaRaw a v,v)

def instructions : Recipe→List Instruction
  | .ret i a=>[inst 0 a CN i]
  | .lam a b body=>instructions body++[inst 1 a b]
  | .zero=>[inst 2]
  | .succ i=>[inst 3 CN CN i]
  | .call i j=>[inst 4 CN CN i j]
  | .bind a b m f=>instructions m++instructions f++[inst 5 a b]
  | .recN a i j k=>[inst 6 a CN i j k]
  | .gen keep j a body=>instructions body++[inst 7 a CN (if keep then 1 else 0) j]
  | .spec a arg body=>instructions body++[inst 8 a arg]

def top (s : Stack) (i : Nat) := s[i]?.getD dummy

def step (s : Stack) (w : Instruction) : Stack :=
  let tag := w.1; let a := w.2.1; let b := w.2.2.1
  let i := w.2.2.2.1; let j := w.2.2.2.2.1; let k := w.2.2.2.2.2
  let t := top s 0; let u := top s 1
  bif tag==0 then etaPair a (v i)::s
  else bif tag==1 then etaPair (.arr a (M b)) (.lam a t.1)::s.drop 1
  else bif tag==2 then etaPair CN (NativeLongAsk.numeral 0)::s
  else bif tag==3 then (etaRaw CN (succRaw (v i)),v 0)::s
  else bif tag==4 then (.app (v i) (v j),v 0)::s
  else bif tag==5 then (bindRaw a b u.1 (.lam a t.1),v 0)::s.drop 2
  else bif tag==6 then (recRaw a (v i) (v j) (v k),v 0)::s
  else bif tag==7 then etaPair a (bif i==1 then .gen (levelKind j) t.2 else t.2)::s.drop 1
  else bif tag==8 then etaPair a (.spec t.2 b)::s.drop 1
  else s

set_option maxHeartbeats 200000
set_option maxRecDepth 5000
theorem stepComputable : Computable₂ step := by
  apply Computable₂.mk
  let A := Stack×Instruction
  have hs : Computable (fun p : A=>p.1) := Computable.fst
  have htag : Computable (fun p : A=>p.2.1) := Computable.fst.comp Computable.snd
  have ha : Computable (fun p : A=>p.2.2.1) := Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hb : Computable (fun p : A=>p.2.2.2.1) := Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have hi : Computable (fun p : A=>p.2.2.2.2.1) := Computable.fst.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd)))
  have hj : Computable (fun p : A=>p.2.2.2.2.2.1) := Computable.fst.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))))
  have hk : Computable (fun p : A=>p.2.2.2.2.2.2) := Computable.snd.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))))
  have ht : Computable (fun p : A=>top p.1 0) := Computable.option_getD (Computable.list_getElem?.comp hs (Computable.const 0)) (Computable.const dummy)
  have hu : Computable (fun p : A=>top p.1 1) := Computable.option_getD (Computable.list_getElem?.comp hs (Computable.const 1)) (Computable.const dummy)
  have ht1 := Computable.fst.comp ht
  have ht2 := Computable.snd.comp ht
  have hu1 := Computable.fst.comp hu
  have hd1 := Primrec.list_drop.to_comp.comp (Computable.const (α:=A) 1) hs
  have hd2 := Primrec.list_drop.to_comp.comp (Computable.const (α:=A) 2) hs
  have vi := termVarPR.to_comp.comp hi
  have vj := termVarPR.to_comp.comp hj
  have vk := termVarPR.to_comp.comp hk
  have zt := Computable.const (α:=A) (v 0)
  have cn := Computable.const (α:=A) CN
  have zer := Computable.const (α:=A) (NativeLongAsk.numeral 0)
  have hM := arrPR.to_comp.comp cn (arrPR.to_comp.comp (arrPR.to_comp.comp hb (Computable.const (.arr CN CN))) cn)
  have hr0 := Computable.list_cons.comp ((etaComp ha vi).pair vi) hs
  have hl := termLamPR.to_comp.comp ha ht1
  have hfun := arrPR.to_comp.comp ha hM
  have hr1 := Computable.list_cons.comp ((etaComp hfun hl).pair hl) hd1
  have hr2 := Computable.list_cons.comp ((etaComp cn zer).pair zer) hs
  have hr3 := Computable.list_cons.comp ((etaComp cn (succComp vi)).pair zt) hs
  have hr4 := Computable.list_cons.comp ((termAppPR.to_comp.comp vi vj).pair zt) hs
  have hr5 := Computable.list_cons.comp ((bindComp ha hb hu1 hl).pair zt) hd2
  have hr6 := Computable.list_cons.comp ((recComp ha vi vj vk).pair zt) hs
  have hv := Computable.cond (Primrec.beq.to_comp.comp hi (Computable.const 1))
    (termGenPR.to_comp.comp (levelKindPR.to_comp.comp hj) ht2) ht2
  have hr7 := Computable.list_cons.comp ((etaComp ha hv).pair hv) hd1
  have hspec := termSpecPR.to_comp.comp ht2 hb
  have hr8 := Computable.list_cons.comp ((etaComp ha hspec).pair hspec) hd1
  let htest := fun n : Nat=>Primrec.beq.to_comp.comp htag (Computable.const n)
  exact Computable.cond (htest 0) hr0 (Computable.cond (htest 1) hr1
    (Computable.cond (htest 2) hr2 (Computable.cond (htest 3) hr3
    (Computable.cond (htest 4) hr4 (Computable.cond (htest 5) hr5
    (Computable.cond (htest 6) hr6 (Computable.cond (htest 7) hr7
    (Computable.cond (htest 8) hr8 hs))))))))

def assemble (p : List Instruction) : Term × Term := top (p.foldl step []) 0

theorem assembleComputable : Computable assemble := by
  have h : Computable (fun p : List Instruction=>p.foldl step []) :=
    Computable.listFoldl id (fun _=>[]) (fun _ s w=>step s w)
      Computable.id (Computable.const []) (stepComputable.comp (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd))
  exact (Computable.option_getD (Computable.list_getElem?.comp h (Computable.const 0)) (Computable.const dummy))

theorem instructionsExact (r : Recipe) (s : Stack) :
    (instructions r).foldl step s = packed (run r)::s := by
  induction r generalizing s with
  | ret i a=>rfl
  | lam a b d ih=>simp [instructions,List.foldl_append,ih,step,top,inst,packed,run,ofRaw,etaPair]
  | zero=>rfl
  | succ i=>rfl
  | call i j=>rfl
  | bind a b m f im jf=>simp [instructions,List.foldl_append,im,jf,step,top,inst,packed,run,etaPair]
  | recN a i j k=>rfl
  | gen keep j a d ih=>cases keep <;> simp [instructions,List.foldl_append,ih,step,top,inst,packed,run,ofRaw,etaPair]
  | spec a arg d ih=>simp [instructions,List.foldl_append,ih,step,top,inst,packed,run,ofRaw,etaPair]

theorem assembleExact (r : Recipe) : assemble (instructions r)=packed (run r) := by
  simp [assemble,instructionsExact,top]

def assembleNumber (p : List Instruction) : Nat :=
  NativeLongAsk.termCode (assemble p).1

theorem assembleNumberComputable : Computable assembleNumber :=
  (Computable.encode.comp (Computable.fst.comp assembleComputable)).of_eq fun _=>rfl

theorem actualCPSAssembly {g : Nat} {Γ : List ATy} {t : Aperture.Pure.Oracle.E} {a : ATy}
    (d : Aperture.Tier.Native.Ask.Check g Γ t a) (κ : List Nat) :
    assembleNumber (instructions (reify d κ)) = NativeLongAsk.termCode
      (NativeQuery.AddressedCPSCompiler.compile d κ).computation.term := by
  unfold assembleNumber
  rw [assembleExact]
  exact congrArg NativeLongAsk.termCode (reifyExact d κ).1

#print axioms assembleNumberComputable
#print axioms actualCPSAssembly
#print axioms stepComputable
#print axioms assembleComputable
#print axioms assembleExact
end NativeQuery.NativeRecipeAssembly


/-! An actual recursive-machine presentation of the proof-free native
CPS register instruction language. The source certificate-to-recipe
transformation remains a distinct compiler stage. -/
namespace NativeQuery.NativeCPSAssemblyMachine
open NativeQuery.NativeRecipeAssembly
open NativeQuery.NativeSyntaxPrimcodable
open scoped NativeQuery.NativeSyntaxPrimcodable
open Encodable Nat.Partrec.Code

def assembleEncoded (n : Nat) : Nat :=
  ((decode (α:=List Instruction) n).map assembleNumber).getD 0

theorem assembleEncodedComputable : Computable assembleEncoded :=
  Computable.option_getD (Computable.option_map Computable.decode
    (Computable₂.mk (assembleNumberComputable.comp Computable.snd))) (Computable.const 0)

theorem assembleEncodedExact (p : List Instruction) : assembleEncoded (encode p)=assembleNumber p := by
  simp [assembleEncoded]

theorem machineExists : ∃ c : Nat.Partrec.Code, eval c=fun n=>Part.some (assembleEncoded n) :=
  exists_code.mp (Partrec.nat_iff.mp assembleEncodedComputable.partrec)

#print axioms assembleEncodedComputable
#print axioms assembleEncodedExact
#print axioms machineExists
end NativeQuery.NativeCPSAssemblyMachine

