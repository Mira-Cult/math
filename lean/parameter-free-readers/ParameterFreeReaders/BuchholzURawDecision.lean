import ParameterFreeReaders.BuchholzURawGrammar
import ParameterFreeReaders.BuchholzIDCheckedCompiler

/-! Total finite syntax decision for the canonical generated U_N image.
The recursion follows only the finite opaque-atom support, all strict
syntactic subterms of the final principal's argument. -/
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.Relative
open ParameterFreeReaders.Buchholz

def lastPrincipal : Term→Option (Nat×Term)
  | .zero=>none
  | .cons i a .zero=>some (i,a)
  | .cons _ _ (.cons i a t)=>lastPrincipal (.cons i a t)

theorem lastAppend (i : Nat) (a t : Term) :
    lastPrincipal (appendPrincipal i a t)=some (i,a) := by
  induction t with
  | zero=>rfl
  | cons j b t ib ih=>
    simp only [appendPrincipal]
    split
    · rfl
    · cases h:appendPrincipal i a t with
      | zero=>rw [h] at ih; cases ih
      | cons k c u=>rw [h] at ih; exact ih

theorem lastArgSize (t : Term) (i : Nat) (a : Term)
    (h : lastPrincipal t=some (i,a)) : sizeOf a<sizeOf t := by
  induction t with
  | zero=>cases h
  | cons j b t ib ih=>
    cases t with
    | zero=>
      have e : (j,b)=(i,a):=Option.some.inj h
      cases e
      simp; omega
    | cons k c u=>
      have h':lastPrincipal (.cons k c u)=some (i,a):=h
      have e:=ih h'
      simp at e ⊢
      omega

theorem lastChildSize (t : Term) (i : Nat) (a : Term)
    (h : lastPrincipal t=some (i,a)) (x : Term) (hx : x∈Support (erase a)) :
    sizeOf x<sizeOf t :=
  Nat.lt_trans (F_size 0 a (erase_support_F _ _ hx)) (lastArgSize t i a h)

def rawValidBit (n : Nat) (sep : Bool) (a : Term) : Bool :=
  if sep then decide (a=.zero) else legalBool a && opaqueBounds n a

theorem rawValidBitExact (n : Nat) (sep : Bool) (a : Term) :
    rawValidBit n sep a=true ↔ rawValid n sep a := by
  cases sep <;> simp [rawValidBit,rawValid,legalBool_iff,opaqueBoundsExact]

def rootBit (N i : Nat) (a t : Term) : Bool :=
  (List.range (N+1)).any (fun n=>decide (0<n) &&
    ((decide (i=rawTag n true) && rawValidBit n true a) ||
     (decide (i=rawTag n false) && rawValidBit n false a))) &&
    decide (t=rawPad i a)

theorem rootBitExact (N i : Nat) (a t : Term) :
    rootBit N i a t=true ↔
      ∃ n sep, 0<n ∧ n≤N ∧ i=rawTag n sep ∧ rawValid n sep a ∧ t=rawPad i a := by
  simp only [rootBit,Bool.and_eq_true,List.any_eq_true,List.mem_range,decide_eq_true_eq,
    Bool.or_eq_true,rawValidBitExact]
  constructor
  · rintro ⟨⟨n,hN,hp,hs⟩,eq⟩
    rcases hs with ⟨hi,hv⟩|⟨hi,hv⟩
    · exact ⟨n,true,hp,by omega,hi,hv,eq⟩
    · exact ⟨n,false,hp,by omega,hi,hv,eq⟩
  · rintro ⟨n,sep,hp,hN,hi,hv,eq⟩
    refine ⟨⟨n,by omega,hp,?_⟩,eq⟩
    cases sep
    · exact Or.inr ⟨hi,hv⟩
    · exact Or.inl ⟨hi,hv⟩

def checkRaw (N : Nat) : Nat→Term→Bool
  | 0,_=>false
  | k+1,t=>
    match lastPrincipal t with
    | none=>false
    | some (i,a)=>rootBit N i a t && (Support (erase a)).all (checkRaw N k)

theorem checkRawSound (N k : Nat) (t : Term) (h : checkRaw N k t=true) :
    RawGenerated N t := by
  induction k generalizing t with
  | zero=>simp [checkRaw] at h
  | succ k ih=>
    cases e:lastPrincipal t with
    | none=>simp [checkRaw,e] at h
    | some p=>
      obtain ⟨i,a⟩:=p
      rw [checkRaw,e,Bool.and_eq_true,List.all_eq_true] at h
      obtain ⟨n,sep,hp,hN,hi,hv,eq⟩:=(rootBitExact _ _ _ _).mp h.1
      rw [eq,hi]
      exact .node n sep a hp hN hv (fun x hx=>ih x (h.2 _ hx))

theorem checkRawComplete (N k : Nat) (t : Term) (h : RawGenerated N t)
    (large : sizeOf t≤k) : checkRaw N k t=true := by
  induction h generalizing k with
  | node n sep a hp hN hv children ih=>
    let t:=rawPad (rawTag n sep) a
    have eq:lastPrincipal t=some (rawTag n sep,a):=lastAppend _ _ _
    cases k with
    | zero=>
      have hsize:=lastArgSize t _ _ eq
      change sizeOf t≤0 at large
      omega
    | succ k=>
      change checkRaw N (k+1) t=true
      rw [checkRaw,eq,Bool.and_eq_true,List.all_eq_true]
      refine ⟨(rootBitExact _ _ _ _).mpr ⟨n,sep,hp,hN,rfl,hv,rfl⟩,?_⟩
      intro x hx
      apply ih x hx
      have hs:=lastChildSize t _ _ eq x hx
      change sizeOf t≤k+1 at large
      omega

def rawSize : Term→Nat
  | .zero=>1
  | .cons i a t=>1+i+rawSize a+rawSize t

theorem rawSizeExact (t : Term) : rawSize t=sizeOf t := by
  induction t <;> simp_all [rawSize]

def generatedBit (N : Nat) (t : Term) : Bool := checkRaw N (rawSize t) t

theorem generatedBitExact (N : Nat) (t : Term) :
    generatedBit N t=true ↔ RawGenerated N t :=
  ⟨checkRawSound N _ _,fun h=>checkRawComplete N _ _ h (by rw [rawSizeExact]; exact Nat.le_refl _)⟩

#print axioms generatedBitExact
end ParameterFreeReaders.Buchholz.Relative
