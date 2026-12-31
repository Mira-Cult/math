import L2LogicMathlib436.AxNumeric
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0
open L2Logic.CodedOmega PALogic.Spec.PA ArithmeticCodingMathlib Aperture.KB

def axResult (a : RawInfo) : RawInfo := a.map (fun p => (p.1+1,p.2))
theorem axResult_prim : Primrec axResult :=
  Primrec.option_map Primrec.id ((Primrec.succ.comp (Primrec.fst.comp Primrec.snd)).pair (Primrec.snd.comp Primrec.snd)).to₂

def extraResult (extra p : Nat) : RawInfo :=
  if extra=p ∧ formHeightCode p≠0 then some (formHeightCode p+1,p) else none

theorem extraResult_prim : Primrec₂ extraResult :=
  Primrec.ite ((Primrec.eq.comp Primrec.fst Primrec.snd).and
    ((Primrec.eq.comp (formHeightCode_prim.comp Primrec.snd) (Primrec.const 0)).not))
    (Primrec.option_some.comp ((Primrec.succ.comp (formHeightCode_prim.comp Primrec.snd)).pair Primrec.snd)) (Primrec.const none)

def mpResult (p q : Nat) (a b : RawInfo) : RawInfo := do
  let (ha,ca) ← a
  let (hb,cb) ← b
  if ca=pair 3 (pair p q) ∧ cb=p ∧ formHeightCode p≠0 ∧ formHeightCode q≠0 then
    some (max (max (formHeightCode p) (formHeightCode q)) (max ha hb)+1,q)
  else none

def genResult (tag x p : Nat) (a : RawInfo) : RawInfo := do
  let (ha,ca) ← a
  if ca=p ∧ formHeightCode p≠0 then some (max (formHeightCode p) ha+1,pair tag (pair x p))
  else none

theorem mpResult_prim : Primrec (fun x : Nat × Nat × RawInfo × RawInfo => mpResult x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  apply Primrec.option_bind (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
  apply Primrec.option_bind (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
  -- Explicit typed environment: ((p,q,a,b), (ha,ca)), (hb,cb).
  let A := (Nat × Nat × RawInfo × RawInfo) × (Nat × Nat)
  let P : Primrec (fun x : A × (Nat×Nat) => x.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  let Q : Primrec (fun x : A × (Nat×Nat) => x.1.1.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  let HA : Primrec (fun x : A × (Nat×Nat) => x.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  let CA : Primrec (fun x : A × (Nat×Nat) => x.1.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  let HB : Primrec (fun x : A × (Nat×Nat) => x.2.1) := Primrec.fst.comp Primrec.snd
  let CB : Primrec (fun x : A × (Nat×Nat) => x.2.2) := Primrec.snd.comp Primrec.snd
  let hp := formHeightCode_prim.comp P
  let hq := formHeightCode_prim.comp Q
  exact Primrec.ite ((Primrec.eq.comp CA (pair_prim.comp (Primrec.const 3) (pair_prim.comp P Q))).and
    ((Primrec.eq.comp CB P).and (((Primrec.eq.comp hp (Primrec.const 0)).not).and ((Primrec.eq.comp hq (Primrec.const 0)).not))))
    (Primrec.option_some.comp ((Primrec.succ.comp (Primrec.nat_max.comp (Primrec.nat_max.comp hp hq) (Primrec.nat_max.comp HA HB))).pair Q))
    (Primrec.const none)

theorem genResult_prim : Primrec (fun x : Nat × Nat × Nat × RawInfo => genResult x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  apply Primrec.option_bind (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  let A := Nat × Nat × Nat × RawInfo
  let T : Primrec (fun x : A × (Nat×Nat) => x.1.1) := Primrec.fst.comp Primrec.fst
  let X : Primrec (fun x : A × (Nat×Nat) => x.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  let P : Primrec (fun x : A × (Nat×Nat) => x.1.2.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  let HA : Primrec (fun x : A × (Nat×Nat) => x.2.1) := Primrec.fst.comp Primrec.snd
  let CA : Primrec (fun x : A × (Nat×Nat) => x.2.2) := Primrec.snd.comp Primrec.snd
  let hp := formHeightCode_prim.comp P
  exact Primrec.ite ((Primrec.eq.comp CA P).and ((Primrec.eq.comp hp (Primrec.const 0)).not))
    (Primrec.option_some.comp ((Primrec.succ.comp (Primrec.nat_max.comp hp HA)).pair (pair_prim.comp T (pair_prim.comp X P))))
    (Primrec.const none)

def proofStep (extra n : Nat) (l : List RawInfo) : RawInfo :=
  let tag := (unpair n).1
  let b := (unpair n).2
  let args := unpack b
  let pr := previous none n l
  if tag=0 then axResult (axRaw b)
  else if tag=1 then extraResult extra b
  else if tag=2 then if args.length=4 then mpResult (args.getD 0 0) (args.getD 1 0)
    (pr (args.getD 2 0)) (pr (args.getD 3 0)) else none
  else if tag=3 ∨ tag=4 then if args.length=3 then genResult (tag+2) (args.getD 0 0)
    (args.getD 1 0) (pr (args.getD 2 0)) else none
  else none

theorem proofStep_prim :
    Primrec (fun x : Nat × Nat × List RawInfo=>proofStep x.1 x.2.1 x.2.2) := by
  let P := Nat × Nat × List RawInfo
  let E : Primrec (fun x : P=>x.1) := Primrec.fst
  let N : Primrec (fun x : P=>x.2.1) := Primrec.fst.comp Primrec.snd
  let L : Primrec (fun x : P=>x.2.2) := Primrec.snd.comp Primrec.snd
  let Tag := Primrec.fst.comp (unpair_prim.comp N)
  let B := Primrec.snd.comp (unpair_prim.comp N)
  let Args := unpack_prim.comp B
  have arg (i : Nat) : Primrec (fun x : P => (unpack (unpair x.2.1).2).getD i 0) :=
    (Primrec.list_getD 0).comp Args (Primrec.const i)
  have back (i : Nat) : Primrec (fun x : P => previous none x.2.1 x.2.2 ((unpack (unpair x.2.1).2).getD i 0)) :=
    (previous_prim none).comp (N.pair (L.pair (arg i)))
  apply Primrec.ite (Primrec.eq.comp Tag (Primrec.const 0)) (axResult_prim.comp (axRaw_prim.comp B))
  apply Primrec.ite (Primrec.eq.comp Tag (Primrec.const 1)) (extraResult_prim.comp E B)
  apply Primrec.ite (Primrec.eq.comp Tag (Primrec.const 2))
  · exact Primrec.ite (Primrec.eq.comp (Primrec.list_length.comp Args) (Primrec.const 4))
      (mpResult_prim.comp ((arg 0).pair ((arg 1).pair ((back 2).pair (back 3))))) (Primrec.const none)
  apply Primrec.ite ((Primrec.eq.comp Tag (Primrec.const 3)).or (Primrec.eq.comp Tag (Primrec.const 4))) _ (Primrec.const none)
  exact Primrec.ite (Primrec.eq.comp (Primrec.list_length.comp Args) (Primrec.const 3))
    (genResult_prim.comp ((Primrec.nat_add.comp Tag (Primrec.const 2)).pair ((arg 0).pair ((arg 1).pair (back 2))))) (Primrec.const none)

def proofRaw (extra n : Nat) := courseValue proofStep extra n
theorem proofRaw_prim : Primrec₂ proofRaw := courseValue_prim proofStep proofStep_prim

theorem pack_lt_member {n : Nat} {ls : List Nat} (h : n∈ls) : n<pack ls := by
  induction ls with
  | nil => simp at h
  | cons a ls ih =>
    simp only [List.mem_cons] at h
    rcases h with rfl | h
    · have hh := (pair_bounds n (pack ls)).1
      exact Nat.lt_succ_of_le hh
    · have hh := (pair_bounds a (pack ls)).2
      exact (ih h).trans (Nat.lt_succ_of_le hh)

#print axioms proofRaw_prim
#print axioms pack_lt_member
end L2Logic.ACA0

namespace L2Logic.ACA0
open L2Logic.CodedOmega PALogic.Spec.PA ArithmeticCodingMathlib Aperture.KB

theorem formCode_eq_iff {p q : L2.Form} : formCode p=formCode q ↔ p=q :=
  formCode_injective.eq_iff

private theorem conclusionMP (p q : L2.Form) (a b : Certificate) : (Certificate.mp p q a b).conclusion=q := rfl
private theorem conclusionGen0 (x : Nat) (p : L2.Form) (a : Certificate) : (Certificate.gen0 x p a).conclusion=.all0 x p := rfl
private theorem conclusionGen1 (X : Nat) (p : L2.Form) (a : Certificate) : (Certificate.gen1 X p a).conclusion=.all1 X p := rfl
private theorem formCode_imp (p q : L2.Form) : formCode (.imp p q)=pair 3 (pair (formCode p) (formCode q)) := rfl

theorem proofRaw_code (extra : L2.Form) (c : Certificate) :
    proofRaw (formCode extra) c.bodyCode =
      if c.validb (fun p=>decide (p=extra)) then some (c.height,formCode c.conclusion) else none := by
  induction c with
  | ax a =>
    simp only [proofRaw,courseValue,proofStep,Certificate.bodyCode,unpair_pair,↓reduceIte]
    rw [axRaw_code]
    cases e : a.validb <;> simp [axResult,e,Certificate.validb,Certificate.height,Certificate.conclusion]
  | extra p =>
    simp [proofRaw,courseValue,proofStep,Certificate.bodyCode,extraResult,formHeightCode_code,
      Nat.ne_of_gt (formHeight_pos _),formCode_eq_iff,Certificate.validb,Certificate.height,Certificate.conclusion,eq_comm]
  | mp p q a b ih jh =>
    let ls := [formCode p,formCode q,a.bodyCode,b.bodyCode]
    let n := pair 2 (pack ls)
    have ha : a.bodyCode<n := (pack_lt_member (by simp [ls])).trans (pair_left_lt 2 _ (by decide))
    have hb : b.bodyCode<n := (pack_lt_member (by simp [ls])).trans (pair_left_lt 2 _ (by decide))
    change proofStep (formCode extra) n (courseTable proofStep (formCode extra) n)=_
    simp only [proofStep,n,unpair_pair,Nat.reduceEqDiff,↓reduceIte,unpack_pack,ls,List.length_cons,List.length_nil,Nat.reduceAdd,List.getD_cons_zero,List.getD_cons_succ]
    rw [previous_correct _ _ _ _ _ ha,previous_correct _ _ _ _ _ hb]
    change mpResult (formCode p) (formCode q) (proofRaw (formCode extra) a.bodyCode) (proofRaw (formCode extra) b.bodyCode)=_
    rw [ih,jh]
    cases ea : a.validb (fun p=>decide (p=extra)) <;> cases eb : b.validb (fun p=>decide (p=extra)) <;>
      simp [mpResult,ea,eb,Certificate.validb,Certificate.height,conclusionMP,formHeightCode_code,formCode_eq_iff,
        Nat.ne_of_gt (formHeight_pos _),← formCode_imp]
  | gen0 x p a ih =>
    let ls := [x,formCode p,a.bodyCode]
    let n := pair 3 (pack ls)
    have ha : a.bodyCode<n := (pack_lt_member (by simp [ls])).trans (pair_left_lt 3 _ (by decide))
    change proofStep (formCode extra) n (courseTable proofStep (formCode extra) n)=_
    simp only [proofStep,n,unpair_pair,Nat.reduceEqDiff,↓reduceIte,true_or,unpack_pack,ls,List.length_cons,List.length_nil,Nat.reduceAdd,List.getD_cons_zero,List.getD_cons_succ]
    rw [previous_correct _ _ _ _ _ ha]
    change genResult 5 x (formCode p) (proofRaw (formCode extra) a.bodyCode)=_
    rw [ih]
    cases ea : a.validb (fun p=>decide (p=extra)) <;>
      simp [genResult,ea,Certificate.validb,Certificate.height,conclusionGen0,formHeightCode_code,
        formCode_eq_iff,Nat.ne_of_gt (formHeight_pos _),formCode]
  | gen1 X p a ih =>
    let ls := [X,formCode p,a.bodyCode]
    let n := pair 4 (pack ls)
    have ha : a.bodyCode<n := (pack_lt_member (by simp [ls])).trans (pair_left_lt 4 _ (by decide))
    change proofStep (formCode extra) n (courseTable proofStep (formCode extra) n)=_
    simp only [proofStep,n,unpair_pair,Nat.reduceEqDiff,↓reduceIte,false_or,unpack_pack,ls,List.length_cons,List.length_nil,Nat.reduceAdd,List.getD_cons_zero,List.getD_cons_succ]
    rw [previous_correct _ _ _ _ _ ha]
    change genResult 6 X (formCode p) (proofRaw (formCode extra) a.bodyCode)=_
    rw [ih]
    cases ea : a.validb (fun p=>decide (p=extra)) <;>
      simp [genResult,ea,Certificate.validb,Certificate.height,conclusionGen1,formHeightCode_code,
        formCode_eq_iff,Nat.ne_of_gt (formHeight_pos _),formCode]

#print axioms proofRaw_code
end L2Logic.ACA0

namespace L2Logic.ACA0
open L2Logic.CodedOmega PALogic.Spec.PA ArithmeticCodingMathlib Aperture.KB

private theorem wordLen3 (l : List Nat) (h : l.length=3) : ∃ a b c,l=[a,b,c] := by
  cases l with
  | nil => simp at h
  | cons a l =>
    cases l with
    | nil => simp at h
    | cons b l =>
      cases l with
      | nil => simp at h
      | cons c l =>
        cases l with
        | nil => exact ⟨a,b,c,rfl⟩
        | cons d l => simp at h

private theorem wordLen4 (l : List Nat) (h : l.length=4) : ∃ a b c d,l=[a,b,c,d] := by
  cases l with
  | nil => simp at h
  | cons a l =>
    obtain ⟨b,c,d,rfl⟩:=wordLen3 l (by simpa using h)
    exact ⟨a,b,c,d,rfl⟩

theorem proofRaw_inv (extra : L2.Form) (n : Nat) (z : Nat × Nat)
    (h : proofRaw (formCode extra) n=some z) :
    ∃ c : Certificate, c.bodyCode=n ∧ c.validb (fun p=>decide (p=extra))=true ∧ z=(c.height,formCode c.conclusion) := by
  induction n using Nat.strong_induction_on generalizing z with
  | ind n ih =>
    cases e : unpair n with
    | mk tag b =>
      have en : pair tag b=n := by
        have h' := Aperture.Batch.encoded n
        rw [show Aperture.Batch.decode n=(tag,b) from e] at h'
        exact h'
      have step : proofStep (formCode extra) n (courseTable proofStep (formCode extra) n)=some z := h
      have finish (c : Certificate) (hc : c.bodyCode=n) :
        ∃ c : Certificate, c.bodyCode=n ∧ c.validb (fun p=>decide (p=extra))=true ∧ z=(c.height,formCode c.conclusion) := by
        have hi := hc ▸ proofRaw_code extra c
        rw [h] at hi
        cases ev : c.validb (fun p=>decide (p=extra))
        · simp [ev] at hi
        · exact ⟨c,hc,ev,by simpa [ev] using hi⟩
      by_cases h0 : tag=0
      · subst tag
        simp only [proofStep,e,↓reduceIte,axResult] at step
        cases ea : axRaw b with
        | none => simp [ea] at step
        | some a =>
          obtain ⟨c,hc,_,_⟩:=axRaw_inv b a ea
          exact finish (.ax c) (by simp [Certificate.bodyCode,hc,en])
      by_cases h1 : tag=1
      · subst tag
        simp only [proofStep,e,Nat.reduceEqDiff,↓reduceIte,extraResult] at step
        split at step
        next ok =>
          obtain ⟨p,hp⟩:=(formHeightCode_valid b).mp ok.2
          exact finish (.extra p) (by simp [Certificate.bodyCode,hp,en])
        next => contradiction
      have hb : b<n := en ▸ pair_left_lt tag b (by omega)
      by_cases h2 : tag=2
      · subst tag
        simp only [proofStep,e,Nat.reduceEqDiff,↓reduceIte] at step
        split at step
        next len =>
          obtain ⟨p,q,a,c,el⟩:=wordLen4 (unpack b) len
          have epack : pack [p,q,a,c]=b := el ▸ pack_unpack b
          have ha : a<n := (show a<b from epack ▸ pack_lt_member (by simp : a∈[p,q,a,c])).trans hb
          have hc : c<n := (show c<b from epack ▸ pack_lt_member (by simp : c∈[p,q,a,c])).trans hb
          simp only [el,List.getD_cons_zero,List.getD_cons_succ] at step
          rw [previous_correct _ _ _ _ _ ha,previous_correct _ _ _ _ _ hc] at step
          change mpResult p q (proofRaw (formCode extra) a) (proofRaw (formCode extra) c)=some z at step
          cases ea : proofRaw (formCode extra) a with
          | none => simp [ea,mpResult] at step
          | some va =>
            cases ec : proofRaw (formCode extra) c with
            | none => simp [ea,ec,mpResult] at step
            | some vc =>
              obtain ⟨ha',ca'⟩:=va
              obtain ⟨hc',cc'⟩:=vc
              rw [ea,ec] at step
              change (if ca'=pair 3 (pair p q) ∧ cc'=p ∧ formHeightCode p≠0 ∧ formHeightCode q≠0 then
                some (max (max (formHeightCode p) (formHeightCode q)) (max ha' hc')+1,q) else none)=some z at step
              split at step
              next ok =>
                obtain ⟨P,eP⟩:=(formHeightCode_valid p).mp ok.2.2.1
                obtain ⟨Q,eQ⟩:=(formHeightCode_valid q).mp ok.2.2.2
                obtain ⟨A,eA,_,_⟩:=ih a ha _ ea
                obtain ⟨C,eC,_,_⟩:=ih c hc _ ec
                exact finish (.mp P Q A C) (by simp only [Certificate.bodyCode,eP,eQ,eA,eC]; rw [epack,en])
              next => contradiction
        next => contradiction
      by_cases h34 : tag=3 ∨ tag=4
      · simp only [proofStep,e,h0,h1,h2,h34,↓reduceIte] at step
        split at step
        next len =>
          obtain ⟨x,p,a,el⟩:=wordLen3 (unpack b) len
          have epack : pack [x,p,a]=b := el ▸ pack_unpack b
          have ha : a<n := (show a<b from epack ▸ pack_lt_member (by simp : a∈[x,p,a])).trans hb
          simp only [el,List.getD_cons_zero,List.getD_cons_succ] at step
          rw [previous_correct _ _ _ _ _ ha] at step
          change genResult (tag+2) x p (proofRaw (formCode extra) a)=some z at step
          cases ea : proofRaw (formCode extra) a with
          | none => simp [ea,genResult] at step
          | some va =>
            obtain ⟨ha',ca'⟩:=va
            rw [ea] at step
            change (if ca'=p ∧ formHeightCode p≠0 then some (max (formHeightCode p) ha'+1,pair (tag+2) (pair x p)) else none)=some z at step
            split at step
            next ok =>
              obtain ⟨P,eP⟩:=(formHeightCode_valid p).mp ok.2
              obtain ⟨A,eA,_,_⟩:=ih a ha _ ea
              rcases h34 with rfl|rfl
              · exact finish (.gen0 x P A) (by simp only [Certificate.bodyCode,eP,eA]; rw [epack,en])
              · exact finish (.gen1 x P A) (by simp only [Certificate.bodyCode,eP,eA]; rw [epack,en])
            next => contradiction
        next => contradiction
      · simp [proofStep,e,h0,h1,h2,h34] at step

def checkRaw (extra n target : Nat) : Bool :=
  match proofRaw extra (unpair n).2 with
  | none=>false
  | some (h,p)=>decide (h=(unpair n).1 ∧ p=target)

theorem checkRaw_prim : Primrec (fun t : Nat × Nat × Nat=>checkRaw t.1 t.2.1 t.2.2) := by
  let P := Nat × Nat × Nat
  let N : Primrec (fun t : P=>t.2.1) := Primrec.fst.comp Primrec.snd
  let H := Primrec.fst.comp (unpair_prim.comp N)
  let Body := Primrec.snd.comp (unpair_prim.comp N)
  have h : Primrec₂ (fun (t : P) (z : Nat × Nat) => decide (z.1=(unpair t.2.1).1 ∧ z.2=t.2.2)) :=
    ((Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (H.comp Primrec.fst)).and
      (Primrec.eq.comp (Primrec.snd.comp Primrec.snd) (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))).decide
  apply (Primrec.option_casesOn (proofRaw_prim.comp Primrec.fst Body) (Primrec.const false) h).of_eq
  rintro ⟨e,n,t⟩
  unfold checkRaw
  cases proofRaw e (unpair n).2 with
  | none=>rfl
  | some z=>cases z; rfl

theorem checkRaw_exact (extra target : L2.Form) (n : Nat) :
    checkRaw (formCode extra) n (formCode target)=
      Certificate.checkNat (fun q=>decide (q=extra)) n target := by
  rw [Bool.eq_iff_iff]
  constructor
  · intro h
    unfold checkRaw at h
    cases e : proofRaw (formCode extra) (unpair n).2 with
    | none => simp [e] at h
    | some z =>
      obtain ⟨c,hc,hv,hz⟩:=proofRaw_inv extra _ z e
      simp [e,hz,formCode_eq_iff] at h
      have ep : c.encode=n := by unfold Certificate.encode; rw [hc,h.1]; exact Aperture.Batch.encoded n
      rw [← ep]
      simp [Certificate.checkNat,Certificate.decode_encode,Certificate.check,hv,h.2]
  · intro h
    unfold Certificate.checkNat at h
    cases e : Certificate.decode n with
    | none => simp [e] at h
    | some c =>
      have ec := Certificate.encode_of_decode e
      simp [e,Certificate.check] at h
      rw [← ec]
      simp [checkRaw,Certificate.encode,proofRaw_code,h.1,h.2]

#print axioms proofRaw_inv
#print axioms checkRaw_prim
#print axioms checkRaw_exact
end L2Logic.ACA0
