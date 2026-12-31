import NativeRawRootRoster

/-! A second, explicit postorder certificate encoding. Each instruction
carries an original raw judgment; acceptance checks that judgment by
one of the original grammar rules against earlier certified stack
entries. No global proof search or invented formation rule is involved. -/
set_option linter.unusedSimpArgs false

namespace NativeQuery.NativeAnnotatedProofRoster
open NativeLongAsk NativeLongAsk.FinitePlan.Numeric NativeQuery.NativeRawCertificate

abbrev Ctx := List Nat
def ctxOf (c : Ctx) (i : Nat) := c[i]?.getD 0
@[simp] theorem ctxNil : ctxOf []=(fun _=>0) := rfl
@[simp] theorem ctxCons (n : Nat) (c : Ctx) : ctxOf (n::c)=setExtend n (ctxOf c) := by
  funext i; cases i <;> rfl

abbrev KJudgment := Ctx×Ty×Nat
abbrev TJudgment := Ctx×List Ty×Term×Ty
abbrev State := List KJudgment×List TJudgment
abbrev KInstruction := Nat×KJudgment×Nat
abbrev TInstruction := Nat×TJudgment×Nat×Ty×List Ty
abbrev Instruction := KInstruction ⊕ TInstruction

def KValid (g : Nat) (j : KJudgment) := RawLongTy g (ctxOf j.1) j.2.1 j.2.2
def TValid (g : Nat) (j : TJudgment) := RawTypedFwd g (ctxOf j.1) j.2.1 j.2.2.1 j.2.2.2
def StateValid (g : Nat) (s : State) := (∀ j∈s.1,KValid g j) ∧ ∀ j∈s.2,TValid g j

def getK (s : State) (n : Nat) : KJudgment := s.1[n]?.getD ([],.var 0,0)
def getT (s : State) (n : Nat) : TJudgment := s.2[n]?.getD ([],[],.var 0,.var 0)
theorem getKValid {g : Nat} {s : State} (h : StateValid g s) {n : Nat} (hn : n<s.1.length) :
    KValid g (getK s n) := by
  simp [getK,List.getElem?_eq_getElem hn,h.1 _ (List.getElem_mem hn)]
theorem getTValid {g : Nat} {s : State} (h : StateValid g s) {n : Nat} (hn : n<s.2.length) :
    TValid g (getT s n) := by
  simp [getT,List.getElem?_eq_getElem hn,h.2 _ (List.getElem_mem hn)]

def kCount (tag : Nat) := if tag=0 then 0 else if tag=1 ∨ tag=4 then 2 else 1
def tKCount (tag : Nat) := if tag=1 ∨ tag=4 then 1 else 0
def tCount (tag : Nat) := if tag=0 then 0 else if tag=2 then 2 else 1

def kAccept (g : Nat) (s : State) (i : KInstruction) : Bool :=
  let tag:=i.1
  let (ctx,t,l):=i.2.1
  let n:=i.2.2
  let (ca,a,la):=getK s 0
  let (cb,b,lb):=getK s 1
  if tag=0 then decide (t=Ty.var n ∧ ctxOf ctx n=l ∧ l+1<g)
  else if tag=1 then decide (ca=ctx ∧ cb=ctx ∧ la=0 ∧ lb=0 ∧ t=Ty.arr b a ∧ l=0)
  else if tag=2 then decide (ca=n::ctx ∧ la=0 ∧ t=Ty.all (levelKind n) a ∧ l=0 ∧ n+1<g)
  else if tag=3 then decide (ca=n::ctx ∧ la=0 ∧ t=Ty.lam (levelKind n) a ∧ l=n+1 ∧ n+2<g)
  else if tag=4 then decide (ca=ctx ∧ cb=ctx ∧ la=n ∧ lb=n+1 ∧ t=Ty.app b a ∧ l=0 ∧ n+2<g)
  else false

def tAccept (g : Nat) (s : State) (i : TInstruction) : Bool :=
  let tag:=i.1
  let (ctx,Γ,t,a):=i.2.1
  let (n,body,conv):=i.2.2
  let (ck,k,l):=getK s 0
  let (ca,Γa,u,b):=getT s 0
  let (cb,Γb,v,d):=getT s 1
  if tag=0 then decide (t=Term.var n ∧ Γ[n]?=some a)
  else if tag=1 then decide (ck=ctx ∧ l=0 ∧ ca=ctx ∧ Γa=k::Γ ∧ t=Term.lam k u ∧ a=Ty.arr k b)
  else if tag=2 then decide (ca=ctx ∧ cb=ctx ∧ Γa=Γ ∧ Γb=Γ ∧ d=Ty.arr b a ∧ t=Term.app v u)
  else if tag=3 then decide (ca=n::ctx ∧ Γa=Γ.map (fun a=>a.ren (·+1)) ∧
    t=Term.gen (levelKind n) u ∧ a=Ty.all (levelKind n) b ∧ n+1<g)
  else if tag=4 then decide (ck=ctx ∧ ca=ctx ∧ Γa=Γ ∧ l=n ∧ b=Ty.all (levelKind n) body ∧
    t=Term.spec u k ∧ a=body.plug k)
  else if tag=5 then decide (ca=ctx ∧ Γa=Γ ∧ b=Ty.arr CN a ∧ t=Term.ask u)
  else if tag=6 then decide (ca=ctx ∧ Γa=Γ ∧ t=u ∧ conversion b conv=some a)
  else false

def kReady (g : Nat) (s : State) (i : KInstruction) : Bool :=
  decide (kCount i.1≤s.1.length) && kAccept g s i
def tReady (g : Nat) (s : State) (i : TInstruction) : Bool :=
  decide (tKCount i.1≤s.1.length ∧ tCount i.1≤s.2.length) && tAccept g s i

def perform (g : Nat) (s : State) : Instruction→Option State
  | .inl i=>if kReady g s i then some (i.2.1::s.1.drop (kCount i.1),s.2) else none
  | .inr i=>if tReady g s i then some (s.1.drop (tKCount i.1),i.2.1::s.2.drop (tCount i.1)) else none

def advance (g : Nat) (s : Option State) (i : Instruction) := s.bind (fun s=>perform g s i)

def run (g : Nat) (s : State) (l : List Instruction) : Option State :=
  l.foldl (advance g) (some s)

theorem kAcceptSound {g : Nat} {s : State} {i : KInstruction}
    (hs : StateValid g s) (h : kReady g s i=true) : KValid g i.2.1 := by
  obtain ⟨tag,⟨ctx,t,l⟩,n⟩:=i
  obtain ⟨hc,h⟩:=Bool.and_eq_true_iff.mp h
  have hk : kCount tag≤s.1.length := of_decide_eq_true hc
  have hv0 := fun h=>getKValid hs (n:=0) h
  have hv1 := fun h=>getKValid hs (n:=1) h
  cases ea : getK s 0 with | mk ca r =>
    obtain ⟨a,la⟩:=r
    cases eb : getK s 1 with | mk cb r =>
      obtain ⟨b,lb⟩:=r
      simp only [kAccept,ea,eb] at h
      by_cases h0 : tag=0
      · simp [h0] at h
        obtain ⟨rfl,he,hg⟩:=h
        exact .var he (by simpa [kindSortLevel] using hg)
      · by_cases h1 : tag=1
        · simp [h0,h1] at h
          obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩:=h
          simp [kCount,h0,h1] at hk
          have ha := hv0 (by omega)
          have hb := hv1 (by omega)
          rw [ea] at ha
          rw [eb] at hb
          exact .arr hb ha
        · by_cases h2 : tag=2
          · simp [h0,h1,h2] at h
            obtain ⟨rfl,rfl,rfl,rfl,hg⟩:=h
            simp [kCount,h0,h1,h2] at hk
            have ha := hv0 (by omega)
            rw [ea] at ha
            exact .all (by simpa [kindSortLevel] using hg) (by simpa [KValid] using ha)
          · by_cases h3 : tag=3
            · simp [h0,h1,h2,h3] at h
              obtain ⟨rfl,rfl,rfl,rfl,hg⟩:=h
              simp [kCount,h0,h1,h3] at hk
              have ha := hv0 (by omega)
              rw [ea] at ha
              exact .lam (by simpa [kindSortLevel] using hg) (by simpa [KValid] using ha)
            · by_cases h4 : tag=4
              · simp [h0,h1,h2,h3,h4] at h
                obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,hg⟩:=h
                simp [kCount,h0,h1,h4] at hk
                have ha := hv0 (by omega)
                have hb := hv1 (by omega)
                rw [ea] at ha
                rw [eb] at hb
                exact .app (by simpa [kindSortLevel] using hg) hb ha
              · simp [h0,h1,h2,h3,h4] at h

theorem tAcceptSound {g : Nat} {s : State} {i : TInstruction}
    (hs : StateValid g s) (h : tReady g s i=true) : TValid g i.2.1 := by
  obtain ⟨tag,⟨ctx,Γ,t,a⟩,n,body,conv⟩:=i
  obtain ⟨hc,h⟩:=Bool.and_eq_true_iff.mp h
  have hk : tKCount tag≤s.1.length ∧ tCount tag≤s.2.length := of_decide_eq_true hc
  have hvk := fun h=>getKValid hs (n:=0) h
  have hv0 := fun h=>getTValid hs (n:=0) h
  have hv1 := fun h=>getTValid hs (n:=1) h
  cases ek : getK s 0 with | mk ck r =>
    obtain ⟨k,l⟩:=r
    cases ea : getT s 0 with | mk ca r =>
      obtain ⟨Γa,u,b⟩:=r
      cases eb : getT s 1 with | mk cb r =>
        obtain ⟨Γb,v,d⟩:=r
        simp only [tAccept,ek,ea,eb] at h
        by_cases h0 : tag=0
        · simp [h0] at h
          obtain ⟨rfl,he⟩:=h
          exact .var he
        · by_cases h1 : tag=1
          · simp [h0,h1] at h
            obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩:=h
            simp [tKCount,tCount,h0,h1] at hk
            have hk' := hvk (by omega)
            have ha := hv0 (by omega)
            rw [ek] at hk'
            rw [ea] at ha
            exact .lam hk' ha
          · by_cases h2 : tag=2
            · simp [h0,h1,h2] at h
              obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩:=h
              simp [tKCount,tCount,h0,h1,h2] at hk
              have ha := hv0 (by omega)
              have hb := hv1 (by omega)
              rw [ea] at ha
              rw [eb] at hb
              exact .app hb ha
            · by_cases h3 : tag=3
              · simp [h0,h1,h2,h3] at h
                obtain ⟨rfl,rfl,rfl,rfl,hg⟩:=h
                simp [tCount,h0,h2,h3] at hk
                have ha := hv0 (by omega)
                rw [ea] at ha
                exact .gen (by simpa [kindSortLevel] using hg) (by simpa [TValid] using ha)
              · by_cases h4 : tag=4
                · simp [h0,h1,h2,h3,h4] at h
                  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩:=h
                  simp [tKCount,tCount,h0,h1,h2,h4] at hk
                  have hk' := hvk (by omega)
                  have ha := hv0 (by omega)
                  rw [ek] at hk'
                  rw [ea] at ha
                  exact .spec ha hk'
                · by_cases h5 : tag=5
                  · simp [h0,h1,h2,h3,h4,h5] at h
                    obtain ⟨rfl,rfl,rfl,rfl⟩:=h
                    simp [tCount,h0,h2,h5] at hk
                    have ha := hv0 (by omega)
                    rw [ea] at ha
                    exact .ask ha
                  · by_cases h6 : tag=6
                    · simp [h0,h1,h2,h3,h4,h5,h6] at h
                      obtain ⟨rfl,rfl,rfl,he⟩:=h
                      simp [tCount,h0,h2,h6] at hk
                      have ha := hv0 (by omega)
                      rw [ea] at ha
                      exact .conv ha (conversionSound he)
                    · simp [h0,h1,h2,h3,h4,h5,h6] at h

theorem performSound {g : Nat} {s u : State} {i : Instruction} (hs : StateValid g s)
    (h : perform g s i=some u) : StateValid g u := by
  cases i with
  | inl i=>
    simp only [perform] at h
    split at h
    · rename_i hi
      cases Option.some.inj h
      refine ⟨?_,hs.2⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl|hj
      · exact kAcceptSound hs hi
      · exact hs.1 _ (List.mem_of_mem_drop hj)
    · contradiction
  | inr i=>
    simp only [perform] at h
    split at h
    · rename_i hi
      cases Option.some.inj h
      refine ⟨?_,?_⟩
      · intro j hj
        exact hs.1 _ (List.mem_of_mem_drop hj)
      · intro j hj
        rcases List.mem_cons.mp hj with rfl|hj
        · exact tAcceptSound hs hi
        · exact hs.2 _ (List.mem_of_mem_drop hj)
    · contradiction

theorem failed (g : Nat) (l : List Instruction) :
    l.foldl (advance g) none=none := by
  induction l with
  | nil=>rfl
  | cons i l ih=>exact ih

theorem runSound {g : Nat} {s u : State} {l : List Instruction}
    (hs : StateValid g s) (h : run g s l=some u) : StateValid g u := by
  induction l generalizing s with
  | nil=>cases Option.some.inj h;exact hs
  | cons i l ih=>
    cases e : perform g s i with
    | none=>simp [run,List.foldl_cons,advance,e,failed] at h
    | some v=>apply ih (performSound hs e)
              simpa [run,List.foldl_cons,advance,e] using h

theorem runAppend {g : Nat} {s v u : State} {p q : List Instruction}
    (hp : run g s p=some v) (hq : run g v q=some u) : run g s (p++q)=some u := by
  unfold run at hp hq ⊢
  rw [List.foldl_append,hp]
  exact hq

theorem kComplete {g : Nat} {ctx : Nat→Nat} {t : Ty} {l : Nat} (h : RawLongTy g ctx t l) :
    ∀ c : Ctx, ctxOf c=ctx → ∀ s : State, ∃ p : List Instruction,
      run g s p=some ((c,t,l)::s.1,s.2) := by
  induction h with
  | var h hg=>
    rename_i ctx i n
    intro c hc s
    refine ⟨[.inl (0,(c,.var i,n),i)],?_⟩
    have h' : ctxOf c i=n := hc ▸ h
    have hg' : n+1<g := by simpa [kindSortLevel] using hg
    simp [run,advance,perform,kReady,kAccept,kCount,h',hg']
  | arr ha hb ia ib=>
    rename_i ctx a b
    intro c hc s
    obtain ⟨p,hp⟩:=ia c hc s
    obtain ⟨q,hq⟩:=ib c hc ((c,a,0)::s.1,s.2)
    refine ⟨p++q++[.inl (1,(c,.arr a b,0),0)],runAppend (runAppend hp hq) ?_⟩
    simp [run,advance,perform,kReady,kAccept,kCount,getK]
  | all hg hb ih=>
    rename_i ctx n b
    intro c hc s
    obtain ⟨p,hp⟩:=ih (n::c) (by simp [hc]) s
    refine ⟨p++[.inl (2,(c,.all (levelKind n) b,0),n)],runAppend hp ?_⟩
    have hg' : n+1<g := by simpa [kindSortLevel] using hg
    simp [run,advance,perform,kReady,kAccept,kCount,getK,hg']
  | lam hg hb ih=>
    rename_i ctx n b
    intro c hc s
    obtain ⟨p,hp⟩:=ih (n::c) (by simp [hc]) s
    refine ⟨p++[.inl (3,(c,.lam (levelKind n) b,n+1),n)],runAppend hp ?_⟩
    have hg' : n+2<g := by simpa [kindSortLevel] using hg
    simp [run,advance,perform,kReady,kAccept,kCount,getK,hg']
  | app hg hf ha if' ia=>
    rename_i ctx n f a
    intro c hc s
    obtain ⟨p,hp⟩:=if' c hc s
    obtain ⟨q,hq⟩:=ia c hc ((c,f,n+1)::s.1,s.2)
    refine ⟨p++q++[.inl (4,(c,.app f a,0),n)],runAppend (runAppend hp hq) ?_⟩
    have hg' : n+2<g := by simpa [kindSortLevel] using hg
    simp [run,advance,perform,kReady,kAccept,kCount,getK,hg']

theorem tComplete {g : Nat} {ctx : Nat→Nat} {Γ : List Ty} {t : Term} {a : Ty} (h : RawTypedFwd g ctx Γ t a) :
    ∀ c : Ctx, ctxOf c=ctx → ∀ s : State, ∃ p : List Instruction,
      run g s p=some (s.1,(c,Γ,t,a)::s.2) := by
  induction h with
  | var h=>
    rename_i ctx Γ i a
    intro c hc s
    exact ⟨[.inr (0,(c,Γ,.var i,a),i,.var 0,[])],by simp [run,advance,perform,tReady,tAccept,tKCount,tCount,h]⟩
  | lam hA ht ih=>
    rename_i ctx Γ a b m
    intro c hc s
    obtain ⟨p,hp⟩:=kComplete hA c hc s
    obtain ⟨q,hq⟩:=ih c hc ((c,a,0)::s.1,s.2)
    refine ⟨p++q++[.inr (1,(c,Γ,.lam a m,.arr a b),0,.var 0,[])],runAppend (runAppend hp hq) ?_⟩
    simp [run,advance,perform,tReady,tAccept,tKCount,tCount,getK,getT]
  | app hf hx if' ix=>
    rename_i ctx Γ f x a b
    intro c hc s
    obtain ⟨p,hp⟩:=if' c hc s
    obtain ⟨q,hq⟩:=ix c hc (s.1,(c,Γ,f,.arr a b)::s.2)
    refine ⟨p++q++[.inr (2,(c,Γ,.app f x,b),0,.var 0,[])],runAppend (runAppend hp hq) ?_⟩
    simp [run,advance,perform,tReady,tAccept,tKCount,tCount,getK,getT]
  | gen hg ht ih=>
    rename_i ctx Γ n b m
    intro c hc s
    obtain ⟨p,hp⟩:=ih (n::c) (by simp [hc]) s
    refine ⟨p++[.inr (3,(c,Γ,.gen (levelKind n) m,.all (levelKind n) b),n,.var 0,[])],runAppend hp ?_⟩
    have hg' : n+1<g := by simpa [kindSortLevel] using hg
    simp [run,advance,perform,tReady,tAccept,tKCount,tCount,getK,getT,hg']
  | spec hf ha ih=>
    rename_i ctx Γ f n b a
    intro c hc s
    obtain ⟨p,hp⟩:=ih c hc s
    obtain ⟨q,hq⟩:=kComplete ha c hc (s.1,(c,Γ,f,.all (levelKind n) b)::s.2)
    refine ⟨p++q++[.inr (4,(c,Γ,.spec f a,b.plug a),n,b,[])],runAppend (runAppend hp hq) ?_⟩
    simp [run,advance,perform,tReady,tAccept,tKCount,tCount,getK,getT]
  | ask hf ih=>
    rename_i ctx Γ f a
    intro c hc s
    obtain ⟨p,hp⟩:=ih c hc s
    refine ⟨p++[.inr (5,(c,Γ,.ask f,a),0,.var 0,[])],runAppend hp ?_⟩
    simp [run,advance,perform,tReady,tAccept,tKCount,tCount,getK,getT]
  | conv hm hc' ih=>
    rename_i ctx Γ m a b
    intro c hc s
    obtain ⟨p,hp⟩:=ih c hc s
    obtain ⟨l,hl⟩:=conversionComplete hc'
    refine ⟨p++[.inr (6,(c,Γ,m,b),0,.var 0,l)],runAppend hp ?_⟩
    simp [run,advance,perform,tReady,tAccept,tKCount,tCount,getK,getT,hl]

#print axioms tComplete
#print axioms kComplete
#print axioms runSound
#print axioms tAcceptSound
#print axioms kAcceptSound
end NativeQuery.NativeAnnotatedProofRoster
