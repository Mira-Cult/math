import ArrowFloorUpper.PhysicalTerms
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
namespace Aperture.Graded.ArrowFloor.Infinitary
open Aperture.InfinitaryTyped
open Ordinal
open scoped Ordinal

theorem viewLevel (h:Nat):(viewTy h).level=4*h:=by
  induction h with
  | zero=>rfl
  | succ h ih=>simp [viewTy,Ty.level,ih,max_comm];omega

theorem kLevel (h:Nat):(KTy h).level=4*h+1:=by simp [KTy,Ty.level,viewLevel]
theorem actionLevel (h:Nat):(ActionTy h).level=4*h+3:=by simp [ActionTy,Ty.level,viewLevel,kLevel];omega

theorem Term.ceilingRename {Γ Δ a k}{t:Term Γ a}(h:t.ceiling k)(r:Ren Γ Δ):
    (t.rename r).ceiling k:=by
  induction t generalizing Δ with
  | var=>exact h
  | lam b ih=>exact ⟨h.1,ih h.2 r.lift⟩
  | app f x ih jh=>exact ⟨ih h.1 r,jh h.2 r⟩
  | pair f x ih jh=>exact ⟨h.1,ih h.2.1 r,jh h.2.2 r⟩
  | fst p ih=>exact ih h r
  | snd p ih=>exact ih h r
  | leaf=>trivial
  | node f ih=>exact fun n=>ih n (h n) r

structure RankLimit (α:Ordinal.{0}):Prop where
  one:1<α
  principal:IsPrincipal (·+·) α

theorem omegaLimit:RankLimit ω:=⟨one_lt_omega0,isPrincipal_add_omega0⟩
theorem epsilonLimit:RankLimit ε₀:=by
  refine ⟨one_lt_omega0.trans (omega0_lt_epsilon 0),?_⟩
  rw [←omega0_opow_epsilon 0]
  exact isPrincipal_add_omega0_opow _

variable {B:Nat}{α:Ordinal.{0}}(L:RankLimit α)
def Good {Γ a}(B:Nat)(α:Ordinal.{0})(t:Term Γ a):Prop:=t.ceiling B∧t.rank<α

theorem Good.ceiling {Γ a}{t:Term Γ a}(h:Good B α t):t.ceiling B:=h.1
theorem Good.rank {Γ a}{t:Term Γ a}(h:Good B α t):t.rank<α:=h.2

include L in
theorem Good.var {Γ a}(v:Aperture.InfinitaryTyped.Var Γ a)(h:a.level≤B):Good B α (.var v):=
  ⟨h,(zero_lt_one.trans L.one)⟩

include L in
theorem Good.leaf {Γ:List Ty}:Good B α (Term.leaf (Γ:=Γ)):=⟨trivial,zero_lt_one.trans L.one⟩

theorem Good.rename {Γ Δ a}{t:Term Γ a}(h:Good B α t)(r:Ren Γ Δ):
    Good B α (t.rename r):=⟨Term.ceilingRename h.1 r,by rw [Term.rankRename];exact h.2⟩

theorem Good.weaken {Γ a b}{t:Term Γ a}(h:Good B α t):Good B α (t.weaken (b:=b)):=
  h.rename _

include L in
theorem Good.lam {Γ a b}{t:Term (a::Γ) b}(h:Good B α t)(ty:(Ty.arr a b).level≤B):
    Good B α (.lam t):=⟨⟨ty,h.1⟩,L.principal h.2 L.one⟩

include L in
theorem Good.app {Γ a b}{f:Term Γ (.arr a b)}{x:Term Γ a}
    (hf:Good B α f)(hx:Good B α x):Good B α (.app f x):=
  ⟨⟨hf.1,hx.1⟩,L.principal (max_lt_iff.mpr ⟨hf.2,hx.2⟩) L.one⟩

include L in
theorem Good.pair {Γ a b}{x:Term Γ a}{y:Term Γ b}(hx:Good B α x)(hy:Good B α y)
    (ty:(Ty.prod a b).level≤B):Good B α (.pair x y):=
  ⟨⟨ty,hx.1,hy.1⟩,L.principal (max_lt_iff.mpr ⟨hx.2,hy.2⟩) L.one⟩

include L in
theorem Good.fst {Γ a b}{p:Term Γ (.prod a b)}(h:Good B α p):Good B α (.fst p):=
  ⟨h.1,L.principal h.2 L.one⟩

include L in
theorem Good.snd {Γ a b}{p:Term Γ (.prod a b)}(h:Good B α p):Good B α (.snd p):=
  ⟨h.1,L.principal h.2 L.one⟩

include L in
theorem Good.node {Γ}{f:Nat→Term Γ .o}{b:Ordinal.{0}}(hb:b<α)
    (h:∀ n,(f n).ceiling B∧(f n).rank≤b):Good B α (.node f):=
  ⟨fun n=>(h n).1,(Ordinal.iSup_le (fun n=>add_le_add_left (h n).2 1)).trans_lt (L.principal hb L.one)⟩

theorem Good.nodeOmega {Γ}{f:Nat→Term Γ .o}
    (h:∀ n,Good B ω (f n)):Good B ε₀ (.node f):=
  ⟨fun n=>(h n).1,(Ordinal.iSup_le (fun n=>Order.add_one_le_iff.mpr (h n).2)).trans_lt (omega0_lt_epsilon 0)⟩

include L in
theorem tickGood {Γ}{t:Term Γ .o}(h:Good B α t):Good B α (tickT t):=
  Good.node L h.2 (fun _=>⟨h.1,le_rfl⟩)

include L in
theorem deadGood {Γ:List Ty}:Good B α (deadT (Γ:=Γ)):=tickGood L (Good.leaf L)

include L in
theorem groundGood {Γ h}{v:TView Γ h}(hv:Good B α v):Good B α (groundT v):=by
  cases h with | zero=>exact hv | succ h=>exact Good.fst L hv

include L in
theorem groundOnlyGood {Γ}(h:Nat)(g:Term Γ .o)(hg:Good B α g)(b:4*h≤B):
    Good B α (groundOnlyT h g):=by
  cases h with
  | zero=>exact hg
  | succ h=>
    apply Good.pair L hg
    · apply Good.lam L;apply Good.lam L;exact deadGood L
      · simp [KTy,Ty.level,viewLevel];omega
      · rw [show (Ty.arr (viewTy h) (.arr (KTy h) .o)).level=(ActionTy h).level from rfl,actionLevel];omega
    · rw [←show viewTy (h+1)=Ty.prod .o (ActionTy h) from rfl,viewLevel];exact b

include L in
theorem callGood {Γ h}{f:TView Γ (h+1)}{x:TView Γ h}{k:TCont Γ h}
    (hf:Good B α f)(hx:Good B α x)(hk:Good B α k):Good B α (callT f x k):=
  Good.app L (Good.app L (Good.snd L hf) hx) hk

include L in
theorem castGood {Γ}(h s t:Nat)(v:TView Γ s)(hv:Good B α v)(bound:4*s≤B∧4*t≤B):
    Good B α (castT h s t v):=by
  induction h generalizing Γ s t with
  | zero=>exact groundOnlyGood L t _ (groundGood L hv) bound.2
  | succ h ih=>
    cases s with
    | zero=>exact groundOnlyGood L t _ (groundGood L hv) bound.2
    | succ s=>
      cases t with
      | zero=>exact groundGood L hv
      | succ t=>
        apply Good.pair L (groundGood L hv)
        · apply Good.lam L
          · apply Good.lam L
            · apply tickGood L
              apply callGood L (hv.weaken.weaken)
              · apply ih t s
                · apply Good.var L;rw [viewLevel];omega
                · omega
              · apply Good.lam L
                · apply tickGood L
                  apply Good.app L
                  · apply Good.var L;rw [kLevel];omega
                  · apply ih s t
                    · apply Good.var L;rw [viewLevel];omega
                    · omega
                · rw [kLevel];omega
            · simp [Ty.level,kLevel,viewLevel];omega
          · rw [show (Ty.arr (viewTy t) (.arr (KTy t) .o)).level=(ActionTy t).level from rfl,actionLevel];omega
        · rw [←show viewTy (t+1)=Ty.prod .o (ActionTy t) from rfl,viewLevel];omega

include L in
theorem installGood {Γ d}{v:TView Γ (d+1)}(h:Good B α v)(b:4*(d+1)≤B):
    Good B α (installT d v):=castGood L _ _ _ _ h (by omega)

include L in
theorem inspectGood {Γ d}{v:TView Γ d}(h:Good B α v)(b:4*(d+1)≤B):
    Good B α (inspectT d v):=castGood L _ _ _ _ h (by omega)

include L in
theorem pickGood {Γ d}(l:List (TView Γ d))(k:TCont Γ d)(i:Nat)
    (hl:∀ x∈l,Good B α x)(hk:Good B α k):Good B α (pickT l k i):=by
  unfold pickT
  split
  · exact Good.leaf L
  · rename_i x e;exact Good.app L hk (hl _ (List.mem_of_getElem? e))

include L in
theorem pickUniform {Γ d}(l:List (TView Γ d))(k:TCont Γ d)
    (hl:∀ x∈l,Good B α x)(hk:Good B α k):
    ∃ b:Ordinal.{0},b<α∧∀ i,(pickT l k i).rank≤b:=by
  induction l with
  | nil=>exact ⟨0,zero_lt_one.trans L.one,fun _=>le_rfl⟩
  | cons x l ih=>
    obtain ⟨b,hb,h⟩:=ih (fun y hy=>hl _ (List.mem_cons_of_mem _ hy))
    let r:Ordinal.{0}:=(Term.app k x).rank
    have hr:r<α:=(Good.app L hk (hl _ (by simp))).2
    refine ⟨max b r,max_lt_iff.mpr ⟨hb,hr⟩,?_⟩
    intro i
    cases i with
    | zero=>exact le_max_right _ _
    | succ i=>exact (h i).trans (le_max_left _ _)

theorem mapGoodWeaken {Γ d a}(l:List (TView Γ d))(h:∀ x∈l,Good B α x):
    ∀ t∈l.map (fun x=>x.weaken (b:=a)),Good B α t:=by
  intro t ht
  obtain ⟨x,hx,rfl⟩:=List.mem_map.mp ht
  exact (h x hx).weaken

include L in
theorem buildGood {Γ}(d n:Nat)(l:List (TView Γ d))(k:TCont Γ d)
    (hl:∀ x∈l,Good B α x)(hk:Good B α k)(b:4*(d+1)≤B):
    Good B α (buildT d n l k):=by
  induction n generalizing Γ with
  | zero=>
    obtain ⟨a,ha,ha'⟩:=pickUniform L l k hl hk
    apply Good.node L ha
    intro i
    exact ⟨(pickGood L l k _ hl hk).1,ha' _⟩
  | succ n ih=>
    -- The infinitely many digits select from a finite family: pool picks,
    -- the one bind branch, the one feed branch, or failure.
    let bind:Term Γ .o:=.app k (installT d (.pair deadT (.lam (.lam
      (tickT (buildT d n ((.var (.succ .zero))::l.map (fun x=>x.weaken.weaken)) (.var .zero)))))))
    let feed:Term Γ .o:=buildT d n l (.lam (tickT (buildT d n (l.map (fun x=>x.weaken))
      (.lam (callT (inspectT d (.var (.succ .zero))) (.var .zero) k.weaken.weaken)))))
    have hb:Good B α bind:=by
      unfold bind
      apply Good.app L hk
      apply installGood L _ b
      apply Good.pair L (deadGood L)
      · apply Good.lam L
        · apply Good.lam L
          · apply tickGood L
            apply ih
            · intro x hx
              rcases List.mem_cons.mp hx with rfl|hx
              · apply Good.var L;rw [viewLevel];omega
              · obtain ⟨z,hz,rfl⟩:=List.mem_map.mp hx
                exact (hl z hz).weaken.weaken
            · apply Good.var L;rw [kLevel];omega
          · simp [Ty.level,kLevel,viewLevel];omega
        · rw [show (Ty.arr (viewTy d) (.arr (KTy d) .o)).level=(ActionTy d).level from rfl,actionLevel];omega
      · rw [←show viewTy (d+1)=Ty.prod .o (ActionTy d) from rfl,viewLevel];omega
    have hf:Good B α feed:=by
      unfold feed
      apply ih l _ hl
      · apply Good.lam L
        · apply tickGood L
          apply ih
          · exact mapGoodWeaken l hl
          · apply Good.lam L
            · apply callGood L
              · apply inspectGood L
                · apply Good.var L;rw [viewLevel];omega
                · exact b
              · apply Good.var L;rw [viewLevel];omega
              · exact hk.weaken.weaken
            · rw [kLevel];omega
        · rw [kLevel];omega
    obtain ⟨a,ha,ha'⟩:=pickUniform L l k hl hk
    let m:=max a (max bind.rank feed.rank)
    have hm:m<α:=max_lt_iff.mpr ⟨ha,max_lt_iff.mpr ⟨hb.2,hf.2⟩⟩
    apply Good.node L hm
    intro i
    generalize e:i%5=j
    cases j with
    | zero=>exact ⟨(pickGood L l k _ hl hk).1,(ha' _).trans (le_max_left _ _)⟩
    | succ j=>cases j with
      | zero=>exact ⟨hb.1,(le_max_left _ _).trans (le_max_right _ _)⟩
      | succ j=>cases j with
        | zero=>exact ⟨hf.1,(le_max_right _ _).trans (le_max_right _ _)⟩
        | succ j=>exact ⟨trivial,bot_le⟩

include L in
theorem loopGood {Γ}(d n:Nat)(f x:TView Γ d)(k:TCont Γ d)
    (hf:Good B α f)(hx:Good B α x)(hk:Good B α k)(b:4*(d+1)≤B):
    Good B α (loopT d n f x k):=by
  induction n generalizing Γ with
  | zero=>exact tickGood L (Good.app L hk hx)
  | succ n ih=>
    apply tickGood L
    apply callGood L (inspectGood L hf b) hx
    apply Good.lam L
    · apply ih f.weaken _ k.weaken hf.weaken _ hk.weaken
      apply Good.var L;rw [viewLevel];omega
    · rw [kLevel];omega

include L in
theorem numeralGood {Γ}(d n:Nat)(b:4*(d+1)≤B):Good B α (numeralT (Γ:=Γ) d n):=by
  unfold numeralT
  apply installGood L _ b
  apply Good.pair L (deadGood L)
  · apply Good.lam L
    · apply Good.lam L
      · apply tickGood L
        apply Good.app L
        · apply Good.var L;rw [kLevel];omega
        · apply installGood L _ b
          apply Good.pair L (deadGood L)
          · apply Good.lam L
            · apply Good.lam L
              · apply tickGood L
                apply loopGood L
                · apply Good.var L;rw [viewLevel];omega
                · apply Good.var L;rw [viewLevel];omega
                · apply Good.var L;rw [kLevel];omega
                · exact b
              · simp [Ty.level,kLevel,viewLevel];omega
            · rw [show (Ty.arr (viewTy d) (.arr (KTy d) .o)).level=(ActionTy d).level from rfl,actionLevel];omega
          · rw [←show viewTy (d+1)=Ty.prod .o (ActionTy d) from rfl,viewLevel];omega
      · simp [Ty.level,kLevel,viewLevel];omega
    · rw [show (Ty.arr (viewTy d) (.arr (KTy d) .o)).level=(ActionTy d).level from rfl,actionLevel];omega
  · rw [←show viewTy (d+1)=Ty.prod .o (ActionTy d) from rfl,viewLevel];omega

theorem tagGood {Γ}(d:Nat)(f:TView Γ d)(hf:Good B ω f)(b:4*(d+1)≤B):
    Good B ε₀ (tagT d f):=by
  unfold tagT
  apply installGood epsilonLimit _ b
  apply groundOnlyGood epsilonLimit _ _ _ b
  apply tickGood epsilonLimit
  apply Good.nodeOmega
  intro n
  apply callGood omegaLimit (inspectGood omegaLimit hf b) (numeralGood omegaLimit d n b)
  apply Good.lam omegaLimit
  · apply groundGood omegaLimit
    apply Good.var omegaLimit;rw [viewLevel];omega
  · rw [kLevel];omega

theorem dotGood {Γ}(d:Nat)(b:4*(d+1)≤B):Good B ε₀ (dotT (Γ:=Γ) d):=by
  unfold dotT
  apply installGood epsilonLimit _ b
  apply Good.pair epsilonLimit (deadGood epsilonLimit)
  · apply Good.lam epsilonLimit
    · apply Good.lam epsilonLimit
      · apply tickGood epsilonLimit
        apply Good.app epsilonLimit
        · apply Good.var epsilonLimit;rw [kLevel];omega
        · apply tagGood _ _ _ b
          apply Good.var omegaLimit;rw [viewLevel];omega
      · simp [Ty.level,kLevel,viewLevel];omega
    · rw [show (Ty.arr (viewTy d) (.arr (KTy d) .o)).level=(ActionTy d).level from rfl,actionLevel];omega
  · rw [←show viewTy (d+1)=Ty.prod .o (ActionTy d) from rfl,viewLevel];omega

theorem initialGood (d:Nat):Good (4*(d+1)) ε₀ (initialT d):=by
  unfold initialT
  apply Good.app epsilonLimit
  · apply Good.lam epsilonLimit
    · apply Good.nodeOmega
      intro n
      apply buildGood omegaLimit d n
      · intro x hx;have eq:x=.var .zero:=List.mem_singleton.mp hx;subst x
        apply Good.var omegaLimit;rw [viewLevel];omega
      · apply Good.lam omegaLimit
        · apply groundGood omegaLimit
          apply Good.var omegaLimit;rw [viewLevel];omega
        · rw [kLevel];omega
      · exact le_rfl
    · rw [kLevel];omega
  · exact dotGood d le_rfl

theorem initialRank (d:Nat):NativeQuery.TreeOrdinalInterpretation.rank (initialTree d)<ε₀:=by
  rw [←initialEval]
  exact (initialT d).groundBound _ (initialGood d).1 (initialGood d).2 emptyEnv

#print axioms initialRank
end Aperture.Graded.ArrowFloor.Infinitary
