import ArithmeticRelationBase
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
namespace SelectedArithmetic
open Aperture.InfinitaryTyped Ordinal
open scoped Ordinal
structure Limit (α:Ordinal.{0}):Prop where
 one:1<α
 add:IsPrincipal (·+·) α

theorem omegaLimit:Limit ω:=⟨one_lt_omega0,isPrincipal_add_omega0⟩
theorem epsilonLimit:Limit ε₀:=by
 refine ⟨one_lt_omega0.trans (omega0_lt_epsilon 0),?_⟩
 rw [←omega0_opow_epsilon 0]
 exact isPrincipal_add_omega0_opow _

def Good {Γ a}(B:Nat)(α:Ordinal.{0})(t:Term Γ a):Prop:=t.ceiling B∧t.rank<α
variable {B D:Nat}{α:Ordinal.{0}}
theorem ceilingRename {Γ Δ a}{t:Term Γ a}(h:t.ceiling B)(r:Ren Γ Δ):
 (t.rename r).ceiling B:=by
 induction t generalizing Δ with
 | var=>exact h
 | lam b ih=>exact ⟨h.1,ih h.2 r.lift⟩
 | app f x ih jh=>exact ⟨ih h.1 r,jh h.2 r⟩
 | pair f x ih jh=>exact ⟨h.1,ih h.2.1 r,jh h.2.2 r⟩
 | fst p ih=>exact ih h r
 | snd p ih=>exact ih h r
 | leaf=>trivial
 | node f ih=>exact fun n=>ih n (h n) r

theorem ceilingMono {Γ a}{t:Term Γ a}(h:t.ceiling B)(le:B≤D):t.ceiling D:=by
 induction t with
 | var=>exact Nat.le_trans h le
 | lam b ih=>exact ⟨Nat.le_trans h.1 le,ih h.2⟩
 | app f x ih jh=>exact ⟨ih h.1,jh h.2⟩
 | pair f x ih jh=>exact ⟨Nat.le_trans h.1 le,ih h.2.1,jh h.2.2⟩
 | fst p ih=>exact ih h
 | snd p ih=>exact ih h
 | leaf=>trivial
 | node f ih=>exact fun n=>ih n (h n)
theorem Good.up {Γ a}{t:Term Γ a}(h:Good B α t)(le:B≤D):Good D α t:=⟨ceilingMono h.1 le,h.2⟩
theorem Good.rename {Γ Δ a}{t:Term Γ a}(h:Good B α t)(r:Ren Γ Δ):Good B α (t.rename r):=
 ⟨ceilingRename h.1 r,by rw [Term.rankRename];exact h.2⟩
theorem Good.weaken {Γ a b}{t:Term Γ a}(h:Good B α t):Good B α (t.weaken (b:=b)):=h.rename _
theorem Good.var (L:Limit α){Γ a}(v:Var Γ a)(h:a.level≤B):Good B α (.var v):=⟨h,zero_lt_one.trans L.one⟩
theorem Good.leaf (L:Limit α){Γ}:Good B α (Term.leaf (Γ:=Γ)):=⟨trivial,zero_lt_one.trans L.one⟩
theorem Good.lam (L:Limit α){Γ a b}{t:Term (a::Γ) b}(h:Good B α t)(le:(Ty.arr a b).level≤B):Good B α (.lam t):=⟨⟨le,h.1⟩,L.add h.2 L.one⟩
theorem Good.app (L:Limit α){Γ a b}{f:Term Γ (.arr a b)}{x:Term Γ a}(h:Good B α f)(j:Good B α x):Good B α (.app f x):=
 ⟨⟨h.1,j.1⟩,L.add (max_lt_iff.mpr ⟨h.2,j.2⟩) L.one⟩
theorem Good.type {Γ a}{t:Term Γ a}(h:Good B α t):a.level≤B:=Term.ceilingType h.1
theorem Good.nodeConst (L:Limit α){Γ}{t:Term Γ .o}(h:Good B α t):Good B α (.node fun _=>t):=
 ⟨fun _=>h.1,(Ordinal.iSup_le (fun _=>le_refl _)).trans_lt (L.add h.2 L.one)⟩

theorem pureGood {Γ a}(L:Limit α){x:@Val Γ a}(h:Good B α x)(le:(C a).level≤B):
 Good B α (pureT x):=by
 apply Good.lam L _ le
 apply Good.app L
 · apply Good.var L
   simp [C,K,Ty.level] at le ⊢;omega
 · exact h.weaken

theorem bindGood {Γ a b}(L:Limit α){m:@Comp Γ a}{k:@Comp (V a::Γ) b}
 (hm:Good B α m)(hk:Good B α k):Good B α (bindT m k):=by
 apply Good.lam L _ hk.type
 apply Good.app L hm.weaken
 apply Good.lam L
 · apply Good.app L (hk.rename _)
   apply Good.var L
   have le:=hk.type
   simp [C,K,Ty.level] at le ⊢;omega
 · have le:=hm.type
   simp [C,K,Ty.level] at le ⊢;omega

theorem waitGood {Γ}(L:Limit α){t:Term Γ .o}(h:Good B α t)(n:Nat):
 Good B α (waitT n t):=by
 induction n with
 | zero=>exact h
 | succ n ih=>exact Good.nodeConst L ih

theorem delayGood {Γ a}(L:Limit α){t:@Comp Γ a}(h:Good B α t)(n:Nat):
 Good B α (delayT n t):=by
 apply Good.lam L _ h.type
 apply waitGood L
 apply Good.app L h.weaken
 apply Good.var L
 have le:=h.type; simp [C,K,Ty.level] at le ⊢;omega

theorem choiceGood {Γ a}{f:Nat→@Comp Γ a}(h:∀ n,Good B ω (f n)):
 Good B ε₀ (choiceT f):=by
 apply Good.lam epsilonLimit _ (h 0).type
 have hn (n:Nat):Good B ω (.app (f n).weaken (.var .zero)):=by
   apply Good.app omegaLimit (h n).weaken
   apply Good.var omegaLimit
   have le:=(h n).type; simp [C,K,Ty.level] at le ⊢;omega
 exact ⟨fun n=>(hn n).1,(Ordinal.iSup_le (fun n=>Order.add_one_le_iff.mpr (hn n).2)).trans_lt (omega0_lt_epsilon 0)⟩

theorem iterGood {Γ a}{z:@Val Γ a}{h:@Val Γ (.arr .ground (.arr a a))}
 (hz:Good B ω z)(hh:Good B ω h)(le:(C a).level≤B)(n:Nat):Good B ω (iterT z h n):=by
 induction n with
 | zero=>exact pureGood omegaLimit hz le
 | succ n ih=>
   apply bindGood omegaLimit ih
   apply bindGood omegaLimit
   · exact Good.app omegaLimit hh.weaken (Good.leaf omegaLimit)
   · apply Good.app omegaLimit
     · apply Good.var omegaLimit
       have l:=hh.type
       simp [V,C,K,Ty.level] at l ⊢;omega
     · apply Good.var omegaLimit
       simp [C,K,Ty.level] at le ⊢;omega

theorem oracleGood {Γ:List Ty}(B:Nat)(h:(V (.arr .ground .ground)).level≤B):
 Good B ε₀ (oracleT (Γ:=Γ)):=by
 apply Good.lam epsilonLimit _ h
 apply choiceGood
 intro n
 apply delayGood omegaLimit _ n
 apply pureGood omegaLimit (Good.leaf omegaLimit)
 simp [V,C,K,Ty.level] at h ⊢;omega

theorem finalGood {Γ:List Ty}(B:Nat)(h:(K .ground).level≤B):Good B ε₀ (finalT (Γ:=Γ)):=by
 apply Good.lam epsilonLimit _ h
 have hn (n:Nat):Good B ω (waitT n (.leaf : Term (V .ground::Γ) .o)):=waitGood omegaLimit (Good.leaf omegaLimit) n
 exact ⟨fun n=>(hn n).1,(Ordinal.iSup_le (fun n=>Order.add_one_le_iff.mpr (hn n).2)).trans_lt (omega0_lt_epsilon 0)⟩

theorem compileGood {g Γ m a}(d:Check g Γ m a)(hs:simpleOnly d=true):
 ∃ B,Good B ε₀ (compile d hs):=by
 induction d with
 | @ret Γ i a f=>
   refine ⟨(C a).level,?_⟩
   apply pureGood epsilonLimit (Good.var epsilonLimit (lookup f) _) le_rfl
   simp [C,K,Ty.level];omega
 | zero=>
   exact ⟨(C .ground).level,pureGood epsilonLimit (Good.leaf epsilonLimit) le_rfl⟩
 | succ f=>
   exact ⟨(C .ground).level,pureGood epsilonLimit (Good.leaf epsilonLimit) le_rfl⟩
 | @lam Γ m a b d ih=>
   have hsd:simpleOnly d=true:=hs
   obtain ⟨B,h⟩:=ih hsd
   refine ⟨max B (C (.arr a b)).level,?_⟩
   apply pureGood epsilonLimit _ (le_max_right _ _)
   apply Good.lam epsilonLimit (h.up (le_max_left _ _))
   have l: (V (.arr a b)).level≤(C (.arr a b)).level:=by simp [C,K,Ty.level];omega
   exact l.trans (le_max_right _ _)
 | @call Γ i j a b f x=>
   refine ⟨max (V (.arr a b)).level (V a).level,?_⟩
   exact Good.app epsilonLimit (Good.var epsilonLimit (lookup f) (le_max_left _ _)) (Good.var epsilonLimit (lookup x) (le_max_right _ _))
 | bind d1 d2 ih jh=>
   have hss:(simpleOnly d1=true) ∧ (simpleOnly d2=true):=by simpa [simpleOnly,Bool.and_eq_true] using hs
   obtain ⟨B,h⟩:=ih hss.1
   obtain ⟨D,j⟩:=jh hss.2
   refine ⟨max B D,?_⟩
   exact bindGood epsilonLimit (h.up (le_max_left _ _)) (j.up (le_max_right _ _))
 | @recN Γ i j l a z h n=>
   refine ⟨max (C a).level (V (.arr .ground (.arr a a))).level,?_⟩
   apply choiceGood
   intro n
   apply iterGood
   · apply Good.var omegaLimit
     have l:(V a).level≤(C a).level:=by simp [C,K,Ty.level];omega
     exact l.trans (le_max_left _ _)
   · exact Good.var omegaLimit (lookup h) (le_max_right _ _)
   · exact le_max_left _ _
 | gen=>simp [simpleOnly] at hs
 | spec=>simp [simpleOnly] at hs

theorem closedGood (w:Aperture.Tier.Native.Ask.Source 0)(hs:simpleOnly w.typed=true):
 ∃ B,Good B ε₀ (closedT w hs):=by
 obtain ⟨B,h⟩:=compileGood w.typed hs
 let A:=V (.arr .ground .ground)
 let D:=max B (max (Ty.arr A (C .ground)).level (K .ground).level)
 refine ⟨D,?_⟩
 apply Good.app epsilonLimit
 · apply Good.app epsilonLimit
   · exact Good.lam epsilonLimit (h.up ((le_max_left _ _):B≤D)) ((le_max_left _ _).trans (le_max_right _ _))
   · apply oracleGood D
     have l:A.level≤(Ty.arr A (C .ground)).level:=by simp [Ty.level];omega
     exact l.trans ((le_max_left _ _).trans (le_max_right _ _))
 · exact finalGood D ((le_max_right _ _).trans (le_max_right _ _))

theorem closedRank (w:Aperture.Tier.Native.Ask.Source 0)(hs:simpleOnly w.typed=true):
 NativeQuery.TreeOrdinalInterpretation.rank ((closedT w hs).eval (fun {_} v=>nomatch v))<ε₀ :=by
 obtain ⟨B,h⟩:=closedGood w hs
 exact Term.groundBound _ B h.1 h.2 (fun {_} v=>nomatch v)

#print axioms compileGood
#print axioms closedGood
end SelectedArithmetic
