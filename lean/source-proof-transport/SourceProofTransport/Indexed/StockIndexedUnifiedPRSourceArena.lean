import SourceProofTransport.Indexed.StockIndexedUnifiedPRMount

set_option warningAsError true
set_option autoImplicit false

namespace StockIndexedUnifiedPRSourceArena
open Aperture.Bridge Aperture.Code Aperture.Batch
open RichGentzen StockIndexedCutTree
open StockTheoryLeafEnvelope (Root Request)
open StockLazyShellLocal (Handle Origin)
open StockLazyUnifiedCommand (Instr Cmd)
open StockLazyUnifiedFront (Code Head originalHead revealHead)
open StockIndexedUnifiedPRScaffold (vec nodeCode)
open StockIndexedUnifiedPRScope (BindWord bindSerial scopePR run5 choose scopeSuffix)
open StockIndexedUnifiedPRPaint (termWord)
open StockIndexedUnifiedPRArithmetic (field fieldRun inspectWord inspectNode)
open StockIndexedUnifiedFiniteWords

def instrWord {R : Root} {k : Nat} {F : Frame} (W : ArenaWords R k) :
    Instr (Code R k) k F → Nat
  | .thin m t => nodeCode 140 [thinWord m,codeWord W t]
  | .cut a l r _ p q => nodeCode 141 [termWord a,roleWord l,roleWord r,codeWord W p,codeWord W q]
  | .andT a b l r h q => nodeCode 142 [termWord a,termWord b,roleWord l,roleWord r,readWord h,codeWord W q]
  | .andF a b l r h p q => nodeCode 143 [termWord a,termWord b,roleWord l,roleWord r,readWord h,
      codeWord W p,codeWord W q]
  | .fresh s a n r h _ q => nodeCode 144 [s,termWord a,n,roleWord r,readWord h,codeWord W q]
  | .notT a r h q => nodeCode 145 [termWord a,roleWord r,readWord h,codeWord W q]
  | .notF a r h q => nodeCode 146 [termWord a,roleWord r,readWord h,codeWord W q]
  | .allT s a w r h _ q => nodeCode 147 [s,termWord a,termWord w,roleWord r,readWord h,codeWord W q]
  | .betaT s a w r h q => nodeCode 148 [s,termWord a,termWord w,roleWord r,readWord h,codeWord W q]
  | .betaF s a w r h q => nodeCode 149 [s,termWord a,termWord w,roleWord r,readWord h,codeWord W q]
  | .bot h => nodeCode 150 [readWord h]
  | .ident a b h j => nodeCode 151 [termWord (.ap a b),readWord h,readWord j]
  | .clashE d h => nodeCode 152 [lineWord d,readWord h]
  | .impossible x d => nodeCode 153 [termWord x,lineWord d]

def headWord {R : Root} {k : Nat} {F : Frame} (W : ArenaWords R k)
    (requestWord : Request → Nat) : Head R k F → Nat
  | .rule i => instrWord W i
  | .ident (a:=a) p q => nodeCode 151 [termWord a,readWord p,readWord q]
  | .demand (F:=D) (u:=h) p m =>
      nodeCode 154 [W.handle h,requestWord p.request,frameWord D,StockIndexedUnifiedPRMount.mountWord m]
  | .guard (F:=D) p m =>
      nodeCode 155 [W.guard p,frameWord D,StockIndexedUnifiedPRMount.mountWord m]
  | .uncompiled h m => nodeCode 156 [W.handle h,StockIndexedUnifiedPRMount.mountWord m]

theorem originSame {R : Root} (x y : Origin R) (h : x.path = y.path) : x = y := by
  rcases x with ⟨p,c,a,s,b⟩
  rcases y with ⟨q,d,e,t,f⟩
  cases h
  have cd := Option.some.inj (a.symm.trans e)
  cases cd
  have st := Option.some.inj (b.symm.trans f)
  cases st
  rfl

theorem handleSame {R : Root} {k : Nat} {F : Frame} (x y : Handle R k F)
    (h : x.source.path = y.source.path) : x = y := by
  have eq := originSame x.source y.source h
  cases x; cases y
  cases eq
  rfl

def sourceKey {R : Root} {k : Nat} (rootId : Nat) {F : Frame} (h : Handle R k F) : Nat :=
    nodeCode 136 [rootId,vec h.source.path,frameWord F]

def sourceEncoding {R : Root} {k : Nat} (rootId : Nat)
    (guards : {F : Frame} → StockLazyUnifiedFront.Guard R k F → Nat) : ArenaWords R k :=
  ⟨sourceKey rootId,guards⟩

theorem vecInjective : Function.Injective vec := by
  intro xs ys eq
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y t =>
      change 0 = encode y (vec t)+1 at eq
      omega
  | cons x t ih =>
    cases ys with
    | nil =>
      change encode x (vec t)+1 = 0 at eq
      omega
    | cons y u =>
      have h : encode x (vec t) = encode y (vec u) := Nat.add_right_cancel eq
      have p := congrArg decode h
      rw [decoded,decoded] at p
      have same : x = y := congrArg Prod.fst p
      rw [same,ih (congrArg Prod.snd p)]

theorem keyComponents {R : Root} {k : Nat} {F D : Frame} (rootId : Nat)
    (x : Handle R k F) (y : Handle R k D) (eq : sourceKey rootId x = sourceKey rootId y) :
    x.source.path = y.source.path ∧ frameWord F = frameWord D := by
  have h : 136::[rootId,vec x.source.path,frameWord F] =
      136::[rootId,vec y.source.path,frameWord D] := vecInjective eq
  simp only [List.cons.injEq] at h
  exact ⟨vecInjective h.2.2.1,h.2.2.2.1⟩

abbrev Locator (R : Root) (k : Nat) := Sigma (Handle R k)

/-- Source-only arena construction: each row comes from the static original
proof cursor and its exact ordered role frame. No command, query, provider
or closed execution appears in this input or this builder. -/
def rows {R : Root} {k : Nat} (hk : 1 < k) (W : ArenaWords R k)
    (requestWord : Request → Nat) (sources : List (Locator R k)) : List BindWord :=
  sources.map (fun s => (W.handle s.2,headWord W requestWord (originalHead hk s.2)))

structure Coverage {R : Root} {k : Nat} (W : ArenaWords R k)
    (sources : List (Locator R k)) {F : Frame} (h : Handle R k F) : Prop where
  listed : (⟨F,h⟩ : Locator R k) ∈ sources
  unambiguous : ∀ e ∈ sources, W.handle e.2 = W.handle h → e = ⟨F,h⟩

theorem nodeInjective {tag tag' : Nat} {x y : List Nat}
    (same : nodeCode tag x = nodeCode tag' y) : tag = tag' ∧ x = y :=
  List.cons.inj (vecInjective same)

theorem nodeEq {tag tag' : Nat} {x y : List Nat} :
    nodeCode tag x = nodeCode tag' y ↔ tag = tag' ∧ x = y := by
  constructor
  · exact nodeInjective
  · rintro ⟨rfl,rfl⟩
    rfl

theorem termInjective : Function.Injective termWord := by
  intro a b same
  induction a generalizing b <;> cases b <;>
    simp [termWord,nodeEq] at same ⊢ <;> try contradiction
  all_goals first | exact same | solve_by_elim | (rcases same with ⟨l,r⟩; apply And.intro <;> solve_by_elim)

theorem roleInjective : Function.Injective roleWord := by
  intro r s same
  cases r
  cases s
  simp only [roleWord,nodeEq,List.cons.injEq,true_and] at same
  have left := vecInjective same.1
  have right := vecInjective same.2.1
  cases left
  cases right
  rfl

theorem signInjective : Function.Injective signWord := by
  intro a b same
  cases a <;> cases b <;> simp [signWord,nodeEq] at same ⊢ <;> try contradiction
  all_goals exact termInjective same

theorem rowInjective : Function.Injective rowWord := by
  intro a b same
  cases a
  cases b
  simp only [rowWord,nodeEq,List.cons.injEq,true_and] at same
  have l := roleInjective same.1
  have r := signInjective same.2.1
  cases l
  cases r
  rfl

theorem frameInjective : Function.Injective frameWord := by
  intro A B same
  have eq : A.map rowWord = B.map rowWord := vecInjective same
  clear same
  induction A generalizing B with
  | nil => cases B <;> simp_all
  | cons a t ih =>
    cases B with
    | nil => simp at eq
    | cons b s =>
      simp only [List.map_cons,List.cons.injEq] at eq
      rw [rowInjective eq.1,ih eq.2]

theorem canonicalCoverage {R : Root} {k : Nat} (rootId : Nat)
    (guards : {F : Frame} → StockLazyUnifiedFront.Guard R k F → Nat)
    (sources : List (Locator R k)) {F : Frame} (h : Handle R k F)
    (chosen : (⟨F,h⟩ : Locator R k) ∈ sources) :
    Coverage (sourceEncoding rootId guards) sources h := by
  refine ⟨chosen,?_⟩
  intro other _ eq
  rcases other with ⟨E,other⟩
  have same := keyComponents rootId other h eq
  have frames := frameInjective same.2
  cases frames
  rw [handleSame other h same.1]

theorem resolveListed {R : Root} {k : Nat} (hk : 1 < k) (W : ArenaWords R k)
    (requestWord : Request → Nat) (sources : List (Locator R k)) {F : Frame} (h : Handle R k F)
    (cover : Coverage W sources h) :
    choose (W.handle h) 0 (rows hk W requestWord sources) = headWord W requestWord (originalHead hk h) := by
  have yes := cover.listed
  have unique := cover.unambiguous
  clear cover
  induction sources with
  | nil => simp at yes
  | cons a t ih =>
    change (if W.handle a.2 = W.handle h then headWord W requestWord (originalHead hk a.2)
      else choose (W.handle h) 0 (rows hk W requestWord t)) = _
    by_cases eq : W.handle a.2 = W.handle h
    · have e := unique a (by simp) eq
      cases e
      rw [ite_eq_left rfl]
    · rw [ite_eq_right eq]
      apply ih
      · rcases List.mem_cons.mp yes with p | p
        · cases p
          exact False.elim (eq rfl)
        · exact p
      · intro v vmem h
        exact unique v (List.mem_cons_of_mem _ vmem) h

def resolverPR : PR 3 :=
  let old := PR.proj 0
  let len := PR.proj 1
  let atlas := PR.proj 2
  let ref := field (field old 2) 2
  .comp scopePR (Fin.cases len (Fin.cases len (Fin.cases atlas (Fin.cases ref (fun _ => .zero)))))

theorem resolverRun (old count atlas : Nat) :
    StockIndexedUnifiedPRTableAt.run3 resolverPR old count atlas =
      run5 scopePR count count atlas (inspectWord (inspectWord old 2) 2) 0 := by
  unfold StockIndexedUnifiedPRTableAt.run3 resolverPR run5
  rw [PR.eval]
  congr 1
  funext i
  refine Fin.cases rfl ?_ i
  intro j
  refine Fin.cases rfl ?_ j
  intro z
  refine Fin.cases rfl ?_ z
  intro n
  refine Fin.cases ?_ (fun q => Fin.cases rfl (fun x => Fin.elim0 x) q) n
  change (field (field (PR.proj (0 : Fin 3)) 2) 2).eval (cons old (cons count (cons atlas Fin.elim0))) = _
  rw [fieldRun,fieldRun]
  rfl

theorem revealOriginal {R : Root} {k : Nat} {C F : Frame} (hk : 1 < k) (W : ArenaWords R k)
    (requestWord : Request → Nat) (sources : List (Locator R k)) (h : Handle R k F)
    (g : StockLazyUnifiedCell.Env (Code R k) k C F) (cover : Coverage W sources h) :
    StockIndexedUnifiedPRTableAt.run3 resolverPR (commandWord W (.exec (.authored h) g))
      (rows hk W requestWord sources).length (vec ((rows hk W requestWord sources).map bindSerial)) =
    headWord W requestWord (revealHead hk (.authored h)) := by
  rw [resolverRun]
  have key : inspectWord (inspectWord (commandWord W (.exec (.authored h) g)) 2) 2 = W.handle h := by
    simp [inspectNode,commandWord,codeWord]
  rw [key,scopeSuffix _ _ _ _ (Nat.le_refl _),Nat.sub_self,List.drop_zero,
    resolveListed hk W requestWord sources h cover]
  rfl

#print axioms originSame
#print axioms revealOriginal
end StockIndexedUnifiedPRSourceArena
