import SourceProofTransport.Source.StockExtNatLowerCases

/-! Replay any finite nest of exposed signed Read, Sym and Trans at
rank zero. Both lower modes use the single scoped machine view; no
numeric result is ever used to choose a signed operand. -/
namespace StockNatExposurePass
open Z3Source RichGentzen RichGentzen.Signed
open StockSealedRelationTermSelf StockLowerNatSupport StockLowerNatRead
open StockLowerNatDiagonal StockPreparedNatPair StockBucketTinyProof StockBucketOrderedFill
open StockTesterGoodGuards StockLinkedNumberTotal
open StockLocalNumberCheck

structure Pass (k : Nat) (C : Br) (d : Desc) (i : Nat) (x y : E) where
  before : Br
  view : NatView
  wrap : Tree → Tree
  well : well k C = true → well k (before++C) = true
  pl : Supported k (before++C) x view.left
  pr : Supported k (before++C) y view.right
  oriented : view.across.ends = (x,y)
  line : view.across.check k (before++C) = true
  shape : ∀ u, u.check k (before++C) = true → (wrap u).check k C = true
  exact : ∀ f, expose d i C f = (f (before++C) view).bind (fun u => some (wrap u))

def Pass.read {k : Nat} {C : Br} {x y : E} {i off : Nat}
    (hit : C[off+i]? = some (pos (.equality .nat x y)))
    (xOK : OK k [] x (.obj 0)) (yOK : OK k [] y (.obj 0)) :
    Pass k C (.read x y i) off x y where
  before := readPrefix x y
  view := readView x y
  wrap := wrapRead x y
  well := fun h => roofWell h (memAt hit)
  pl := .old x 2 (.refl x) rfl rfl (decide_eq_true xOK.check) xOK xOK
  pr := .old y 0 (.refl y) rfl rfl (decide_eq_true yOK.check) yOK yOK
  oriented := rfl
  line := decide_eq_true (List.Mem.tail _ (List.Mem.head _))
  shape := fun _ ck => readWrap (memAt hit) ck
  exact := fun f => exposeRead x y C i off f hit

def Pass.sym {k : Nat} {C : Br} {d : Desc} {off : Nat} {x y : E}
    (h : Pass k C d off x y) : Pass k C (.sym d) off y x where
  before := h.before
  view := ⟨h.view.right,h.view.left,.sym h.view.across⟩
  wrap := h.wrap
  well := h.well
  pl := h.pr
  pr := h.pl
  oriented := by simp only [Line.ends,h.oriented]
  line := h.line
  shape := h.shape
  exact := fun f => by
    rw [expose.eq_5,h.exact]

def Pass.trans {k : Nat} {C : Br} {d j : Desc} {off : Nat} {x y z : E}
    (h : Pass k C d off x y)
    (next : Pass k (h.before++C) j (off+h.before.length) y z) :
    Pass k C (.trans d j) off x z where
  before := next.before ++ h.before
  view := ⟨h.view.left.raise next.before.length,next.view.right,.trans h.view.across next.view.across⟩
  wrap := h.wrap ∘ next.wrap
  well := fun hC => by simpa only [List.append_assoc] using next.well (h.well hC)
  pl := by simpa only [List.append_assoc] using added next.before h.pl
  pr := by simpa only [List.append_assoc] using next.pr
  oriented := by simp only [Line.ends,h.oriented,next.oriented]
  line := by
    have l : h.view.across.check k (next.before++(h.before++C)) = true :=
      lineMono _ (fun f hf => List.mem_append_right _ hf) h.line
    simp [Line.check,l,next.line,h.oriented,next.oriented]
  shape := fun u hu => h.shape _ (next.shape _ (by simpa only [List.append_assoc] using hu))
  exact := fun f => by
    rw [expose.eq_6,h.exact]
    have off1 : off + ((h.before++C).length-C.length) = off+h.before.length := by simp
    rw [off1,next.exact]
    have off2 : (next.before++(h.before++C)).length-(h.before++C).length = next.before.length := by simp
    rw [off2,List.append_assoc]
    cases f (next.before++(h.before++C))
      ⟨h.view.left.raise next.before.length,next.view.right,.trans h.view.across next.view.across⟩ <;> rfl

/-- Common dispatcher closing lemma; no branch test against a formula's
truth. Relation fixes both endpoints, Good fixes the right endpoint. -/
theorem preparePass {k : Nat} {r : Request} {x y G : E} (hk : 1 < k)
    (qNat : r.sort = .nat) (ends : r.d.ends = some (x,y)) (goalEq : goal .nat r.mode x y = some G)
    (rwf : well k r.roof = true) (gate : r.roof[r.negativePort]? = some (neg G))
    (p : Pass k r.roof r.d 0 x y) (xOK : OK k [] x (.obj 0)) (yOK : OK k [] y (.obj 0)) :
    TypedRequest k r ∧ ∃ t, NatPremises k r t := by
  let C := r.roof
  let D := p.before++C
  have wfD := p.well rwf
  have m : neg G ∈ D := List.mem_append_right _ (memAt gate)
  have close : ∃ t, closeView k r.mode x y D p.view = some t ∧ t.audit k D = true := by
    cases c : r.mode
    · rw [c] at goalEq
      have eq : E.equality .nat x y = G := Option.some.inj goalEq
      rw [← eq] at m
      exact closeRel hk wfD m p.pl p.pr p.oriented p.line
    · rw [c] at goalEq
      have eq : E.number y = G := Option.some.inj goalEq
      rw [← eq] at m
      exact closeGood hk wfD m p.pr p.oriented p.line
  obtain ⟨u,at',aud⟩ := close
  let t := p.wrap u
  have ht : t.audit k C = true := Bool.and_eq_true_iff.mpr ⟨rwf,p.shape u (Bool.and_eq_true_iff.mp aud).2⟩
  have result : natRefute k r x y = some t := by
    change expose r.d 0 C (fun C v => closeView k r.mode x y C v) = some t
    rw [p.exact,at']
    rfl
  have choose : atPort r.roof r.negativePort (neg G) = true := decide_eq_true gate
  have prepared : prepare k r = some (.ready t) := by
    unfold prepare
    simp [ends,qNat,goalEq,choose,result]
  have xt : OK k [] x (.obj r.sort.level) := by rw [qNat]; exact xOK
  have yt : OK k [] y (.obj r.sort.level) := by rw [qNat]; exact yOK
  have matching : goal r.sort r.mode x y = some G := by rw [qNat]; exact goalEq
  exact ⟨⟨rwf,⟨x,y,G,ends,matching,xt,yt,gate⟩⟩,
    t,⟨(by omega),qNat,⟨x,y,G,ends,goalEq,choose⟩,prepared,ht⟩⟩

end StockNatExposurePass
