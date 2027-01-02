import EquationalCore
set_option autoImplicit false
set_option warningAsError true
namespace NativeLongAsk.EquationalOrders
open NativeLongAsk

/-- Finite data for one equation-generating beta edge. These are
unrestricted syntactic equations, not selected evaluation steps. -/
inductive EdgeReceipt where
  | beta (k:Kind)(body arg:Ty)
  | arrL (p:EdgeReceipt)(b:Ty)
  | arrR (a:Ty)(p:EdgeReceipt)
  | all (k:Kind)(p:EdgeReceipt)
  | lam (k:Kind)(p:EdgeReceipt)
  | appL (p:EdgeReceipt)(a:Ty)
  | appR (f:Ty)(p:EdgeReceipt)

def EdgeReceipt.ends : EdgeReceipt→Ty×Ty
  | .beta k b a=>(.app (.lam k b) a,b.plug a)
  | .arrL p b=>(.arr p.ends.1 b,.arr p.ends.2 b)
  | .arrR a p=>(.arr a p.ends.1,.arr a p.ends.2)
  | .all k p=>(.all k p.ends.1,.all k p.ends.2)
  | .lam k p=>(.lam k p.ends.1,.lam k p.ends.2)
  | .appL p a=>(.app p.ends.1 a,.app p.ends.2 a)
  | .appR f p=>(.app f p.ends.1,.app f p.ends.2)

theorem EdgeReceipt.sound (p:EdgeReceipt):TyStep p.ends.1 p.ends.2:=by
  induction p with
  | beta=>exact .beta _ _ _
  | arrL _ _ ih=>exact .arrL ih
  | arrR _ _ ih=>exact .arrR ih
  | all _ _ ih=>exact .all ih
  | lam _ _ ih=>exact .lam ih
  | appL _ _ ih=>exact .appL ih
  | appR _ _ ih=>exact .appR ih

theorem EdgeReceipt.complete {a b:Ty}(h:TyStep a b):∃ p:EdgeReceipt,p.ends=(a,b):=by
  induction h with
  | beta k b a=>exact ⟨.beta k b a,rfl⟩
  | @arrL a a' b _ ih=>obtain ⟨p,e⟩:=ih;exact ⟨.arrL p b,by simp [ends,e]⟩
  | @arrR a b b' _ ih=>obtain ⟨p,e⟩:=ih;exact ⟨.arrR a p,by simp [ends,e]⟩
  | @all k b b' _ ih=>obtain ⟨p,e⟩:=ih;exact ⟨.all k p,by simp [ends,e]⟩
  | @lam k b b' _ ih=>obtain ⟨p,e⟩:=ih;exact ⟨.lam k p,by simp [ends,e]⟩
  | @appL f f' a _ ih=>obtain ⟨p,e⟩:=ih;exact ⟨.appL p a,by simp [ends,e]⟩
  | @appR f a a' _ ih=>obtain ⟨p,e⟩:=ih;exact ⟨.appR f p,by simp [ends,e]⟩

inductive EqReceipt where
  | refl (t:Ty)
  | edge (p:EdgeReceipt)
  | symm (p:EqReceipt)
  | trans (p q:EqReceipt)

/-- Verification returns the actual endpoints and rejects unmatched
middle terms. No proof search is used. -/
def EqReceipt.read : EqReceipt→Option (Ty×Ty)
  | .refl t=>some (t,t)
  | .edge p=>some p.ends
  | .symm p=>p.read.map Prod.swap
  | .trans p q=>do
    let a←p.read
    let b←q.read
    if a.2=b.1 then some (a.1,b.2) else none

theorem EqReceipt.sound (p:EqReceipt){a b:Ty}(h:p.read=some (a,b)):TyEq a b:=by
  induction p generalizing a b with
  | refl t=>simp [read] at h;rcases h with ⟨rfl,rfl⟩;exact .refl _
  | edge p=>
    have eq:p.ends=(a,b):=Option.some.inj h
    simpa [eq] using TyEq.edge p.sound
  | symm p ih=>
    cases hp:p.read with
    | none=>simp [read,hp] at h
    | some e=>
      rcases e with ⟨x,y⟩
      simp [read,hp,Prod.swap] at h
      rcases h with ⟨rfl,rfl⟩
      exact .symm (ih hp)
  | trans p q ip iq=>
    cases hp:p.read with
    | none=>simp [read,hp] at h
    | some e=>
      rcases e with ⟨x,y⟩
      cases hq:q.read with
      | none=>simp [read,hp,hq] at h
      | some e=>
        rcases e with ⟨z,w⟩
        simp [read,hp,hq] at h
        rcases h with ⟨rfl,rfl,rfl⟩
        exact .trans (ip hp) (iq hq)

theorem EqReceipt.complete {a b:Ty}(h:TyEq a b):∃ p:EqReceipt,p.read=some (a,b):=by
  induction h with
  | refl=>exact ⟨.refl _,rfl⟩
  | edge h=>obtain ⟨p,e⟩:=EdgeReceipt.complete h;exact ⟨.edge p,by simp [read,e]⟩
  | symm h ih=>obtain ⟨p,e⟩:=ih;exact ⟨.symm p,by simp [read,e,Prod.swap]⟩
  | trans _ _ ih jh=>
    obtain ⟨p,e⟩:=ih
    obtain ⟨q,f⟩:=jh
    exact ⟨.trans p q,by simp [read,e,f]⟩

def EqReceipt.accept (p:EqReceipt)(a b:Ty):Bool:=decide (p.read=some (a,b))

theorem EqReceipt.acceptSound {p:EqReceipt}{a b:Ty}(h:p.accept a b=true):TyEq a b:=
  p.sound (of_decide_eq_true h)

theorem EqReceipt.acceptComplete {a b:Ty}(h:TyEq a b):∃ p:EqReceipt,p.accept a b=true:=by
  obtain ⟨p,e⟩:=complete h
  exact ⟨p,decide_eq_true e⟩

#print axioms EqReceipt.acceptSound
#print axioms EqReceipt.acceptComplete
end NativeLongAsk.EquationalOrders
