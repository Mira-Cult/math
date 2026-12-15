# Typed choice to BM4, II: the closed compiler

11 December 2026. Read after z2-native-p-bridge-geometry-20261211.md. Paper proof; not a Lean verification. It uses exactly ordinary Call, Batch, Open, and terminal Stop of part I. The point is to handle arbitrary impredicative instantiation, not a finite menu of concrete specializations.

## 1. Raw syntax and interfaces

Types are System F with products and a base type o:
    A ::= o | X | A→A | A×A | ∀X.A.
Terms are explicit typed λ, application, pairs, projections, Λ, type application, variables, nil:o, and ★_A(a,f):A for a:A and f:A→A. Launch any closed typed term of type o. In weak-head contexts [] | E u | πᵢ E | E[D] perform a term β, projection, type β, or ★_A(a,f) →ₙ fⁿ a with arbitrary n≥0. No reductions under binders or in arguments. These are raw source moves, not resource moves.

A dynamic type is ordinary finite type syntax in which free source type variables have been replaced only by **brand names**. Each brand m denotes an older closed dynamic type D but remains atomic for rank. Names are not ordinary references; the material marker reference is required only by conversion code. Methods carrying an opaque name cannot open it on that account.

Every dynamic A has three interfaces: value V(A), consumer K(A), suspended argument T(A). Their rows are v(A), v(A)+1, v(A)+2 respectively, where
    v(o)=v(m)=0                       also v(X)=0 for a bound variable
    v(A→B)=1+max(v(A)+2,v(B)+1)
    v(A₁×A₂)=2+max(v(A₁),v(A₂))
    v(∀X.B)=v(B)+2.
Method signatures (all actual **record** arguments strictly lower than the method):
    T(A)       (K(A))
    K(A)       (V(A))
    V(A→B)     (T(A), K(B))
    V(A₁×A₂)   (i ; K(Aᵢ))          i=1 or 2
    V(∀X.B)    (m ; K(B[m/X]))       m is a nominal parameter only.
V(o) is an inert unit. V(m) is an inert sealed token, constructed only as in part I. A marker for D has row v(D)+2 and supplies the sole authority to open or pack that brand.

Use the finite set of **all type expressions and their subexpressions in the original annotated typing derivation**, including type operands D and result types B[D/X]. Put H one greater than the maximum of v(A)+2 on that set, counting type variables as atoms. A dynamic command only replaces free type variables by brand atoms. In a conversion at a type application it uses subexpressions of the two written types B and B[D/X], likewise with free variables replaced by atoms. The rank of a brand does not depend on its descriptor. Consequently every interface used has row <H. Fully expanding descriptors in the *proof of readback* may yield arbitrarily larger expressions; those are not used for command typing.

## 2. Machine notation

Batch [u₁:=record₁,…,u_N:=record_N]; C installs records in order and runs C in the extended environment. Each record saves precisely the references required by its future method, which can include earlier members of that batch. “Call b(args)” is a tail transfer, not an allocation. Stop has no outgoing command. The code templates below have no recursion at runtime except through actual stored methods. A right side beginning with another template is just a choice of the next command syntax; unfold to Call, Batch, Open or Stop, not through a Call. Fresh local letters always denote different allocation sites.

For a source term M in a closing environment ρ (term variables to T records, type variables to brand names) and k:K(A), write E(M,ρ,k) for its computation. Scalars such as an authored subterm or an opaque name in a type environment are inert. A reference displayed inside a record constructor denotes a stored capability. T[M,ρ] is a thunk whose method on k enters E(M,ρ,k). Write U for the inert unit and Done for the K(o) method which stops on U.

## 3. Evaluation templates

- E(x,ρ,k) = Call ρ(x)(k).
- E(nil,ρ,k) = Batch [v:=U]; Call k(v).
- E(λx.M,ρ,k) = Batch [v:=Lam(x,M,ρ)]; Call k(v). Lam on (u,k′) enters E(M,ρ[x:=u],k′).
- E(⟨M₁,M₂⟩,ρ,k) = Batch [v:=Pair(M₁,M₂,ρ)]; Call k(v). Pair on (i;k′) enters E(Mᵢ,ρ,k′). No component is forced when the pair is constructed.
- E(ΛX.M,ρ,k) = Batch [v:=Poly(X,M,ρ)]; Call k(v). Poly on (m;k′) enters E(M,ρ[X:=m],k′). It receives no marker authority for m.
- E(M N,ρ,k) = Batch [u:=T[N,ρ], c:=Arg(u,k)]; E(M,ρ,c). Arg on v executes Call v(u,k).
- E(πᵢM,ρ,k) = Batch [c:=Sel(i,k)]; E(M,ρ,c). Sel on v executes Call v(i;k).
- E(M[D],ρ,k) for M:∀X.B is Batch [c:=Spec(B,X,D,ρ,k)]; E(M,ρ,c). When Spec receives v, let D₀ be D with the free variables interpreted by ρ. Execute
      Batch [m:=Marker(D₀), c′:=ConvK(B,+,m,ρ,k)]; Call v(m;c′).
  Here B later uses the distinguished placeholder X. In type expressions m denotes the new name; inside ConvK the actual marker **reference** is retained. A new name is generated at each specialization even if the actual D looks identical to an old one.
- E(★_A(a,f),ρ,k) chooses the actual reply n and performs one batch
      Batch [u₀:=T[a,ρ], g:=T[f,ρ], u₁:=Iter(g,u₀),…,uₙ:=Iter(g,uₙ₋₁)]; Call uₙ(k).
  Iter(g,u) on k′ executes Batch [c:=Arg(u,k′)]; Call g(c). Reusing g shares immutable code; it never shares the answers to choices made while forcing that code. At n=0 the batch contains just u₀ and g and the call is u₀(k).

Boot is Batch [k:=Done]; E(M,∅,k). Term-variable environments need contain only the free variables of the indicated subterm. This can always be ensured by restriction.

## 4. Conversion through a type expression

Let B be the authored result body at a specialization site, X its distinguished free placeholder, ρ the remaining atom assignment, m a marker for D₀. Write Bˢ for B with X:=m and Bᵃ for B with X:=D₀, using ρ elsewhere and capture-free binding. Direction + converts sealed to actual, − actual to sealed. I,O denote the input and output side at the current direction σ. All occurrences below of B in the conversion schema are syntactic subexpressions of the same authored B. In particular the test for X is on a placeholder in that syntax, **not** an equality test on dynamic names or types.

ConvK(B,σ,m,ρ,k):K(Bᴵ) saves m,k and, on v:V(Bᴵ), enters C(B,σ,m,ρ,v,k), where k:K(Bᴼ). ConvT(B,σ,m,ρ,u):T(Bᴼ) on k′:K(Bᴼ) executes
    Batch [c:=ConvK(B,σ,m,ρ,k′)]; Call u(c)
with the saved u:T(Bᴵ). The methods for C are these:

1. For o or any variable other than X, Call k(v). Nominal input and output types are equal here.
2. For X in direction −, execute Batch [l:=Token(m,v)]; Call k(l). The token has V(m), captures the actual marker and the actual v:V(D₀), and has no method.
3. For X in direction +, execute Open(m,v,k) and use the guaranteed successor Call k(v′) from part I. The copied payload v′ has V(D₀), not merely a type of matching rank.
4. For A→L, execute Batch [w:=WrapArrow(A,L,σ,m,ρ,v)]; Call k(w). The wrapper has interface V(Aᴼ→Lᴼ). On (u:T(Aᴼ),k′:K(Lᴼ)) execute
      Batch [t:=ConvT(A,−σ,m,ρ,u), c:=ConvK(L,σ,m,ρ,k′)]; Call v(t,c).
   In particular the contravariant argument remains suspended.
5. For A₁×A₂, allocate and return a similar WrapPair. Its method on (i;k′) executes Batch [c:=ConvK(Aᵢ,σ,m,ρ,k′)]; Call v(i;c).
6. For ∀Z.A first freshen the binder Z away from X. Allocate and return WrapPoly. Its method on (z;k′) executes Batch [c:=ConvK(A,σ,m,ρ[Z:=z],k′)]; Call v(z;c). The same opaque z passes through; there is no recursive inspection of z.

Only the conversion closures save an actual key for this specialization. A concrete payload may contain functions, use the key internally or carry later brands hidden in its environment. Its interface D₀ only mentions earlier names, so the proof of Open in part I applies even then.

## 5. A finite grade assignment

For each template use an upper bound on its grade, interpreted as the number of mark slots required on entry before its next transfer. Larger grades can be restricted. A Call, Open (whose successor is a Call), or Stop needs zero marks. A batch has grade at most one plus the maximum of its successor's and all its newly stored methods' grades. In particular a batch of unbounded cardinality is not an unbounded-**grade** batch.

For the conversion command and ConvK use c(B)=3·(depth(B)+1), where depth of an atom is 0, each constructor adds 1 to the maximum argument depth. For ConvT use 1+c(B). At an arrow the method of WrapArrow requires at most 1+max(1+c(A),c(L)); enclosing allocation adds one, bounded by c(A→L). At a pair or universal the method requires one plus the relevant subcost and allocation one more. An atomic conversion uses at most one. Spec has grade 1+c(B). Arg, Sel and Done have grade zero. Iter requires one. Methods of Lam, Pair, Poly and T[M,ρ] have the grades of the relevant body or the maximum of the alternatives.

A safe source assignment is
    g(M)=1+max({1} ∪ {g(N): N immediate term child of M}
                      ∪ {1+c(B): if M is a specialization of a term of type ∀X.B}).
Each template satisfies the batch rule above; in particular no term-substitution or type-substitution of the evaluated runtime body is needed to compute g. Boot uses d=1+g(M). Together with H from §1 the launch is one fixed one-edge BM4 seed S_{H+2}, at first reply d; both numbers are primitive recursive in the supplied explicit derivation. The running grade may rise after a call: it is restored from the earlier stored record, as proved by the graph lemma, not paid again by the caller.