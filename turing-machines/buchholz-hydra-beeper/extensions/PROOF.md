# Correctness of the four- and six-symbol Buchholz beepers

## Statement and scope

Call the two machines B4 and B6. Start with a two-way blank tape, head at coordinate zero and control state zero. A beep occurs on the *transition* listed in the machine's event sidecar, when its source state and scanned symbol match. An undefined slot stops; it does not beep or self-loop. The claim concerns the single blank-start trajectory, not arbitrary prepared tapes.

Both trajectories beep infinitely often in the standard model. With the same proof-theoretic and metatheoretic hypotheses used for the published binary **paired-context60** machine M60, the arithmetic infinite-beeping assertion for each is independent of full `Π¹₁-CA + BI`. The affirmative side below uses the published bounded-witness extraction theorem, not an assumption that the theory proves the new machine refines M60 on arbitrary warm tapes. The negative side uses standard-model truth and the same soundness premise as the original theorem. This is a written extension of the published proof, not a new Lean formalization. No state, symbol or arm minimality is claimed.

## Public reference and logical geometry

The fixed reference is [the public M60 development at revision 8707db33…](https://github.com/Mira-Cult/math/tree/8707db33484dfd2c90483cc5771b4deff3e9f93f/turing-machines/buchholz-hydra-beeper). `Machine59/Table.lean` supplies `namedStep`, `coverBlocksList` and the 144 licensed-role projection checks to the actual binary table. A role may occur in more than one cover block. That fact is important: this refinement does not identify one arbitrary representative for each role. `Machine59/Simulates.lean` supplies `machine59RoleSim`: boot, work and renewal for the exact original StrictCondBare hydra. The work cases are Ω, normal/fused zero, and positive comparison followed by bare or nonbare copy. `Main.lean` proves the M60 recurrence and its two-sided independence.

Use G,N,O,U for the bit pairs 00,10,01,11 with the tag bit first. A logical cell at h decodes to positions 2h and 2h+1 in M60. Named controls include the old scalar head residue, 0 or 1. The founder is TailFirstTag/0; the old marked scalar read is RenewTestT/0, covered by M60 state 3/read 0. The settled contour origin starts at 2. Renewal moves it by an even number, and each work witness keeps it. Thus all complete tag/value pairs and paired-boundary arguments below refer to the same alignment.

Boot, the arithmetic work, and renewal concatenate into the actual infinite named trajectory by the published witness construction. No phase proof uses a claimed runtime bound inferred from simulation.

### Ordinary pair lowering

A raw packed entry expands the actual old scalar instructions until the head first leaves the pair. Passing from its even bit to its odd bit is not an extra packed entry. On every licensed exit this has the same write to the pair and the same L/R move and resulting named residue. The old arm's mark is carried at its true internal offset, not reassigned to a separate state. The exit length is 1–4.

The conservative initial support is obtained by a finite abstract reachability computation on the old named program: record the named control, scalar residue, entry flag, and a window of 21 bits centered on the head. Start with all zeros. On each scalar move use the actual write and shift the window; its newly exposed cell out of either side is unknown and is allowed both values. Record whether the move crossed a pair. At each flagged entry, take either compatible pair word and run the finite in-pair interpreter; emit a packed arm only for a completed exit. The reachable abstract closure has 12,860 contexts, giving 43 entry roles and 106 arms. There is no in-pair cycle in the 752 possible role/residue/word starts (516 exits and 236 typed-hole cases). Abstract support is an overapproximation of actual pair entry, not a set of experimental traces, and the published witness never takes a missing old arm.

The reductions below trade this conservative support for narrower, independently justified caller licenses; they do not restrict the original hydra work. Every quiet replacement expands to at most 5 old scalar moves. All replacement endpoints below include the head, all projected tape cells, and the next named role. A short temporary role alias is permitted only up to the next exact rejoin.

## The common packed source

### 1. Separate the preissued and comparison output roles

In `PositiveCopy.lean` the nonbare first-copy call has actual `numPairs (.fin u)` followed by a preissued O and next tag zero. Its ordinary right loop on N may be shared inside its own caller. At that O the old local read of the virgin next tag and return can be replaced by writing U and moving left to the old ReturnFromNewTile0 continuation. This does not change the fixed E or the older U source awaiting repayment. Every surviving ordinary Out1/O is instead the **fixed interior E** of `Tape.srcCopyOne`, whose next pair is N or U. Old OutOneNextT and Out1 give the same next action on that pair, so the ordinary path can bypass that temporary alias.

In `PositiveCompare.acceptFinalEmit`, the actual BeforeU2V/N case borrows a U, and the rightward AllNU comparison ray reaches G followed by N. The old five-step excursion changes that G to N and goes left to RecoverHFinalV. Perform exactly that write and continuation directly. The rejection's BeforeU2V/U leaves to scope and does not borrow. On ordinary copy calls, Out1/G is the real virgin G followed by G, so it instead writes U and returns left to ReturnFromNewTile0. The earlier first preissue and the bare branch are distinct.

The zero ray has corresponding authored caller types. The real EnterE/N echo borrows a numeric N and forwards through an AllNU ray. In `echoZero` it meets O followed by G and keeps O, then returns left to PairSkipV. In `echoStep` and the final excessive-donor echo in `rejectOpenGe`, it meets G followed by N and replaces that G by N, then returns left to PairSkipV. Generic source Out0/O is the fixed E preceding actual N/U; the temporary ProbeH1 alias matches ordinary Out0 on those inputs. Generic Out0 at the virgin G followed by G instead writes N and returns left to ReturnFromNewTile0. These are the actual contents supplied by the public proofs; no specialized ray claims a decision on an unproved neighbor.

### 2. Remove unsupported packed ingress, not scalar instructions

For the original scan blocks, the actual two-step entry chains at Out0, Out1, and SeekScopeDebt end in ProbeH0/ProbeH1, OneZeroNextT/OutOneNextT, or ScopeNextTag/PhysicalModeT. The public work witnesses explicitly supply their exact suffixes. For ProbeH0, OneZeroNextT and ScopeNextTag the next bit after the then-scanned bit is zero; for ProbeH1 this is required only when its current bit is zero. Ordinary OutOneNextT/read zero also has next bit zero; its code disappears in step 1, and its restriction is *not* applied to the new first-copy O. The two genuine U continuations after a copied interior E remain licensed. These are the only narrowed scan ingress cases. Boot and renewal use the closed tail-normalization path, not these scan chains.

Three independent positional restrictions apply only to entries at residue 1.

- **TailBeforeV:** the right edge from FindDone/0 is wholly inside one pair. The external left edge is TailFirstTag/1. Settled positive and zero finite-leaf starts give the preceding N; stripping a true J tag gives the preceding U. Empty founder/renewal reads zero at TailFirstTag instead. The external packed input is therefore N or U.
- **LastUnitV:** its single predecessor TailEraseX/1 leaves the finite-leaf end. Positive leaves supply another numeric N; the zero-leaf tail supplies U. The blank-exterior FindDone route uses TailEraseX/0, and the bare/strip routes use TailEraseJFirst. G is not a paid packed entry of LastUnitV/1.
- **SrcV:** right steps from Src or HoldOpenT are internal pair moves. The only external ingress is the initial Ω bank's left step from BankWestT/0. `OmegaZero.omega_phase` explicitly supplies six blank bits west of this bank end, so the paid pair here is G.

These claims are about the pinned source witness call sites. The released source projections do not give a general contract for hostile head placements or a different even/odd entry.

### 3. Contract the Ω bank excursion

At the first Ω west extension, the authentic BankWestV/G writes N and moves left to the just-proved SrcV/G. It leaves the left blank unchanged, returns right to Out0 on the newly written N and moves right again without changing it. The direct N write and right move to Out0 is exactly the same endpoint after five old scalar moves. No mark is crossed. This retires the sole native SrcV boundary caller; it does not affect scalar SrcV inside ordinary pairs.

## B4: a blank with a closing-scope owner

There are three true SeekScopeDebt callers. They give ordinary H debt O with next G; closing J debt O with next N; or a genuinely virgin G with next G. The following implementation preserves the same three cases without a fifth physical symbol.

The public `Tape.scopeSkipFullP` entry to a real closing J=[U,N] leases the U while leaving its right N in place. Paint this loan G instead of O. This physically blank cell still has a specific live owner and decodes as the old O until that owner's return reaches it. Its custodian is the source control, not an extra tape bit or an oracle. The recursive `scopeSkipFullOT` child traverses only the contour to the left, including its own last N; it cannot read or overwrite a parent's marked closing address to its right. Inductively children repay their own closes in nested order. The rightward SeekScopeDebt sweeps an exact AllNU interior and reaches its own private blank first. Neither unrelated arithmetic nor a pending ordinary O is identified with it.

At SeekScopeDebt on G, eagerly write O and move right into a common poll:

- On actual N, preserve N, turn left and run the old closing repayment O→U,L.
- On actual G, write N and move right into ZeroTail2, the original physical-mode output. This is the real virgin branch.

An ordinary H O remains O and goes left directly to BackToScopeEstep0; its old excursion observed a genuine G without changing it. Thus the same initial G instruction handles both authentic G variants, while the existing right symbol selects the exact continuation. No private blank survives its discharge. Erasing a different O, or choosing a different right neighbor, is not licensed. This yields 85 owned arms; the paid arm set is the full union checked against the included allocation map, with 77 emitted arms.

## B6: share two rewinds by source-authored loan type

The scaled four-symbol ancestor has two left sweeps: ReturnFromNewTile0 before the fixed E and BeforeEOwner0 after it. Their N/U steps agree. But the fixed E and the consumed source U formerly both looked like O, and an echo G and an ordinary G require different returns. B6 keeps the B4 closing-blank convention and distinguishes those two live loan types with A0 and A1:

| Physical word on the unified left sweep | Old meaning | Action |
| --- | --- | --- |
| N, U | unchanged ordinary data | keep it and move left |
| O | fixed E | keep it and move left |
| G | consumed source N or initial Ω blank-bank loan | restore N, go right to Src |
| A0 | the actual G loan from CompareZeroBorrow | restore N, go right to EnterE |
| A1 | an authorized U loan | restore U, go right to Src |

A0 projects to old G and A1 to old O. Source N remains G. `Tape.srcCopyOne` gives two AllNU swaths separated by the genuine unchanged E, followed by repayment of the one consumed source. The U issuer paints A1 and its return never traverses that location as ordinary data. `OmegaZero.omega_phase` supplies the real initial source-bank G. In the fused-zero case the actual ScopeV/U opening carries A1 to its shared return; in other scope callers the existing checked left LeaseLeft or BackToScope discharges that same opening under its own continuation. The normal echo and excess-donor rejection have the actual CompareZeroBorrow G; in the new layout this A0 is owned by the echo and reclaimed at BackToScope in the rejection or the shared return in an accepted echo. All 16 left-scan call sites of these families are the published Tape/PositiveCompare/PositiveCopy/OmegaZero witnesses. Renewal/boot do not enter them.

For positive H, color the original H lease created by **ComparePositiveBorrow**, not the later fixed E. In the bare donor case RecoverHFinalV finds that A1 through the numerical run, restores the same H and invokes FindDone. In the nonbare case RecoverHFinalV instead first meets a real intervening U, writes the ordinary fixed E O at that different address, and uses the actual preissued output. After passing this O the unified sweep traverses the unchanged dpRest and only then reclaims the older H A1. The public `positive_copy_bare_phase` and `positive_copy_nonbare_phase` display the distinct coordinates, especially the retained `lr0` suffix and `ePos`. No formula calls the fixed interior E a source loan. The B6 role maps its unified return to either old sweep only in those actual owned frames. This is the same packing/copy clock as B4, not raw tape equality while a replacement ink is present. There are 83 owned and 76 emitted B6 arms.

## Closing the proof and transferring independence

The phase argument is an induction over the original published boot/work/renewal witnesses with (i) paired head/residue, (ii) the explicit projection of occupied cells, (iii) disjoint owned loans, and (iv) correct continuation. A primitive pair burst stays in its certified pair. The explicit quiet excursions described above modify only their claimed footprint and rejoin at the stated role, with every ambient cell projected identically. All inequalities and suffix properties are those supplied by the actual source witnesses, including nested sibling completion before a parent's closing repay. The role-to-native allocation maps preserve each licensed write, direction, mark and mapped successor; each emitted physical arm has a source owner. The founder and the unique paid mark are preserved. This proves that the actual trajectory never reaches an unlicensed action and that its genuine renewal marks continue indefinitely. It does not prove a deterministic native state has only one abstract source-role owner on arbitrary tape.

For the affirmative unprovability, use the original `pi11_cabi_pi02_bounded` extraction and the public obstruction `sim_exceeds_cTower_often` for M60 (the same arguments used in `Main.lean`'s M60 independence theorem). For an actual native beep at time t, its matched actual binary beep has time s with **t ≤ s ≤ 5(t+1)**: each native transition corresponds to between one and five scalar actions, and the marked scalar offset is inside that block. This is an actual event bound from the all-time phase induction, not an entailment about all malformed colored tapes.

For clarity, the arithmetic predicate submitted to extraction can ask for a padded witness w containing a finite deterministic blank-to-t trace, t≥N, its last mark, and w≥10(t+1)+2. Encode state, signed head shifted by t, and every tape cell in the bounded cone [-t,t] by finite β-coded arrays. Verify each time/location by bounded universals below w, guarding out-of-range indices; test transition effects by a finite list of this machine's actual arms. Remainder coding uses arithmetic equalities and inequalities with existential quotients. No hydra statement occurs in this formula. PA proves equivalence of its padded ∀N∃w assertion with ordinary infinite marking. If the target theory proved the native assertion, its machine-independent extraction gives fixed r,K and a real such w for every N with `2w+2 < R(cTower(r), max(K,2N+2))`. Since s≥N and 2s+2≤w, the corresponding actual M60 events would give the same forbidden uniform bound. That contradicts the published M60 obstruction. The negation is false in the standard model by the positive trajectory proof and hence unprovable under the same soundness premise used for M60.

The checked finite sample is a regression independently against both native tables. It checks the public 144 scalar-cover action premises, every allocated arm, then the exact M60 signed motion through 638667 moves and both packed trajectories through 309505 native moves. It is **not** the all-time induction or the proof-theoretic extraction. The outstanding A1 at final cell 2301 is a real still-open U loan projecting to O, not an omitted operation.
