---
name: public-writeup
description: Turn mathematical research into coherent public Markdown writeups and research workspaces, with precise results, complete proof dependencies, meaningful open problems, references, stable claim identifiers, reader-facing announcements, and checked rendering. Use for an assigned public-publication or mirroring pass in Mira-Cult/math, not for intermediate math-wip research, a formal journal-paper workflow, or a verbatim internal archive.
---

# Public research writeups

Write mathematics for a reader, not a transcript of how the workers produced it.
The public workspace is a coherent account of what is known and what remains to
be understood. Collaboration does not require a special genre of exposition.

## Publication boundary

This skill lives in `Mira-Cult/math` and belongs to a deliberate public-publication
or mirroring pass. An intermediate research edit, source milestone, or research PR
in `Mira-Cult/math-wip` does not trigger a public writeup, hosted-rendering pass,
or public-repository PR. Research workers finish their assigned proof, evidence,
and handoff work in math-wip; the publication owner coordinates public updates.
Existing authorized mirroring commitments remain in force. Batch public exposition
and rendering checks at publication checkpoints rather than repeating them after
every intermediate change. Follow the assigned publication workflow; do not open
a public PR merely because the skill was discovered.

For a release from `Mira-Cult/math-wip`, stage changes there first. Reuse
the research PRs for their source changes and an agreed private PR for a
coordinated edition. Locate both checkouts by remote, fetch the current
branches and keep the work isolated. Verify the private PR, then give each
contributor its URL, scope and full source revision. Keep one integration
owner for the collection.

Stage every public change in math-wip, including the index, guide pages,
papers, Lean code, scripts and edits to this skill. Keep the public edition
of this skill outside math-wip’s active skills directory. Preserve canonical
proofs and private provenance. Reference unchanged sources by path and
immutable revision. Keep generated PDFs out of math-wip and build them from
the staged TeX. Check the resulting edition locally before publication.

Only once the private sources are finalized, reuse or open the authorized
public PR. Export just the reviewed files from the pinned private commits.
Check the diff against the current public base, push without rewriting
history, and verify the published head. Apply any subsequent correction in
math-wip first, then rebuild, check and export the affected files again.
Leave both PRs for review unless the user authorizes integration.

## Establish scope before rewriting

Read the repository instructions, relevant problem contract, claim records,
proofs, references, code and review evidence at identified revisions. Inspect
the actual public destination and a few relevant existing writeups. Do not
infer a result from its filename, a worker's summary or a successful test.

Separate the mathematical assertions from their evidence:
- theorem with a complete conventional proof;
- theorem conditional on explicitly stated inputs;
- construction or computation with a stated finite range;
- proof draft with an identified gap;
- conjecture or research direction.

A restricted parameterization is not a full classification. A list of tested
instances is not an exhaustion theorem. Formalization, finite replay and
mathematical review have different scopes. Preserve these distinctions while
removing administrative clutter.

Build a private source-to-public crosswalk: claim, source revision and location,
public statement/proof location, dependencies, evidence and known gaps. Retain
the internal originals and review records. Do not publish private discussions,
credentials or unrelated material simply because it appears nearby.

For a collection, reconcile the requested inventory against that crosswalk
twice, before drafting and at the final head. Include conventional proofs
and partial results within scope, even when another result has a much larger
formal development. Make each entry reachable from the repository index.
Link earlier accounts in both directions where a new result extends them.
Where a paper is appropriate, keep its editable source and a checked PDF
together. Let the note supply orientation, verification and any results
outside the paper.

## Check prior work for each result

Before public release, search separately for each main theorem and material
side result. Check equivalent formulations, earlier special cases, related
models, recent preprints and revisions, withdrawals, and public certificates.
Compare the quantifiers, normalization and numerical bounds against primary
sources. Record versions, theorem or page locators, scope of the search and
unresolved comparisons in the private references or handoff. Cite prior work
where the reader encounters the result, including in the editable paper.
Distinguish a previously claimed proof from later assessments, and a formal
statement from a verified proof. A search that finds no match cannot establish
priority. Carry corrections through private staging, then rebuild the release.

## Choose a mathematical unit, not a historical unit

First outline the mathematics without referring to the old file layout.
Group lemmas around the theorem or construction they explain.

**One manuscript normally covers one coherent result or closely connected
family of results**, with enough definitions and proofs to read it continuously.
A useful short construction can be a single note. A larger programme needs
several focused manuscripts and a short overview, not one enormous dump.

Combine incremental improvements, repeated setup and dependent lemmas when the
combined argument is clearer. Split when the questions, assumptions, methods
or audiences genuinely differ, or an independently useful theorem would
otherwise be buried. Do not make one file per worker, session, claim, review
or proof step. Conversely, do not collapse genuinely different statements
merely because they came from the same project.

Keep complementary proof routes when they teach different mathematics: for
example a direct existence proof and the broader structural framework that
first produced it. Explain their relationship and different scopes, rather
than presenting them as competing versions of the same page.

## Write the research account

A typical manuscript contains the following material, with headings adapted
to the mathematics rather than imposed as a rigid template:

1. **Problem and context.** The exact question, why it matters, relevant known
   results and what this note contributes.
2. **Results obtained.** Precise theorems or constructions with quantifiers,
   conventions, hypotheses, ranges and exceptions. State the strongest
   supported result, not the aspiration.
3. **Mechanism and proof.** Explain the key idea, define the objects, then give
   the lemmas and argument in dependency order. Include illuminating examples
   and boundary cases. A proof guide must not masquerade as a complete proof.
4. **Consequences and limitations.** What follows, what does not, and which
   restrictions are structural rather than artifacts of the proof.
5. **Open problems.** Specific unresolved questions arising from these results,
   if there are substantive ones.
6. **References and reproducibility.** Usable bibliography and source/check
   instructions appropriate to the result.

Give full accessible proof dependencies or precise citations. A private link
is not a public proof dependency. Supply authorized necessary source, replace
it with a self-contained argument, or state the unresolved dependency honestly.
Keep executable generators, inputs and build recipes sufficient for the
claims about computation; do not equate source availability with a rerun.

This is a **research writeup/workspace**, not necessarily a formal paper.
A later paper may have an abstract, a selected narrative, journal conventions,
LaTeX/PDF production and a submission workflow. Do not require those to make
a useful public research account; do not duplicate the separate paper-writing
workflow. A workspace can also record precise open questions, current scope
and reusable source beyond a paper's chosen thesis.

### Guide readers to the Lean theorems

If a result has a Lean formalization, put a **Reader’s guide to the Lean
formalization** near the result. Highlight the main fully qualified theorem
in bold and link to its declaration. Translate its quantifiers, hypotheses
and conclusion into the language of the paper. Walk from the definitions
through the decisive lemmas to that theorem. Distinguish each checked
direction, any external hypotheses and any parts proved only on paper.

Check the original question and search for existing statements in Mathlib
and relevant collections such as Google DeepMind's Formal Conjectures.
Look at pending changes as well as the default branch. Link the exact
statement at a pinned revision, identify its status and compare conventions,
scope and equality cases. Prefer an existing faithful statement. Where useful,
prove a wrapper or an equivalence and preserve the source license. Never
import an assumed answer as a premise. If a search finds no match, cite the
published formulation and explain the local definition. Bound any claim
about the search by the sources actually checked.

Keep problem-specific code beside the note. Extract a shared library when
several proofs use the same interface and can share its toolchain. Include
the toolchain, dependency lockfile and exact build and axiom-check commands.
Check the public package from clean sources, including any wrappers outside
the default build. Inspect the printed types and axioms of the advertised
theorems. Record any extra kernel or independent checks separately and
identify exactly what they covered.

For an independence result, distinguish truth in the intended model from
non-derivability in the object theory. In a beeper writeup, lead with (1) Lean
proves the literal blank-tape run takes the marked transition infinitely often,
and (2) Lean proves PA cannot derive the arithmetic sentence expressing that
fact. Mention unprovability of the negation separately if it is also proved.
Show which observer and table the theorem uses; do not present a finite replay
or a generic simulation lemma as the endpoint.

## Organize the public workspace for both audiences

Use one canonical front page and one authoritative catalogue. The front page
should answer: **What have we achieved? What important work can I do next?**
Give short mathematical summaries, links to full proofs, and the research
objective. Do not lead with release machinery or a wall of disclaimers.

The catalogue should cover the published claims and distinguish their scopes.
For AI and specialist readers, provide navigable definitions, dependencies,
complete writeups, references and reproducible sources. These support the
human-facing page; they need not be copied into it.

Avoid parallel CURRENT_RESULTS/RESULTS catalogues, repeated status tables,
empty scaffolds, and “legacy” pages created during the first publication.
Choose names that describe the mathematics. When relocating an established
public URL, preserve a short redirecting note if needed, not a second competing
canonical exposition.

An open problem must state the objects and assumptions, the exact desired
conclusion or counterexample, the known boundary and why solving it advances
the programme. Separate subproblems when their answers differ. “Contribute a
reference,” “review our work” and routine maintenance are contribution routes,
not mathematical open problems. Put reference invitations beside the public
bibliography or in brief contribution guidance.

## Write the announcement

An announcement is the reader-facing list of results, not a second proof
catalogue or a diary of how the release was assembled. Start with at most a
short orientation paragraph. Leave private projects, future plans, agent roles,
and release logistics out of the public copy.

### Title and result count

Choose **one to three highlights** that absolutely belong in the title: the
strongest, clearest results supported by the release. Name them concretely,
then use the form **“[highlights], and N other math results”** for a roundup.
Count distinct results from the reconciled release inventory, then subtract
the highlighted results. Two separately stated theorems in one bullet can
count as two; a proof, PDF, replay, Lean formalization, or new proof of the
same listed theorem is evidence, not another result. Recount after editorial
changes. If there are no other results, omit the suffix.

List the highlights as ordinary entries in the appropriate sections. They can
lead those sections, but do not repeat them in a separate headline essay or
upgrade a limited theorem to an unrestricted one for the title.

### Use the same sections across roundups

Use these headings in this order; omit a section when empty.

1. **Solved questions and exact answers.** Fully supported answers to the
   questions as stated, exact thresholds, algorithms with their proved bounds,
   and sharp results for the explicitly named model.
2. **Scoped advances and proof drafts.** Restricted theorems advancing a wider
   question, conditional claims, finite computations, and incomplete proofs as
   applicable. State precisely what is proved, the material assumption or gap,
   and what remains open. Do not demote a complete result just because it is
   presented as a Markdown writeup rather than a PDF.
3. **Small machines.** Abstract machine tables, recurrence, termination and
   independence results. State the input model and what is actually checked.
   Do not mix in unrelated device projects or future development plans.

Within each section, put the most important and most complete results first.
Lead with fully supported answers and strong, reviewable evidence rather than
sorting by date, paper count, research lane, or how recently files were added.
When importance and completeness diverge, retain the right scope and put the
strongest release-ready result first. Group related entries where that helps
readers. Do not add a catch-all based on which batch an entry came from or
whether it once lacked public links.

Use a short bold result name, then one or two sentences stating what changed
with the relevant hypotheses, quantitative bound and evidence. Credit prior
attainment or an earlier theorem where it changes what is new. Distinguish
a completed proof from a proof draft, a computer-assisted proof from sampled
tests, and a Lean theorem from an informal proof or a replay.

### Links and final review

- Give every entry its own **reader-facing public GitHub page**. Also give the
  **matching paper link** when a paper exists, plus a separate proof or replay
  link when useful. Do not link raw TeX in the announcement; preserve it in
  the repository. Prefer a direct result page over a merge PR, a generic
  directory index or a private research link.
- If an entry has no public page, stage and publish an authorized standalone
  writeup with its proof or clearly scoped evidence before announcing it.
  A good Markdown research note is sufficient; do not create empty stubs or
  invent a PDF. If an exact public source is not cleared, leave the item out
  of the announcement until it is. An older version can be labeled historical
  but cannot substantiate a new bound.
- At the final head, reconcile counts and verify links as a signed-out reader.
  Check that the landing page, PDF and public evidence support the stated
  version, exact claim and byline. Treat a 404, a draft-only link or a redirect
  to a different version as a release blocker for that entry, not as evidence
  of a failed submission. Copy canonical links from the actual public pages.
- Check the intended medium as well as GitHub: a long-form post can keep the
  full list in one article. Check the preview for list breaks, links, math
  and title clipping; do not assume Markdown paste preserves links. Preparing
  an announcement, opening a PR, and posting externally are separate actions;
  do not post publicly without authorization for that action.

## Claim IDs and provenance

Where indexed manuscripts are requested, use stable four-digit claim prefixes,
such as `0007-descriptive-result.md`. Inspect the existing registry first.
Do not silently renumber, reuse or allocate someone else's reserved ID.

A claim ID identifies a mathematical assertion, not an author or a file.
A combined manuscript may contain several indexed claims; a claim may have
two complementary proof routes. Record this mapping explicitly in the
catalogue/crosswalk. An omnibus open claim does not lend its ID to all later
results. If a public namespace differs from internal IDs, label the distinction
and maintain a crosswalk; never imply a newly assigned number was the original
internal claim ID.

Use the agreed collective authorship, **Mira Cult**, for the project's own
public exposition. Preserve third-party attribution, citations and licenses.
Remove worker names, internal agent roles, handoff instructions, redaction
placeholders and review-management chatter from the mathematical narrative.
Keep recoverable internal provenance separately. Do not remove mathematical
caveats along with the chatter, or invent human review, independent review,
formal verification or historical priority. Put concise, accurate evidence
details where readers need them, without repeating them on every paragraph.

### Acknowledge model contributions

Keep the human byline separate from the account of how the work was done.
When models contributed, give readers a concise acknowledgment that names
the provider and model/version for each known contribution and says what
it contributed (for example, finding a proof, writing the paper or checking
an argument). Describe the human author’s guidance where established.
Use the author’s account or another reliable record; do not infer a model
identity from an agent name or invent an assignment. If a model or role
cannot be verified, acknowledge the assistance at the level actually known.
Keep the published acknowledgment consistent across the source and PDF.

## Validate the actual publication

Before publication, check theorem statements against their sources after
consolidation, dependencies and references, claim crosswalks, examples, and
every local link and heading anchor. Run repository integrity checks and
relevant source tests when applicable; report what was actually run.

Inspect the **rendered target pages**, not just raw Markdown or a local preview.
Check all changed prose pages, including long proofs and catalogue tables:
- formulas render with intact symbols, subscripts and delimiters;
- surrounding words have not been swallowed by math or emphasis;
- lists, tables, code, links and anchors are readable;
- there is no raw TeX, renderer error or unexpected horizontal clipping.

Use math syntax supported by the actual host. On GitHub, fenced `math` blocks
and protected inline math can avoid Markdown/TeX interactions; verify them
rather than assuming a delimiter conversion is enough. Renderer behavior can
change. Fix unsupported macros and inspect again. A clean error count alone
does not show that every intended formula and adjacent word survived.

Check both the number and the content of the rendered formulas. Wait for
the math renderer to finish and inspect error banners inside it. In the
December 2026 GitHub checks, `\operatorname` triggered a macro error,
a literal less-than sign before a letter could truncate a display, and
formulas inside link labels could disappear. Where appropriate use
`\mathrm` for upright labels, `\lt` in displays, and plain link text with
the formula outside the link. GitHub also skipped indented math fences
in lists and stacked some displays with `\tag` vertically. Use unindented
display fences and put the equation number in ordinary text inside the
display when needed. Compare the result with the source. Check the shape
of numbered equations visually even when all symbols are present.

Publish on the repository's permitted branch/PR workflow without overwriting
active work. Preserve source history. Check the published revision, links and
rendering after the push. If access or tooling prevents a rendering check,
name that exact gap; do not call it completed. Report the canonical entry
point and substantive changes, not an internal file-by-file activity log.
