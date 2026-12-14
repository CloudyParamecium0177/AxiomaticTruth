# Mathematical Results in Axiomatic Truth

The project studies definability, propositional soundness, induction and changes of truth predicate over arithmetic. It also treats internal syntax, primitive recursive proof conversion, elementary chains and partial satisfaction.

## The Seven Papers

[Reading and citation guide](PAPERS.md) · [Further results in the papers](#paper-results) · [Results at a glance](#overview) · [Lean declarations](#results-b)

<a id="paper-i"></a>

### I. Definable Elements and Uniform Truth

[PDF](papers/01-Uniform-Truth.pdf) · [LaTeX](papers/01-Uniform-Truth.tex) · [Theorems 1 and 3 (pp. 2, 4)](papers/01-Uniform-Truth.pdf#page=2)

For a model of PA, uniform truth is definable in every $\mathsf{DEF}^{-}$ expansion exactly when the parameter-free arithmetically definable elements are cofinal. A single parameter-free formula works in all positive cases. In the negative direction, the candidate formula first determines a parameter-free arithmetically definable set. The section index, parameters and bounds on the relations then determine two separating points. The same pair works as the interpretations of the relations vary within those bounds. This order of quantifiers gives more than ruling out uniform satisfaction one interpretation at a time.

<a id="paper-ii"></a>

### II. Propositional Soundness and Bounded Truth Induction

[PDF](papers/02-PropSnd.pdf) · [LaTeX](papers/02-PropSnd.tex) · [§§1–6 and Appendices A–C. Theorems 1.1, 4.1, 5.1 and 6.1 (pp. 3, 8, 11, 16)](papers/02-PropSnd.pdf#page=3)

For numeral witnesses, propositional soundness is equivalent to bounded truth induction. Cezary Cieśliński has priority for the overlapping result. Without typing, induction applies to truth restricted to sentence codes. The distinction between full and nonvacuous quantifier clauses matters especially for reflection over PA in the original predicate. The factorial shift, iteration of term contexts and Horner numerals show which names suffice. With all closed terms as witnesses, a polynomial construction gives two equivalent supplements to soundness, one using conjunctions of equations and the other a restricted form of regularity.

<a id="paper-iii"></a>

### III. Compositional Truth with Closed-Term Witnesses

[PDF](papers/03-Closed-Terms.pdf) · [LaTeX](papers/03-Closed-Terms.tex) · [Theorems 1, 4 and 5 (pp. 2, 8, 10). Comparison identities in Proposition 7 (p. 12)](papers/03-Closed-Terms.pdf#page=2)

Over PA a parameter-free definition interprets a different witness convention. The new predicate can be made regular while preserving bounded induction. The general translation uses coverage, but the example with terms of even value shows how a change of representation can circumvent this requirement. Over EA the definitions work on the same arithmetic model. Of the two routes being compared, the one through the paper’s satisfaction relation requires an initial conversion to numeral witnesses.

<a id="paper-iv"></a>

### IV. An Arithmetical Criterion for Rigidity in Compositional Truth

[PDF](papers/04-Rigidity.pdf) · [LaTeX](papers/04-Rigidity.tex) · [Theorem 1 (p. 2) and Corollaries 6–8 (pp. 15–16)](papers/04-Rigidity.pdf#page=2)

There are three criteria for the single-test family when no standard input is a hit. Separation on a given countable arithmetic model is possible exactly when it admits the stipulated truth expansion and has an internal hit. The theory proves rigidity exactly when it proves that there is no hit. The program has all the counterexample properties exactly when the specified typed numeral theory cannot prove that there is no hit. The equivalence of provability persists on adding any set of arithmetic sentences. The original theory proves the biconditional itself only if it already proves the no-hit sentence.

<a id="paper-v"></a>

### V. Inductive Traces of Truth on Elementary End Extensions

[PDF](papers/05-Inductive-Traces.pdf) · [LaTeX](papers/05-Inductive-Traces.tex) · [Theorems 1 and 2 (p. 2). Witnesses in §6 (pp. 13–15)](papers/05-Inductive-Traces.pdf#page=2)

Let $D$ be an inductive set containing the elementary diagram in numeral form. Internal relative consistency at every standard stage of reflection is necessary and sufficient for a truth class containing $D$ on a proper elementary end extension of the same cardinality. To obtain $D$ as the exact trace one must also decide every old sentence. In the nonstandard case, whenever an inductive trace exists one can choose one containing an existential sentence with no numeral witness from the old domain. Prescribing the whole trace goes beyond bounding the arithmetic strength of the truth theory.

<a id="paper-vi"></a>

### VI. Substitution and Disquotation over Elementary Arithmetic

[PDF](papers/06-Substitution.pdf) · [LaTeX](papers/06-Substitution.tex) · [Theorems 5, 7, 9 and 11 (pp. 6, 9, 11, 14)](papers/06-Substitution.pdf#page=6)

The five equivalent conditions for internal substitution use induction in the language with a function symbol. Induction for its graph alone does not suffice. Disquotation for standard templates requires preservation of the type of the old parameter tuple and, for each applicable existential condition, a single update realizing it with the updated parameters. For a fixed class of closed terms there is a separate coverage criterion.

<a id="paper-vii"></a>

### VII. Axiomatic Truth in Lean

[PDF](papers/07-Truth-in-Lean.pdf) · [LaTeX](papers/07-Truth-in-Lean.tex) · [Theorems 2, 4 and 7 (pp. 5, 7, 9). Proposition 5 (p. 8) and Proposition 8 (p. 10)](papers/07-Truth-in-Lean.pdf#page=5)

Proof conversion in both directions preserves the end sequent and the internal list of extra axioms. Along an elementary ω-chain of PA models, preservation of bounded induction for every compatible family of predicates is equivalent to coverage of initial segments. For typed Boolean truth predicates a single sentence in an earlier model tests an entire table, so coverage is unnecessary. Without typing, values on nonsentences can encode a counterexample.

<a id="paper-results"></a>

## Further results in the papers and their formal scope

The tables below include further theorems and variants whose hypotheses or presentations differ from those in the library. Roman numerals refer to papers. Sections 1–8 and Appendix B retain the numbering of the v0.1.1 catalogue. The supplements to IV and VII are separate from that software release. Results shared by several papers point back to the same proof.

With all closed terms as witnesses, typing and full clauses, assume PropSnd without adding regularity or truth induction. Whether PropRef follows and whether the resulting theory is arithmetically conservative over PA remain [two open questions](#open-1-4).

The numbered statements in §§1–8 use the following conventions. **Typing** means that truth is false off arithmetic sentence codes; **REG** means simultaneous substitution invariance for equal-valued closed terms. Put $T_{\mathrm s}(x)=\operatorname{Sent}(x)\land T(x)$. CT⁻ denotes compositional truth, and CT₀ adds bounded truth induction; the witness, typing and REG conventions are specified in each group. The five logical constructors are $\neg,\land,\lor,\exists,\forall$. All lists, formulas and proof codes described as internal may be nonstandard.

[I](#more-i) · [II](#more-ii) · [III](#more-iii) · [IV](#more-iv) · [V](#more-v) · [VI](#more-vi) · [VII](#more-vii)

<a id="more-i"></a>

### I. Definability and uniform omission

| Question | Hypotheses and conclusion | Paper | Lean evidence |
| --- | --- | --- | --- |
| Can arbitrary section indices replace formula codes? | For $M\models\mathrm{PA}$, cofinality of $\operatorname{dcl}^M(\varnothing)$ is equivalent to every $\mathsf{DEF}^{-}$ expansion defining a binary relation, with finite parameters, whose sections include every parameter-free arithmetically definable unary set. The indices need no prescribed numbering. | I, Theorem 1(iii) | [§5.1](#thm-5-1) covers (i)–(ii). The paper adds (iii). |
| Can two expansions of the same model differ? | If the parameter-free definable elements are bounded, the least $\mathsf{DEF}^{-}$ expansion admits no such family even after adjoining arbitrary bounded relations. Another $\mathsf{DEF}^{-}$ expansion of that model defines uniform truth without parameters. | I, Theorem 1 and §4 | [§5.3](#prop-5-3) covers undefinability of uniform truth in the least expansion. The two-expansion comparison is proved in the paper. |
| What does conversion from satisfaction guarantee? | In any binary expansion of a PA model, the truth predicate constructed from uniform satisfaction uses the same parameters, rejects nonsentences and evaluates all internal closed-term instances of standard parameter-free arithmetic templates with at most one free variable. | I, Proposition 2 | [§5.5](#prop-5-5), [`toUnaryParams_instances`](TruthLib/TruthLib/DefinableElements.lean#L124), [`toUnaryParams_typed`](TruthLib/TruthLib/PaperIConversionTyping.lean#L23) |
| Can one formula define the omitted set in every model? | Fix $\theta(u,z,\vec p)$ in arithmetic expanded by relations only. One parameter-free arithmetic formula $\delta_\theta(z)$ works in every PA model. Its extension differs from the $\theta$ section at every $u,\vec p$, for all external relations in individually bounded boxes. No expanded-language induction is assumed. | I, Theorem 3 | Paper proof. In [§5.7](#thm-5-7), [`BoundedRelations.noUSB`](TruthLib/TruthLib/BoundedRelations.lean#L193) rules out every external numbering in a fixed expansion. |
| Can one pair witness omission for all interpretations? | Given $M,u,\vec p$ and the bounds, arithmetic selects two points before the relations are interpreted. $\delta_\theta$ separates them. In each permitted interpretation $\theta$ agrees on the pair, though the common value may vary. | I, Theorem 3 and Lemma 5 | [`oppositeBits`](TruthLib/TruthLib/BoundedArithmetic.lean#L23) gives $w,y<2^B$ with opposite bits at $i=f(w)=f(y)$ when $f$ is arithmetically definable with parameters and $f(x)<B$ for $x<2^B$. The uniform selection is proved in the paper. |
| How uniform is bounded factorization? | For each formula $\chi$ with added relations bounded by $\vec c$, PA proves totality and $h_\chi(\vec x,\vec c)<B_\chi(\vec c)$ for fixed arithmetic functions. Each interpretation supplies a possibly external $U\subseteq[0,B_\chi(\vec c))$ such that $\chi(\vec x)$ holds exactly when $h_\chi(\vec x,\vec c)\in U$. | I, Proposition 4 | [§5.6](#prop-5-6) covers definable input tuples in a fixed expansion. The paper constructs the uniform graphs and bounds. |

<a id="more-ii"></a>

### II. Soundness, witnesses and reflection

| Question | Hypotheses and conclusion | Paper | Lean evidence |
| --- | --- | --- | --- |
| Does [§1.1](#thm-1-1) extend to unrestricted $T$ without typing? | No. In a nonstandard model with full numeral clauses, changing $T$ only on codes of open equations preserves PropSnd, PropRef and REG but can falsify $I\Delta_0(T)$. The induction scheme for $T_{\mathrm s}$ still holds. | II, §3, “Why restrict truth to sentences?” | Paper counterexample. The [Lean counterexample](PropSnd_Lean4/PropSnd/Witness/EraseVacuousCountermodel.lean#L160) concerns nonvacuous clauses in Appendix A. |
| What remains of [§1.3](#thm-1-3) without typing? | With all closed terms as witnesses and either full or nonvacuous clauses, adding PropSnd with either $A_=$ or $R_=$ is deductively equivalent to adding $I\Delta_0(T_{\mathrm s})$. | II, §4, after Thm. 4.1 | The paper restricts $T$ to sentences. Lean assumes typing for [full](PropSnd_Lean4/PropSnd/Hilbert/TermTheories.lean#L236) and [nonvacuous](PropSnd_Lean4/PropSnd/Hilbert/TermTheories.lean#L352) clauses. |
| How strong is quantifier-free correctness? | With typing, full closed-term clauses and PropSnd, agreement of $T$ with arithmetic evaluation on **all internal quantifier-free sentences** is equivalent to each of $A_=$, $R_=$ and $I\Delta_0(T)$. No REG assumption is needed. | II, §4, “Other formulations” | Paper proof. The [fixed-formula theorem](PropSnd_Lean4/PropSnd/Witness/FixedFormula.lean#L362) concerns standard templates. |
| Which PA proofs does the original $T$ reflect? | Full successor-numeral clauses and $I\Delta_0(T_{\mathrm s})$ give simultaneous REG and reflection for $\mathrm{PA}+K$ at every assignment, even without typing. Every axiom in the internal list $K$ must hold at every assignment. For sentences, truth alone suffices. | II, Thm. 6.1 and Prop. C.1 | The paper proves the result for Hilbert proofs with named variables. Lean uses decoded sequents under typed $\mathrm{CT}_0$ for [§1.7](#thm-1-7), [§1.8](#thm-1-8) and [REG](PropSnd_Lean4/PropSnd/NumeralRule/NativeGroundMarker.lean#L32). The single Lean reflection sentence takes $K$ empty and the zero assignment. |
| What survives with only nonvacuous clauses? | Suppose PA proves that a parameter-free arithmetic class $W$ consists of closed terms and names every value. With nonvacuous $W$-clauses and $I\Delta_0(T_{\mathrm s})$, erasing vacuous binders gives a new predicate with full clauses and bounded induction. This yields $\mathrm{Con}(\mathrm{PA})$. The original $T$ can fail to reflect PA even with REG and full induction. | II, Appendix A and §6.3 | The paper combines [erasure](PropSnd_Lean4/PropSnd/Witness/EraseVacuousTruth.lean#L38) and [witness transfer](PropSnd_Lean4/PropSnd/Witness/Interpretation.lean#L253) for general $W$. Lean also proves the [failure of reflection](PropSnd_Lean4/PropSnd/Witness/EraseVacuousCountermodel.lean#L139). |
| Which names suffice? | With full typed clauses use [1.5–1.6](#thm-1-5). One may require a unique binary Horner name only at powers of two, or the successor numeral only on a set PA proves contains intervals of every length. Elsewhere allow all names. A return word in a fixed finite automaton also supplies iterates when PA verifies unique names, legal term generation by letter contexts and injectivity on legal words. | II, Theorem 5.1 and §5.1 | [Thick sets](PropSnd_Lean4/PropSnd/Witness/ThickContext.lean#L152). The [return word](PropSnd_Lean4/PropSnd/Hilbert/AutomatonReturnWord.lean#L30) and the [internal orbit](PropSnd_Lean4/PropSnd/Hilbert/AutomatonNumerals.lean#L98) are separate results. The latter assumes the program laws. |
| What does changing witnesses preserve? | With full typed clauses, if PA proves that both parameter-free classes consist of closed terms and each names every value, their CT₀ theories have the same arithmetic consequences. The translation can change the predicate. | II, Proposition 5.2. Compare III, Theorem 1. | [`witness_classes`](PropSnd_Lean4/PropSnd/Witness/Interpretation.lean#L269) in the three-constructor language. See [§2](#results-2) for five constructors. |
| How much regularity suffices for all closed terms? | Assume typing, full clauses and PropSnd. Call a value good if changing any name of it to its numeral preserves truth in the unary conjunctions of implications between equations in II §5.3. PropRef, bounded induction, good values on progressions of every positive internal length with positive step, and goodness at all powers of two are equivalent. | II, Propositions 3.3 and 5.3 | [`BPRef_equiv_BInd`](PropSnd_Lean4/PropSnd/Hilbert/Reflection.lean#L273), [`CTtermPSProg_equiv_CT0term`](PropSnd_Lean4/PropSnd/Hilbert/ProgressionObject.lean#L123), [`CTtermPSPower_equiv_CT0term`](PropSnd_Lean4/PropSnd/Hilbert/IteratedSelectorObject.lean#L45). The [iteration lemma](PropSnd_Lean4/PropSnd/Hilbert/IteratedSelector.lean#L58) uses the distinct good values and endpoint inequality of §5.3. |

<a id="more-iii"></a>

### III. Changing the truth predicate

| Question | Hypotheses and conclusion | Paper | Lean evidence |
| --- | --- | --- | --- |
| When can the same predicate serve two witness sets? | Fix a PA model and a regular truth predicate $U$ for $B$. For arbitrary sets $B,B'$ of internal closed terms, $U$ satisfies the clauses for $B'$ exactly when the sets of values coincide. Necessity holds without REG. One regular numeral predicate therefore serves all covering sets at once. | III, §3, (6) | Paper proof. [§2.1](#thm-2-1) allows a new predicate for each target. |
| Must the source name every value if the predicate may change? | All closed terms of even value suffice for the interpretations in [§2.1](#thm-2-1) by representing $a$ as $2a$. With only $0$ as witness, there is a typed regular expansion of $\mathbb{N}$ satisfying full induction in which numeral truth is undefinable even with parameters. | III, §3, “The coverage hypothesis” | Both examples are proved on paper. |
| When do dense environments give exact-domain satisfaction? | In an EA model, a compositional relation on dense environments induces a unique typed satisfaction relation as in [§3.2](#prop-3-2) exactly when it depends only on the values of the formula’s free variables. | III, Prop. 6 | Lean 4.36 [`dense_criterion`](release-v0.1/clients/436/Examples/Domain.lean#L15) quantifies over all environment codes. Non-list codes have length zero and all coordinates read as zero. |
| When does simple numeral closure suffice? | On each EA model, for any unary $T$, $C(T)$ is a typed binary satisfaction relation exactly when $T_{\mathrm s}$ satisfies the numeral truth clauses. This explains the initial change of predicate in [§3.3](#prop-3-3). | III, §5, before Prop. 7 | Lean 4.36 [`numeralTruth_defines_CS`](TruthLib/TruthLib/EATruth/Canonical.lean#L80) gives satisfaction from typed numeral truth. The converse is proved on paper. |
| Does the EA construction depend on successor numerals? | The same definitions adapt to additive numerals and sequences of symbol numbers under the specified conventions for order and legal assignments. Bounded scans preserve symbols and binding. No term in a sentence already tested by the source predicate has to be renamed. | III, end of §5 | Paper argument. For the original presentation see [§3](#results-3) and [B.3](#results-b.3). |

<a id="more-iv"></a>

### IV. Rigidity and arithmetic extensions

Use the notation of [§4](#results-4). For the three criteria of Theorem 1 see [4.3](#thm-4-3). The Gödel test of Corollary 7 has a closed instance in Lean 4.24. The specified reflection test of Corollary 8 uses the two separate developments in [4.4](#thm-4-4).

| Question | Hypotheses and conclusion | Paper | Lean evidence |
| --- | --- | --- | --- |
| Does the rigidity criterion survive arithmetic extensions? | Let $E=E_\varepsilon$ for either typing flag, $R=\operatorname{Rig}(\rho_f)$ and $\mathbb N\models N_f$. For every set $\Gamma$ of arithmetic sentences, even without an effective enumeration, $(E+\Gamma\vdash R)\iff(E+\Gamma\vdash N_f)$. | IV, Cor. 6 | Lean 4.24 supplement, [`RigidityConsequences.corollary_six`](papers/04-Rigidity-Lean/RigidityConsequences.lean#L173), field `Results.extensions`. |
| When is the biconditional itself provable? | Under the same hypotheses, $E+R$ and $E$ have the same arithmetic consequences, as do $E+\neg R$ and $E+\neg N_f$. Moreover, $(E\vdash(R\leftrightarrow N_f))\iff(E\vdash N_f)$. | IV, Cor. 6 | Same supplement, [`Results.positive`](papers/04-Rigidity-Lean/RigidityConsequences.lean#L28), `Results.negative` and `Results.internal`. |
| What if the test has a standard hit? | Any standard hit makes rigidity provable for both typing flags. Among all primitive recursive tests in this family, $\rho_f$ is a full counterexample exactly when $\mathbb N\models N_f$ and $C_0^\forall\nvdash N_f$. | IV, §7 after Cor. 6 | The standard-hit case is proved in the paper. [§4.3](#thm-4-3) assumes no standard hit. |

<a id="more-v"></a>

### V. Prescribing the trace of truth

Put $A_0=\mathrm{PA}$ and $A_{j+1}=A_j+\mathrm{RFN}(A_j)$ for full uniform arithmetic reflection. Write $A_\omega$ for the union of the standard finite stages. Here CT₀ uses numeral witnesses, typing, simultaneous regularity and full quantifier clauses, including vacuous binders.

| Question | Hypotheses and conclusion | Paper | Lean evidence |
| --- | --- | --- | --- |
| Which prescribed sentences extend to truth? | Let $M\models\mathrm{PA}$ and $\operatorname{Diag}(M)\subseteq D\subseteq\operatorname{Sent}^M$, with the elementary diagram in numeral form and full induction in $(M,D)$. Some proper elementary end extension $N$ of the same cardinality admits a typed numeral CT₀ predicate $T$ with REG and $D\subseteq T$ iff, for each standard reflection stage $A_j$, adding any $M$-finite list from $D$ to $A_j$ yields no internal proof of contradiction. Under these conditions one can require $D=T\cap M$ iff $D$ decides every old sentence. | V, Thm. 1 | Paper proof. [§8.1](#thm-8-1) preserves the arithmetic theory without prescribing $D$. |
| Which models admit an inductive trace? | A PA model $M$ admits an exact inductive trace as above iff $M\models A_\omega$ and some $(M,U)\models\mathrm{UTB}$, with full induction and uniform disquotation for every standard arithmetic formula at all tuples in $M$. | V, Thm. 2 | Paper proof. [§8.1](#thm-8-1) gives a countable model arithmetically equivalent to $M$. |
| Can a trace lose witnesses? | For every nonstandard $M\models A_\omega$ and every given UTB expansion $(M,U)$, there are an exact inductive trace $X$ definable with parameters in $(M,U)$ and an internal unary formula $p$ with $\exists v\,p(v)\in X$ but $p(\bar b)\notin X$ for every $b\in M$. In every realization all witnesses lie above $M$. | V, Thm. 2, §6 | Paper proof. |
| At which ranks are witnesses guaranteed? | For every inductive trace $X$ on a nonstandard $M$ there is a nonstandard $d\in M$ such that whenever $\operatorname{rk}_1(p)\le d$ and $\exists v\,p(v)\in X$, some $b\in M$ satisfies $p(\bar b)\in X$. The rank uses the compiled existential prefix. | V, §6 after the proof of Thm. 2 | Paper proof. [§8.7](#thm-8-7) gives internal partial satisfaction. |
| Can one predicate meet several prescriptions? | Let $(M,U)\models\mathrm{UTB}$ be nonstandard with full induction in $(M,U,P,Q)$. Let $D_s$ collect sentences prescribed by $P(i,\cdot)$ and negations of those rejected by $Q(i,\cdot)$ for $i<s$. A single CT₀ predicate on some proper elementary end extension meets all prescriptions at standard indices iff $\operatorname{Con}_M(A_j+\operatorname{Diag}(M)+D_s)$ for all standard $j,s$, testing all internal lists. The extension can have the same cardinality and an inductive trace definable with parameters in $(M,U,P,Q)$. | V, §6, Cor. 9 | Paper proof. |
| Which internal proofs does truth reflect? | In V’s CT₀, for every standard $j$ and every internally finite list of true sentences, every internal sentence provable internally from $A_j$ and that list is true. Together with the model construction, this shows that CT₀ and $A_\omega$ have exactly the same arithmetic consequences. | V, Lem. 3 and Prop. 10 | [`CountableCT.reflects`](TruthLib/TruthLib/RigidityArithmeticUpperTowerModel.lean#L52) covers PA with no extra premises. [§8.1](#thm-8-1) and [§8.2](#cor-8-2) give the model construction and upper bound in Lean’s presentation. |
| Which disquotation instances have internal proofs? | For each internal $a$ in any PA model, a single $\operatorname{Sat}_a$ constructed by primitive recursion works for all internal arities $k$ and matrices $p$ of compiled rank $\operatorname{rk}_k(p)\le a$. PA proves that internal proofs exist for the open and universally closed tuple equivalences, $p[e]\leftrightarrow\operatorname{Sat}_a(\bar p,\bar e)$ for each length-$k$ list $e$, and the domain restriction on $\operatorname{Sat}_a$. | V, Prop. 4 | [§8.7](#thm-8-7) covers the open all-arity and sentence cases with Lean’s syntax and proof codes. |
| How are old decisions preserved at a successor stage? | Let $M,D$ be as in Theorem 1 with $M$ nonstandard. For $J=\mathbb N$ or a nonempty standard initial segment, assume $\operatorname{Con}_M(A_{j+1}+D)$ for each $j\in J$. In a proper elementary end extension $N$ of the same size, an inductive $D'$ contains $D$ and the diagram of $N$, decides all old sentences, supplies witnesses in $N$ for old existentials it accepts and satisfies $\operatorname{Con}_N(A_j+D')$ for $j\in J$. | V, Lemma 6 | Paper proof. The prescribed set may be incomplete. |
| When does the union give CT₀? | Along an elementary end-extension chain indexed by the external natural numbers, take increasing inductive sets of internal sentences containing their respective numeral diagrams and internally consistent over PA. If each next set decides all old sentences and witnesses the old existentials it accepts, their union gives typed numeral CT₀ with REG. | V, Lemma 7 | Paper proof. The sets need not already agree on old codes, as the predicates in VII do. The separate compact test of V, Corollary 11, corresponds to [8.3](#prop-8-3) and [8.4](#thm-8-4) in the library’s presentation. |

<a id="more-vi"></a>

### VI. Internal syntax and disquotation

| Question | Hypotheses and conclusion | Paper | Lean evidence |
| --- | --- | --- | --- |
| What bound holds for printed term trees? | In an EA model, let a term have $m$ tokens and relevant assignment entries at most $a$. For $b=1+\ell(a+1)$ the unique subterm value table of row width $bm$ has code below $2^{bm^2+1}$. | VI, Lem. 3 | [`value_table_elementary_code`](TruthLib/TruthLib/EATermValues.lean#L204) uses a different bound for tables that allow shared rows. |
| When does one substitution exist? | In $M\models\mathrm{EA}$ let $r$ assign closed-term codes or $0$ for no change. An internal expression $p$ has a literal result iff the entries of $r$ on its free indices are coded in increasing index order. The result $A_r p$ is unique and its free indices are exactly the old free indices with entry $0$. | VI, Lem. 4 | [§7.2](#thm-7-2) proves bounds, reparsing and one inclusion for locally $\Delta_0$ maps. Recovery and equality are proved in the paper. |
| Which maps work on all internal expressions? | For an external $r$ as above, five equivalent conditions characterize admissibility. (1) $I\Delta_0(r)$ with $r$ a function symbol. (2) Local $\Delta_0$ definability of its graph with bounded images of initial segments. (3) Coded lists of values on every internal initial segment. (4) Literal results on all internal terms and formulas. (5) Literal results on every right-associated $t_A=x_0+(x_1+(\cdots+(x_{A-1}+0)\cdots))$, with $t_0=0$. The atoms $t_A=0$ alone also suffice. | VI, Thm. 5 | Paper equivalence. [§7.2](#thm-7-2) gives the forward substitution construction. |
| Does induction for the graph suffice? | For the graph predicate $G$ of $r$, admissibility is equivalent to $I\Delta_0(G)$ together with bounded images of all internal initial segments. Neither condition alone suffices, even for maps into closed terms on countable nonstandard PA models. | VI, §3 after Thm. 5 | Paper proof and counterexamples. [§7.1](#thm-7-1) concerns unary predicates over PA. |
| Can two simultaneous substitutions be combined? | If $A_r p$ exists and the entries of $s$ on the remaining free indices form a coded list, word concatenation gives $B_s(A_r p)=B_{r\triangleright s}p$. The combined map takes $r(i)$ if $r(i)>0$ and $s(i)$ otherwise. The second pass permits arbitrary positive word codes. Closed terms give a literal result. | VI, Prop. 6 | [§7.3](#prop-7-3) treats a second pass replacing one name under local definability and width hypotheses. |
| Which updates give standard disquotation? | Assume compositional evaluation over EA. For each environment, each fresh index $f\in M$ and each externally finite tuple of indices below $f$, let $\vec a$ be the old readings, $\vec b_w$ the readings there after updating with witness $w$, and $z_w$ the new value at $f$. Disquotation for all standard templates holds iff every $\vec b_w$ has the parameter-free arithmetic type of $\vec a$ and, for each parameter-free $\theta$ with $M\models\exists z\,\theta(z,\vec a)$, some $w$ gives $M\models\theta(z_w,\vec b_w)$. | VI, Thm. 7 | [§7.4](#thm-7-4) gives sufficiency for standard indices, surjectivity and preservation of all other readings, with template terms built from $0,1,+,\times$. The full criterion is proved in the paper. |
| What changes with internal numerals? | Suppose also that $V(\bar a,e)=a$ for every $a\in M$ and environment $e$. Allowing finitely many arbitrary internal numerals in each template, disquotation holds iff at every $e,f$ all readings below $f$ are preserved pointwise and the new values at $f$ range over $M$. | VI, Prop. 8 | Paper equivalence. [§7.4](#thm-7-4) uses standard templates without arbitrary internal numerals. |
| Can disquotation coexist with bounded ranges? | Some countable nonstandard $M\models\operatorname{Th}(\mathbb N)$ admits two compositional relations on dense assignments, both with standard disquotation and witnesses in $M$. The joint expansion satisfies full induction. At each $e,f$ both updates have range $[0,B(e,f)]$ at $f$. One fixes every other reading. The other can change index $0$ when updating $1$. The relations disagree on $\forall x_1\,(x_0=\bar b)$ for some nonstandard $b$. | VI, Thm. 9 | Paper construction. Even for a sentence, the first relation can depend on the assignment. |
| Do singleton tests suffice over EA? | In some countable $M\models\mathrm{EA}$ there are $a\in M$ and a nonempty set $X\subseteq[0,a)$ definable over $a$ with $X\cap\operatorname{dcl}_M(a)=\varnothing$. Thus a range containing every element definable over $a$ can miss a nonempty set definable over $a$. | VI, Prop. 10 | Paper proof of a local separation. It does not assert existence of a compositional relation on this $M$. |
| When does closure by terms give disquotation? | Over EA let $T$ satisfy the equality and Boolean clauses and both quantifier clauses for a fixed class $K$ of closed terms. On all admissible closed-term assignments $c$ with literal updates, $R(p,c)=T(A_c p)$ is compositional. Standard disquotation, disquotation allowing arbitrary internal closed terms as constants, and $\{w^\circ:w\in K\}=M$ are equivalent. Testing $\exists z\,(z=y)$ on constant numeral assignments suffices. | VI, Thm. 11 | [`close_rawCS`](TruthLib/TruthLib/EAPaperTruthDisquotation.lean#L86) and [`fixed_disquotation`](TruthLib/TruthLib/EAPaperTruthDisquotation.lean#L98) cover numeral and all-closed-term cases with Lean’s environments and standard indices. The general equivalence is proved in the paper. |

<a id="more-vii"></a>

### VII. Elementary chains and bounded induction

| Question | Hypotheses and conclusion | Paper | Lean evidence |
| --- | --- | --- | --- |
| May the extra axiom lists differ during replacement? | Over $I\Sigma_1$ with the common proof syntax and provably $\Delta_1$ axiom tests, suppose the target proves $g$ by $q$ with its list and accepts every source axiom or listed entry other than $g$. The jointly primitive recursive $F(g,q,d)$ sends each internal source proof $d$ to a target proof of the same sequent. | VII, Lemma 1 | [`Replace.translate_primrec_joint`](TruthLib/TruthLib/Checker/ReplacePR.lean#L102), [`Replace.derivation`](TruthLib/TruthLib/Checker/ReplaceProof.lean#L159). For Theorem 2 with the same list, see [§6.1](#thm-6-1) and [§6.2](#prop-6-2). |
| How much of a predicate does a bounded formula use? | Each standard bounded $\varphi(\vec x,P)$ has a bounded arithmetic translation $\psi(\vec x,d)$. In any PA model, for each $B$ one bound $R$ works for all $P$. Any $d$ coding $P$ below $R$ gives agreement throughout $\vec x\le B$. | VII, Proposition 3 | [`native_query_bound`](TruthLib/TruthLib/Arithmetic/LocalCoding/Native.lean#L45), [`arithmetic_bit_replacement`](TruthLib/TruthLib/Arithmetic/LocalCoding/Native.lean#L89). Lean gives $R$ in each model. The paper gives a term for $R$. See [§7.1](#thm-7-1) for code existence under bounded induction. |
| Which chains preserve bounded induction for every predicate? | Let $M$ be the union of PA models $M_n$ forming an elementary chain in arithmetic indexed by the external naturals. Bounded induction passes from the stages to the union for every $P\subseteq M$ with traces $P_n=P\cap M_n$ iff each $[0,b)^M$ lies in some stage. Failure admits a bounded counterexample with externally finite traces. | VII, Theorem 4 | Supplement [`InductionUnion.preservation_iff`](papers/07-Truth-in-Lean-Lean/InductionUnion.lean#L100), [`SegmentCover.System.sparse`](papers/07-Truth-in-Lean-Lean/SegmentCover.lean#L96). Boundedness and external finiteness follow from the construction. |
| What is the criterion for one fixed $P$? | The union satisfies $I\Delta_0(P)$ iff for each $b$ some stage contains $b$ and a single code correct below $b$ at that stage and all later ones. With bounded induction at every stage, this is equivalent to eventual constancy of the reduced codes below $2^b$ for each $b$. | VII, Proposition 5 | Supplement [`InductionUnion.stable_iff`](papers/07-Truth-in-Lean-Lean/InductionUnion.lean#L110) proves the first equivalence. The reduced-code criterion has a paper proof. |
| When do bounded instances eventually agree? | Assume bounded induction at each stage. The union satisfies it iff, for every standard bounded formula and $B\in M$, all sufficiently late stages containing $B$ agree with the union on every tuple from that stage bounded by $B$. | VII, Corollary 6 | Paper proof from Propositions 3 and 5. |
| Do typed Boolean truth predicates need segment coverage? | No. Fix common primitive recursive syntax with PA-verifiable constructor laws. Assume compatible predicates on the chain, false off sentences, satisfying the clauses for $\top$, negation and conjunction, with bounded induction at each stage. One closed sentence tests an entire proposed table. Every correct old table persists. The union satisfies bounded induction and each expanded stage is $\Delta_0$-elementary in it. | VII, Theorem 7 | Supplement [`BooleanTruth.table_test`](papers/07-Truth-in-Lean-Lean/BooleanTruth.lean#L97) and `BooleanTruth.Native` results [`persistence`](papers/07-Truth-in-Lean-Lean/NativeBoolean.lean#L73), [`induction_union`](papers/07-Truth-in-Lean-Lean/NativeBoolean.lean#L81), [`bounded_elementary`](papers/07-Truth-in-Lean-Lean/BoundedElementarity.lean#L143) use a common recursion, implemented with duality in negation normal form. Directed unions have a paper proof. |
| What if nonsentence values are arbitrary? | Assume one compatible typed family as in Theorem 7 and a primitive recursive $h$ that PA proves injective with nonsentence range. Keeping the Boolean clauses on sentences, bounded induction for the whole predicate passes from all stages to the union for every compatible family iff each initial segment is covered as in Theorem 4. | VII, Proposition 8 | Paper proof. When coverage fails, the construction changes only finitely many nonsentence values at each stage. |

<a id="overview"></a>

## Results at a glance

### Propositional soundness, induction and reflection

In this table the base theory is PA with compositional truth in the primitive $\neg,\land,\forall$ syntax, except for the row explicitly using five constructors. “Full” quantifier clauses include vacuous binders; “nonvacuous” clauses apply when the bound variable occurs free in the body. PropSnd uses internal propositional proofs without premises; PropRef allows internally finite lists of true premises. Assignment soundness asserts truth of arithmetic sentences whose Boolean skeleton is true under every internal Boolean assignment. All rows omit REG unless stated otherwise.

| Mathematical question | Hypotheses and scope | Conclusion | Location |
| --- | --- | --- | --- |
| Numeral soundness with typing | Successor numerals; typing; full clauses | $\mathsf{PropSnd}\ \Longleftrightarrow\ I\Delta_0(T)$ for the original $T$. | [1.1(1)](#thm-1-1) |
| Numeral soundness without typing | Successor numerals; full clauses; arbitrary values of $T$ on nonsentences | $\mathsf{PropSnd}\ \Longleftrightarrow\ I\Delta_0(T_{\mathrm s})$. | [1.1(2)](#thm-1-1) |
| Nonvacuous numeral soundness with typing | Successor numerals; typing; nonvacuous clauses | $\mathsf{PropSnd}\ \Longleftrightarrow\ I\Delta_0(T)$. | [1.1(3)](#thm-1-1) |
| Nonvacuous numeral soundness without typing | Successor numerals; nonvacuous clauses; typing omitted | $\mathsf{PropSnd}\ \Longleftrightarrow\ I\Delta_0(T_{\mathrm s})$. | [1.1(4)](#thm-1-1) |
| Exact outer disjunction | Successor numerals; full clauses; PropSnd; typing optional; $\sigma$ is an internal list of arithmetic sentences | One fixed arithmetic code function $D$, provably total in PA, satisfies $T(D(\sigma))\leftrightarrow\exists i<\operatorname{lh}(\sigma)\,T(\sigma_i)$, including the empty list. | [1.2](#prop-1-2) |
| Closed-term soundness with a true-equality conjunction principle | All closed terms; typing; full clauses; $A_=$ says that an internal nonempty left-associated conjunction of equalities to one common right term is true whenever all term values agree | $\mathsf{PropSnd}+A_=\ \Longleftrightarrow\ I\Delta_0(T)$. | [1.3](#thm-1-3) |
| Closed-term soundness with restricted REG | All closed terms; typing; full clauses; $R_=$ is simultaneous regularity restricted to those common-right-term equality conjunctions | $\mathsf{PropSnd}+R_=\ \Longleftrightarrow\ I\Delta_0(T)$. | [1.3](#thm-1-3) |
| Nonvacuous closed-term soundness with $A_=$ | All closed terms; typing; nonvacuous clauses | $\mathsf{PropSnd}+A_=\ \Longleftrightarrow\ I\Delta_0(T)$. | [1.3](#thm-1-3) |
| Nonvacuous closed-term soundness with $R_=$ | All closed terms; typing; nonvacuous clauses | $\mathsf{PropSnd}+R_=\ \Longleftrightarrow\ I\Delta_0(T)$. | [1.3](#thm-1-3) |
| Bare closed-term soundness | All closed terms; typing; full clauses; PropSnd alone, with neither REG nor truth induction | **Open:** does PropRef follow? Is the theory arithmetically conservative over PA? | [1.4](#open-1-4) |
| Other witness classes | PA proves closedness and coverage of a parameter-free arithmetic class $W$. Uniformly in $b>0$, a PA-provably total choice gives a one-variable context $C(x)$, a closed seed $u$ and values $e_i$. For the literal iterates $t_0=u$, $t_{j+1}=C[t_j/x]$ through $b+b!$, each $t_i$ with $i<b$ is the unique **term code** in $W$ of value $e_i$, and $\operatorname{val}(t_b)\ne\operatorname{val}(t_{b+b!})$. Typing; full clauses. | Assignment soundness is equivalent to $I\Delta_0(T)$. | [1.5](#thm-1-5) |
| Horner numeral witnesses | Any standard radix $k>1$; literal Horner terms, retaining addition of zero; typing and full clauses | Assignment soundness is equivalent to $I\Delta_0(T)$. | [1.6](#cor-1-6) |
| PA reflection for the original predicate | Typed numeral CT₀; full clauses; the fixed PA proof predicate and its decoded numeral closure | Every internal PA proof yields a sentence true in the original $T$ at every internal assignment; zero-assignment reflection is provable. | [1.7](#thm-1-7) |
| Reflection with internal extra axioms | The preceding truth theory; an internal finite axiom list whose entries are true at every assignment | Every internal proof from PA and that same list has a true conclusion at every assignment. | [1.8](#thm-1-8) |
| Reflection with internal closed extra axioms | As above, with every added axiom closed | Truth of the axioms at the zero assignment suffices for the same reflection conclusion. | [1.8](#thm-1-8) |
| Arithmetic consequence of numeral PropSnd | Successor numerals; full clauses; typing optional | $\mathrm{CT}^{-}+\mathsf{PropSnd}\vdash\operatorname{Con}(\mathrm{PA})$; arithmetic nonconservativity. | [1.9](#cor-1-9) |
| Arithmetic consequence of closed-term induction | Typed closed-term CT₀; full five-connective clauses | $\operatorname{Con}(\mathrm{PA})$ is provable; arithmetic nonconservativity. | [1.9](#cor-1-9) |

### Changing witnesses and interpreting satisfaction over PA

All theories in this group are typed and use the five logical constructors with full quantifier clauses. For the first four rows, $A$ and $B$ are parameter-free arithmetic classes that PA proves consist of closed terms, and PA proves that $A$ covers every value; $B$ need not cover every value. Every interpretation is parameter-free and fixes arithmetic. Typing for binary satisfaction means falsity off legal formula–assignment pairs, where the assignment has exactly the formula's free-variable domain.

| Mathematical question | Hypotheses and scope | Conclusion | Location |
| --- | --- | --- | --- |
| Change witnesses without truth induction | Source: compositional truth for $A$, without REG | A defined predicate $P_B$ satisfies compositional truth for $B$. | [2.1(1)](#thm-2-1) |
| Define a regular target predicate | The same source, without REG | A defined predicate $P_B^*$ satisfies compositional truth for $B$ **and REG**. | [2.1(2)](#thm-2-1) |
| Change witnesses with bounded induction | Source: CT₀ for $A$, without REG | $P_B$ satisfies CT₀ for $B$. | [2.1(3)](#thm-2-1) |
| Define a regular target with bounded induction | Source: CT₀ for $A$, without REG | $P_B^*$ satisfies CT₀ for $B$ **and REG**. | [2.1(4)](#thm-2-1) |
| Numeral versus closed-term strength: neither regular | Typed numeral CT₀ and typed closed-term CT₀, both without REG | Exactly the same arithmetic theorems. | [2.2](#cor-2-2) |
| Numeral versus closed-term strength: numeral side regular | Typed numeral CT₀ + REG; typed closed-term CT₀ without REG | Exactly the same arithmetic theorems. | [2.2](#cor-2-2) |
| Numeral versus closed-term strength: closed-term side regular | Typed numeral CT₀ without REG; typed closed-term CT₀ + REG | Exactly the same arithmetic theorems. | [2.2](#cor-2-2) |
| Numeral versus closed-term strength: both regular | Typed numeral CT₀ + REG; typed closed-term CT₀ + REG | Exactly the same arithmetic theorems. | [2.2](#cor-2-2) |
| Define binary satisfaction from truth | Typed truth for a parameter-free arithmetic witness class that PA proves closed and covering; no REG or truth induction | Parameter-free interpretation of typed binary compositional satisfaction, fixing arithmetic. Numeral and all-closed-term sources both qualify. | [2.3](#thm-2-3) |
| Define truth from binary satisfaction | Typed binary compositional satisfaction; target class is parameter-free arithmetic and PA-provably consists of closed terms | Parameter-free interpretation of typed compositional truth for that class, fixing arithmetic. Numeral and all-closed-term targets are included. | [2.3](#thm-2-3) |

### Definitions over EA

The truth and satisfaction theories here have typing and full five-connective clauses on a fixed $M\models\mathrm{EA}$, without REG or truth induction. A legal assignment lists the values of exactly its formula's free names, in increasing order; a dense environment supplies values at all names.

The parameter-free definitions $R_b$ convert unary truth to unary truth with target witnesses $b\in\{\mathsf n,\mathsf c\}$; $S$ sends unary truth to binary satisfaction, and $P_b$ converts binary satisfaction to unary truth. The operation $C$ sends a unary predicate $T$ to the binary relation $C(T)(p,a)=T(\operatorname{cl}_{\mathsf n}(p,a))$ on legal pairs, and to false on illegal pairs; $\operatorname{cl}_{\mathsf n}$ is simultaneous literal numeral closure. The comparison identities hold for arbitrary unary predicates.

| Mathematical question | Hypotheses and scope | Conclusion | Location |
| --- | --- | --- | --- |
| Numeral truth to closed-term truth | A numeral truth predicate $T$ on $M$ | $R_{\mathsf c}(T)$ is closed-term truth on the same $M$. | [3.1(1)](#thm-3-1) |
| Closed-term truth to numeral truth | A closed-term truth predicate $T$ on $M$ | $R_{\mathsf n}(T)$ is numeral truth on the same $M$. | [3.1(1)](#thm-3-1) |
| Numeral truth to numeral truth | A numeral truth predicate $T$ on $M$ | $R_{\mathsf n}(T)$ is numeral truth on the same $M$. | [3.1(1)](#thm-3-1) |
| Closed-term truth to closed-term truth | A closed-term truth predicate $T$ on $M$ | $R_{\mathsf c}(T)$ is closed-term truth on the same $M$. | [3.1(1)](#thm-3-1) |
| Truth to binary satisfaction | Either witness convention on $M$ | $S(T)$ is binary compositional satisfaction on $M$. | [3.1(2)](#thm-3-1) |
| Binary satisfaction to truth | A binary compositional satisfaction predicate $D$ on $M$ | $P_{\mathsf n}(D)$ is numeral truth and $P_{\mathsf c}(D)$ is closed-term truth on $M$. | [3.1(3)](#thm-3-1) |
| Which arithmetic structures admit these predicates? | Any fixed EA model $M$ | A numeral-truth expansion exists iff a closed-term-truth expansion exists iff a binary-satisfaction expansion exists. | [3.1](#thm-3-1) |
| Typing of satisfaction | A relation satisfying composition on legal formula–assignment pairs | Exactly one typed relation agrees with it on legal pairs. Legal assignments are restrictions of dense environments. | [3.2](#prop-3-2) |
| Compare direct conversion with numeral closure | **Any** unary $T\subseteq M$, without truth axioms | $P_b(C(T))=R_b(T)$ as predicates on all of $M$. | [3.3](#prop-3-3) |
| Compare direct conversion with the satisfaction definition | **Any** unary $T\subseteq M$, without truth axioms | $P_b(S(T))=R_b(R_{\mathsf n}(T))$ on all inputs, including nonsentences. | [3.3](#prop-3-3) |

### Rigidity

Here $E_\varepsilon$ is numeral CT₀ with simultaneous REG in the primitive $\neg,\land,\exists$ syntax; $\varepsilon$ adds or omits typing. The theory $C_0^\forall$ is typed numeral CT₀ in the primitive $\neg,\land,\forall$ syntax, without REG. Write $\operatorname{Rig}(\rho)$ for $\forall s\in\operatorname{Sent}\,[T(s)\leftrightarrow T(\rho(s))]$. A fixed construction assigns a primitive recursive sentence-code transformation $\rho_f$ to each primitive recursive numerical test $f$; a hit means $f(j)=1$.

| Mathematical question | Hypotheses and scope | Conclusion | Location |
| --- | --- | --- | --- |
| A fixed primitive recursive counterexample | PA; either typing flag | There exists one standard parameter-free primitive recursive program $\rho$ for which PA proves totality, functionality, sentence preservation, fixation of nonsentences and $\rho^2=\rho$. The same $\rho$ has all the properties in the next four rows. | [4.1(1)](#thm-4-1) |
| Standard-input preservation | Every PA model and every external standard $n$ | $\rho(\bar n)=\bar n$. | [4.1(2)](#thm-4-1) |
| Uniform theory and model preservation | Every $(M,T)\models E_\varepsilon$, for either typing flag | $(M,T\circ\rho)\models E_\varepsilon$ on the same arithmetic structure; replacing $T$ by $T\circ\rho$ also preserves every theorem of $E_\varepsilon$. | [4.1(3)](#thm-4-1) |
| Disagreement on one carrier | The same fixed $\rho$ | There exist a countable $M$, a predicate $U$ and a sentence code $e$ above all standard numerals such that both $(M,U)$ and $(M,U\circ\rho)$ satisfy typed numeral CT₀ with REG, but $U(e)$ and $\neg U(\rho(e))$. | [4.1(4)](#thm-4-1) |
| Provability of rigidity | Either $E_\varepsilon$, for the same fixed $\rho$ | $E_\varepsilon\nvdash\operatorname{Rig}(\rho)$. | [4.1(5)](#thm-4-1) |
| Preservation for the single-test family | **Every** primitive recursive test $f$ | PA proves totality, functionality, $\rho_f^2=\rho_f$, sentence preservation and fixation of nonsentences; $\rho_f$ interprets each $E_\varepsilon$ in itself and preserves every source model. | [4.2](#prop-4-2) |
| Classify carriers admitting a separating pair | $f(n)\ne1$ for every standard $n$; fixed countable $M\models\mathrm{PA}$ | There exist $U$ and a sentence code $e$ above all standard numerals, with both $U$ and $U\circ\rho_f$ satisfying typed numeral CT₀ with REG and $U(e)\land\neg U(\rho_f(e))$, **iff** $M$ admits a $C_0^\forall$ expansion and $M\models\exists j\,f(j)=1$. | [4.3(1)](#thm-4-3) |
| Classify provable rigidity | The same standard no-hit hypothesis; $N_f:=\forall j\,f(j)\ne1$ | $E_\varepsilon\vdash\operatorname{Rig}(\rho_f)$ **iff** $E_\varepsilon\vdash N_f$, for either typing flag. | [4.3(2)](#thm-4-3) |
| Classify full counterexamples | The same standard no-hit hypothesis | $\rho_f$ satisfies all five fixed-program results listed above **iff** $C_0^\forall\nvdash N_f$. | [4.3(3)](#thm-4-3) |
| The specified iterated-reflection program | Use the witnessed contradiction test for the compact reflection progression of 8.3 | The fixed $\rho_{\mathrm{ref}}$ has the same idempotence, standard-input preservation, uniform theory preservation, separation and unprovable rigidity as $\rho$ above. The separating source is the countable truth model with a least nonstandard hit supplied by 8.4. | [4.4](#thm-4-4) |

### Definability and bounded relations

Throughout this group $M\models\mathrm{PA}$. A DEF expansion satisfies $D(\ulcorner\delta\urcorner,b)$ exactly when $b$ is the unique solution of the standard parameter-free arithmetic formula $\delta(x)$; other first coordinates are unrestricted. Its minimal DEF relation contains only those required pairs. Uniform truth satisfies $T(\ulcorner\varphi(\bar a)\urcorner)\leftrightarrow M\models\varphi(a)$ for every standard one-variable arithmetic template $\varphi$ and every $a\in M$, with instances formed inside $M$. Uniform satisfaction gives the same evaluation from $(\ulcorner\varphi\urcorner,a)$.

| Mathematical question | Hypotheses and scope | Conclusion | Location |
| --- | --- | --- | --- |
| Which PA models have uniform truth in every DEF expansion? | Any $M\models\mathrm{PA}$; finite parameters allowed in the definition | Every DEF expansion defines uniform truth **iff** the parameter-free definable elements of $M$ are cofinal. | [5.1](#thm-5-1) |
| Can the positive definition be uniform and parameter-free? | All PA models with cofinal parameter-free definable elements; every DEF expansion | **One standard parameter-free formula** defines uniform truth in all these expansions. | [5.2](#cor-5-2) |
| What happens when cofinality fails? | A PA model whose parameter-free definable elements are bounded | Its minimal DEF relation is bounded in both coordinates and defines no uniform truth with **any finite tuple of parameters**. | [5.3](#prop-5-3) |
| Is primeness necessary? | PA models | There exists $M$ whose every DEF expansion defines uniform truth, yet $M$ is nonprime: there is $N\equiv M$ with no elementary embedding $M\to N$. | [5.4](#thm-5-4) |
| Uniform truth versus uniform satisfaction | Any DEF-language expansion; one fixed finite parameter assignment | One is definable **iff** the other is definable, using the same parameters. | [5.5](#prop-5-5) |
| Dependence on bounded external relations | An expansion $\mathcal M$ of a PA model by relations in bounded boxes; fix a standard formula $\psi(\vec x,\vec b)$, finite parameters $\vec b$ and arithmetically definable inputs $\vec a(e)$, $e\in M$ | There exist an arithmetically definable $f:M\to M$ with bounded range and a possibly external $U\subseteq M$ such that $\psi(\vec a(e),\vec b)$ holds exactly when $f(e)\in U$. Arithmetic definitions may use parameters. | [5.6](#prop-5-6) |
| Can bounded relations define satisfaction? | Such an expansion, with no expanded-language induction required; **any external** map $q$ from standard one-variable arithmetic templates to $M$ | No expanded-language formula, even with finite parameters, satisfies $\mathcal M\models\theta(q(\varphi),a)$ iff $M\models\varphi(a)$ for every such $\varphi$ and all $a\in M$. | [5.7](#thm-5-7) |

### Internal proofs and syntax

The two PA proof presentations below have common formula and derivation codes and differ only at the gap axiom: one uses $x<y\to\exists z\,(x+z=y)$, and the other bounds the witness by $y$.

For substitution, a word of payload bit-length $\ell$ is coded by $2^\ell+x$, $x<2^\ell$. A replacement map is locally $\Delta_0$ when its graph on each internal bounded box has a bounded definition with parameters and its values on each initial segment are bounded. The entry $0$ leaves a name unchanged. The operation $A_W(p,r)$ simultaneously replaces the other free names by their entries in $r$; $W\ge\ell(p)+1$ and those entries have codes at most $2^W$.

| Mathematical question | Hypotheses and scope | Conclusion | Location |
| --- | --- | --- | --- |
| Convert proofs between two PA presentations | Common formula and derivation coding; the two gap-axiom presentations; any model of $I\Sigma_1$ | Fixed primitive recursive functions convert proofs in both directions, preserving the end-sequent and **the same internal finite list of extra axioms**. $I\Sigma_1$ proves totality, functionality and correctness. | [6.1](#thm-6-1) |
| Can the original proof number always be retained? | The same two presentations | No: the one-node proof of the unbounded gap axiom is accepted by one and rejected by the other. | [6.2](#prop-6-2) |
| Bounded induction for an arbitrary predicate | Any $M\models\mathrm{PA}$ and external $P\subseteq M$ | $I\Delta_0(P)$ holds **iff** every internal initial segment of $P$ has a bit code; restricting the code below $2^b$ gives uniqueness. | [7.1](#thm-7-1) |
| Simultaneous substitution over EA | EA; a parsed internal term or formula word with $n$ tokens; locally $\Delta_0$ replacement map $r$ as above; every nonzero entry at a free name of $p$ is a closed-term word | The output has the same syntactic sort, **bit-length** $\le nW$ and code $\le2^{nW}$. Only unchanged free names survive; replacing them all gives a closed word. | [7.2](#thm-7-2) |
| Fuse a simultaneous substitution and one more replacement | The preceding conditions on $p,r,W$; $r$ leaves $x$ unchanged. Let $u>0$ be any word. On free names, locally $\Delta_0$ $q$ has value $u$ at $x$ and agrees with $r$ elsewhere. Require $B\ge\ell(p)+1$ and $q(y)\le2^B$ on free names. | $A_W(p,r)[u/x]=A_B(p,q)$ as literal words, including when $u$ is not closed. | [7.3](#prop-7-3) |
| Disquotation for general witness updates | EA; compositional evaluation of words; updates preserve other names and attain every value at the updated name; standard arithmetic templates with argument slots and no additional free names | Evaluation of the translated template equals ordinary arithmetic satisfaction at the environment's argument values, for every internal environment. Repeated argument names and noninjective, environment-dependent updates are allowed. | [7.4](#thm-7-4) |

### Reflection models, elementary limits and partial satisfaction

Put $A_0=\mathrm{PA}$, $A_{n+1}=A_n+\operatorname{RFN}(A_n)$ and $A_\omega=\bigcup_{n\in\mathbb N}A_n$, using full uniform arithmetic reflection and external standard stages. The decidable axiom presentation $A_*$ in 8.3 attaches to each axiom a literal conjunction of $\top$'s indexed by a code for its stage and verification certificates. Coded truth prefixes are bit codes for each internal initial segment of the truth predicate, as in 7.1.

In the chain results, initiality is relative to a family $\mathcal R$ of binary formulas: $i:M\to N$ is initial if $N\models R(y,i(x))$ implies $y\in i[M]$ for every $R\in\mathcal R$.

In the last two rows, the rank counts constant blocks of the prefix produced by the fixed prenex translation, adding one if the nonempty prefix begins with $\forall$; the empty rank is zero. The notation $\bar p$ denotes the numeral for the code of the internal formula $p$.

| Mathematical question | Hypotheses and scope | Conclusion | Location |
| --- | --- | --- | --- |
| Models admitting regular bounded-induction truth | Every $M\models A_\omega$ | There is a countable $(N,T)$ with typed numeral CT₀, REG and coded truth prefixes, whose arithmetic reduct satisfies $N\equiv_{\mathrm{ar}}M$. | [8.1](#thm-8-1) |
| Arithmetic upper bound | An arithmetic sentence true in every countable expansion just described | The sentence is provable in $A_\omega$. | [8.2](#cor-8-2) |
| Compact versus iterated reflection | The fixed compact presentation $A_*$ and the progression $A_\omega$ | $A_*\vdash\theta$ **iff** $A_\omega\vdash\theta$ for every arithmetic sentence $\theta$. | [8.3](#prop-8-3) |
| Exact consistency test | The witnessed contradiction checker for $A_*$ | $I\Sigma_1$ proves that absence of a hit is equivalent to $\operatorname{Con}(A_*)$. | [8.3](#prop-8-3) |
| A nonstandard first contradiction proof | The fixed compact reflection presentation $A_*$ | There exists a countable typed numeral CT₀ model with REG, coded truth prefixes and PA reflection whose arithmetic reduct satisfies $A_\omega$ and has a least paired proof-and-witness code of a contradiction for $A_*$, above every standard numeral. | [8.4](#thm-8-4) |
| Initiality in elementary direct limits | An external $\omega$-chain of elementary embeddings, in any first-order language and for any family $\mathcal R$ | All successor embeddings are $\mathcal R$-initial **iff** every canonical embedding into the direct limit is $\mathcal R$-initial. | [8.5](#thm-8-5) |
| Initiality from one stage | The canonical embedding of one stage into the elementary limit is $\mathcal R$-initial | Its transition to every later stage is $\mathcal R$-initial. | [8.5](#thm-8-5) |
| Arithmetic end-extension limits | Every successor is an elementary end extension | The direct limit is an elementary end extension of every stage. | [8.6](#cor-8-6) |
| Partial satisfaction at arbitrary internal rank and arity | $M\models\mathrm{PA}$; the **compiled** $\Sigma$-prefix rank is bounded by the internal cutoff $a$ | For each $a$, one internal two-place formula $\mathrm{Sat}_a$ works for **all internal arities** $n$, with internal PA proofs of its biconditionals on this domain. The formula and proofs may be nonstandard. | [8.7(1)](#thm-8-7) |
| Sentence instances of partial satisfaction | The same cutoff condition; $p$ is a sentence | An internal PA proof of $p\leftrightarrow\mathrm{Sat}_a(\bar p,\bar0)$. | [8.7(2)](#thm-8-7) |

<a id="conventions"></a>

## Notation and theories

PA is first-order Peano arithmetic, and $\mathrm{EA}=I\Delta_0+\mathrm{Exp}$. Models may be nonstandard. An *internal* formula, term, proof or finite list is an element of a model satisfying its arithmetic coding predicate. A *standard template* is a formula in the external language. The symbol $\vdash$ denotes derivability in the stated object theory.

For a class $W$ of internal closed-term codes, let $\mathcal C_W$ be PA with compositional truth and quantifier witnesses in $W$, without typing, REG or truth-language induction. Put
$$
\begin{aligned}
 \mathrm{Ty}(T)&:=\forall e\,(T(e)\to\operatorname{Sent}(e)),\\
 T_{\mathrm s}(e)&:=\operatorname{Sent}(e)\land T(e),\\
 \mathcal C_W^{\mathrm{ty}}&:=\mathcal C_W+\mathrm{Ty}(T),&
 \mathcal C_{0,W}&:=\mathcal C_W^{\mathrm{ty}}+I\Delta_0(T).
\end{aligned}
$$
Here $I\Delta_0(T_{\mathrm s})$ means the scheme obtained by substituting $T_{\mathrm s}$ for the predicate in bounded induction. Numeral witnesses, denoted by $\mathsf n$, are the literal successor numerals of all elements of the model; $\mathsf c$ denotes all closed terms. REG is invariance under simultaneous substitution of equal-valued closed terms into the same formula, whenever both results are sentences.

A superscript $\mathrm{nv}$ restricts the quantifier clauses to binders whose variable occurs free in the body. The full clauses include vacuous binders. The exact clauses are displayed in [Appendix A](#results-a). Section 1 uses the primitive $\neg,\land,\forall$ syntax; Sections 2 and 3 use $\neg,\land,\lor,\exists,\forall$; Section 4 specifies its primitive-existential syntax. Arithmetic code operations in displayed formulas are expressed through their graphs.

<a id="results-1"></a>

## 1. Propositional soundness, induction and reflection

Propositional soundness requires $T(\sigma)$ whenever $\sigma$ has an internal propositional proof with no premises. Its Boolean atoms are arithmetic sentences. Propositional reflection permits an internally finite list of premises, all true in $T$. Write these principles as $\mathsf{PropSnd}$ and $\mathsf{PropRef}$.

<a id="thm-1-1"></a>

**Theorem 1.1 (Numeral witnesses).** The following are deductive equivalences in the language with the original predicate $T$:
$$
\begin{aligned}
 \mathcal C_{\mathsf n}^{\mathrm{ty}}+\mathsf{PropSnd}
   &\equiv \mathcal C_{\mathsf n}^{\mathrm{ty}}+I\Delta_0(T), &&\text{(1)}\\
 \mathcal C_{\mathsf n}+\mathsf{PropSnd}
   &\equiv \mathcal C_{\mathsf n}+I\Delta_0(T_{\mathrm s}), &&\text{(2)}\\
 \mathcal C_{\mathsf n}^{\mathrm{nv},\mathrm{ty}}+\mathsf{PropSnd}
   &\equiv \mathcal C_{\mathsf n}^{\mathrm{nv},\mathrm{ty}}+I\Delta_0(T), &&\text{(3)}\\
 \mathcal C_{\mathsf n}^{\mathrm{nv}}+\mathsf{PropSnd}
   &\equiv \mathcal C_{\mathsf n}^{\mathrm{nv}}+I\Delta_0(T_{\mathrm s}). &&\text{(4)}
\end{aligned}
$$

<a id="prop-1-2"></a>

**Proposition 1.2 (Outer disjunction).** There is an arithmetic sentence-code function $D$, provably total in PA, such that $\mathcal C_{\mathsf n}+\mathsf{PropSnd}$ proves, for every internal list $\sigma=(\varphi_i)_{i<b}$ of sentences,
$$
 T(D(\sigma))\ \longleftrightarrow\ \exists i<b\,T(\varphi_i).
$$
The empty list is sent to a fixed false sentence. The function $D$ constructs the selector formula used for this equivalence.

### Closed-term witnesses

Let $L(\vec s,r)$ be the code of the left-associated conjunction
$(s_0=r)\land\cdots\land(s_{m-1}=r)$, where $\vec s$ is an internal list of closed terms of length $m>0$ and $r$ is closed. The principle $A_=$ asserts
$$
 \bigl[\forall i<m\ \operatorname{val}(s_i)=\operatorname{val}(r)\bigr]
 \ \longrightarrow\ T(L(\vec s,r)).
$$
The principle $R_=$ asserts
$$
 T(L(\vec s,r))\ \longleftrightarrow\ T(L(\vec s',r'))
$$
when the two lists have the same positive length, corresponding left terms have equal values, and $\operatorname{val}(r)=\operatorname{val}(r')$.

<a id="thm-1-3"></a>

**Theorem 1.3 (Equality conjunctions).** With full quantifier clauses,
$$
\begin{aligned}
 \mathcal C_{\mathsf c}^{\mathrm{ty}}+\mathsf{PropSnd}+A_=
 &\equiv \mathcal C_{\mathsf c}^{\mathrm{ty}}+\mathsf{PropSnd}+R_=\\
 &\equiv \mathcal C_{0,\mathsf c}.
\end{aligned}
$$
With nonvacuous quantifier clauses,
$$
\begin{aligned}
 \mathcal C_{\mathsf c}^{\mathrm{nv},\mathrm{ty}}+\mathsf{PropSnd}+A_=
 &\equiv \mathcal C_{\mathsf c}^{\mathrm{nv},\mathrm{ty}}+\mathsf{PropSnd}+R_=\\
 &\equiv \mathcal C_{\mathsf c}^{\mathrm{nv},\mathrm{ty}}+I\Delta_0(T).
\end{aligned}
$$

<a id="open-1-4"></a>

**Open questions 1.4 (Bare closed-term soundness).** For
$\mathcal U=\mathcal C_{\mathsf c}^{\mathrm{ty}}+\mathsf{PropSnd}$, is
$$
 \mathcal U\vdash\mathsf{PropRef}\,?
$$
Is $\mathcal U$ arithmetically conservative over PA? Here the witnesses are all closed terms, and neither REG nor truth induction is assumed.

### Other witness classes

Assignment soundness, written $\mathsf{AS}$, requires $T(\sigma)$ for every internal arithmetic sentence whose Boolean skeleton is true under every internal Boolean assignment.

<a id="thm-1-5"></a>

**Theorem 1.5 (Uniquely named iterates).** Let $W$ be a parameter-free arithmetic witness class. Suppose PA proves its closed-term and coverage conditions,
$$
 \forall t\,(W(t)\to\operatorname{ClTerm}(t)),
 \qquad
 \forall a\,\exists t\,(W(t)\land\operatorname{val}(t)=a),
$$
and the following uniform choice condition. For each internal $b>0$, an arithmetic function, provably total and single-valued in PA, chooses a term context $C$, a closed seed $u$ and a coded sequence $e$ such that the literal iterates
$t_0=u$, $t_{i+1}=C[t_i/x_0]$ satisfy
$$
\begin{aligned}
 &\operatorname{OnlyVar}_0(C)\land\operatorname{ClTerm}(u),\\
 &\operatorname{val}(t_b)\ne\operatorname{val}(t_{b+b!}),\\
 &\forall i<b\,
 \bigl(W(t_i)\land\operatorname{val}(t_i)=e_i
 \land\forall w\,[(W(w)\land\operatorname{val}(w)=e_i)\to w=t_i]\bigr).
\end{aligned}
$$
Then
$$
 \mathcal C_W^{\mathrm{ty}}+\mathsf{AS}
 \ \equiv\ \mathcal C_W^{\mathrm{ty}}+I\Delta_0(T).
$$
The quantifier clauses are full, and REG is not assumed. Equality $w=t_i$ is equality of term codes; the uniqueness condition concerns the displayed values $e_i$.

Explicitly, the choice function may be given by a fixed arithmetic graph $G(c,b)$ satisfying
$\mathrm{PA}\vdash\forall b\,\exists!c\,G(c,b)$, with $c=\langle C,\langle u,e\rangle\rangle$. PA proves that $0<b\land G(c,b)$ implies the three displayed conditions. The iterates are formed without simplifying terms; iteration, factorial and indexing are represented by their arithmetic graphs.

<a id="cor-1-6"></a>

**Corollary 1.6 (Horner numerals).** For each standard radix $k>1$, the typed compositional theory with literal Horner witnesses satisfies
$$
 \mathcal C_{H_k}^{\mathrm{ty}}+\mathsf{AS}
 \ \equiv\ \mathcal C_{H_k}^{\mathrm{ty}}+I\Delta_0(T),
$$
with full quantifier clauses and no REG.

The witnesses are $H_k(n)$ for all internal $n$, where
$$
 H_k(n)=\bar n\quad(n<k),\qquad
 H_k(qk+d)=(H_k(q)\cdot\bar k)+\bar d
 \quad(q>0,\ 0\le d<k).
$$
The final addition remains when $d=0$. In Theorem 1.5 take
$C(x_0)=(x_0\cdot\bar k)+0$, $u=\bar1$, and $e_i=k^i$.

### Reflection for the original predicate

Let $\operatorname{Prf}_{\mathrm{PA}}(d,p)$ be the fixed internal PA proof predicate used here. Write $\operatorname{cl}(p,a)$ for its arithmetic decoding followed by literal numeral closure at the internal assignment $a$. This specifies the sentence code to which $T$ is applied.

<a id="thm-1-7"></a>

**Theorem 1.7 (Global PA reflection).** Every
$(M,T)\models\mathcal C_{0,\mathsf n}$ satisfies
$$
 \forall d,p,a\,
 \bigl(\operatorname{Prf}_{\mathrm{PA}}(d,p)
       \to T(\operatorname{cl}(p,a))\bigr).
$$
At the zero assignment, the displayed reflection principle is a single provable sentence of $\mathcal C_{0,\mathsf n}$.

<a id="thm-1-8"></a>

**Theorem 1.8 (Internal finite extensions).** Let
$(M,T)\models\mathcal C_{0,\mathsf n}$, and let $k$ code an internally finite list of additional arithmetic axioms $\alpha_i$. If
$$
 \forall i<\operatorname{lh}(k)\,\forall a\,
 T(\operatorname{cl}(\alpha_i,a)),
$$
then
$$
 \forall d,p,a\,
 \bigl(\operatorname{Prf}_{\mathrm{PA}+k}(d,p)
       \to T(\operatorname{cl}(p,a))\bigr).
$$
If all $\alpha_i$ are sentences, the hypothesis reduces to
$\forall i<\operatorname{lh}(k)\,T(\operatorname{cl}(\alpha_i,0))$.
Both $k$ and $d$ may have nonstandard length.

<a id="cor-1-9"></a>

**Corollary 1.9 (Arithmetic nonconservativity).**
$$
\begin{aligned}
 \mathcal C_{\mathsf n}+\mathsf{PropSnd}
     &\vdash\operatorname{Con}(\mathrm{PA}),\\
 \mathrm{CT}_{0,\mathsf c}
     &\vdash\operatorname{Con}(\mathrm{PA}).
\end{aligned}
$$
The first theory has full numeral clauses and assumes neither typing nor REG. The second is the typed five-connective closed-term theory of Section 2, again without REG. Both are arithmetically nonconservative over PA. The consistency sentence uses the fixed proof predicate of Theorem 1.7.

<a id="results-2"></a>

## 2. Witness classes and arithmetic consequences over PA

For typed compositional truth over PA, a parameter-free definition can change the witness class and impose regularity on the resulting predicate. Bounded truth induction is preserved by the same definitions.

Use the five primitive constructors $\neg,\land,\lor,\exists,\forall$. Let
$\mathrm{CT}^{-}_W$ be the typed compositional theory for $W$ and
$\mathrm{CT}_{0,W}=\mathrm{CT}^{-}_W+I\Delta_0(T)$. REG permits internally many simultaneous substitutions for distinct variables by closed terms of matching values, whenever both resulting codes are sentences. The substituted terms can be any closed terms.

<a id="thm-2-1"></a>

**Theorem 2.1 (Changing witnesses).** Fix parameter-free arithmetic formulas $A,B$ such that PA proves
$$
\begin{aligned}
 &\forall t\,(A(t)\to\operatorname{ClTerm}(t)),\\
 &\forall a\,\exists t\,(A(t)\land\operatorname{val}(t)=a),\\
 &\forall t\,(B(t)\to\operatorname{ClTerm}(t)).
\end{aligned}
$$
There are fixed parameter-free truth-language formulas $P_B,P_B^*$ for which, for every truth-language sentence $\varphi$,
$$
\begin{array}{rcll}
 \mathrm{CT}^{-}_B\vdash\varphi
 &\Longrightarrow&\mathrm{CT}^{-}_A\vdash\varphi[P_B/T], &(1)\\
 \mathrm{CT}^{-}_B+\mathrm{REG}\vdash\varphi
 &\Longrightarrow&\mathrm{CT}^{-}_A\vdash\varphi[P_B^*/T], &(2)\\
 \mathrm{CT}_{0,B}\vdash\varphi
 &\Longrightarrow&\mathrm{CT}_{0,A}\vdash\varphi[P_B/T], &(3)\\
 \mathrm{CT}_{0,B}+\mathrm{REG}\vdash\varphi
 &\Longrightarrow&\mathrm{CT}_{0,A}\vdash\varphi[P_B^*/T]. &(4)
\end{array}
$$
Here $\varphi[P/T]$ is capture-avoiding replacement of $T$ by $P$. All four translations fix arithmetic sentences. The source class $A$ covers every value; the target class $B$ is required only to consist of closed terms. In (2) and (4), regularity belongs to the defined predicate.

<a id="cor-2-2"></a>

**Corollary 2.2 (Numeral and closed-term arithmetic consequences).** For
$\varepsilon,\delta\in\{0,1\}$ and every arithmetic sentence $\theta$,
$$
 \mathrm{CT}_{0,\mathsf n}+\varepsilon\mathrm{REG}\vdash\theta
 \quad\Longleftrightarrow\quad
 \mathrm{CT}_{0,\mathsf c}+\delta\mathrm{REG}\vdash\theta.
$$
Both theories are typed and have full quantifier clauses. Thus the equality of arithmetic consequences holds with REG on neither side, on the numeral side only, on the closed-term side only, or on both sides.

<a id="thm-2-3"></a>

**Theorem 2.3 (Truth and binary satisfaction over PA).** Let $\mathrm{CS}^{\mathrm{ty}}$ be PA with a binary compositional satisfaction predicate $D(p,a)$, false on illegal pairs. A legal assignment code lists the values of exactly the free variables of $p$, in increasing variable order.

For every parameter-free arithmetic witness class $W$ whose closedness and coverage are provable in PA, there is a parameter-free interpretation
$$
 \mathrm{CT}^{-}_W\ \triangleright\ \mathrm{CS}^{\mathrm{ty}}.
$$
For every parameter-free arithmetic class $W$ whose closedness is provable in PA, there is a parameter-free interpretation
$$
 \mathrm{CS}^{\mathrm{ty}}\ \triangleright\ \mathrm{CT}^{-}_W.
$$
The symbol $\triangleright$ points from the interpreting theory to the interpreted theory. These interpretations fix arithmetic. In particular, typed numeral truth, typed closed-term truth and typed binary satisfaction mutually interpret one another over PA. The satisfaction language has an actual binary predicate.

### Defining the target predicates

Let $\tau$ expand $\lor,\exists$ into the $\neg,\land,\forall$ syntax, and let $\iota$ embed the three-symbol syntax into the five-symbol syntax. For a three-symbol sentence code $p$, take its logical tree, retaining the constructors but omitting the terms in equations and the names of bound variables. A formula $F_\lambda(x)$ is generated from each tree $\lambda$, with
$$
 F_\lambda(x)=\exists y\,(y=x\land G_\lambda(y)).
$$
At a leaf, $G_\lambda$ tests whether $y$ is a true closed equation. At a Boolean node it reads the child codes through their arithmetic graphs and uses the corresponding Boolean operation. A child with subtree $\kappa$ has the form
$\exists z\,(L(y,z)\land F_\kappa(z))$, where $L$ is its child graph.
At a universal node the body is
$\forall w\,\forall z\,(J_B(y,w,z)\to F_\kappa(z))$, where
$$
 J_B(y,w,z)\ \longleftrightarrow\
 \exists v\,\exists q\,
 \bigl(y=\ulcorner\forall v\,q\urcorner\land B(w)\land z=q[w/v]\bigr).
$$
Substitution and equality between codes are literal.

Let $H_B(p)$ substitute the numeral for $p$ into the free slot of the generated formula. The normalized version $H_B^*(p)$ substitutes $N(p)$ and replaces $z=q[w/v]$ in the instance graph by $z=N(q[w/v])$. Here $N$ replaces every maximal variable-free term by the successor numeral for its value, leaving the logical tree unchanged. The two definitions in Theorem 2.1 are
$$
\begin{aligned}
 E_T(s)&=\operatorname{Sent}_3(s)\land T(\iota(s)),\\
 P_B(e)&=\operatorname{Sent}_5(e)\land E_T(H_B(\tau(e))),\\
 P_B^*(e)&=\operatorname{Sent}_5(e)\land E_T(H_B^*(\tau(e))).
\end{aligned}
$$
The formula generation and all code operations are internal to PA.

<a id="results-3"></a>

## 3. Truth and satisfaction over EA

Numeral truth, closed-term truth and binary satisfaction also admit parameter-free definitions from one another over EA, on a fixed arithmetic structure.

Write $\mathrm{CT}_{\mathsf n}(M,T)$ and $\mathrm{CT}_{\mathsf c}(M,T)$ for typed compositional truth with the two witness conventions in an EA model $M$, and $\mathrm{CS}(M,D)$ for typed binary satisfaction. All three use full Boolean and quantifier clauses, including vacuous binders; none assumes REG or truth induction. A legal pair $(p,a)$ consists of a formula word and a code for the values of exactly its free names, in increasing order.

<a id="thm-3-1"></a>

**Theorem 3.1 (Conversions on the same arithmetic structure).** There are fixed parameter-free definitions $R_b,S,P_b$, for $b\in\{\mathsf n,\mathsf c\}$, such that every $M\models\mathrm{EA}$ satisfies the following, for either $a,b\in\{\mathsf n,\mathsf c\}$:
$$
\begin{aligned}
 \mathrm{CT}_a(M,T)&\ \Longrightarrow\
       \mathrm{CT}_b(M,R_b(T)), &(1)\\
 \mathrm{CT}_a(M,T)&\ \Longrightarrow\
       \mathrm{CS}(M,S(T)), &(2)\\
 \mathrm{CS}(M,D)&\ \Longrightarrow\
       \mathrm{CT}_b(M,P_b(D)). &(3)
\end{aligned}
$$
Consequently, on each fixed $M$,
$$
 \exists T\,\mathrm{CT}_{\mathsf n}(M,T)
 \ \Longleftrightarrow\
 \exists T\,\mathrm{CT}_{\mathsf c}(M,T)
 \ \Longleftrightarrow\
 \exists D\,\mathrm{CS}(M,D).
$$

<a id="prop-3-2"></a>

**Proposition 3.2 (Typed satisfaction).** Legal assignment codes are exactly the restrictions of dense environments to the free names of a formula. Every binary relation satisfying the six compositional clauses on legal pairs has a unique typed extension of its restriction to those pairs:
$$
 D^{\mathrm{ty}}(p,a)=\operatorname{Legal}(p,a)\land D(p,a).
$$

### The defining formulas

For a sentence word $s$, let $F_b(s)$ be the one-free-name arithmetic formula generated by inserting at each logical node a fixed template for the original syntax code: closed-term equality at a leaf, an immediate-child graph at a Boolean node, and the $b$-witness instance graph at a quantifier. The function $F_b$ is undefined on nonsentences. The generation and instance operations have elementary bounds in EA.

Writing $\operatorname{cl}_{\mathsf n}(p,a)$ for simultaneous literal numeral closure, define
$$
\begin{aligned}
 R_b(T)(s)&=T(F_b(s)[\bar s/x_0]),\\
 C(T)(p,a)&=T(\operatorname{cl}_{\mathsf n}(p,a)),\\
 S(T)(p,a)&=R_{\mathsf n}(T)(\operatorname{cl}_{\mathsf n}(p,a)),\\
 P_b(D)(s)&=D(F_b(s),\langle s\rangle).
\end{aligned}
$$
The first and fourth predicates are false when $F_b(s)$ is undefined; the second and third are false on illegal pairs. The term $\bar s$ is the literal numeral for the input code, and $\langle s\rangle$ is the singleton assignment to the generated formula's argument slot.

<a id="prop-3-3"></a>

**Proposition 3.3 (Comparison of the definitions).** For every
$M\models\mathrm{EA}$, every unary predicate $T\subseteq M$ and either target convention $b$,
$$
 P_b(C(T))=R_b(T),
 \qquad
 P_b(S(T))=R_b(R_{\mathsf n}(T)).
$$
Both are equalities of predicates on all of $M$, including nonsentence inputs. They require no compositional axioms for $T$.

<a id="results-4"></a>

## 4. Idempotent transformations and rigidity

Let $E_\varepsilon$ be PA with compositional truth for the primitive
$\neg,\land,\exists$ syntax, successor-numeral witnesses, simultaneous REG and
$I\Delta_0(T)$. The flag $\varepsilon\in\{0,1\}$ specifies whether typing is added.
For an arithmetic code transformation $\rho$, put
$$
 T^\rho(s)=T(\rho(s)),\qquad
 \operatorname{Rig}(\rho):=
 \forall s\,\bigl(\operatorname{Sent}(s)\to
       (T(s)\leftrightarrow T(\rho(s)))\bigr).
$$
The definition of $T^\rho$ uses the graph of $\rho$ in the same arithmetic structure.

<a id="thm-4-1"></a>

**Theorem 4.1 (An idempotent counterexample).** There is one standard
parameter-free primitive recursive program $\rho$, independent of
$\varepsilon$, with all the following properties.

1. PA proves totality and functionality of its graph and
   $$
   \begin{aligned}
    &\forall s\,
       (\operatorname{Sent}(s)\to\operatorname{Sent}(\rho(s))),\\
    &\forall s\,
       (\neg\operatorname{Sent}(s)\to\rho(s)=s),\\
    &\forall s\ \rho(\rho(s))=\rho(s).
   \end{aligned}
   $$
2. For every $M\models\mathrm{PA}$ and every external $n\in\mathbb N$,
   $\rho^M(\bar n^M)=\bar n^M$.
3. For either $\varepsilon$ and every truth-language sentence $\varphi$,
   $$
    E_\varepsilon\vdash\varphi
       \ \Longrightarrow\
    E_\varepsilon\vdash\varphi[T^\rho/T].
   $$
   On every model, this interpretation keeps the arithmetic structure:
   $$
    (M,T)\models E_\varepsilon
       \ \Longrightarrow\
    (M,T^\rho)\models E_\varepsilon.
   $$
4. There are a countable $M$, a predicate $U\subseteq M$ and an internal
   sentence code $e$ above every standard numeral such that
   $$
    (M,U),(M,U\circ\rho)\models E_0+E_1,\qquad
    U(e)\land\neg U(\rho(e)).
   $$
5. For both $\varepsilon$, $E_\varepsilon\nvdash\operatorname{Rig}(\rho)$.

### A family of transformations

Fix a primitive recursive program $f$. A *hit* is an internal $j$ with
$f(j)=1$. The construction below associates a fixed primitive recursive
transformation $\rho_f$ with $f$. Let
$$
 N_f:=\forall j\,f(j)\ne1,
$$
expressed through the arithmetic graph of the program. Write
$C_0^\forall=\mathcal C_{0,\mathsf n}$ for the typed numeral theory with
primitive $\neg,\land,\forall$, full quantifier clauses and bounded truth
induction, without REG.

<a id="prop-4-2"></a>

**Proposition 4.2 (Preservation for every test).** For every $f$, PA proves
that $\rho_f$ is total, single-valued, sentence-preserving, fixes nonsentences
and satisfies $\rho_f^2=\rho_f$. For either typing flag, it defines an
arithmetic-preserving interpretation of $E_\varepsilon$ in itself:
$$
\begin{aligned}
 E_\varepsilon\vdash\varphi
 &\ \Longrightarrow\
 E_\varepsilon\vdash\varphi[T^{\rho_f}/T],\\
 (M,U)\models E_\varepsilon
 &\ \Longrightarrow\
 (M,U\circ\rho_f)\models E_\varepsilon.
\end{aligned}
$$

<a id="thm-4-3"></a>

**Theorem 4.3 (Classification by one arithmetic test).** Assume
$f(n)\ne1$ for every standard $n$.

1. **Separation on a prescribed carrier.** For every fixed countable
   $M\models\mathrm{PA}$,
   $$
   \begin{aligned}
    &\exists U,e\,
      \bigl[(M,U),(M,U\circ\rho_f)\models E_0+E_1,\
       \operatorname{Sent}^M(e),\\
    &\hspace{40mm}e>\bar n^M\ (n\in\mathbb N),\
       U(e)\land\neg U(\rho_f(e))\bigr]\\
    &\qquad\Longleftrightarrow\
      \bigl[\exists V\ (M,V)\models C_0^\forall\bigr]
       \ \land\ \bigl[M\models\exists j\,f(j)=1\bigr].
   \end{aligned}
   $$
2. **Provable rigidity.** For each $\varepsilon$,
   $$
    E_\varepsilon\vdash\operatorname{Rig}(\rho_f)
       \quad\Longleftrightarrow\quad
    E_\varepsilon\vdash N_f.
   $$
3. **Existence of a counterexample.** The program $\rho_f$ has all five
   properties in Theorem 4.1 if and only if
   $$
    C_0^\forall\nvdash N_f.
   $$

<a id="thm-4-4"></a>

**Theorem 4.4 (The iterated-reflection transformation).** The fixed tagged
transformation $\rho_{\mathrm{ref}}$ whose test is the witnessed
contradiction test for the compact reflection progression of Proposition
8.3 has the five properties in Theorem 4.1. A source for its separating
pair is the marked model of Theorem 8.4.

<a id="transformation-code"></a>

### The code transformation

The following construction defines $\rho_f$. In the primitive-universal
syntax, search $0\le j\le s$ for a hit. Return $0$ if there is none and $p+1$
if $p$ is the least hit. If the search is inactive, or $s$ is not a sentence,
the preliminary transformation $\eta_f$ fixes $s$. Otherwise it forms the
internally finite disjunction, starting with $0\ne0$, over the canonical sign
tables $z<2^p$; bits at nonsentence positions are zero. The disjunct for $z$ is
$$
 B(p,z)\land
 \bigl[(S(p,z)\land H(p,z,s))\lor(\neg S(p,z)\land s)\bigr].
$$
Here formulas stand for their codes. The formula $B(p,z)$ conjoins the
positive or negative instances of sentences below $p$, starting with $0=0$
and skipping nonsentence positions. The formula $S(p,z)$ is the odd-parity
proof test $\operatorname{vectorSigma}(p,z,1)$, using the fixed PA proof
predicate and the signed prefix as additional axioms. The formula
$H(p,z,s)$ asserts the existence of an internally coded history from that
prefix to a table in which $s$ has positive sign. It is generated by the
fixed history construction with its descent bound. The table and formula
constructors are independent of $f$.

Tag the image by
$$
 g_f(t)=\eta_f(t)\land(\bar t=\bar t).
$$
For a sentence $s$ at which the search is active, let $r_f(s)=g_f(s)$ unless
$s$ is already exactly $g_f(t)$ for a sentence $t$, in which case $r_f(s)=s$.
In all other cases $r_f(s)=s$. The tag test decodes $t$ from the right
equality and compares $s$ with the entire reconstructed code.

Finally,
$$
 \rho_f=d\circ r_f\circ d,
$$
where $d$ is the primitive recursive involution between the
primitive-existential and primitive-universal codings. It fixes atomic
codes, commutes with conjunction, and translates a binder by negating the
binder and toggling the leading negation of the translated body. The
toggle pairs leading-negation lengths $2k$ and $2k+1$, so $d^2$ is literally
the identity. In Theorem 4.3(1) the separating sentence is
$e=d(\operatorname{vectorSigma}(p,z,1))$ for the least hit $p$ and a canonical
table $z$ chosen in the construction.

<a id="results-5"></a>

## 5. Definable elements and bounded relations

The ability of a DEF expansion to define uniform truth is determined by
the cofinality of the parameter-free definable elements.

For $M\models\mathrm{PA}$, a DEF expansion $(M,D)$ satisfies, for every
standard arithmetic template $\delta(x)$ with at most $x$ free,
$$
 D(\ulcorner\delta\urcorner,b)
 \quad\Longleftrightarrow\quad
 M\models\delta(b)\land\forall x\,(\delta(x)\to x=b).
$$
Other first coordinates of $D$ are unrestricted. Write
$\operatorname{Def}(M)$ for the parameter-free arithmetically definable elements of $M$.
Uniform truth and uniform satisfaction require, respectively,
$$
\begin{aligned}
 T(\ulcorner\varphi(\bar a)\urcorner)&\ \Longleftrightarrow\
          M\models\varphi(a),\\
 S(\ulcorner\varphi\urcorner,a)&\ \Longleftrightarrow\
          M\models\varphi(a),
\end{aligned}
$$
for every standard one-variable arithmetic template $\varphi$ and every
$a\in M$. Instances are formed inside $M$. The numeral constructor here
iterates the literal context $t+1$ from $0$.

<a id="thm-5-1"></a>

**Theorem 5.1 (Cofinality classification).** For every $M\models\mathrm{PA}$,
$$
\begin{aligned}
 &\text{every DEF expansion of }M\text{ defines uniform truth}\\
 &\hspace{15mm}\text{with a finite tuple of parameters}\\
 &\qquad\Longleftrightarrow\
   \forall a\in M\,\exists b\in\operatorname{Def}(M)\ (a\le b).
\end{aligned}
$$

<a id="cor-5-2"></a>

**Corollary 5.2 (A uniform parameter-free definition).** There is one
standard parameter-free formula $\theta(e)$ in the language with $D$ such
that, for every $M\models\mathrm{PA}$ with cofinal $\operatorname{Def}(M)$
and every DEF expansion $(M,D)$, the predicate defined by $\theta$ is uniform
truth.

<a id="prop-5-3"></a>

**Proposition 5.3 (Failure with arbitrary finite parameters).** If
$\operatorname{Def}(M)$ is not cofinal, let $D_{\min}$ consist of exactly the
pairs required by the DEF scheme. There is $c\in M$ such that
$$
 D_{\min}\subseteq[0,c)\times[0,c).
$$
No formula in $(M,D_{\min})$, with any standard finite tuple of parameters
from $M$, defines uniform truth.

<a id="thm-5-4"></a>

**Theorem 5.4 (A nonprime example).** There is a model $M\models\mathrm{PA}$
for which every DEF expansion defines uniform truth, but which is not
prime in its complete theory. More precisely, there is $N\equiv M$ into
which $M$ has no elementary embedding.

<a id="prop-5-5"></a>

**Proposition 5.5 (Uniform truth and satisfaction).** In any DEF-language
expansion of $M\models\mathrm{PA}$, at each fixed standard finite parameter
assignment $\vec b$,
$$
 \text{uniform truth is definable over }\vec b
 \quad\Longleftrightarrow\quad
 \text{uniform satisfaction is definable over }\vec b.
$$

### Arbitrary bounded relation expansions

Let $\mathcal M=(M,(R_i)_{i\in I})$, where $M\models\mathrm{PA}$ and each
$R_i$ is contained in a bounded box. The bounds may depend on $i$. The
relations can be external, and no induction in the expanded language is
assumed.

<a id="prop-5-6"></a>

**Proposition 5.6 (Bounded factorization).** Fix a standard formula
$\psi(\vec x,\vec b)$ of this expansion, a finite tuple $\vec b$ of
parameters from $M$, and an arithmetically definable tuple of inputs $\vec a(e)$.
There are an arithmetically definable function $f:M\to M$ with bounded
range and an external set $U\subseteq M$ such that
$$
 \mathcal M\models\psi(\vec a(e),\vec b)
 \quad\Longleftrightarrow\quad f(e)\in U
 \qquad(e\in M).
$$

<a id="thm-5-7"></a>

**Theorem 5.7 (Undefinability from bounded relations).** For every external
assignment $q$ of elements of $M$ to standard one-variable arithmetic
templates, no formula $\theta(u,a,\vec b)$ of the expansion, with a finite
parameter tuple $\vec b$, satisfies
$$
 \mathcal M\models\theta(q(\varphi),a,\vec b)
 \quad\Longleftrightarrow\quad M\models\varphi(a)
$$
for all standard $\varphi$ and all $a\in M$. In particular, $\mathcal M$
does not define uniform satisfaction with parameters.

<a id="results-6"></a>

## 6. Primitive recursive conversion of internal proofs

Two PA axiom predicates on the same formula and derivation codes may
require a genuine transformation of proof codes. The transformations below
preserve the conclusion and every additional axiom.

Fix the common coding of formula and derivation trees. Let $P_u$ use the
unbounded gap axiom “if $x<y$, there exists $z$ with $x+z=y$,” and let $P_b$
bound that existential witness by $y$. All other axiom clauses agree.
Write $\operatorname{Der}_u(d,\Gamma;k)$ and
$\operatorname{Der}_b(d,\Gamma;k)$ for acceptance of a derivation of
end-sequent $\Gamma$ with additional axiom list $k$.

<a id="thm-6-1"></a>

**Theorem 6.1 (Uniform proof conversion).** There are fixed primitive
recursive functions $c_{ub},c_{bu}$ whose arithmetic graphs are provably
total and single-valued in $I\Sigma_1$, and for which $I\Sigma_1$ proves
$$
\begin{aligned}
 \operatorname{Der}_u(d,\Gamma;k)
    &\ \longrightarrow\ \operatorname{Der}_b(c_{ub}(d),\Gamma;k),\\
 \operatorname{Der}_b(d,\Gamma;k)
    &\ \longrightarrow\ \operatorname{Der}_u(c_{bu}(d),\Gamma;k).
\end{aligned}
$$
The same internal list $k$ occurs on both sides. The assertions hold in
every model of $I\Sigma_1$, including for nonstandard derivations and
nonstandard finite axiom lists.

<a id="prop-6-2"></a>

**Proposition 6.2 (The identity does not convert proofs).** In every model
of $I\Sigma_1$, the one-node derivation citing the unbounded gap axiom is
accepted by $P_u$ and rejected by $P_b$.

The conversion replaces each use of the exceptional axiom by a fixed
derivation in the other presentation. The general primitive recursive
replacement function takes three inputs: the axiom label, its replacement
derivation and the original derivation.

<a id="results-7"></a>

## 7. Local coding, substitution and disquotation

### Bounded induction for arbitrary predicates

<a id="thm-7-1"></a>

**Theorem 7.1 (Local coding).** For every $M\models\mathrm{PA}$ and every
external unary predicate $P\subseteq M$,
$$
\begin{aligned}
 (M,P)\models I\Delta_0(P)
 &\ \Longleftrightarrow\
 \forall b\in M\,\exists d\in M\,\forall i<b\,
       (\operatorname{Bit}(d,i)=1\leftrightarrow P(i))\\
 &\ \Longleftrightarrow\
 \forall b\in M\,\exists!d<2^b\,\forall i<b\,
       (\operatorname{Bit}(d,i)=1\leftrightarrow P(i)).
\end{aligned}
$$
Induction ranges over standard bounded formula templates with arbitrary
parameters from $M$.

### Simultaneous substitution over EA

Fix $M\models\mathrm{EA}$. A word of bit-length $\ell$ with payload
$x<2^\ell$ has code $2^\ell+x$. The empty word has code $1$. Write
$\ell(p)=\lfloor\log_2 p\rfloor$ for the length of a positive word code.
A total map $r:M\to M$ is *locally $\Delta_0$* if, for every $A\in M$,
its graph on $x,y\le A$ agrees with a bounded arithmetic formula with
parameters, and there is $Y\in M$ such that $r(x)\le Y$ for all $x\le A$.
The formula and its parameters may depend on $A$.

<a id="thm-7-2"></a>

**Theorem 7.2 (Substitution with elementary bounds).** Let $p$ be a
completely parsed term or formula word with internal token count $n$, and
let $r$ be locally $\Delta_0$. Suppose $W\ge\ell(p)+1$ and, for every free
name $y$ of $p$,
$$
 r(y)\le2^W,\qquad
 r(y)=0\ \text{or }r(y)\text{ is a closed-term word}.
$$
Let $A_W(p,r)$ simultaneously replace each free name $y$ with nonzero
entry by $r(y)$, leaving entries with value $0$ unchanged. Then
$A_W(p,r)$ parses as the same sort as $p$, and
$$
\begin{aligned}
 \ell(A_W(p,r))&\le nW,& A_W(p,r)&\le2^{nW},\\
 \operatorname{FV}(A_W(p,r))
     &\subseteq\{y\in\operatorname{FV}(p):r(y)=0\}.
\end{aligned}
$$
If every free name receives a closed-term word, the result is closed.
The number $0$ denotes “leave unchanged”; the numeral zero has a different
word code.

<a id="prop-7-3"></a>

**Proposition 7.3 (Fusion of substitutions).** Under the hypotheses of
Theorem 7.2, suppose $r(x)=0$ whenever $x$ is free in $p$. Let $u>0$ be a
word, let $B\ge\ell(p)+1$, and let $q$ be locally $\Delta_0$ with, on the
free names of $p$,
$$
 q(y)=
 \begin{cases}
  u,&y=x,\\
  r(y),&y\ne x,
 \end{cases}
 \qquad q(y)\le2^B.
$$
Then literal replacement of the remaining free occurrences of $x$ gives
the word identity
$$
 A_W(p,r)[u/x]=A_B(p,q).
$$
The identity holds for arbitrary positive words $u$; the parsing conclusion
of Theorem 7.2 applies when $u$ is a closed-term word.

### Disquotation under surjective updates

Let $e$ range over environments, let $r(e,x)\in M$ be the value at name
$x$, and let $u(e,x,w)$ update $x$ using a witness $w$. Let $R(p,e)$ satisfy
the equality, Boolean and quantifier clauses on well-formed words, with
quantifiers ranging over $w$. Term evaluation reads variables by $r$ and
obeys the arithmetic equations.

For a standard arithmetic template $\varphi$ with $n$ argument slots and no additional free names, a
standard list $v$ of names and a standard fresh-name threshold $f$ with
$v_i<f$, write $\operatorname{code}(\varphi,v,f)$ for the named-variable
translation specified below. Repeated entries in $v$ are permitted.

<a id="thm-7-4"></a>

**Theorem 7.4 (Surjective-update disquotation).** Suppose $M\models\mathrm{EA}$
and, for every $e,x$,
$$
 \{r(u(e,x,w),x):w\}=M,\qquad
 r(u(e,x,w),y)=r(e,y)\quad(y\ne x).
$$
Then for every standard $\varphi,v,f$ as above and every environment $e$,
$$
 R(\operatorname{code}(\varphi,v,f),e)
 \quad\Longleftrightarrow\quad
 M\models\varphi[(r(e,v_i))_{i<n}].
$$
The surjection may depend on the old environment and need not be injective.
Environments and their values range over the whole model. The induction
in this result is on the external standard template.

The translation is a prefix word in
$0,S,+,\times,=,\neg,\land,\lor,\exists,\forall$. It sends argument slot $i$
to $v_i$, sends $1$ to $S0$, preserves addition, multiplication and equality,
and uses $0=0$ and its negation for the truth constants. The template grammar
has positive and negated atomic relations, conjunction, disjunction and
quantifiers. At a quantifier, the newly bound slot is assigned the current
fresh name $f$, placed at the front of the body's slot list; the new
threshold is $f+1$. An atom $t<u$ is translated as
$\exists x_f\,S(t'+x_f)=u'$, and a negated atom by negation of that word.
Boolean branches use the same threshold, with separate binder scopes.

<a id="results-8"></a>

## 8. Reflection, elementary chains and partial satisfaction

### Finite reflection iterates

Let
$$
 A_0=\mathrm{PA},\qquad
 A_{n+1}=A_n\cup\operatorname{RFN}(A_n),\qquad
 A_\omega=\bigcup_{n\in\mathbb N}A_n,
$$
where $\operatorname{RFN}$ is full uniform arithmetic reflection and the
stage index $n$ is external. Write $\mathcal K$ for the countable models
with a typed numeral-compositional truth predicate, simultaneous REG and
bounded truth induction, together with codes for all bounded initial
segments of the predicate.

<a id="thm-8-1"></a>

**Theorem 8.1 (Models from iterated reflection).** For every
$M\models A_\omega$, there is $(N,T)\in\mathcal K$ such that
$$
 M\equiv_{\mathrm{ar}}N.
$$

<a id="cor-8-2"></a>

**Corollary 8.2 (Arithmetic upper bound).** For every arithmetic sentence
$\theta$,
$$
 \bigl[\forall(N,T)\in\mathcal K\ \ N\models\theta\bigr]
 \ \Longrightarrow\ A_\omega\vdash\theta.
$$

For the consistency test, fix the compact axiom numbering of the finite
reflection stages. It starts with the compact PA axiom predicate and adds
full uniform reflection at each successor. Let $E(b,p)$ be the bounded
verifier of a tuple $b=\langle n,c,t,w\rangle$: $t$ records the literal
construction of the $\Sigma_1$ formula with code $c$ defining the stage-$n$ axiom predicate,
and $w$ certifies a PA proof of that formula's numeral instance at $p$.
Put
$$
 V_0=\top,\qquad V_{b+1}=\top\land V_b,\qquad
 A_*:=\{\sigma\land V_b:\mathbb N\models E(b,\ulcorner\sigma\urcorner)\}.
$$
Here $\sigma$ and $b$ range over standard sentences and numbers in the
axiom set. Internal axiom recognition interprets the same verifier in
the arithmetic model.

<a id="prop-8-3"></a>

**Proposition 8.3 (Compact progression and consistency test).** The fixed
compact presentation $A_*$ of this progression has the same arithmetic
theorems as $A_\omega$:
$$
 A_*\vdash\theta\quad\Longleftrightarrow\quad A_\omega\vdash\theta
 \qquad(\theta\text{ arithmetic}).
$$
Let $h(b)$ be its arithmetic contradiction test: $b$ codes a pair consisting
of a proof of contradiction and its verification witness. For the
corresponding witnessed proof predicate,
$$
 I\Sigma_1\vdash
 \bigl(\forall b\,\neg h(b)\bigr)
       \leftrightarrow\operatorname{Con}(A_*).
$$

<a id="thm-8-4"></a>

**Theorem 8.4 (A nonstandard contradiction proof).** There are
$(M,T)\in\mathcal K$ and $b\in M$ such that
$$
\begin{aligned}
 M&\models A_\omega,\\
 M&\models h(b)\land\forall y<b\,\neg h(y),\\
 b&>\bar n^M\qquad(n\in\mathbb N).
\end{aligned}
$$
The predicate $T$ also reflects internal PA proofs of sentences.

### Initiality in elementary chains

Let
$$
 M_0\xrightarrow{i_{0,1}}M_1\xrightarrow{i_{1,2}}M_2\longrightarrow\cdots
$$
be an elementary chain in any first-order language, indexed by the external
natural numbers, with direct limit $M_\infty$ and canonical maps $j_n$.
Fix a family $\mathcal R$ of binary formula operators $R(y,x)$.
An elementary embedding $i:M\to N$ is $\mathcal R$-initial if
$$
 N\models R(y,i(x))\ \Longrightarrow\ y\in i[M]
 \quad(R\in\mathcal R,\ x\in M,\ y\in N).
$$

<a id="thm-8-5"></a>

**Theorem 8.5 (Initial elementary limits).**
$$
\begin{aligned}
 &\forall n\ \ i_{n,n+1}\text{ is }\mathcal R\text{-initial}\\
 &\qquad\Longleftrightarrow\
 \forall n\ \ j_n:M_n\to M_\infty\text{ is }\mathcal R\text{-initial}.
\end{aligned}
$$
For a fixed $n$, if $j_n$ is $\mathcal R$-initial, then
$i_{n,m}$ is $\mathcal R$-initial for every $m\ge n$. There are no
restrictions on the sizes of the stages or an arithmetic base theory.

<a id="cor-8-6"></a>

**Corollary 8.6 (Elementary end extensions).** If every successor of an
arithmetic elementary chain is an end extension of its predecessor, then
its direct limit is an elementary end extension of every stage.

### Partial satisfaction at internal ranks

Fix $M\models\mathrm{PA}$. For an internal semisentence $p$ of arity $n$,
the specified prenex transformation produces a $\Sigma$-side quantifier
prefix $v$ and a bounded matrix $m$. Read the prefix from the outside in,
with $0$ for $\exists$ and $1$ for $\forall$. If $b(v)$ counts maximal
constant blocks and $b(\varnothing)=0$, put
$$
 \sigma\operatorname{rank}(v)=
 b(v)+\mathbf1_{\,v\ne\varnothing,\ v_0=1}.
$$
Let $\mathcal D_a$ consist of the semisentences whose compiled prefix has
$\sigma\operatorname{rank}\le a$. A nonempty universal-first prefix
therefore counts an additional initial existential block.

<a id="thm-8-7"></a>

**Theorem 8.7 (Internal partial satisfaction).** For every $a\in M$ there
is an internal two-place arithmetic formula code
$\mathrm{Sat}_a(x,e)$ with the following properties.

1. If $p\in\mathcal D_a$ has arity $n$, let $p^{\mathrm{open}}$ replace its
   slots with the corresponding free names, and let $A_n$ be the arithmetic
   tuple term for those names. There is an internal PA proof, accepted in
   $M$, of the code of
   $$
    p^{\mathrm{open}}\ \longleftrightarrow\
    \exists e\,\bigl(\operatorname{Decode}(e,A_n)
                  \land\mathrm{Sat}_a(\bar p,e)\bigr).
   $$
2. If $p\in\mathcal D_a$ is a sentence, there is an internal PA proof,
   accepted in $M$, of the code of
   $$
    p\ \longleftrightarrow\ \mathrm{Sat}_a(\bar p,\bar0).
   $$

The indices $a,n$, the code $p$ and these proof codes may all be nonstandard.
Here $\operatorname{Decode}$ specifies the assignment decoded from the
tuple, and the displayed formulas are formed by the internal code
operations.

The formula $\mathrm{Sat}_a$ first checks the compiled-prefix rank at arity
$\operatorname{lh}(e)$, then obtains the prefix and bounded matrix and
applies a block satisfaction formula to them and $e$. At an empty prefix
this is bounded satisfaction. The alternating existential and universal
block clauses are generated by internal recursion up to $a$. The
ingredients are fixed standard arithmetic formulas for the prenex graph,
bounded satisfaction and block transitions; the resulting formula code
may have nonstandard complexity.

<a id="results-a"></a>

## Appendix A. Quantifier conventions

Compositional truth evaluates internally coded arithmetic sentences. Let $W$ be the set of closed-term codes admitted as witnesses in the model. For a formula $\varphi(x)$ with at most $x$ free, write $\varphi[t/x]$ for literal substitution of the term coded by $t$. In the full quantifier clauses,
$$
\begin{aligned}
 T(\ulcorner\exists x\,\varphi\urcorner)
 &\;\Longleftrightarrow\; \exists t\in W\ T(\ulcorner\varphi[t/x]\urcorner),\\
 T(\ulcorner\forall x\,\varphi\urcorner)
 &\;\Longleftrightarrow\; \forall t\in W\ T(\ulcorner\varphi[t/x]\urcorner).
\end{aligned}
$$

<a id="results-b"></a>

## Appendix B. Sources and formal proofs

This index gives the Lean declarations for the numbered results in §§1–8. Module links are relative to the distribution root. The two source directories use Lean 4.24 and 4.36, respectively, with their own arithmetic codings. The [API guide](release-v0.1/guide/API.md) gives examples, and the [v0.1.1 reproduction guide](release-v0.1/guide/PAPERS.md) groups declarations by the four original manuscripts.

<a id="results-b.1"></a>

### B.1. Propositional soundness and reflection (§1)

The numeral and closed-term soundness results belong to *Propositional Soundness and Bounded Truth Induction*. Relevant literature includes [*The two halves of disjunctive correctness*](https://arxiv.org/abs/2108.13718v1), Wcisło’s [*Compositional truth with propositional tautologies and quantifier-free correctness*](https://doi.org/10.1007/s00153-023-00893-3), and Cieśliński’s [*Nonconservativity of CT⁻ + PS over PA*](https://arxiv.org/abs/2612.11590). The project overlap is recorded in [CONTRIBUTIONS.md](CONTRIBUTIONS.md). For reflection, see Łełyk’s [*Model theory and proof theory of the global reflection principle*](https://doi.org/10.1017/jsl.2022.39).

**Theorem 1.1 and Proposition 1.2.** The Object declarations give 1.1(1)–(2), the NonVacuous declarations give 1.1(3)–(4), and Outer gives 1.2.

**Lean (4.24).** [PropSnd.Hilbert.Object](PropSnd_Lean4/PropSnd/Hilbert/Object.lean): `PropSnd.Hilbert.Object.CTSnd_equiv_CT0`, `PropSnd.Hilbert.Object.CSnd_equiv_CInd`. [PropSnd.Hilbert.NonVacuous](PropSnd_Lean4/PropSnd/Hilbert/NonVacuous.lean): `PropSnd.Hilbert.Object.CTSndNV_equiv_CT0NV`, `PropSnd.Hilbert.Object.CSndNV_equiv_CIndNV`. [PropSnd.Hilbert.Outer](PropSnd_Lean4/PropSnd/Hilbert/Outer.lean): `PropSnd.Hilbert.exactDisjunctionH`.

**Theorem 1.3, Theorem 1.5 and Corollary 1.6.**

**Lean (4.24).** [PropSnd.Hilbert.TermTheories](PropSnd_Lean4/PropSnd/Hilbert/TermTheories.lean): `PropSnd.Hilbert.Object.theorem_4_1`, `PropSnd.Hilbert.Object.theorem_4_1_nv`. [PropSnd.Witness.ContextChoiceAxioms](PropSnd_Lean4/PropSnd/Witness/ContextChoiceAxioms.lean): `PropSnd.Witness.ContextSelector.context_original_assignment_equivalence`. [PropSnd.Witness.HornerNumerals](PropSnd_Lean4/PropSnd/Witness/HornerNumerals.lean): `PropSnd.Witness.ContextIteration.horner_assignment_equivalence`.

**Theorems 1.7–1.8 and Corollary 1.9.** PAReadout and PaperIIGlobalReflection give the original-predicate reflection and numeral nonconservativity; the two FinitePA modules give the arbitrary and closed extra-axiom versions. Five.CorollaryIII gives the closed-term arithmetic consequence.

**Lean (4.24).** [PropSnd.Reflection.PAReadout](PropSnd_Lean4/PropSnd/Reflection/PAReadout.lean): `PropSnd.Reflection.OldKernel.PA_global_reflection_old_codes`. [PropSnd.Reflection.PaperIIGlobalReflection](PropSnd_Lean4/PropSnd/Reflection/PaperIIGlobalReflection.lean): `PropSnd.Reflection.OldKernel.CT0_proves_PA_global_reflection`, `PropSnd.Reflection.OldKernel.CSnd_proves_PA_consistency`, `PropSnd.Reflection.OldKernel.CSnd_not_arithmetically_conservative`. [PropSnd.NumeralRule.FinitePAReflection](PropSnd_Lean4/PropSnd/NumeralRule/FinitePAReflection.lean) and [PropSnd.NumeralRule.FinitePAClosedReflection](PropSnd_Lean4/PropSnd/NumeralRule/FinitePAClosedReflection.lean): `PropSnd.NumeralRule.FinitePAProof.finite_PA_global_reflection`, `PropSnd.NumeralRule.FinitePAProof.finite_PA_closed_reflection`. [PropSnd.Five.CorollaryIII](PropSnd_Lean4/PropSnd/Five/CorollaryIII.lean): `PropSnd.Five.closedTerm_CT0_proves_PA_consistency` and `PropSnd.Five.corollary3_not_arithmetically_conservative`.

<a id="results-b.2"></a>

### B.2. Witness interpretations over PA (§2)

Theorems 2.1 and 2.3 and Corollary 2.2 are the PA results of *Compositional Truth with Closed-Term Witnesses*, stated in the five-connective language. The four general transfer declarations establish the four interpretations in Theorem 2.1. The two satisfaction declarations give the directions of Theorem 2.3.

Lean 4.24: in [`PropSnd.Five.Object`](PropSnd_Lean4/PropSnd/Five/Object.lean), `PropSnd.Five.theorem1_five`, `PropSnd.Five.corollary_five`, and the general `PropSnd.Five.transfer5_interpretation`, `PropSnd.Five.transfer5_interpretation0`, `PropSnd.Five.transfer5_interpretation_reg`, and `PropSnd.Five.transfer5_interpretation0_reg`; in [`PropSnd.Five.SatObject`](PropSnd_Lean4/PropSnd/Five/SatObject.lean), `PropSnd.Five.theorem4_five`, `PropSnd.Five.sat5_forward`, and `PropSnd.Five.sat5_backward`.

<a id="results-b.3"></a>

### B.3. Truth over EA (§3)

The truth–satisfaction construction is the EA result of *Compositional Truth with Closed-Term Witnesses*. Direct transfer, typed extension and the comparison identities are additional results of the formal development. The coding uses [Concatenation and the EA infrastructure of AlphaCentauri](release-v0.1/THIRD_PARTY.md#software).

The Domain declarations give Proposition 3.2; truth_satisfaction, expansion_iff and rebaseTruth_CT give Theorem 3.1; the two Comparison declarations give Proposition 3.3.

Lean 4.36: [compiler and defining formulas](TruthLib/TruthLib/EAPaperDefinitionFormulas.lean), `TruthLib.EAPaperDefinitionFormulas.paperCompile`; [TruthLib.EATruth.Domain](TruthLib/TruthLib/EATruth/Domain.lean), `TruthLib.EATruth.legal_iff_assignment` and `TruthLib.EATruth.unique_typed_extension`; [TruthLib.EATruth](TruthLib/TruthLib/EATruth.lean), `TruthLib.EATruth.truth_satisfaction` and `TruthLib.EATruth.expansion_iff`; [TruthLib.EATruth.Transfer](TruthLib/TruthLib/EATruth/Transfer.lean), `TruthLib.EATruth.rebaseTruth_CT`; [TruthLib.EATruth.Comparison](TruthLib/TruthLib/EATruth/Comparison.lean), `TruthLib.EATruth.via_numeral_closure` and `TruthLib.EATruth.via_paper_satisfaction`.

The four defining operations in Section 3 are named `rebaseTruth`, `satisfactionOfNumeral`, `paperSatisfactionFromTruth`, `paperTruthFromSatisfaction` in the Lean source, respectively.

<a id="results-b.4"></a>

### B.4. Rigidity (§4)

**Theorem 4.1.** The single-test construction gives a closed existence proof using a Gödel-sentence test in place of the iterated-reflection test in the original manuscript *An Idempotent Counterexample to Rigidity in CT₀*. This proof uses the 4.24 development alone. Proposition 4.2 and Theorem 4.3 are the preservation and classification results for the general test family.

*Lean:* [`PropSnd.NumeralRule.NativeExistentialMain`](PropSnd_Lean4/PropSnd/NumeralRule/NativeExistentialMain.lean), `PropSnd.NumeralRule.NativeExistential.idempotent_counterexample`.

*Lean:* [PropSnd.Rigidity.SingleTest](PropSnd_Lean4/PropSnd/Rigidity/SingleTest.lean), `PropSnd.Rigidity.SingleTest.pa_idem`, `PropSnd.Rigidity.SingleTest.preserves`, `PropSnd.Rigidity.SingleTest.interprets`, `PropSnd.Rigidity.SingleTest.carrier_iff`, `PropSnd.Rigidity.SingleTest.rigidity_iff`, and `PropSnd.Rigidity.SingleTest.counterexample_iff`. The construction uses [BoundedCutoff](PropSnd_Lean4/PropSnd/NumeralRule/BoundedCutoff.lean), [the preliminary rewrite](PropSnd_Lean4/PropSnd/NumeralRule/PositiveHistoryEta.lean), [Tags](PropSnd_Lean4/PropSnd/NumeralRule/Tags.lean), and [the syntactic involution](PropSnd_Lean4/PropSnd/NumeralRule/NativeExistentialDual.lean).

**Theorem 4.4.** The specific program `chosenDual` uses the fixed raw-syntax reading and least-hit source. The 4.36 source theorem supplies a countable arithmetic carrier, a reading satisfying the equality, negation, conjunction, universal-instance and bounded-induction clauses, and a least nonstandard hit. The 4.24 theorem proves the counterexample from this shared source statement. The correspondence and the two separate toolchain checks are documented in [the rigidity guide](release-v0.1/guide/RIGIDITY.md).

*Lean:* [modern source theorem](TruthLib/TruthLib/RigidityArithmeticUpperTowerTraceArithmetic.lean), `TruthLib.RigidityArithmeticUpper.Tower.Trace.source`; [legacy conditional theorem](PropSnd_Lean4/PropSnd/NumeralRule/NativeTraceDualMain.lean), `PropSnd.NumeralRule.NativeTrace.chosen_idempotent_counterexample`.

<a id="results-b.5"></a>

### B.5. Definability (§5)

Theorems 5.1 and 5.4 and the associated positive and negative statements are results of *Definable Elements and Uniform Truth*. See Łełyk and Wcisło’s [*Universal properties of truth*](https://arxiv.org/abs/2304.00370v1) and Smith’s [*Extendible sets in Peano arithmetic*](https://doi.org/10.1090/S0002-9947-1989-0946223-4). Proposition 5.6 and Theorem 5.7 state the bounded-relation obstruction independently of DEF.

The classification declarations give Theorem 5.1; cofinal_defines_UTB gives Corollary 5.2; existsDEF_noUTB gives Proposition 5.3; exists_nonprime_model_allDEF_defineUTB gives Theorem 5.4; definesUSB_iff_definesUTB gives Proposition 5.5. The BoundedRelations declarations give Proposition 5.6 and Theorem 5.7.

**Lean (4.36).** [TruthLib.PaperIClassification](TruthLib/TruthLib/PaperIClassification.lean): `TruthLib.DefinableElements.allDEF_defineUTB_iff_cofinal`, `TruthLib.DefinableElements.existsDEF_noUTB`. [TruthLib.DefinableElements](TruthLib/TruthLib/DefinableElements.lean): `TruthLib.DefinableElements.cofinal_defines_UTB`, `TruthLib.DefinableElements.definesUSB_iff_definesUTB`. [TruthLib.PaperINonprime](TruthLib/TruthLib/PaperINonprime.lean): `TruthLib.DefinableElements.exists_nonprime_model_allDEF_defineUTB`. The 4.24 [PropSnd.Definability.CanonicalUTBClassification](PropSnd_Lean4/PropSnd/Definability/CanonicalUTBClassification.lean) gives a separate proof as `PropSnd.Definability.allDEF_defineUTB_iff_cofinal`.

**Lean (4.36):** [TruthLib.BoundedRelations](TruthLib/TruthLib/BoundedRelations.lean), `TruthLib.DefinableElements.BoundedRelations.boundedFactor`, `TruthLib.DefinableElements.BoundedRelations.noUSB`.

<a id="results-b.6"></a>

### B.6. Proof conversion (§6)

Theorem 6.1 concerns two PA axiom predicates within the common 4.36 code space; Proposition 6.2 compares their acceptance of the same derivation number. The conversion is an independent result of the internal proof development using Foundation/AlphaCentauri coding. Its specialized functions contain fixed numerical constants obtained by choosing standard proofs of the replacement axioms; evaluated numerals for those constants are not supplied in the release.

Lean 4.36: [`TruthLib.Checker.ReplaceVerify`](TruthLib/TruthLib/Checker/ReplaceVerify.lean), `TruthLib.Checker.Replace.verify`; [`TruthLib.Checker.ReplacePA`](TruthLib/TruthLib/Checker/ReplacePA.lean), `TruthLib.Checker.Legacy.toModern_primrec`, `TruthLib.Checker.Legacy.toLegacy_primrec`, `TruthLib.Checker.Legacy.toModern_derivation`, `TruthLib.Checker.Legacy.toLegacy_derivation`, `TruthLib.Checker.Legacy.isigma1_toModern` and `TruthLib.Checker.Legacy.isigma1_toLegacy`; [`TruthLib.Checker.Boundary`](TruthLib/TruthLib/Checker/Boundary.lean), `TruthLib.Checker.Legacy.same_number_fails`.

<a id="results-b.7"></a>

### B.7. Local coding and syntax (§7)

Theorem 7.1 is the piecewise coding criterion from Enayat and Pakhomov’s [*Truth, disjunction, and induction*](https://doi.org/10.1007/s00153-018-0657-9), here formulated for arbitrary predicates in Foundation’s arithmetic language. The free-name and width formulations in Theorem 7.2 and Proposition 7.3, and the surjective-update formulation in Theorem 7.4, are generalizations from the formal development.

The Native declarations give Theorem 7.1. In Substitution, act_bounds, act_reparse and act_closed give Theorem 7.2, and replace_after_act gives Proposition 7.3. The last two declarations give Theorem 7.4 and its value-update instance.

**Lean (4.36):** [TruthLib.Arithmetic.LocalCoding.Native](TruthLib/TruthLib/Arithmetic/LocalCoding/Native.lean), `TruthLib.Arithmetic.LocalCoding.coded_iff_native_induction`, `TruthLib.Arithmetic.LocalCoding.native_induction_iff_unique_tables`.

Lean 4.36, [TruthLib.EASyntax.Substitution](TruthLib/TruthLib/EASyntax/Substitution.lean): `TruthLib.EASyntax.act_bounds`, `TruthLib.EASyntax.act_reparse`, `TruthLib.EASyntax.replace_after_act`, `TruthLib.EASyntax.act_closed`.

Lean 4.36: [template renderer](TruthLib/TruthLib/EAFixedGraphWords.lean), `TruthLib.EAFixedGraphWords.code`; [TruthLib.EAFixedGraphDisquotation](TruthLib/TruthLib/EAFixedGraphDisquotation.lean), `TruthLib.EAFixedGraphDisquotation.code_disquotation_of_surjective` and the value-update instance `TruthLib.EAFixedGraphDisquotation.actual_code_disquotation`.

<a id="results-b.8"></a>

### B.8. Reflection models and elementary chains (§8)

The compact presentation, arithmetic upper bound and marked model belong to the formalization of the iterated-reflection argument. The elementary-chain statements generalize its initiality argument. Background and related model constructions appear in Łełyk’s [*Model theory and proof theory of the global reflection principle*](https://doi.org/10.1017/jsl.2022.39) and [the source notes](release-v0.1/THIRD_PARTY.md).

The declarations countable_equivalent, arithmetic_upper and countable_ct0_slot give Theorem 8.1, Corollary 8.2 and Theorem 8.4. For Proposition 8.3, [the axiom-numbering module](TruthLib/TruthLib/RigiditySlotAxiomNumbering.lean) supplies the two mutual `WeakerThan` instances between `(compactStageAxiomTheory A)` and `compactOmega` in the namespace `TruthLib.RigidityFullReflection.RigidityCompactStages.slotLiteralAxioms`, specialized to the fixed PA-instance verifier. Together with compactOmega_equiv, these give the comparison for $A_*$; the consistency-test declaration gives the second assertion. The EndChains declarations give Theorem 8.5, with the arithmetic instance in Corollary 8.6. The all-arities and sentence declarations give Theorem 8.7(1) and (2).

*Lean:* [progression](TruthLib/TruthLib/RigidityFullReflectionStages.lean), `TruthLib.RigidityFullReflection.stage_succ` and `TruthLib.RigidityFullReflection.omega`; [compact comparison](TruthLib/TruthLib/RigidityCompactReflectionStages.lean), `TruthLib.RigidityFullReflection.compactOmega_equiv`; [exact consistency test](TruthLib/TruthLib/RigiditySlotConcreteCutoff.lean), `TruthLib.RigidityFullReflection.RigidityCompactStages.slotLiteralFinal.stageCutCon_equiv`; [existence and upper bound](TruthLib/TruthLib/RigidityArithmeticUpperTowerExistence.lean), `TruthLib.RigidityArithmeticUpper.Tower.countable_equivalent`, `TruthLib.RigidityArithmeticUpper.Tower.arithmetic_upper`, and `TruthLib.RigidityArithmeticUpper.Tower.countable_ct0_slot`.

*Lean:* [`TruthLib.ModelTheory.EndChains`](TruthLib/TruthLib/ModelTheory/EndChains.lean), `TruthLib.ModelTheory.EndChains.initial_iff`, `TruthLib.ModelTheory.EndChains.map_initial_of_initial`; arithmetic application: [`TruthLib.RigidityArithmeticUpperTowerEmbedding`](TruthLib/TruthLib/RigidityArithmeticUpperTowerEmbedding.lean), `TruthLib.RigidityArithmeticUpper.Tower.Stages.stageEnd_elementary`.

*Lean:* [TruthLib.RigidityArithmeticUpperSatProofReadUniversal](TruthLib/TruthLib/RigidityArithmeticUpperSatProofReadUniversal.lean), `TruthLib.RigidityArithmeticUpper.SatBlock.provable_satAssignment_all_arities`; [TruthLib.RigidityArithmeticUpperSatProofReadSentences](TruthLib/TruthLib/RigidityArithmeticUpperSatProofReadSentences.lean), `TruthLib.RigidityArithmeticUpper.SatBlock.provable_sat_all_sentences`; [cutoff definition](TruthLib/TruthLib/RigidityArithmeticUpperNormalizerCorrect.lean), `TruthLib.RigidityArithmeticUpper.InternalPrefix.Merge.Normalize.SigmaPullback`; [rank and blocks](TruthLib/TruthLib/RigidityArithmeticUpperInternalPrefix.lean); [reader recursion](TruthLib/TruthLib/RigidityArithmeticUpperSatCode.lean); [two-place code](TruthLib/TruthLib/RigidityArithmeticUpperSatA.lean).

<a id="results-c"></a>

## Appendix C. Verification and reproduction

Software release v0.1.1 contains the full Reproduction source profile. The following figures are the recorded release verification results. The default Light build selects the ordinary library entries; it is deliberately smaller than the scope of this catalogue. Both profiles were built with the pinned toolchains and checked upstream dependencies. The 4.24 Reproduction build covered 802 project modules and 106 vendored Foundation modules; the 4.36 build covered 625 project modules. The six 4.24 and four 4.36 reproduction probes all passed. The probes' printed axiom dependencies were subsets of `propext`, `Classical.choice` and `Quot.sound`. These are Lean foundational axioms, not additional axioms of the arithmetical object theories. The scope of historical and optional entries is specified in the [build guide](release-v0.1/guide/BUILD.md).

For verification commands and check files, start with the [four-paper reproduction guide](release-v0.1/guide/PAPERS.md). The two argument paths for the rigidity theorem have their own [reproduction instructions](release-v0.1/guide/RIGIDITY.md). See [sources and acknowledgments](release-v0.1/THIRD_PARTY.md) for the pinned upstream libraries and further bibliographic context, and [Contributions and Verification](CONTRIBUTIONS.md) for the project contribution record.
