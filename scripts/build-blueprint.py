#!/usr/bin/env python3
"""Generate the hgraph-compatible blueprint JSON for tetrahedron-obstructions.

Outputs:
  site/blueprint/index.html
  site/blueprint/figures.json
  site/blueprint/tet/{project,graph,data,extrefs,coverage,
                       proof-provenance,current-proof-provenance,
                       proof-source-resolutions}.json
  site/blueprint/tet/chapters/{0..N}.json
"""
import hashlib, json, subprocess, sys, textwrap
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OUT  = ROOT / "site" / "blueprint"

# ---------------------------------------------------------------------------
# Statement data
# ---------------------------------------------------------------------------
# Each entry: label, title, chapter_idx, kind, body (LaTeX), lean (list of
# {name, file}), uses (list of labels), lean_status, abbr
# lean_status: "lean_ok" | "lean_sorry" | "empty"

CHAPTERS = [
    "Introduction & Local Refactorization",
    "Formal Series at ρ = 1",
    "Gauge Obstructions & Counterexamples",
    "Coordinatewise Matrix Rigidity",
    "Algebraic Rigidity in Characteristic Zero",
    "Newton Polytopes in ℤ³",
]

STMTS = [
    # ── Chapter 0: Introduction & Local Refactorization ──────────────────────
    dict(
        label="def:tetrahedron-equation",
        title="The tetrahedron equation",
        chapter=0,
        kind="definition",
        abbr="Def",
        lean=[],
        uses=[],
        lean_status="empty",
        body=(
            r"Let $X$ be a set and $R : X^4 \to X^4$ a map on quadruples, "
            r"written $R(x_i, x_j, x_k, x_l) = (x'_i, x'_j, x'_k, x'_l)$. "
            r"The \emph{tetrahedron equation} (Zamolodchikov 1980) is the identity "
            r"of maps on $X^6$ "
            r"$$R^{012} \circ R^{034} \circ R^{135} \circ R^{245} = "
            r"R^{245} \circ R^{135} \circ R^{034} \circ R^{012},$$"
            r"where $R^{ijk\ell}$ applies $R$ to the components at indices "
            r"$(i,j,k,\ell)$ and acts as the identity on the remaining index."
        ),
    ),
    dict(
        label="def:n-simplex-equation",
        title="The N-simplex equation",
        chapter=0,
        kind="definition",
        abbr="Def",
        lean=[],
        uses=["def:tetrahedron-equation"],
        lean_status="empty",
        body=(
            r"For $N \ge 2$, let $S$ be a set, and for each $(N+1)$-element "
            r"subset $I \subset [2N]$ let $R_I : S^{N+1} \to S^{N+1}$ be a "
            r"map. The \emph{$N$-simplex equation} requires equality of the two "
            r"compositions of maps on $S^{\binom{2N}{N}}$ obtained by composing "
            r"one factor $R_I$ for each $(N+1)$-element subset, in the two "
            r"orderings prescribed by the facets of the standard $N$-simplex. "
            r"The case $N = 3$ is the tetrahedron equation."
        ),
    ),
    dict(
        label="def:lax-operator",
        title="Lax operator on a quadruple state",
        chapter=0,
        kind="definition",
        abbr="Def",
        lean=[
            dict(name="IntegrableSystems.Simplex.FourSimplex.Refactorization.canonicalProduct",
                 file="IntegrableSystems/Simplex/FourSimplexRefactorization.lean"),
        ],
        uses=[],
        lean_status="lean_ok",
        body=(
            r"Let $X$ be a type with a monoid $M$ of operators on $X$. "
            r"A \emph{Lax family} is a function $L : \{0,\dots,9\} \to X \to M$ "
            r"assigning to each of the ten edges of the complete graph $K_5$ "
            r"on five vertices a matrix-valued function of the state. "
            r"The \emph{canonical product} of $L$ at a state $x$ is "
            r"$L_A(x) L_B(x) L_C(x) L_D(x) L_E(x)$, composing the five faces "
            r"of the 4-simplex in the prescribed left-to-right order."
        ),
    ),
    dict(
        label="def:paths-regular",
        title="Regularity of refactorization paths",
        chapter=0,
        kind="definition",
        abbr="Def",
        lean=[
            dict(name="IntegrableSystems.Simplex.FourSimplex.PathsRegular",
                 file="IntegrableSystems/Simplex/FourSimplex.lean"),
        ],
        uses=["def:lax-operator"],
        lean_status="lean_ok",
        body=(
            r"Given a local map $R : X^4 \to X^4$ with domain $D \subseteq X^4$ "
            r"and an initial state $x$, the left path "
            r"$\ell = R^{ABCDE}(x)$ and right path $r = R^{EDCBA}(x)$ are the two "
            r"compositions of the five face maps in forward and reverse order. "
            r"The state $x$ is \emph{paths-regular} if all five intermediate "
            r"quadruples encountered along both paths lie in the domain $D$."
        ),
    ),
    dict(
        label="def:refactorizes",
        title="The refactorization structure",
        chapter=0,
        kind="definition",
        abbr="Def",
        lean=[
            dict(name="IntegrableSystems.Simplex.FourSimplex.Refactorization.Refactorizes",
                 file="IntegrableSystems/Simplex/FourSimplexRefactorization.lean"),
        ],
        uses=["def:lax-operator", "def:paths-regular"],
        lean_status="lean_ok",
        body=(
            r"A Lax family $L$ \emph{refactorizes} with local map $R$ "
            r"on domain $D$ if for every paths-regular state $x$ the "
            r"map $R$ sends $(L_{e_0}(x),\dots,L_{e_3}(x))$ to "
            r"$(L_{e_0}(R(x)),\dots,L_{e_3}(R(x)))$ for each face edge "
            r"quadruple, while $L$ commutes across disjoint-edge pairs and "
            r"$L_e(x)$ depends only on the edge-variable components of $x$."
        ),
    ),
    dict(
        label="thm:canonicalProduct-paths",
        title="Canonical product equals composed path products",
        chapter=0,
        kind="theorem",
        abbr="Thm",
        lean=[
            dict(name="IntegrableSystems.Simplex.FourSimplex.Refactorization.canonicalProduct_paths",
                 file="IntegrableSystems/Simplex/FourSimplexRefactorization.lean"),
        ],
        uses=["def:refactorizes", "def:paths-regular"],
        lean_status="lean_ok",
        body=(
            r"If $L$ refactorizes with $R$ and $x$ is paths-regular, then "
            r"the canonical product at the left path equals the canonical "
            r"product at the right path: "
            r"$$\mathrm{canon}(L, \ell(x)) = \mathrm{canon}(L, r(x)).$$"
        ),
    ),
    dict(
        label="thm:foursimplex-of-refactorization",
        title="4-simplex equation follows from refactorization",
        chapter=0,
        kind="theorem",
        abbr="Thm",
        lean=[
            dict(name="IntegrableSystems.Simplex.FourSimplex.Refactorization.fourSimplex_of_refactorization",
                 file="IntegrableSystems/Simplex/FourSimplexRefactorization.lean"),
        ],
        uses=["thm:canonicalProduct-paths", "def:refactorizes"],
        lean_status="lean_ok",
        body=(
            r"Let $L$ be a Lax family that refactorizes with an injective "
            r"local map $R$ on a suitable domain. Then $R$ satisfies the "
            r"4-simplex (Bazhanov--Sergeev) equation on that domain."
        ),
    ),
    dict(
        label="thm:foursimplex-of-injective",
        title="4-simplex equation from injectivity of Lax data",
        chapter=0,
        kind="theorem",
        abbr="Thm",
        lean=[
            dict(name="IntegrableSystems.Simplex.FourSimplex.Refactorization.fourSimplex_of_injective",
                 file="IntegrableSystems/Simplex/FourSimplexRefactorization.lean"),
        ],
        uses=["thm:canonicalProduct-paths"],
        lean_status="lean_ok",
        body=(
            r"If the state-to-Lax map $(x \mapsto L(x))$ is injective on "
            r"the paths-regular states and $L$ refactorizes with $R$, then "
            r"the left and right paths from every regular state agree: "
            r"$\ell(x) = r(x)$, so $R$ satisfies the 4-simplex equation."
        ),
    ),

    # ── Chapter 1: Formal Series at ρ = 1 ────────────────────────────────────
    dict(
        label="def:parameters",
        title="Nine-parameter formal Lax family",
        chapter=1,
        kind="definition",
        abbr="Def",
        lean=[
            dict(name="IntegrableSystems.Simplex.FormalRhoOne.linear",
                 file="IntegrableSystems/Simplex/FormalRhoOne/Tetrahedron.lean"),
        ],
        uses=[],
        lean_status="lean_ok",
        body=(
            r"Let $k$ be a field with $(2:k)\ne 0$, $S=k[[t]]$, $K=\operatorname{Frac}(S)$, "
            r"and $X = S^3$. A \emph{parameter vector} is a tuple "
            r"$v = (v_0,\dots,v_8) \in X^9$. The associated $3\times 3$ "
            r"Lax matrix has three diagonal blocks: "
            r"$$A(v) = \begin{pmatrix} 1+tv_0 & tv_1 & 0 \\ tv_2 & 1+tv_0 & 0 \\ "
            r"0 & 0 & 0 \end{pmatrix} + \cdots,$$"
            r"where the full block structure is specified by the \emph{linear} map "
            r"$v \mapsto \mathrm{linear}(v)$."
        ),
    ),
    dict(
        label="def:linear-part",
        title="Linear parameterization of the Lax matrix",
        chapter=1,
        kind="definition",
        abbr="Def",
        lean=[
            dict(name="IntegrableSystems.Simplex.FormalRhoOne.inverseLinear",
                 file="IntegrableSystems/Simplex/FormalRhoOne/Tetrahedron.lean"),
        ],
        uses=["def:parameters"],
        lean_status="lean_ok",
        body=(
            r"The \emph{linear part} of the Lax matrix is the linear map "
            r"$\mathrm{linear} : X^9 \to M_3(K)$ whose image consists of "
            r"$3\times 3$ matrices of the form "
            r"$\mathrm{first}(v)+\mathrm{second}(v)+\mathrm{third}(v)$, "
            r"where each summand fills a $2\times 2$ diagonal block. "
            r"The map has an explicit inverse $\mathrm{inverseLinear}$."
        ),
    ),
    dict(
        label="thm:inverseLinear-linear",
        title="Inversion formula for the linear parameterization",
        chapter=1,
        kind="theorem",
        abbr="Thm",
        lean=[
            dict(name="IntegrableSystems.Simplex.FormalRhoOne.inverseLinear_linear",
                 file="IntegrableSystems/Simplex/FormalRhoOne/Tetrahedron.lean"),
        ],
        uses=["def:linear-part"],
        lean_status="lean_ok",
        body=(
            r"If $(2:k)\ne 0$, then for every parameter vector $v \in X^9$, "
            r"$$\mathrm{inverseLinear}(\mathrm{linear}(v)) = v.$$"
            r"In particular $\mathrm{linear}$ is injective."
        ),
    ),
    dict(
        label="def:step-map",
        title="Nonlinear iteration step",
        chapter=1,
        kind="definition",
        abbr="Def",
        lean=[
            dict(name="IntegrableSystems.Simplex.FormalRhoOne.step",
                 file="IntegrableSystems/Simplex/FormalRhoOne/Tetrahedron.lean"),
        ],
        uses=["def:linear-part"],
        lean_status="lean_ok",
        body=(
            r"Given a parameter vector $q \in X^9$, the \emph{step map} "
            r"$\mathrm{step}_q : X^9 \to X^9$ is defined by "
            r"$$\mathrm{step}_q(p) = q + t \cdot \mathrm{nonlinear}(q, p),$$"
            r"where $\mathrm{nonlinear}(q,p)$ is an explicit quadratic expression "
            r"in $q$ and $p$ derived from the local matrix equation. "
            r"The analogous \emph{reverse step} is $\mathrm{stepRev}_p(q)$."
        ),
    ),
    dict(
        label="thm:step-raises-prefix",
        title="Step map raises the leading-order prefix",
        chapter=1,
        kind="theorem",
        abbr="Thm",
        lean=[
            dict(name="IntegrableSystems.Simplex.FormalRhoOne.step_raisesPrefix",
                 file="IntegrableSystems/Simplex/FormalRhoOne/Tetrahedron.lean"),
        ],
        uses=["def:step-map"],
        lean_status="lean_ok",
        body=(
            r"For every $q, p \in X^9$, if $p$ agrees with $q$ modulo $t^n$, "
            r"then $\mathrm{step}_q(p)$ agrees with $q$ modulo $t^{n+1}$. "
            r"In particular the iteration $p \mapsto \mathrm{step}_q(p)$ "
            r"converges in the $t$-adic topology."
        ),
    ),
    dict(
        label="def:local-lift",
        title="The local lift fixed-point map",
        chapter=1,
        kind="definition",
        abbr="Def",
        lean=[
            dict(name="IntegrableSystems.Simplex.FormalRhoOne.localLift",
                 file="IntegrableSystems/Simplex/FormalRhoOne/Tetrahedron.lean"),
        ],
        uses=["def:step-map", "thm:step-raises-prefix"],
        lean_status="lean_ok",
        body=(
            r"The \emph{local lift} $\mathrm{localLift}(q)$ is the unique "
            r"fixed point of $\mathrm{step}_q$ in $X^9$, defined as the "
            r"$t$-adic limit of the iteration $p_0 = q$, "
            r"$p_{n+1} = \mathrm{step}_q(p_n)$. "
            r"The reverse local lift $\mathrm{localLiftRev}(p)$ is the "
            r"unique fixed point of $\mathrm{stepRev}_p$."
        ),
    ),
    dict(
        label="thm:localLift-fixed",
        title="Local lift satisfies the fixed-point equation",
        chapter=1,
        kind="theorem",
        abbr="Thm",
        lean=[
            dict(name="IntegrableSystems.Simplex.FormalRhoOne.localLift_fixed",
                 file="IntegrableSystems/Simplex/FormalRhoOne/Tetrahedron.lean"),
        ],
        uses=["def:local-lift"],
        lean_status="lean_ok",
        body=(
            r"For every $q \in X^9$, "
            r"$$\mathrm{step}_q(\mathrm{localLift}(q)) = \mathrm{localLift}(q).$$"
            r"Equivalently, $p = \mathrm{localLift}(q)$ is a solution of the "
            r"local matrix equation $\mathrm{nonlinear}(q,p) = p - q$."
        ),
    ),
    dict(
        label="thm:localLift-unique",
        title="Uniqueness of the local lift",
        chapter=1,
        kind="theorem",
        abbr="Thm",
        lean=[
            dict(name="IntegrableSystems.Simplex.FormalRhoOne.localLift_unique",
                 file="IntegrableSystems/Simplex/FormalRhoOne/Tetrahedron.lean"),
        ],
        uses=["def:local-lift", "thm:localLift-fixed"],
        lean_status="lean_ok",
        body=(
            r"If $p \in X^9$ satisfies $\mathrm{step}_q(p) = p$, "
            r"then $p = \mathrm{localLift}(q)$. "
            r"The fixed-point solution is unique in $X^9$."
        ),
    ),
    dict(
        label="thm:det-constraint",
        title="Determinant constraint from the local equation",
        chapter=1,
        kind="theorem",
        abbr="Thm",
        lean=[
            dict(name="IntegrableSystems.Simplex.FormalRhoOne.det_eq_of_localEquation_eq_diag",
                 file="IntegrableSystems/Simplex/FormalRhoOne/Tetrahedron.lean"),
        ],
        uses=["def:local-lift"],
        lean_status="lean_ok",
        body=(
            r"If two $2\times 2$ matrices $U, V, W, X, Y, Z$ satisfy the "
            r"local matrix refactorization equation $UVW = XYZ$ and both "
            r"products have equal diagonal blocks, then "
            r"$\det(U)\det(V)\det(W) = \det(X)\det(Y)\det(Z)$."
        ),
    ),
    dict(
        label="thm:tetrahedron-rho-one",
        title="Formal series satisfies tetrahedron equation at ρ = 1",
        chapter=1,
        kind="theorem",
        abbr="Thm",
        lean=[
            dict(name="IntegrableSystems.Simplex.Tetrahedron.Concrete.tetrahedron_via_refactorization",
                 file="IntegrableSystems/Simplex/ConcreteRefactorization.lean"),
        ],
        uses=["thm:localLift-unique", "def:refactorizes", "thm:foursimplex-of-refactorization"],
        lean_status="lean_ok",
        body=(
            r"The normalized $2\times 2$ block family "
            r"$A(a,b,c) = \begin{pmatrix} 1+ta & tb \\ tc & 1+ta \end{pmatrix}$ "
            r"over $k[[t]]$ refactorizes at $\rho = 1$ via the local lift, "
            r"and consequently satisfies the tetrahedron equation on the "
            r"paths-regular domain."
        ),
    ),

    # ── Chapter 2: Gauge Obstructions & Counterexamples ──────────────────────
    dict(
        label="def:factor-chart",
        title="Factor chart regularity",
        chapter=2,
        kind="definition",
        abbr="Def",
        lean=[
            dict(name="IntegrableSystems.Simplex.Tetrahedron.Concrete.FactorChart",
                 file="IntegrableSystems/Simplex/ConcreteRefactorization.lean"),
        ],
        uses=[],
        lean_status="lean_ok",
        body=(
            r"A state $x = (x_1,\dots,x_6) \in K^6$ is in the "
            r"\emph{factor chart} if $x_1 \ne 0$, $x_3 \ne 0$, and $x_4 \ne 0$. "
            r"On this open locus the six Lax factors of the Bobenko--Suris "
            r"tetrahedron operator can be read off from the product matrix by "
            r"explicit rational formulas."
        ),
    ),
    dict(
        label="def:front-product",
        title="Front matrix product of Lax factors",
        chapter=2,
        kind="definition",
        abbr="Def",
        lean=[
            dict(name="IntegrableSystems.Simplex.Tetrahedron.Concrete.frontProduct",
                 file="IntegrableSystems/Simplex/ConcreteRefactorization.lean"),
        ],
        uses=["def:factor-chart"],
        lean_status="lean_ok",
        body=(
            r"The \emph{front product} $F(x) \in M_4(K)$ is the ordered "
            r"product of the six $4\times 4$ Lax factors corresponding to "
            r"the planes $(12,13,23,14,24,34)$ of a four-dimensional vector "
            r"space, evaluated at a state $x$."
        ),
    ),
    dict(
        label="thm:parameters-eq-of-product-eq",
        title="Product equality implies parameter equality",
        chapter=2,
        kind="theorem",
        abbr="Thm",
        lean=[
            dict(name="IntegrableSystems.Simplex.Tetrahedron.Concrete.parameters_eq_of_product_eq",
                 file="IntegrableSystems/Simplex/ConcreteRefactorization.lean"),
        ],
        uses=["def:front-product", "def:factor-chart"],
        lean_status="lean_ok",
        body=(
            r"If $x, y \in K^6$ both lie in the factor chart and $F(x) = F(y)$, "
            r"then $x = y$. That is, the front product determines the state "
            r"uniquely within the factor chart."
        ),
    ),
    dict(
        label="thm:canonical-injOn",
        title="Canonical product is injective on the factor chart",
        chapter=2,
        kind="theorem",
        abbr="Thm",
        lean=[
            dict(name="IntegrableSystems.Simplex.Tetrahedron.Concrete.canonical_injOn",
                 file="IntegrableSystems/Simplex/ConcreteRefactorization.lean"),
        ],
        uses=["thm:parameters-eq-of-product-eq"],
        lean_status="lean_ok",
        body=(
            r"The map $x \mapsto F(x)$ is injective on the factor chart: "
            r"distinct states in the chart produce distinct products. "
            r"This is the uniqueness half of the local refactorization principle."
        ),
    ),
    dict(
        label="thm:canonical-not-injective",
        title="Canonical product is not globally injective",
        chapter=2,
        kind="theorem",
        abbr="Thm",
        lean=[
            dict(name="IntegrableSystems.Simplex.Tetrahedron.Concrete.canonical_not_injective",
                 file="IntegrableSystems/Simplex/ConcreteRefactorization.lean"),
        ],
        uses=["def:front-product"],
        lean_status="lean_ok",
        body=(
            r"There exist distinct states $x \ne y$ in $K^6$, with $x$ "
            r"outside the factor chart, such that $F(x) = F(y)$. "
            r"The canonical singular fiber is non-trivial: "
            r"local uniqueness fails at the boundary of the chart."
        ),
    ),
    dict(
        label="def:schwarzian-bkp",
        title="The Schwarzian BKP equation",
        chapter=2,
        kind="definition",
        abbr="Def",
        lean=[
            dict(name="IntegrableSystems.CubeType.schwarzianBKP",
                 file="IntegrableSystems/Classification/CubeTypeCounterexample.lean"),
        ],
        uses=[],
        lean_status="lean_ok",
        body=(
            r"The \emph{Schwarzian BKP equation} (Adler--Bobenko--Suris 2003, eq.\ (74)) "
            r"is the eight-variable function "
            r"$$\mathrm{sBKP}(x_1,\dots,x_8) = x_{12}x_{34} - x_{13}x_{24} + x_{14}x_{23}$$"
            r"with denominators cleared, where the indices label cube-vertex coordinates. "
            r"It defines a consistent quad-graph equation on the faces of the 3-dimensional cube."
        ),
    ),
    dict(
        label="thm:schwarzian-bkp-multiaffine",
        title="Schwarzian BKP is multiaffine",
        chapter=2,
        kind="theorem",
        abbr="Thm",
        lean=[
            dict(name="IntegrableSystems.CubeType.schwarzianBKP_multiAffine",
                 file="IntegrableSystems/Classification/CubeTypeCounterexample.lean"),
        ],
        uses=["def:schwarzian-bkp"],
        lean_status="lean_ok",
        body=(
            r"The Schwarzian BKP function $\mathrm{sBKP}$ is affine in each of "
            r"its eight variables separately: "
            r"$\partial^2 \mathrm{sBKP}/\partial x_i^2 = 0$ for every $i \in \{1,\dots,8\}$."
        ),
    ),
    dict(
        label="thm:schwarzian-bkp-obstruction",
        title="Schwarzian BKP top value depends on x₁",
        chapter=2,
        kind="theorem",
        abbr="Thm",
        lean=[
            dict(name="IntegrableSystems.CubeType.schwarzianBKP_top_depends_on_x₁",
                 file="IntegrableSystems/Classification/CubeTypeCounterexample.lean"),
        ],
        uses=["def:schwarzian-bkp"],
        lean_status="lean_ok",
        body=(
            r"There exist two rational initial data sets $A$ and $B$ that agree "
            r"in every variable except $x_1$ (with $x_1^A \ne x_1^B$), such that "
            r"all four computed top values $x_0^A$ and $x_0^B$ are well-defined "
            r"but $x_0^A \ne x_0^B$. "
            r"The Schwarzian BKP top is therefore not independent of $x_1$: "
            r"a gauge fixing of the initial weight-one data "
            r"cannot normalize the top value."
        ),
    ),
    dict(
        label="thm:schwarzian-bkp-obstruction-regular",
        title="Schwarzian BKP obstruction on regular data",
        chapter=2,
        kind="theorem",
        abbr="Thm",
        lean=[
            dict(name="IntegrableSystems.CubeType.schwarzianBKP_top_depends_on_x₁_regular",
                 file="IntegrableSystems/Classification/CubeTypeCounterexample.lean"),
        ],
        uses=["thm:schwarzian-bkp-obstruction"],
        lean_status="lean_ok",
        body=(
            r"The two data sets $A$ and $B$ from the previous theorem are "
            r"both regular: all ten cube equations are satisfied and every "
            r"denominator in the computation of $x_0$ is nonzero. "
            r"The dependence of the top on $x_1$ therefore cannot be dismissed "
            r"as a degenerate boundary phenomenon."
        ),
    ),
    dict(
        label="prop:gauge-not-unique",
        title="Gauge equivalence is not unique in positive characteristic",
        chapter=2,
        kind="proposition",
        abbr="Prop",
        lean=[],
        uses=["thm:canonical-not-injective", "thm:schwarzian-bkp-obstruction-regular"],
        lean_status="empty",
        body=(
            r"Over a finite field $\mathbb{F}_q$ (or more generally in positive "
            r"characteristic), local uniqueness of the Lax refactorization does "
            r"not imply global gauge rigidity. Specifically: "
            r"(a) the Bobenko--Suris tetrahedron map has a singular fiber at "
            r"the boundary of the factor chart, and (b) the Schwarzian BKP "
            r"top is gauge-sensitive, so no uniform gauge reduction is available."
        ),
    ),

    # ── Chapter 3: Coordinatewise Matrix Rigidity ─────────────────────────────
    dict(
        label="def:obeys",
        title="The coordinatewise obedience condition",
        chapter=3,
        kind="definition",
        abbr="Def",
        lean=[
            dict(name="IntegrableSystems.Simplex.CoordinatewiseMatrixRigidity.Obeys",
                 file="IntegrableSystems/Simplex/CoordinatewiseMatrixRigidity.lean"),
        ],
        uses=[],
        lean_status="lean_ok",
        body=(
            r"Let $X$ be a type, $E$ a field, and $f : X \to X$ a function. "
            r"A matrix family $L : X \to M_3(E)$ \emph{obeys} $f$ if "
            r"for every $x \in X$ the matrices $L(x)$ and $L(f(x))$ satisfy "
            r"the entry-wise local tetrahedron constraint "
            r"$L(f(x))_{ij} = g(L(x))_{ij}$ for a fixed ring automorphism $g$, "
            r"i.e., the local matrix equation holds coordinatewise."
        ),
    ),
    dict(
        label="thm:nine-entries",
        title="Nine-entry constraint from coordinatewise obedience",
        chapter=3,
        kind="theorem",
        abbr="Thm",
        lean=[
            dict(name="IntegrableSystems.Simplex.CoordinatewiseMatrixRigidity.nine",
                 file="IntegrableSystems/Simplex/CoordinatewiseMatrixRigidity.lean"),
        ],
        uses=["def:obeys"],
        lean_status="lean_ok",
        body=(
            r"If $L$ obeys $f$, then each of the nine entries of $L(f(x))$ "
            r"is determined by the corresponding entry of $L(x)$ via the same "
            r"affine formula. In particular, $L(f^2(x)) = L(x)$ for every $x$: "
            r"the Lax matrix is 2-periodic along $f$-orbits."
        ),
    ),
    dict(
        label="thm:coordinatewise-twice",
        title="Gauge element is involutive for faithful actions",
        chapter=3,
        kind="theorem",
        abbr="Thm",
        lean=[
            dict(name="IntegrableSystems.Simplex.CoordinatewiseMatrixRigidity.twice",
                 file="IntegrableSystems/Simplex/CoordinatewiseMatrixRigidity.lean"),
        ],
        uses=["def:obeys", "thm:nine-entries"],
        lean_status="lean_ok",
        body=(
            r"If $f : X \to X$ is a bijection and $L$ obeys $f$ on all of $X$, "
            r"then $f$ is involutive: $f \circ f = \mathrm{id}_X$."
        ),
    ),
    dict(
        label="thm:involutive-of-faithful",
        title="Faithfulness forces involutivity of the gauge bijection",
        chapter=3,
        kind="theorem",
        abbr="Thm",
        lean=[
            dict(name="IntegrableSystems.Simplex.CoordinatewiseMatrixRigidity.involutive_of_faithful",
                 file="IntegrableSystems/Simplex/CoordinatewiseMatrixRigidity.lean"),
        ],
        uses=["thm:coordinatewise-twice"],
        lean_status="lean_ok",
        body=(
            r"If $f : X \xrightarrow{\sim} X$ is a bijection whose action on "
            r"matrix entries through $L$ is faithful (i.e.\ the orbit of a "
            r"generic $x$ has period $> 1$), then necessarily $f^2 = \mathrm{id}$. "
            r"Non-involutive bijections cannot give rise to faithful matrix families."
        ),
    ),
    dict(
        label="thm:not-faithful",
        title="Non-involutive gauge cannot be faithful",
        chapter=3,
        kind="theorem",
        abbr="Thm",
        lean=[
            dict(name="IntegrableSystems.Simplex.CoordinatewiseMatrixRigidity.not_faithful",
                 file="IntegrableSystems/Simplex/CoordinatewiseMatrixRigidity.lean"),
        ],
        uses=["thm:involutive-of-faithful"],
        lean_status="lean_ok",
        body=(
            r"If $f : X \xrightarrow{\sim} X$ is not involutive, there is no "
            r"faithful $L : X \to M_3(E)$ that obeys $f$. "
            r"Equivalently, any $L$ obeying a non-involutive $f$ must be "
            r"constant on $f$-orbits (and hence not of gauge type)."
        ),
    ),
    dict(
        label="def:gauge-rigid",
        title="Gauge rigidity for matrix families",
        chapter=3,
        kind="definition",
        abbr="Def",
        lean=[
            dict(name="IntegrableSystems.Simplex.GaugeClass2.GaugeRigid",
                 file="IntegrableSystems/Simplex/GaugeClass2/Rigid.lean"),
        ],
        uses=["def:obeys"],
        lean_status="lean_ok",
        body=(
            r"A family $A : X \to M_2(K)$ is \emph{gauge rigid} for a quotient "
            r"$\phi : X \to Y$, a gauge relation $\mathrm{Rel}$, and a region "
            r"$S$ of a vertex star, if any two states $x, y$ with the same "
            r"$\phi$-value and related by $\mathrm{Rel}$ have equal $A$-blocks "
            r"on all slots in $S$. Gauge rigidity is the quantitative form of "
            r"the statement that $\mathrm{Rel}$ acts trivially on $S$."
        ),
    ),
    dict(
        label="thm:tetrahedron-of-gaugeRigid",
        title="Tetrahedron equation from gauge rigidity",
        chapter=3,
        kind="theorem",
        abbr="Thm",
        lean=[
            dict(name="IntegrableSystems.Simplex.GaugeClass2.tetrahedron_of_gaugeRigid",
                 file="IntegrableSystems/Simplex/GaugeClass2/Rigid.lean"),
        ],
        uses=["def:gauge-rigid", "def:refactorizes"],
        lean_status="lean_ok",
        body=(
            r"If a Lax family $A$ is gauge rigid for $\phi$, $\mathrm{Rel}$, "
            r"and a chosen star region $S$, and the gauge lemma $C$ holds on "
            r"every left endpoint of the tetrahedron diagram while $\phi$ is "
            r"$R$-invariant, then the left and right path states agree: "
            r"$A$ satisfies the tetrahedron equation."
        ),
    ),
    dict(
        label="thm:gaugeRigid-diag",
        title="Diagonal Lax matrices are gauge rigid",
        chapter=3,
        kind="theorem",
        abbr="Thm",
        lean=[
            dict(name="IntegrableSystems.Simplex.GaugeClass2.gaugeRigid_diag",
                 file="IntegrableSystems/Simplex/GaugeClass2/Rigid.lean"),
        ],
        uses=["def:gauge-rigid"],
        lean_status="lean_ok",
        body=(
            r"If $A(x) \in M_2(K)$ satisfies $A(x)_{00} \ne 0$ and "
            r"$A(x)_{11} \ne 0$ for all $x$, then $A$ is gauge rigid for "
            r"the invariant $\phi(x) = (A(x)_{00}, A(x)_{11})$ (the diagonal "
            r"pair), the full $\mathrm{Gauge}_6$ relation, and all six slots. "
            r"The diagonal determines the block up to gauge."
        ),
    ),

    # ── Chapter 4: Algebraic Rigidity in Characteristic Zero ─────────────────
    dict(
        label="def:fibreIsOrbit",
        title="Gauge orbit structure of a fiber",
        chapter=4,
        kind="definition",
        abbr="Def",
        lean=[
            dict(name="IntegrableSystems.Simplex.GaugeClass2.FibreIsOrbit",
                 file="IntegrableSystems/Simplex/GaugeClass2/Sharp.lean"),
        ],
        uses=[],
        lean_status="lean_ok",
        body=(
            r"Given a block tuple $s = (s_0,\dots,s_5)$ of $2\times 2$ matrices, "
            r"the \emph{fiber is a gauge orbit} ($\mathrm{FibreIsOrbit}(s)$) "
            r"if every other block tuple $s'$ with the same canonical product "
            r"as $s$ is obtained from $s$ by a gauge transformation: "
            r"there exists $g \in \mathrm{GL}_2(K)$ such that $s'_i = g s_i g^{-1}$ "
            r"for all $i$."
        ),
    ),
    dict(
        label="thm:fibreIsOrbit-of-omega6",
        title="Omega₆ condition implies fiber is a gauge orbit",
        chapter=4,
        kind="theorem",
        abbr="Thm",
        lean=[
            dict(name="IntegrableSystems.Simplex.GaugeClass2.fibreIsOrbit_of_omega6",
                 file="IntegrableSystems/Simplex/GaugeClass2/Sharp.lean"),
        ],
        uses=["def:fibreIsOrbit"],
        lean_status="lean_ok",
        body=(
            r"If the block tuple $s$ satisfies the $\Omega_6$ condition "
            r"(a set of explicit non-degeneracy inequalities on the six blocks), "
            r"then $\mathrm{FibreIsOrbit}(s)$ holds: the product fiber is a "
            r"single gauge orbit."
        ),
    ),
    dict(
        label="lem:not-fibreIsOrbit-slot1",
        title="Obstruction criterion when a diagonal entry vanishes",
        chapter=4,
        kind="lemma",
        abbr="Lem",
        lean=[
            dict(name="IntegrableSystems.Simplex.GaugeClass2.not_fibreIsOrbit_of_slot1_a",
                 file="IntegrableSystems/Simplex/GaugeClass2/Sharp.lean"),
        ],
        uses=["def:fibreIsOrbit"],
        lean_status="lean_ok",
        body=(
            r"If the block tuple $s$ has all blocks invertible and $s_1^{00} = 0$ "
            r"(the $(0,0)$-entry of the first block vanishes), then "
            r"$\mathrm{FibreIsOrbit}(s)$ fails: the fiber contains two distinct "
            r"gauge orbits. The same holds when $s_1^{11} = 0$ or when "
            r"the fourth block $s_4$ has a vanishing diagonal entry."
        ),
    ),
    dict(
        label="thm:omega6-iff-fibreIsOrbit",
        title="Omega₆ characterizes gauge orbits",
        chapter=4,
        kind="theorem",
        abbr="Thm",
        lean=[
            dict(name="IntegrableSystems.Simplex.GaugeClass2.omega6_iff_fibreIsOrbit",
                 file="IntegrableSystems/Simplex/GaugeClass2/Sharp.lean"),
        ],
        uses=["thm:fibreIsOrbit-of-omega6", "lem:not-fibreIsOrbit-slot1"],
        lean_status="lean_ok",
        body=(
            r"For a block tuple $s$ with all blocks invertible and $s_3^{00} \ne 0$, "
            r"$$\Omega_6(s) \iff \mathrm{FibreIsOrbit}(s).$$"
            r"The $\Omega_6$ condition is therefore both necessary and sufficient "
            r"for the product fiber to be a single gauge orbit."
        ),
    ),
    dict(
        label="thm:vasconcelos-rigidity",
        title="Finite formally étale algebras over 𝔸ⁿ are isomorphisms",
        chapter=4,
        kind="theorem",
        abbr="Thm",
        lean=[
            dict(name="IntegrableSystems.Simplex.TetrahedronColDirEtale.finite_formallyEtale_mvPolynomial_bijective",
                 file="Challenge.lean"),
        ],
        uses=["thm:omega6-iff-fibreIsOrbit"],
        lean_status="lean_sorry",
        body=(
            r"Let $K$ be an algebraically closed field of characteristic zero, "
            r"$n \ge 1$, and $C$ a domain over $K$ that is a finite and formally "
            r"étale $K[x_1,\dots,x_n]$-algebra. Then the structure map "
            r"$K[x_1,\dots,x_n] \to C$ is bijective. "
            r"Equivalently, $\pi_1^{\mathrm{\acute{e}t}}(\mathbb{A}^n_K) = 1$: "
            r"the affine $n$-space over an algebraically closed field of "
            r"characteristic zero has trivial étale fundamental group."
        ),
    ),
    dict(
        label="thm:etale-affine-plane",
        title="Affine plane specialization of étale rigidity",
        chapter=4,
        kind="theorem",
        abbr="Thm",
        lean=[
            dict(name="IntegrableSystems.Simplex.TetrahedronColDirEtale.finite_formallyEtale_affinePlane_bijective",
                 file="Challenge.lean"),
        ],
        uses=["thm:vasconcelos-rigidity"],
        lean_status="lean_sorry",
        body=(
            r"Let $K$ be an algebraically closed field of characteristic zero "
            r"and $C$ a domain over $K$ that is a finite and formally étale "
            r"$K[x_1, x_2]$-algebra. Then $K[x_1, x_2] \xrightarrow{\sim} C$. "
            r"This is the $n=2$ case of Vasconcelos's theorem, supplying the "
            r"algebraic rigidity needed for birational tetrahedron maps over $\mathbb{A}^2$."
        ),
    ),

    # ── Chapter 5: Newton Polytopes in ℤ³ ────────────────────────────────────
    dict(
        label="def:set-mixed-volume",
        title="Set-theoretic mixed volume in ℝ³",
        chapter=5,
        kind="definition",
        abbr="Def",
        lean=[
            dict(name="IntegrableSystems.Simplex.TetrahedronPolytopes.setMixedVolume",
                 file="Challenge.lean"),
        ],
        uses=[],
        lean_status="lean_sorry",
        body=(
            r"For measurable sets $P, Q, R \subseteq \mathbb{R}^3$, the "
            r"\emph{set-theoretic mixed volume} is "
            r"$$\mathrm{MV}(P,Q,R) = \mathrm{vol}(P+Q+R) - \mathrm{vol}(P+Q) "
            r"- \mathrm{vol}(P+R) - \mathrm{vol}(Q+R) + \mathrm{vol}(P) + "
            r"\mathrm{vol}(Q) + \mathrm{vol}(R),$$"
            r"where $+$ denotes the Minkowski sum. For non-empty bodies this "
            r"coincides with the classical mixed volume $6\,[\![P,Q,R]\!]$."
        ),
    ),
    dict(
        label="def:polytope-characteristic-mv",
        title="Polytope characteristic mixed volume",
        chapter=5,
        kind="definition",
        abbr="Def",
        lean=[
            dict(name="IntegrableSystems.Simplex.TetrahedronPolytopes.polytopeCharacteristicMV",
                 file="Challenge.lean"),
        ],
        uses=["def:set-mixed-volume"],
        lean_status="lean_sorry",
        body=(
            r"Given a triple of integer $3\times 3$ matrices $B = (B_0, B_1, B_2)$ "
            r"and a lattice polytope $N \subseteq \mathbb{R}^3$, the "
            r"\emph{polytope characteristic mixed volume} is "
            r"$$\mathrm{pMV}(B, N) = \mathrm{MV}(B_0(N),\, B_1(N),\, B_2(N)),$$"
            r"where $B_i(N) = \{B_i v : v \in N\}$ is the image of $N$ "
            r"under the linear map of $B_i$. The constraint $\mathrm{pMV}(B,N)=1$ "
            r"selects \emph{unit-mixed-volume} polytopes for the gauge orbit."
        ),
    ),
    dict(
        label="def:d0-matrices",
        title="The d0 Lax matrix data",
        chapter=5,
        kind="definition",
        abbr="Def",
        lean=[
            dict(name="IntegrableSystems.Simplex.TetrahedronPolytopes.d0F",
                 file="Challenge.lean"),
            dict(name="IntegrableSystems.Simplex.TetrahedronPolytopes.d0R",
                 file="Challenge.lean"),
        ],
        uses=[],
        lean_status="lean_sorry",
        body=(
            r"The \emph{d0 forward matrix triple} $d0F = (d0F_0, d0F_1, d0F_2)$ "
            r"and \emph{d0 reverse matrix triple} $d0R$ are explicit integer "
            r"$3\times 3$ matrices encoding the leading-order Newton polytope "
            r"data of the forward and reverse Lax operators for the d0 gauge locus."
        ),
    ),
    dict(
        label="def:b0-matrices",
        title="The b0 Lax matrix data",
        chapter=5,
        kind="definition",
        abbr="Def",
        lean=[
            dict(name="IntegrableSystems.Simplex.TetrahedronPolytopes.b0F",
                 file="Challenge.lean"),
            dict(name="IntegrableSystems.Simplex.TetrahedronPolytopes.b0R",
                 file="Challenge.lean"),
        ],
        uses=[],
        lean_status="lean_sorry",
        body=(
            r"The \emph{b0 forward matrix triple} $b0F$ and \emph{b0 reverse "
            r"matrix triple} $b0R$ are explicit integer $3\times 3$ matrices "
            r"encoding the Newton polytope data for the b0 gauge locus. "
            r"They differ from d0 in the off-diagonal block structure."
        ),
    ),
    dict(
        label="def:d0-polytopes",
        title="The four d0 Newton polytope types",
        chapter=5,
        kind="definition",
        abbr="Def",
        lean=[
            dict(name="IntegrableSystems.Simplex.TetrahedronPolytopes.d0T",
                 file="Challenge.lean"),
            dict(name="IntegrableSystems.Simplex.TetrahedronPolytopes.d0D2",
                 file="Challenge.lean"),
            dict(name="IntegrableSystems.Simplex.TetrahedronPolytopes.d0D3",
                 file="Challenge.lean"),
        ],
        uses=["def:d0-matrices"],
        lean_status="lean_sorry",
        body=(
            r"The four orbit representatives for the d0 locus are lattice "
            r"polytopes in $\mathbb{Z}^3$: "
            r"$$d0T = \mathrm{conv}\{e_1,e_2,e_3\}, \quad "
            r"d0T^- = \mathrm{conv}\{-e_1,-e_2,-e_3\},$$"
            r"$$d0D_2 = \mathrm{conv}\{e_3,e_2+e_3,e_1,e_1+e_3\}, \quad "
            r"d0D_3 = \mathrm{conv}\{e_2,e_2+e_3,e_1,e_1+e_2\},$$"
            r"where $e_1,e_2,e_3$ are the standard basis vectors."
        ),
    ),
    dict(
        label="def:b0-polytopes",
        title="The four b0 Newton polytope types",
        chapter=5,
        kind="definition",
        abbr="Def",
        lean=[
            dict(name="IntegrableSystems.Simplex.TetrahedronPolytopes.b0B1",
                 file="Challenge.lean"),
            dict(name="IntegrableSystems.Simplex.TetrahedronPolytopes.b0B2",
                 file="Challenge.lean"),
            dict(name="IntegrableSystems.Simplex.TetrahedronPolytopes.b0B3",
                 file="Challenge.lean"),
            dict(name="IntegrableSystems.Simplex.TetrahedronPolytopes.b0B4",
                 file="Challenge.lean"),
        ],
        uses=["def:b0-matrices"],
        lean_status="lean_sorry",
        body=(
            r"The four orbit representatives for the b0 locus are: "
            r"$$b0B_1 = \mathrm{conv}\{e_3, e_2, e_2+e_3, e_1+e_3\},$$"
            r"$$b0B_2 = \mathrm{conv}\{e_2, e_1, e_1+e_3, e_1+e_2\},$$"
            r"$$b0B_3 = \mathrm{conv}\{e_2+e_3, 2e_2, e_1+e_3\},$$"
            r"$$b0B_4 = \mathrm{conv}\{2e_2, e_1+e_3, e_1+e_2\}.$$"
        ),
    ),
    dict(
        label="thm:polytopes-d0",
        title="Classification of d0 unit-mixed-volume lattice polytopes",
        chapter=5,
        kind="theorem",
        abbr="Thm",
        lean=[
            dict(name="IntegrableSystems.Simplex.TetrahedronPolytopes.thm_polytopes_d0",
                 file="Challenge.lean"),
        ],
        uses=["def:polytope-characteristic-mv", "def:d0-polytopes",
              "def:d0-matrices"],
        lean_status="lean_sorry",
        body=(
            r"Let $N \subseteq \mathbb{R}^3$ be a lattice polytope of "
            r"affine dimension $\ge 1$. Then "
            r"$$\mathrm{pMV}(d0F, N) = 1 \text{ and } \mathrm{pMV}(d0R, N) = 1$$"
            r"if and only if $N$ is a lattice translate of one of the four types "
            r"$d0T$, $d0T^-$, $d0D_2$, $d0D_3$. "
            r"These are the \emph{d0 orbit} Newton polytopes of simultaneous "
            r"unit mixed volume."
        ),
    ),
    dict(
        label="thm:polytopes-b0",
        title="Classification of b0 unit-mixed-volume lattice polytopes",
        chapter=5,
        kind="theorem",
        abbr="Thm",
        lean=[
            dict(name="IntegrableSystems.Simplex.TetrahedronPolytopes.thm_polytopes_b0",
                 file="Challenge.lean"),
        ],
        uses=["def:polytope-characteristic-mv", "def:b0-polytopes",
              "def:b0-matrices"],
        lean_status="lean_sorry",
        body=(
            r"Let $N \subseteq \mathbb{R}^3$ be a lattice polytope of "
            r"affine dimension $\ge 1$. Then "
            r"$$\mathrm{pMV}(b0F, N) = 1 \text{ and } \mathrm{pMV}(b0R, N) = 1$$"
            r"if and only if $N$ is a lattice translate of one of the four types "
            r"$b0B_1$, $b0B_2$, $b0B_3$, $b0B_4$. "
            r"These are the \emph{b0 orbit} Newton polytopes of simultaneous "
            r"unit mixed volume."
        ),
    ),
]

# ---------------------------------------------------------------------------
# Helpers
# ---------------------------------------------------------------------------
def make_id(label: str) -> str:
    return hashlib.md5(label.encode()).hexdigest()[:12]

def num_str(ch: int, pos: int) -> str:
    return f"{ch + 1}.{pos + 1}"

def lean_status_overall(stmt: dict) -> str:
    statuses = {L["name"]: stmt["lean_status"] for L in stmt["lean"]}
    if not stmt["lean"]:
        return "empty"
    return stmt["lean_status"]

# Build lookup tables
_label_to_id   = {s["label"]: make_id(s["label"]) for s in STMTS}
_label_to_stmt = {s["label"]: s for s in STMTS}

# Assign numbering within chapters
_ch_counters: dict[int, int] = {}
for s in STMTS:
    ch = s["chapter"]
    _ch_counters[ch] = _ch_counters.get(ch, 0) + 1
    s["_num"] = f"{ch + 1}.{_ch_counters[ch]}"

# ---------------------------------------------------------------------------
# graph.json entries
# ---------------------------------------------------------------------------
KIND_ABBR = {"definition": "Def", "theorem": "Thm", "lemma": "Lem",
             "proposition": "Prop", "corollary": "Cor", "remark": "Rmk"}

def make_graph_entry(s: dict) -> dict:
    deps = []
    for dep_label in s.get("uses", []):
        dep = _label_to_stmt.get(dep_label)
        if dep is None:
            continue
        deps.append({
            "id":    make_id(dep_label),
            "title": dep["title"],
            "label": dep_label,
            "type":  "uses",
        })
    lean_list = []
    for L in s.get("lean", []):
        lean_list.append({
            "name":   L["name"],
            "status": s["lean_status"],
            "file":   L["file"],
            "code":   "",
        })
    return {
        "id":           make_id(s["label"]),
        "label":        s["label"],
        "title":        s["title"],
        "chapter":      CHAPTERS[s["chapter"]],
        "kind":         s["kind"],
        "level":        None,
        "ref":          None,
        "sketch":       False,
        "body":         s["body"],
        "lean_status":  s["lean_status"],
        "mathlib_name": None,
        "status":       None,
        "tags":         None,
        "lean":         lean_list,
        "deps":         deps,
        "reviewed":     False,
        "maths_verdict": None,
        "lean_verdict": None,
        "reviews":      [],
        "comments":     [],
    }

# ---------------------------------------------------------------------------
# DOT graph → SVG
# ---------------------------------------------------------------------------
def build_dot() -> str:
    lines = ["digraph overview {",
             '  graph [rankdir=LR, bgcolor=transparent, fontname="sans-serif"];',
             '  node  [shape=box, style=filled, fontname="sans-serif", fontsize=10, '
             'margin="0.12,0.07"];',
             '  edge  [arrowsize=0.6];']
    colors = {
        "lean_ok":    "#c8f7c5",
        "lean_sorry": "#fde9a2",
        "empty":      "#e8e8e8",
    }
    for s in STMTS:
        fill  = colors.get(s["lean_status"], "#e8e8e8")
        shape = "diamond" if s["kind"] == "definition" else "box"
        label = s["label"].replace('"', '\\"')
        title = s["title"].replace('"', '\\"')[:40]
        lines.append(f'  "{label}" [label="{title}", fillcolor="{fill}", shape={shape}];')
    for s in STMTS:
        for dep in s.get("uses", []):
            if dep in _label_to_stmt:
                sl = s["label"].replace('"', '\\"')
                dl = dep.replace('"', '\\"')
                lines.append(f'  "{dl}" -> "{sl}";')
    lines.append("}")
    return "\n".join(lines)

def render_dot(dot_src: str) -> str:
    result = subprocess.run(
        ["/usr/bin/dot", "-Tsvg"],
        input=dot_src.encode(),
        capture_output=True,
    )
    if result.returncode != 0:
        print("WARNING: dot failed:", result.stderr.decode(), file=sys.stderr)
        return '<svg xmlns="http://www.w3.org/2000/svg" width="1" height="1"></svg>'
    return result.stdout.decode()

# ---------------------------------------------------------------------------
# data.json / project.json blocks
# ---------------------------------------------------------------------------
def make_stmt_block(s: dict, pos_in_chapter: int) -> dict:
    deps_enrich = []
    for dep_label in s.get("uses", []):
        dep = _label_to_stmt.get(dep_label)
        if dep is None:
            continue
        deps_enrich.append({
            "id":    make_id(dep_label),
            "title": dep["title"],
            "label": dep_label,
            "type":  "uses",
        })
    lean_list_raw = [L["name"] for L in s.get("lean", [])]
    lean_enrich = []
    for L in s.get("lean", []):
        lean_enrich.append({
            "name":   L["name"],
            "status": s["lean_status"],
            "file":   L["file"],
            "code":   "",
        })
    abbr_map = {"definition": "Def", "theorem": "Thm", "lemma": "Lem",
                "proposition": "Prop", "corollary": "Cor", "remark": "Rmk"}
    return {
        "t":            "stmt",
        "label":        s["label"],
        "labels":       [s["label"]],
        "title":        s["title"],
        "content_type": s["kind"],
        "lean":         lean_list_raw,
        "uses":         s.get("uses", []),
        "leanok":       False,
        "mathlibok":    False,
        "sketch":       False,
        "level":        None,
        "ref":          None,
        "body":         s["body"],
        "num":          s["_num"],
        "abbr":         abbr_map.get(s["kind"], "Def"),
        "id":           make_id(s["label"]),
        "enrich": {
            "lean_status":    s["lean_status"],
            "mathlib_name":   None,
            "reviewed":       False,
            "maths_verdict":  None,
            "lean_verdict":   None,
            "lean":           lean_enrich,
            "deps":           deps_enrich,
            "reviews":        [],
            "comments":       [],
            "status":         None,
            "tags":           None,
            "ref":            None,
            "sketch":         False,
        },
    }

def build_chapters_data() -> list[dict]:
    chapters: dict[int, dict] = {}
    for i, title in enumerate(CHAPTERS):
        chapters[i] = {"title": title, "blocks": [], "labels": [f"ch:{i}"]}

    # Group by chapter
    ch_pos: dict[int, int] = {}
    for s in STMTS:
        ch = s["chapter"]
        pos = ch_pos.get(ch, 0)
        ch_pos[ch] = pos + 1
        chapters[ch]["blocks"].append(make_stmt_block(s, pos))

    return [chapters[i] for i in range(len(CHAPTERS))]

# ---------------------------------------------------------------------------
# coverage.json (minimal)
# ---------------------------------------------------------------------------
def build_coverage() -> dict:
    roots: dict[str, list[str]] = {}
    for s in STMTS:
        for L in s.get("lean", []):
            name = L["name"]
            roots.setdefault(name, []).append(s["label"])
    return {
        "kind":                   "discrete",
        "roots":                  roots,
        "required_nodes":         [s["label"] for s in STMTS],
        "source_hashes":          {},
        "kernel":                 "lean",
        "grouped_original_nodes": {},
        "excluded":               [],
    }

# ---------------------------------------------------------------------------
# index.html
# ---------------------------------------------------------------------------
THEME = {
    "accent":       "#4a3728",
    "accentDark":   "#2d1f14",
    "gradientFrom": "#f9f4ee",
    "gradientTo":   "#f0ece4",
    "pillBg":       "#f9f4ee",
    "pillText":     "#4a3728",
}

TET_SVG = (
    "data:image/svg+xml;base64,"
    "PHN2ZyB4bWxucz0iaHR0cDovL3d3dy53My5vcmcvMjAwMC9zdmciIHZpZXdCb3g9IjAgMCAyMDAg"
    "MTgwIiBmaWxsPSJub25lIj4KICA8cG9seWdvbiBwb2ludHM9IjEwMCwxMCA0MCwxNTAgMTYwLDE1"
    "MCIgc3Ryb2tlPSIjNGEzNzI4IiBzdHJva2Utd2lkdGg9IjIiLz4KICA8bGluZSB4MT0iMTAwIiB5"
    "MT0iMTAiIHgyPSI3NSIgeTI9IjEwMCIgc3Ryb2tlPSIjNGEzNzI4IiBzdHJva2Utd2lkdGg9IjEu"
    "NSIgc3Ryb2tlLWRhc2hhcnJheT0iNiAzIi8+CiAgPGxpbmUgeDE9IjQwIiB5MT0iMTUwIiB4Mj0i"
    "NzUiIHkyPSIxMDAiIHN0cm9rZT0iIzRhMzcyOCIgc3Ryb2tlLXdpZHRoPSIxLjUiIHN0cm9rZS1k"
    "YXNoYXJyYXk9IjYgMyIvPgogIDxsaW5lIHgxPSIxNjAiIHkxPSIxNTAiIHgyPSI3NSIgeTI9IjEw"
    "MCIgc3Ryb2tlPSIjNGEzNzI4IiBzdHJva2Utd2lkdGg9IjEuNSIgc3Ryb2tlLWRhc2hhcnJheT0i"
    "NiAzIi8+CiAgPGcgc3Ryb2tlPSIjNGEzNzI4IiBmaWxsPSIjZjlmNGVlIiBzdHJva2Utd2lkdGg9"
    "IjEuNSI+CiAgICA8Y2lyY2xlIGN4PSIxMDAiIGN5PSIxMCIgcj0iNSIvPgogICAgPGNpcmNsZSBj"
    "eD0iNDAiIGN5PSIxNTAiIHI9IjUiLz4KICAgIDxjaXJjbGUgY3g9IjE2MCIgY3k9IjE1MCIgcj0i"
    "NSIvPgogICAgPGNpcmNsZSBjeD0iNzUiIGN5PSIxMDAiIHI9IjUiLz4KICA8L2c+Cjwvc3ZnPgo="
)

def stats() -> dict:
    total = len(STMTS)
    done  = sum(1 for s in STMTS if s["lean_status"] == "lean_ok")
    sorry = sum(1 for s in STMTS if s["lean_status"] == "lean_sorry")
    empty = sum(1 for s in STMTS if s["lean_status"] == "empty")
    pct   = round(done * 100 / total) if total else 0
    return {"statements": total, "done": done, "partial": sorry,
            "todo": empty, "pct": pct}

HGRAPH_DATA = {
    "title":       "Tetrahedron Obstructions · Blueprint",
    "subtitle":    "Gauge obstructions to the tetrahedron and higher simplex equations",
    "brand":       None,
    "overviewHtml": None,
    "tabs":        [],
    "footer":      None,
    "sections": [{
        "category": None,
        "subtitle": None,
        "theme":    THEME,
        "projects": [{
            "name":        "Tetrahedron Obstructions",
            "root":        "tet",
            "category":    None,
            "author":      None,
            "bookTitle":   None,
            "tag":         None,
            "links":       None,
            "icon":        None,
            "image":       TET_SVG,
            "imageAlt":    "Tetrahedron with one interior vertex",
            "imageOffset": None,
            "imageFit":    "contain",
            "blurb":       None,
            "theme":       THEME,
            "stats":       stats(),
        }],
    }],
}

INDEX_HTML = """\
<!doctype html>
<html lang="en">
  <head>
    <meta charset="UTF-8" />
    <meta name="viewport" content="width=device-width, initial-scale=1.0" />
    <title>Tetrahedron Obstructions · Blueprint</title>
    <script>window.__HGRAPH_DATA__={data}</script>
    <script type="module" crossorigin src="./assets/index-C4TMhbz3.js"></script>
    <link rel="stylesheet" crossorigin href="./assets/index-BXW1kTPG.css">
  <link rel="stylesheet" href="./reader.css"><script type="module" src="./reader-bridge.js"></script><link rel="stylesheet" href="./reader-current.css"><link rel="stylesheet" href="./oldschool.css"><script type="module" src="./reader-current.js"></script></head>
  <body><header class="blueprint-site-nav"><a class="blueprint-site-brand" href="/web/"><span aria-hidden="true">◇</span> Tetrahedron Obstructions</a><nav aria-label="Main"><a href="/web/">Home</a><a href="/web/blueprint/#/tet" aria-current="page">Blueprint</a><a href="/paper/tetrahedron-refactorization.pdf">Paper</a><a href="https://github.com/kejace/tetrahedron-obstructions">GitHub</a></nav></header>
    <div id="root"></div>
  </body>
</html>
"""

# ---------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------
def main():
    tet_dir = OUT / "tet"
    ch_dir  = tet_dir / "chapters"
    ch_dir.mkdir(parents=True, exist_ok=True)

    # Build data
    chapters_data = build_chapters_data()

    # project.json (enriched)
    refs: dict[str, dict] = {}
    for i, ch in enumerate(chapters_data):
        refs[f"ch:{i}"] = {"num": str(i + 1), "id": None,
                            "abbr": "Chapter", "kind": "chap",
                            "ch": i, "anchor": ""}
        for block in ch["blocks"]:
            if block["t"] == "stmt":
                refs[block["label"]] = {
                    "num":    block["num"],
                    "id":     block["id"],
                    "abbr":   block["abbr"],
                    "kind":   block["content_type"],
                    "ch":     i,
                    "anchor": "",
                }

    project = {"title": "Tetrahedron Obstructions", "mode": "doc",
               "refs": refs, "chapters": chapters_data}
    (tet_dir / "project.json").write_text(
        json.dumps(project, ensure_ascii=False, indent=2), encoding="utf-8")

    # data.json (same without refs)
    data = {"title": "Tetrahedron Obstructions", "mode": "doc",
             "chapters": chapters_data}
    (tet_dir / "data.json").write_text(
        json.dumps(data, ensure_ascii=False, indent=2), encoding="utf-8")

    # chapters/{i}.json
    for i, ch in enumerate(chapters_data):
        (ch_dir / f"{i}.json").write_text(
            json.dumps(ch, ensure_ascii=False, indent=2), encoding="utf-8")

    # graph.json
    entries = [make_graph_entry(s) for s in STMTS]
    dot_src = build_dot()
    svg     = render_dot(dot_src)
    graph   = {"entries": entries, "gvsvg": {"overview": svg}}
    (tet_dir / "graph.json").write_text(
        json.dumps(graph, ensure_ascii=False), encoding="utf-8")

    # extrefs.json
    (tet_dir / "extrefs.json").write_text("{}", encoding="utf-8")

    # coverage.json
    (tet_dir / "coverage.json").write_text(
        json.dumps(build_coverage(), ensure_ascii=False, indent=2), encoding="utf-8")

    # proof-provenance.json
    (tet_dir / "proof-provenance.json").write_text("[]", encoding="utf-8")

    # current-proof-provenance.json
    cpp = {
        "recorded_at": "2026-12-10T00:00:00+00:00",
        "revision":    "main",
        "base_commit": "",
        "scope":       "tetrahedron-obstructions",
        "files":       {},
        "root_headers": [],
        "audited_declarations": [],
        "evidence":    {},
        "full_build":  False,
        "appendix_audit_counts": {},
        "shared_construction_audit": {},
        "comparator_scope": [],
    }
    (tet_dir / "current-proof-provenance.json").write_text(
        json.dumps(cpp, ensure_ascii=False, indent=2), encoding="utf-8")

    # proof-source-resolutions.json
    (tet_dir / "proof-source-resolutions.json").write_text("{}", encoding="utf-8")

    # figures.json
    (OUT / "figures.json").write_text("{}", encoding="utf-8")

    # index.html
    hgraph_json = json.dumps(HGRAPH_DATA, ensure_ascii=False)
    (OUT / "index.html").write_text(
        INDEX_HTML.replace("{data}", hgraph_json), encoding="utf-8")

    # Summary
    total = len(STMTS)
    done  = sum(1 for s in STMTS if s["lean_status"] == "lean_ok")
    sorry = sum(1 for s in STMTS if s["lean_status"] == "lean_sorry")
    empty = sum(1 for s in STMTS if s["lean_status"] == "empty")
    print(f"Blueprint generated: {total} statements "
          f"({done} lean_ok, {sorry} lean_sorry, {empty} empty)")
    print(f"Output: {OUT}")


if __name__ == "__main__":
    main()
