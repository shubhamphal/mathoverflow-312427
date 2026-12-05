module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Simple
public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Artinian.Ring

/-!
# Challenge: Sum and Spectrum of Projective Dimensions of Simple Modules (MathOverflow 312427)

Standalone statement module declaring all public definitions, structures, instances, and theorem
signatures of `Mathoverflow312427` with theorem proofs replaced by `sorry` for kernel-level
verification via `comparator`.
-/

@[expose] public section

namespace Mathoverflow312427

section

open CategoryTheory

universe u

/-- The left global dimension of a ring `A`, defined as the supremum of the projective dimensions
of all left `A`-modules in `ModuleCat.{u} A`. -/
noncomputable def globalDimension (A : Type u) [Ring A] : WithBot ℕ∞ :=
  ⨆ (M : ModuleCat.{u} A), projectiveDimension M

/-- A family `S : Fin t → ModuleCat.{u} A` is a complete irredundant list of simple left
`A`-modules if each `S i` is simple, distinct indices are non-isomorphic, and every simple left
`A`-module is isomorphic to some `S i`. -/
def IsCompleteSimpleFamily {A : Type u} [Ring A] {t : ℕ}
    (S : Fin t → ModuleCat.{u} A) : Prop :=
  (∀ i, Simple (S i)) ∧
    (∀ i j, i ≠ j → IsEmpty (S i ≅ S j)) ∧
      (∀ (M : ModuleCat.{u} A), Simple M → ∃ i, Nonempty (M ≅ S i))

/-- A tuple `p : Fin t → ℕ` records the projective dimensions of the family `S`. -/
def IsSimplePDTuple {A : Type u} [Ring A] {t : ℕ}
    (S : Fin t → ModuleCat.{u} A) (p : Fin t → ℕ) : Prop :=
  ∀ i, projectiveDimension (S i) = p i

/-- A ring `A` is connected if it is nontrivial and its only central idempotents are `0` and
`1`. -/
def IsConnectedRing (A : Type u) [Ring A] : Prop :=
  Nontrivial A ∧ ∀ e : A, IsIdempotentElem e → (∀ x : A, e * x = x * e) → e = 0 ∨ e = 1

/-- A finite-dimensional `k`-algebra `A` is split-basic with `t` simple modules if `A` modulo a
nilpotent two-sided ideal `I` is `k`-algebra isomorphic to the product `Fin t → k`. -/
def IsSplitBasicAlgebra (k A : Type u) [Field k] [Ring A] [Algebra k A] (t : ℕ) : Prop :=
  ∃ I : TwoSidedIdeal A,
    (∃ m : ℕ, ∀ x : A, x ∈ (I.asIdeal ^ m : Ideal A) → x = 0) ∧
      ∃ φ : A →ₐ[k] (Fin t → k), Function.Surjective φ ∧ ∀ x : A, φ x = 0 ↔ x ∈ I

/-- The admissible simple projective-dimension tuples for global dimension `n` and `t` simple
modules: every entry is at most `n`, and both `n` and `n - 1` appear. -/
def IsAdmissiblePDTuple (n : ℕ) {t : ℕ} (p : Fin t → ℕ) : Prop :=
  (∀ i, p i ≤ n) ∧ (∃ i, p i = n) ∧ (∃ j, p j = n - 1)

/-- The set of sums `φ(A) = ∑ i, pd_A(S_i)` realized by finite-dimensional `k`-algebras `A` of
left global dimension `n` with `t` isomorphism classes of simple left `A`-modules. -/
def realizedPDSums (k : Type u) [Field k] (n t : ℕ) : Set ℕ :=
  {s : ℕ | ∃ (A : Type u) (_ : Ring A) (_ : Algebra k A) (_ : Module.Finite k A),
    globalDimension A = n ∧
      ∃ (S : Fin t → ModuleCat.{u} A) (p : Fin t → ℕ),
        IsCompleteSimpleFamily S ∧ IsSimplePDTuple S p ∧ ∑ i, p i = s}

/-- The set of sums `φ(A) = ∑ i, pd_A(S_i)` realized by connected split-basic finite-dimensional
`k`-algebras `A` with `globalDimension A = n`, `globalDimension Aᵐᵒᵖ = n`, and `t` simple
modules. -/
def realizedConnectedBasicPDSums (k : Type u) [Field k] (n t : ℕ) : Set ℕ :=
  {s : ℕ | ∃ (A : Type u) (_ : Ring A) (_ : Algebra k A) (_ : Module.Finite k A),
    IsConnectedRing A ∧ IsSplitBasicAlgebra k A t ∧
      globalDimension A = n ∧ globalDimension Aᵐᵒᵖ = n ∧
        ∃ (S : Fin t → ModuleCat.{u} A) (p : Fin t → ℕ),
          IsCompleteSimpleFamily S ∧ IsSimplePDTuple S p ∧ ∑ i, p i = s}

/-- **Auslander's global-dimension theorem for left Artinian rings**: for every nontrivial left
Artinian ring `A` with a complete irredundant family `S : Fin t → ModuleCat.{u} A` of simple left
`A`-modules whose projective dimensions are finite (`p : Fin t → ℕ`), the left global dimension of
`A` equals the maximum of `p i`. -/
theorem artinian_globalDimension_eq_sup {A : Type u} [Ring A] [IsArtinianRing A] [Nontrivial A]
    {t : ℕ} {S : Fin t → ModuleCat.{u} A} {p : Fin t → ℕ}
    (hS : IsCompleteSimpleFamily S) (hp : IsSimplePDTuple S p) :
    globalDimension A = Finset.univ.sup (fun i : Fin t => (p i : WithBot ℕ∞)) := by sorry

/-- **Universal left-Artinian No-Top-Gap theorem**: for every left Artinian ring `A` of finite left
global dimension `n ≥ 1` and every complete irredundant family `S : Fin t → ModuleCat.{u} A` of
simple left `A`-modules with projective dimensions `p : Fin t → ℕ`, we have `2 ≤ t` and
`IsAdmissiblePDTuple n p`, i.e., `∀ i, p i ≤ n`, `∃ i, p i = n`, and `∃ j, p j = n - 1`. -/
theorem artinian_no_top_gap {A : Type u} [Ring A] [IsArtinianRing A]
    {n t : ℕ} (hn : 1 ≤ n) (hgl : globalDimension A = n)
    {S : Fin t → ModuleCat.{u} A} {p : Fin t → ℕ}
    (hS : IsCompleteSimpleFamily S) (hp : IsSimplePDTuple S p) :
    2 ≤ t ∧ IsAdmissiblePDTuple n p := by sorry

/-- **Sharp universal two-sided bounds and extremal-multiset characterizations for left Artinian
rings**: every admissible tuple (and hence every left Artinian ring of left global dimension
`n ≥ 1` with `t` simple modules) satisfies `2 * n - 1 ≤ ∑ i, p i ≤ n * t - 1`, with upper
equality if and only if a unique index equals `n - 1` and all others equal `n`, and lower equality
if and only if one index equals `n`, one equals `n - 1`, and all others equal `0`. -/
theorem admissible_sum_bounds_and_cases {n t : ℕ} (hn : 1 ≤ n) {p : Fin t → ℕ}
    (hp : IsAdmissiblePDTuple n p) :
    2 * n - 1 ≤ ∑ i, p i ∧
      ∑ i, p i ≤ n * t - 1 ∧
      (∑ i, p i = n * t - 1 ↔ ∃ j : Fin t, p j = n - 1 ∧ ∀ i : Fin t, i ≠ j → p i = n) ∧
      (∑ i, p i = 2 * n - 1 ↔
        ∃ i₁ i₀ : Fin t, i₁ ≠ i₀ ∧ p i₁ = n ∧ p i₀ = n - 1 ∧
          ∀ i : Fin t, i ≠ i₁ → i ≠ i₀ → p i = 0) := by sorry

/-- Corollary for every left Artinian ring `A` of left global dimension `n ≥ 1`: its simple
projective dimensions exist as finite natural numbers summing into `[2 * n - 1, n * t - 1]`. -/
theorem artinian_simple_pd_sum_bounds {A : Type u} [Ring A] [IsArtinianRing A]
    {n t : ℕ} (hn : 1 ≤ n) (hgl : globalDimension A = n)
    {S : Fin t → ModuleCat.{u} A} (hS : IsCompleteSimpleFamily S) :
    2 ≤ t ∧ ∃ p : Fin t → ℕ, IsSimplePDTuple S p ∧ IsAdmissiblePDTuple n p ∧
      2 * n - 1 ≤ ∑ i, p i ∧ ∑ i, p i ≤ n * t - 1 := by sorry

/-- Exact inclusion-exclusion count of admissible ordered tuples: for every `n ≥ 1` and `t ≥ 2`,
the number of admissible tuples `p : Fin t → Fin (n + 1)` (equivalently `p : Fin t → ℕ` with
`IsAdmissiblePDTuple n p`) equals `(n + 1) ^ t - 2 * n ^ t + (n - 1) ^ t`. -/
theorem card_admissible_ordered_tuples (n t : ℕ) (hn : 1 ≤ n) :
    Nat.card {p : Fin t → ℕ // IsAdmissiblePDTuple n p} + 2 * n ^ t =
      (n + 1) ^ t + (n - 1) ^ t ∧
    Nat.card {p : Fin t → ℕ // IsAdmissiblePDTuple n p} =
      (n + 1) ^ t + (n - 1) ^ t - 2 * n ^ t := by sorry

/-- The unordered admissible simple projective-dimension multisets for global dimension `n` and `t`
simple modules. -/
def IsAdmissiblePDMultiset (n t : ℕ) (M : Multiset ℕ) : Prop :=
  M.card = t ∧ (∀ x ∈ M, x ≤ n) ∧ n ∈ M ∧ (n - 1) ∈ M

/-- Exact binomial count of admissible unordered multisets: for every `n ≥ 1` and `t ≥ 2`, there
are `Nat.choose (n + t - 2) (t - 2)` multisets `M : Multiset ℕ` satisfying
`IsAdmissiblePDMultiset n t M` (equivalently, multisets `Finset.univ.val.map p` as `p` ranges over
admissible tuples `Fin t → ℕ`). -/
theorem card_admissible_multisets (n t : ℕ) (hn : 1 ≤ n) (ht : 2 ≤ t) :
    Nat.card {M : Multiset ℕ // IsAdmissiblePDMultiset n t M} =
      Nat.choose (n + t - 2) (t - 2) := by sorry

/-- A quiver on vertex type `V` and arrow type `E` with a relation `zeroRel a b` of forbidden
length-two compositions `a * b = 0`, restricted to composable arrow pairs (`src a = tgt b`). -/
structure QuadMonomialQuiver (V E : Type) where
  /-- Source vertex of an arrow. -/
  src : E → V
  /-- Target vertex of an arrow. -/
  tgt : E → V
  /-- Forbidden length-two compositions `a * b = 0` (`a` applied after `b`). -/
  zeroRel : E → E → Prop
  /-- Every forbidden pair is composable (`src a = tgt b`). -/
  zeroRel_composable : ∀ ⦃a b : E⦄, zeroRel a b → src a = tgt b

/-- A quiver-relation isomorphism between two quadratic-monomial quivers: bijections on vertices
and arrows intertwining `src`, `tgt`, and `zeroRel`. -/
structure QuadMonomialQuiver.Iso {V₁ E₁ V₂ E₂ : Type}
    (Q₁ : QuadMonomialQuiver V₁ E₁) (Q₂ : QuadMonomialQuiver V₂ E₂) where
  /-- Bijection on vertices. -/
  vertEquiv : V₁ ≃ V₂
  /-- Bijection on arrows. -/
  arrowEquiv : E₁ ≃ E₂
  /-- Compatibility with source maps. -/
  map_src : ∀ e : E₁, Q₂.src (arrowEquiv e) = vertEquiv (Q₁.src e)
  /-- Compatibility with target maps. -/
  map_tgt : ∀ e : E₁, Q₂.tgt (arrowEquiv e) = vertEquiv (Q₁.tgt e)
  /-- Exact compatibility with forbidden length-two relations. -/
  map_zeroRel : ∀ a b : E₁, Q₂.zeroRel (arrowEquiv a) (arrowEquiv b) ↔ Q₁.zeroRel a b

/-- The opposite quadratic-monomial quiver, reversing every arrow and every forbidden pair. -/
def QuadMonomialQuiver.opp {V E : Type} (Q : QuadMonomialQuiver V E) :
    QuadMonomialQuiver V E where
  src := Q.tgt
  tgt := Q.src
  zeroRel a b := Q.zeroRel b a
  zeroRel_composable {_ _} h := (Q.zeroRel_composable h).symm

/-- Admissibility of an arrow word `l : List E` (read left-to-right as a composite `a₁ ⋯ aᵣ`)
starting at vertex `s : V` in a quadratic-monomial quiver `Q`. -/
inductive QuadMonomialQuiver.IsAdm {V E : Type} (Q : QuadMonomialQuiver V E) :
    V → List E → Prop
  /-- Trivial length-zero path `e_v` at vertex `v`. -/
  | nil (v : V) : Q.IsAdm v []
  /-- Single arrow `a` starting at `Q.src a`. -/
  | single (a : E) : Q.IsAdm (Q.src a) [a]
  /-- Prepending `a` to a nonempty admissible path `b :: l` when `src a = tgt b` and
  `¬ zeroRel a b`. -/
  | cons {s : V} {a b : E} {l : List E} :
      Q.src a = Q.tgt b → ¬ Q.zeroRel a b → Q.IsAdm s (b :: l) → Q.IsAdm s (a :: b :: l)

/-- The type of admissible paths in a quadratic-monomial quiver `Q`, forming the canonical basis of
its bound-quiver algebra `Q.Alg k`. -/
structure QuadMonomialQuiver.AdmPath {V E : Type} (Q : QuadMonomialQuiver V E) where
  /-- Starting (source) vertex of the path. -/
  start : V
  /-- Sequence of arrows read from last-applied (head) to first-applied (last). -/
  arrows : List E
  /-- Proof that `arrows` is an admissible path starting at `start`. -/
  adm : Q.IsAdm start arrows

/-- Target (ending) vertex of an admissible path in `Q`. -/
def QuadMonomialQuiver.AdmPath.target {V E : Type} {Q : QuadMonomialQuiver V E}
    (p : Q.AdmPath) : V :=
  match p.arrows with
  | [] => p.start
  | a :: _ => Q.tgt a

/-- Weak connectedness of the underlying undirected graph of a quiver `Q`. -/
def QuadMonomialQuiver.IsWeaklyConnected {V E : Type} (Q : QuadMonomialQuiver V E) : Prop :=
  Nonempty V ∧ ∀ u v : V, Relation.ReflTransGen
    (fun x y => ∃ a : E, (Q.src a = x ∧ Q.tgt a = y) ∨ (Q.src a = y ∧ Q.tgt a = x)) u v

/-- Bounded path length (nilpotency of the arrow ideal) for a quadratic-monomial quiver `Q`. -/
def QuadMonomialQuiver.HasPathBound {V E : Type} (Q : QuadMonomialQuiver V E) (B : ℕ) : Prop :=
  ∀ p : Q.AdmPath, p.arrows.length ≤ B

/-- The quadratic-monomial bound-quiver `k`-algebra `kQ / ⟨zeroRel⟩`, realized directly in
universe `u` as finitely supported `k`-linear combinations of admissible paths `Q.AdmPath`. -/
abbrev QuadMonomialQuiver.Alg {V E : Type} (Q : QuadMonomialQuiver V E) (k : Type u) [Field k] :
    Type u :=
  ULift.{u} Q.AdmPath →₀ k

/-- The Cartan matrix `C` of a quadratic-monomial quiver `Q`, with entry `C u v` counting
admissible paths from `v` to `u` (i.e. the multiplicity of `S_u` in `P_v`). -/
noncomputable def QuadMonomialQuiver.cartanMatrix {V E : Type}
    (Q : QuadMonomialQuiver V E) : Matrix V V ℤ :=
  fun u v => (Nat.card {p : Q.AdmPath // p.start = v ∧ p.target = u} : ℤ)

namespace QuadMonomialQuiver

section PathAlgebra

variable {V E : Type} {Q : QuadMonomialQuiver V E}

/-- Concatenation closure of `Q.IsAdm` when source matches target and no forbidden length-two
product crosses the boundary. -/
theorem isAdm_append {s₁ s₂ : V} {l₁ l₂ : List E}
    (h₁ : Q.IsAdm s₁ l₁) (h₂ : Q.IsAdm s₂ l₂)
    (hs : s₁ = AdmPath.target ⟨s₂, l₂, h₂⟩)
    (hnr : ∀ a ∈ l₁.getLast?, ∀ b ∈ l₂.head?, ¬ Q.zeroRel a b) :
    Q.IsAdm s₂ (l₁ ++ l₂) := by sorry

/-- Predicate asserting that admissible path `p` may be concatenated on the left of `q` without
creating a forbidden length-two subword at the junction. -/
def pathCanMul (p q : Q.AdmPath) : Prop :=
  p.start = q.target ∧ ∀ a ∈ p.arrows.getLast?, ∀ b ∈ q.arrows.head?, ¬ Q.zeroRel a b

/-- Concatenation of two composable admissible paths `p` and `q` when `pathCanMul p q` holds. -/
def pathConcat (p q : Q.AdmPath) (h : pathCanMul p q) : Q.AdmPath where
  start := q.start
  arrows := p.arrows ++ q.arrows
  adm := isAdm_append p.adm q.adm h.1 h.2

/-- Finiteness of `Q.AdmPath` whenever both `V` and `E` are finite and path lengths are bounded. -/
theorem finite_admPath_of_bound [Finite V] [Finite E] {B : ℕ}
    (hB : Q.HasPathBound B) : Finite Q.AdmPath := by sorry

/-- Product of two basis path elements in `Q.Alg k`: their concatenated path when composable and
relation-free at the junction, and `0` otherwise. -/
noncomputable def basisMul (Q : QuadMonomialQuiver V E) (k : Type u) [Field k]
    (p q : Q.AdmPath) : Q.Alg k :=
  @dite _ (pathCanMul p q) (Classical.propDecidable _)
    (fun h => Finsupp.single (ULift.up (pathConcat p q h)) 1)
    (fun _ => 0)

/-- Bilinear multiplication map on the path-basis space `Q.Alg k`. -/
noncomputable def algMulLin (Q : QuadMonomialQuiver V E) (k : Type u) [Field k] :
    Q.Alg k →ₗ[k] Q.Alg k →ₗ[k] Q.Alg k :=
  Finsupp.lsum k (R := k) fun p : ULift.{u} Q.AdmPath =>
    LinearMap.toSpanSingleton k (Q.Alg k →ₗ[k] Q.Alg k)
      (Finsupp.lsum k (R := k) fun q : ULift.{u} Q.AdmPath =>
        LinearMap.toSpanSingleton k (Q.Alg k) (basisMul Q k p.down q.down))

/-- Length-zero stationary admissible path `e_v` at vertex `v : V`. -/
def idPath (Q : QuadMonomialQuiver V E) (v : V) : Q.AdmPath :=
  ⟨v, [], .nil v⟩

/-- Multiplicative identity `∑ v, e_v` of `Q.Alg k`. -/
noncomputable def algOne (Q : QuadMonomialQuiver V E) [Fintype V]
    (k : Type u) [Field k] : Q.Alg k :=
  ∑ v : V, Finsupp.single (ULift.up (Q.idPath v)) (1 : k)

/-- Associativity of multiplication on `Q.Alg k`. -/
theorem algMulLin_assoc (Q : QuadMonomialQuiver V E) (k : Type u) [Field k]
    (x y z : Q.Alg k) :
    algMulLin Q k (algMulLin Q k x y) z = algMulLin Q k x (algMulLin Q k y z) := by sorry

/-- Left-identity law for `algOne Q k` on `Q.Alg k`. -/
theorem algMulLin_one_left (Q : QuadMonomialQuiver V E) [Fintype V]
    (k : Type u) [Field k] (x : Q.Alg k) :
    algMulLin Q k (algOne Q k) x = x := by sorry

/-- Right-identity law for `algOne Q k` on `Q.Alg k`. -/
theorem algMulLin_one_right (Q : QuadMonomialQuiver V E) [Fintype V]
    (k : Type u) [Field k] (x : Q.Alg k) :
    algMulLin Q k x (algOne Q k) = x := by sorry

/-- The ring structure on the quadratic-monomial bound-quiver algebra `Q.Alg k`. -/
noncomputable instance instRingAlg (Q : QuadMonomialQuiver V E) [Fintype V]
    (k : Type u) [Field k] : Ring (Q.Alg k) :=
  { (inferInstance : AddCommGroup (Q.Alg k)) with
    mul := fun x y => algMulLin Q k x y
    one := algOne Q k
    zero_mul := fun y => LinearMap.congr_fun (map_zero (algMulLin Q k)) y
    mul_zero := fun x => map_zero (algMulLin Q k x)
    left_distrib := fun x y z => map_add (algMulLin Q k x) y z
    right_distrib := fun x y z => LinearMap.congr_fun (map_add (algMulLin Q k) x y) z
    mul_assoc := algMulLin_assoc Q k
    one_mul := algMulLin_one_left Q k
    mul_one := algMulLin_one_right Q k }

/-- Left-scalar linearity of multiplication on `Q.Alg k`. -/
theorem algMulLin_smul_left (Q : QuadMonomialQuiver V E) (k : Type u) [Field k]
    (r : k) (x y : Q.Alg k) :
    algMulLin Q k (r • x) y = r • algMulLin Q k x y := by sorry

/-- Left scalar-identity law `(r • 1) * x = r • x` on `Q.Alg k`. -/
theorem algMul_smul_one_left (Q : QuadMonomialQuiver V E) [Fintype V] (k : Type u) [Field k]
    (r : k) (x : Q.Alg k) : (r • (1 : Q.Alg k)) * x = r • x := by sorry

/-- Right scalar-identity law `x * (r • 1) = r • x` on `Q.Alg k`. -/
theorem algMul_smul_one_right (Q : QuadMonomialQuiver V E) [Fintype V] (k : Type u) [Field k]
    (r : k) (x : Q.Alg k) : x * (r • (1 : Q.Alg k)) = r • x := by sorry

/-- The `k`-algebra structure on the quadratic-monomial bound-quiver algebra `Q.Alg k`. -/
noncomputable instance instAlgebraAlg (Q : QuadMonomialQuiver V E) [Fintype V]
    (k : Type u) [Field k] : Algebra k (Q.Alg k) :=
  Algebra.ofModule' (algMul_smul_one_left Q k) (algMul_smul_one_right Q k)

/-- Canonical `k`-basis of `Q.Alg k` indexed by `ULift.{u} Q.AdmPath`. -/
noncomputable def algBasis (Q : QuadMonomialQuiver V E)
    (k : Type u) [Field k] : Module.Basis (ULift.{u} Q.AdmPath) k (Q.Alg k) :=
  Finsupp.basisSingleOne

/-- Finite-dimensionality of `Q.Alg k` whenever `Q.AdmPath` is finite. -/
instance instModuleFiniteAlg (Q : QuadMonomialQuiver V E) [Finite Q.AdmPath]
    (k : Type u) [Field k] : Module.Finite k (Q.Alg k) :=
  Module.Finite.of_basis (algBasis Q k)

/-- Exact vector-space dimension of `Q.Alg k`: `finrank_k (Q.Alg k) = Nat.card Q.AdmPath`. -/
theorem finrank_alg (Q : QuadMonomialQuiver V E) [Finite Q.AdmPath]
    (k : Type u) [Field k] :
    Module.finrank k (Q.Alg k) = Nat.card Q.AdmPath := by sorry

/-- Every finite-dimensional quadratic-monomial algebra `Q.Alg k` on `Fin t` is split-basic. -/
theorem isSplitBasicAlgebra_alg {t : ℕ} {E : Type} (Q : QuadMonomialQuiver (Fin t) E)
    [Finite Q.AdmPath] (k : Type u) [Field k] :
    IsSplitBasicAlgebra k (Q.Alg k) t := by sorry

/-- Every weakly connected finite-dimensional quadratic-monomial algebra `Q.Alg k` is connected
(has no nontrivial central idempotents). -/
theorem isConnectedRing_alg (Q : QuadMonomialQuiver V E) [Fintype V] [Finite Q.AdmPath]
    (hconn : Q.IsWeaklyConnected) (k : Type u) [Field k] :
    IsConnectedRing (Q.Alg k) := by sorry

end PathAlgebra

end QuadMonomialQuiver

/-- Parity identity ensuring composability of opposite-parity arrows in `fibonacciQuiver n`. -/
theorem opp_parity_composable {i j : ℕ} (h : j % 2 ≠ i % 2) :
    (j + 1) % 2 = (i + 2) % 2 := by sorry

/-- The two-vertex Fibonacci quadratic-monomial quiver `fibonacciQuiver n` (Happel 1991, following
Green): vertices `Fin 2`, arrows `m : Fin n` with source `(m + 1) mod 2` and target `(m + 2) mod 2`,
and zero relations `j * i = 0` whenever `i < j` and `i, j` have opposite parity. -/
def fibonacciQuiver (n : ℕ) : QuadMonomialQuiver (Fin 2) (Fin n) where
  src m := ⟨(m.1 + 1) % 2, Nat.mod_lt _ Nat.two_pos⟩
  tgt m := ⟨(m.1 + 2) % 2, Nat.mod_lt _ Nat.two_pos⟩
  zeroRel j i := i.1 < j.1 ∧ j.1 % 2 ≠ i.1 % 2
  zeroRel_composable {_ _} h := Fin.ext (opp_parity_composable h.2)

/-- Every admissible path in `fibonacciQuiver n` has arrow length at most `n`. -/
theorem fibonacciQuiver_hasPathBound (n : ℕ) :
    (fibonacciQuiver n).HasPathBound n := by sorry

/-- Finiteness of admissible paths in `fibonacciQuiver n`. -/
instance instFiniteFibonacciAdmPath (n : ℕ) : Finite (fibonacciQuiver n).AdmPath :=
  QuadMonomialQuiver.finite_admPath_of_bound (fibonacciQuiver_hasPathBound n)

/-- Unit Cartan determinant for every Fibonacci quiver `fibonacciQuiver n`. -/
theorem fibonacciQuiver_cartan_det (n : ℕ) :
    (fibonacciQuiver n).cartanMatrix.det = 1 := by sorry

/-- Homological and structural package for the Fibonacci two-vertex algebra
`(fibonacciQuiver n).Alg k`: connected, split-basic, `finrank = F_{n + 3}` (with `F_0 = 0`,
`F_1 = 1`), `det C = 1`, `globalDimension A = globalDimension Aᵐᵒᵖ = n`, left simple projective
dimensions `(n - 1, n)`, and both left and right simple projective-dimension sums equal to
`2 * n - 1`. -/
theorem fibonacciAlg_properties (k : Type u) [Field k] {n : ℕ} (hn : 1 ≤ n) :
    IsConnectedRing ((fibonacciQuiver n).Alg k) ∧
      IsSplitBasicAlgebra k ((fibonacciQuiver n).Alg k) 2 ∧
      Module.finrank k ((fibonacciQuiver n).Alg k) = Nat.fib (n + 3) ∧
      (fibonacciQuiver n).cartanMatrix.det = 1 ∧
      globalDimension ((fibonacciQuiver n).Alg k) = n ∧
      globalDimension ((fibonacciQuiver n).Alg k)ᵐᵒᵖ = n ∧
      (∃ S : Fin 2 → ModuleCat.{u} ((fibonacciQuiver n).Alg k),
        IsCompleteSimpleFamily S ∧
          IsSimplePDTuple S (fun i => if i = 0 then n - 1 else n) ∧
          ∑ i : Fin 2, (if i = 0 then n - 1 else n) = 2 * n - 1) ∧
      (∃ S' : Fin 2 → ModuleCat.{u} ((fibonacciQuiver n).Alg k)ᵐᵒᵖ,
        IsCompleteSimpleFamily S' ∧
          ∃ p' : Fin 2 → ℕ, IsSimplePDTuple S' p' ∧ ∑ i : Fin 2, p' i = 2 * n - 1) := by sorry

/-- **Sharp Fibonacci minimum-dimension and rigidity theorem for two-vertex quadratic-monomial
algebras**: for every field `k : Type u`, every `n ≥ 1`, every finite arrow type `E`, and every
two-vertex quadratic-monomial quiver `Q : QuadMonomialQuiver (Fin 2) E` with finitely many
admissible paths (equivalently finite-dimensional `Q.Alg k`) and `globalDimension (Q.Alg k) = n`,
we have `Nat.fib (n + 3) ≤ Module.finrank k (Q.Alg k)`, with equality if and only if `Q` is
quiver-relation isomorphic to `fibonacciQuiver n`. -/
theorem fibonacci_min_finrank_and_rigidity (k : Type u) [Field k] {n : ℕ} (hn : 1 ≤ n)
    {E : Type} [Finite E] (Q : QuadMonomialQuiver (Fin 2) E) [Finite Q.AdmPath]
    (hgl : globalDimension (Q.Alg k) = n) :
    Nat.fib (n + 3) ≤ Module.finrank k (Q.Alg k) ∧
      (Module.finrank k (Q.Alg k) = Nat.fib (n + 3) ↔
        Nonempty (QuadMonomialQuiver.Iso (fibonacciQuiver n) Q)) := by sorry

/-- Arrow type of the spectrum-realising quiver `spectrumQuiver n p i₁ i₀`: the `n` core Fibonacci
arrows between `i₀` (pd `n - 1`) and `i₁` (pd `n`), one source arrow `pos v` out of each remaining
vertex with `1 ≤ p v ≤ n`, and one unkilled sink arrow `sink v` from `i₁` into each remaining
vertex with `p v = 0`. -/
inductive SpectrumArrow (n t : ℕ) (p : Fin t → ℕ) (i₁ i₀ : Fin t) : Type
  /-- Core Fibonacci arrow indexed by `m : Fin n`. -/
  | core (m : Fin n)
  /-- Source arrow attached at a non-core vertex `v` with `1 ≤ p v ≤ n`. -/
  | pos (v : Fin t) (hv : v ≠ i₁ ∧ v ≠ i₀ ∧ 1 ≤ p v ∧ p v ≤ n)
  /-- Unkilled sink arrow from `i₁` to a non-core vertex `v` with `p v = 0`. -/
  | sink (v : Fin t) (hv : v ≠ i₁ ∧ v ≠ i₀ ∧ p v = 0)

/-- The connected quadratic-monomial quiver `spectrumQuiver n p i₁ i₀` on `Fin t` realising an
arbitrary admissible tuple `p : Fin t → ℕ` (with `p i₁ = n`, `p i₀ = n - 1`, `i₁ ≠ i₀`). -/
def spectrumQuiver (n : ℕ) {t : ℕ} (p : Fin t → ℕ) (i₁ i₀ : Fin t) :
    QuadMonomialQuiver (Fin t) (SpectrumArrow n t p i₁ i₀) where
  src
    | .core m => if (m.1 + 1) % 2 = 0 then i₀ else i₁
    | .pos v _ => v
    | .sink _ _ => i₁
  tgt
    | .core m => if (m.1 + 2) % 2 = 0 then i₀ else i₁
    | .pos v _ => if (n - p v + 2) % 2 = 0 then i₀ else i₁
    | .sink v _ => v
  zeroRel
    | .core j, .core i => i.1 < j.1 ∧ j.1 % 2 ≠ i.1 % 2
    | .core j, .pos v _ => n - p v < j.1 ∧ j.1 % 2 ≠ (n - p v) % 2
    | _, _ => False
  zeroRel_composable {a b} h :=
    match a, b, h with
    | .core _, .core _, ⟨_, hpar⟩ =>
      congr_arg (fun r => if r = 0 then i₀ else i₁) (opp_parity_composable hpar)
    | .core _, .pos _ _, ⟨_, hpar⟩ =>
      congr_arg (fun r => if r = 0 then i₀ else i₁) (opp_parity_composable hpar)

/-- Exact closed-form Fibonacci vector-space dimension of the spectrum-realising algebra
`(spectrumQuiver n p i₁ i₀).Alg k`:
`F_{n + 3} + ∑_{v extra, p v ≥ 1} (1 + F_{n + 2 - p v}) +
 k₀ * (1 + F_{n + 1} + ∑_{v extra, p v ≥ 1} F_{n - p v})`,
with `F_0 = 0`, `F_1 = 1`. -/
def spectrumAlgDim (n : ℕ) {t : ℕ} (p : Fin t → ℕ) (i₁ i₀ : Fin t) : ℕ :=
  let posSum := ∑ v : Fin t,
    if v ≠ i₁ ∧ v ≠ i₀ ∧ 1 ≤ p v then 1 + Nat.fib (n + 2 - p v) else 0
  let posToOne := ∑ v : Fin t,
    if v ≠ i₁ ∧ v ≠ i₀ ∧ 1 ≤ p v then Nat.fib (n - p v) else 0
  let k0 := ∑ v : Fin t, if v ≠ i₁ ∧ v ≠ i₀ ∧ p v = 0 then 1 else 0
  Nat.fib (n + 3) + posSum + k0 * (1 + Nat.fib (n + 1) + posToOne)

/-- **Full homological and structural theorem for `spectrumQuiver n p i₁ i₀`**: for every field
`k : Type u`, every `n ≥ 1`, and every tuple `p : Fin t → ℕ` with `∀ v, p v ≤ n`, `p i₁ = n`, and
`p i₀ = n - 1`, the algebra `A = (spectrumQuiver n p i₁ i₀).Alg k` is finite-dimensional of exact
dimension `spectrumAlgDim n p i₁ i₀`, connected, split-basic, has unit Cartan determinant, satisfies
`globalDimension A = n` and `globalDimension Aᵐᵒᵖ = n`, and realises `p` on the nose as the
projective-dimension tuple of its complete irredundant simple left modules. -/
theorem spectrumAlg_realises (k : Type u) [Field k] {n t : ℕ} (hn : 1 ≤ n)
    (p : Fin t → ℕ) (i₁ i₀ : Fin t) (hle : ∀ v, p v ≤ n) (hi₁ : p i₁ = n) (hi₀ : p i₀ = n - 1) :
    let Q := spectrumQuiver n p i₁ i₀
    Module.Finite k (Q.Alg k) ∧
      Module.finrank k (Q.Alg k) = spectrumAlgDim n p i₁ i₀ ∧
      IsConnectedRing (Q.Alg k) ∧
      IsSplitBasicAlgebra k (Q.Alg k) t ∧
      Q.cartanMatrix.det = 1 ∧
      globalDimension (Q.Alg k) = n ∧
      globalDimension (Q.Alg k)ᵐᵒᵖ = n ∧
      (∃ S : Fin t → ModuleCat.{u} (Q.Alg k),
        IsCompleteSimpleFamily S ∧ IsSimplePDTuple S p) := by sorry

/-- **Complete simple projective-dimension tuple spectrum equivalence**: for every field
`k : Type u`, every `n ≥ 1`, every `t : ℕ`, and every tuple `p : Fin t → ℕ`, the following are
equivalent:
1. `p` is the simple projective-dimension tuple of a connected split-basic quadratic-monomial
   finite-dimensional `k`-algebra `A` with `globalDimension A = n`, `globalDimension Aᵐᵒᵖ = n`,
   and unit Cartan determinant;
2. `p` is the simple projective-dimension tuple of a finite-dimensional `k`-algebra `A` with
   `globalDimension A = n`;
3. `p` is the simple projective-dimension tuple of a left Artinian ring `A` with
   `globalDimension A = n`;
4. `IsAdmissiblePDTuple n p`, i.e. `(∀ i, p i ≤ n) ∧ (∃ i, p i = n) ∧ (∃ j, p j = n - 1)`. -/
theorem simple_pd_tuple_spectrum_iff (k : Type u) [Field k] {n t : ℕ} (hn : 1 ≤ n)
    (p : Fin t → ℕ) :
    ((∃ (E : Type) (_ : Fintype E) (Q : QuadMonomialQuiver (Fin t) E) (_ : Finite Q.AdmPath),
        IsConnectedRing (Q.Alg k) ∧ IsSplitBasicAlgebra k (Q.Alg k) t ∧
          Q.cartanMatrix.det = 1 ∧
          globalDimension (Q.Alg k) = n ∧ globalDimension (Q.Alg k)ᵐᵒᵖ = n ∧
          ∃ S : Fin t → ModuleCat.{u} (Q.Alg k),
            IsCompleteSimpleFamily S ∧ IsSimplePDTuple S p) ↔
      IsAdmissiblePDTuple n p) ∧
    ((∃ (A : Type u) (_ : Ring A) (_ : Algebra k A) (_ : Module.Finite k A),
        globalDimension A = n ∧
          ∃ S : Fin t → ModuleCat.{u} A,
            IsCompleteSimpleFamily S ∧ IsSimplePDTuple S p) ↔
      IsAdmissiblePDTuple n p) ∧
    ((∃ (A : Type u) (_ : Ring A) (_ : IsArtinianRing A),
        globalDimension A = n ∧
          ∃ S : Fin t → ModuleCat.{u} A,
            IsCompleteSimpleFamily S ∧ IsSimplePDTuple S p) ↔
      IsAdmissiblePDTuple n p) := by sorry

/-- **Complete resolution of MathOverflow 312427 (`r_{n, t} = n * t - 1`, `s_{n, t} = 2 * n - 1`,
full integer interval `[2 * n - 1, n * t - 1]`, and field/connectedness/basicness invariance)**:
for every field `k : Type u` and all `1 ≤ n` and `2 ≤ t`, both `realizedConnectedBasicPDSums k n t`
and `realizedPDSums k n t` equal `Set.Icc (2 * n - 1) (n * t - 1)`, with exact maximum
`r_{n, t} = n * t - 1` and exact minimum `s_{n, t} = 2 * n - 1`. -/
theorem realized_pd_sums_interval_and_extrema (k : Type u) [Field k] {n t : ℕ}
    (hn : 1 ≤ n) (ht : 2 ≤ t) :
    realizedConnectedBasicPDSums k n t = Set.Icc (2 * n - 1) (n * t - 1) ∧
      realizedPDSums k n t = Set.Icc (2 * n - 1) (n * t - 1) ∧
      IsGreatest (realizedPDSums k n t) (n * t - 1) ∧
      IsGreatest (realizedConnectedBasicPDSums k n t) (n * t - 1) ∧
      IsLeast (realizedPDSums k n t) (2 * n - 1) ∧
      IsLeast (realizedConnectedBasicPDSums k n t) (2 * n - 1) := by sorry

/-- The canonical extremal tuple `extremalPDTuple n t : Fin t → ℕ` sending `0 ↦ n - 1` and every
`i ≠ 0` to `n`, whose sum is `n * t - 1`. -/
def extremalPDTuple (n t : ℕ) : Fin t → ℕ :=
  fun i => if i.1 = 0 then n - 1 else n

/-- **Opposite-algebra extremal duality**: for every field `k : Type u` and all `1 ≤ n` and
`2 ≤ t`, the connected split-basic quadratic-monomial algebra `A` attached to `extremalPDTuple n t`
has exact dimension `Nat.fib (n + 3) + 2 * (t - 2)` (with `F_0 = 0`, `F_1 = 1`), unit Cartan
determinant, `globalDimension A = n`, `globalDimension Aᵐᵒᵖ = n`, maximum left sum
`φ(A) = n * t - 1 = r_{n, t}`, and minimum right sum `φ(Aᵐᵒᵖ) = 2 * n - 1 = s_{n, t}`; passing to
`Aᵐᵒᵖ` simultaneously attains `φ(Aᵐᵒᵖ) = 2 * n - 1` on the left and `n * t - 1` on the right in
the same dimension `Nat.fib (n + 3) + 2 * (t - 2)`. -/
theorem extremal_opposite_duality (k : Type u) [Field k] {n t : ℕ} (hn : 1 ≤ n) (ht : 2 ≤ t) :
    ∃ (E : Type) (_ : Fintype E) (Q : QuadMonomialQuiver (Fin t) E) (_ : Finite Q.AdmPath),
      Module.finrank k (Q.Alg k) = Nat.fib (n + 3) + 2 * (t - 2) ∧
        IsConnectedRing (Q.Alg k) ∧
        IsSplitBasicAlgebra k (Q.Alg k) t ∧
        Q.cartanMatrix.det = 1 ∧
        globalDimension (Q.Alg k) = n ∧
        globalDimension (Q.Alg k)ᵐᵒᵖ = n ∧
        (∃ (S : Fin t → ModuleCat.{u} (Q.Alg k)) (p : Fin t → ℕ),
          IsCompleteSimpleFamily S ∧ IsSimplePDTuple S p ∧ ∑ i, p i = n * t - 1) ∧
        (∃ (S' : Fin t → ModuleCat.{u} (Q.Alg k)ᵐᵒᵖ) (p' : Fin t → ℕ),
          IsCompleteSimpleFamily S' ∧ IsSimplePDTuple S' p' ∧ ∑ i, p' i = 2 * n - 1) := by sorry

/-- Arrow type of the simultaneous bi-maximal bridge quiver `biMaximalQuiver n t` (`2 ≤ n`,
`2 ≤ t`): the `n` core Fibonacci arrows on `{0, 1}` together with a paired out-arrow `outArr v`
(`v → 0`) and in-arrow `inArr v` (`(n mod 2) → v`) for each extra vertex `v ≥ 2`, with the
length-two bridge `outArr v * inArr v` left unkilled. -/
inductive BiMaxArrow (n t : ℕ) : Type
  /-- Core Fibonacci arrow indexed by `m : Fin n`. -/
  | core (m : Fin n)
  /-- Left-killed arrow from extra vertex `v + 2` into vertex `0`. -/
  | outArr (v : Fin (t - 2))
  /-- Right-killed arrow from vertex `n mod 2` into extra vertex `v + 2`. -/
  | inArr (v : Fin (t - 2))

/-- Linear `A_t` quiver `0 → 1 → ⋯ → t - 1` achieving `(φ(A), φ(Aᵐᵒᵖ)) = (t - 1, t - 1)` at
global dimension `n = 1` in dimension `t * (t + 1) / 2`. -/
def linearQuiver (t : ℕ) : QuadMonomialQuiver (Fin t) (Fin (t - 1)) where
  src i := ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le t 1)⟩
  tgt i := ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩
  zeroRel _ _ := False
  zeroRel_composable {_ _} h := False.elim h

/-- The simultaneous bi-maximal connected quadratic-monomial bridge quiver `biMaximalQuiver n t`
(`2 ≤ n`, `2 ≤ t`) achieving `globalDimension A = globalDimension Aᵐᵒᵖ = n`,
`(φ(A), φ(Aᵐᵒᵖ)) = (n * t - 1, n * t - 1)`, unit Cartan determinant, and dimension
`Nat.fib (n + 3) + 4 * (t - 2)`. -/
def biMaximalQuiver (n t : ℕ) (ht : 2 ≤ t) :
    QuadMonomialQuiver (Fin t) (BiMaxArrow n t) where
  src
    | .core m => ⟨(m.1 + 1) % 2, Nat.lt_of_lt_of_le (Nat.mod_lt _ Nat.two_pos) ht⟩
    | .outArr v => ⟨v.1 + 2, Nat.add_lt_of_lt_sub v.2⟩
    | .inArr _ => ⟨n % 2, Nat.lt_of_lt_of_le (Nat.mod_lt _ Nat.two_pos) ht⟩
  tgt
    | .core m => ⟨(m.1 + 2) % 2, Nat.lt_of_lt_of_le (Nat.mod_lt _ Nat.two_pos) ht⟩
    | .outArr _ => ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two ht⟩
    | .inArr v => ⟨v.1 + 2, Nat.add_lt_of_lt_sub v.2⟩
  zeroRel
    | .core j, .core i => i.1 < j.1 ∧ j.1 % 2 ≠ i.1 % 2
    | .core j, .outArr _ => (j.1 + 1) % 2 = 0
    | .inArr _, .outArr _ => n % 2 = 0
    | .inArr _, .core i => (i.1 + 2) % 2 = n % 2
    | _, _ => False
  zeroRel_composable {a b} h :=
    match a, b, h with
    | .core _, .core _, ⟨_, hpar⟩ => Fin.ext (opp_parity_composable hpar)
    | .core _, .outArr _, hj => Fin.ext hj
    | .inArr _, .outArr _, hn0 => Fin.ext hn0
    | .inArr _, .core _, hi => Fin.ext hi.symm

/-- Exact closed-form dimension of the simultaneous bi-maximal algebra: `t * (t + 1) / 2` for
`n = 1` and `Nat.fib (n + 3) + 4 * (t - 2)` for `n ≥ 2`. -/
def biMaximalAlgDim (n t : ℕ) : ℕ :=
  if n = 1 then t * (t + 1) / 2 else Nat.fib (n + 3) + 4 * (t - 2)

/-- **Simultaneous two-sided bi-maximal realisation (`(φ(A), φ(Aᵐᵒᵖ)) = (n t - 1, n t - 1)`)**: for
every field `k : Type u` and all `1 ≤ n` and `2 ≤ t`, there exists a connected split-basic
quadratic-monomial finite-dimensional `k`-algebra `A = Q.Alg k` of exact dimension
`biMaximalAlgDim n t` and unit Cartan determinant with `globalDimension A = n`,
`globalDimension Aᵐᵒᵖ = n`, `φ(A) = n * t - 1`, and `φ(Aᵐᵒᵖ) = n * t - 1` simultaneously. -/
theorem simultaneous_bimaximal_realisation (k : Type u) [Field k] {n t : ℕ}
    (hn : 1 ≤ n) (ht : 2 ≤ t) :
    ∃ (E : Type) (_ : Fintype E) (Q : QuadMonomialQuiver (Fin t) E) (_ : Finite Q.AdmPath),
      Module.finrank k (Q.Alg k) = biMaximalAlgDim n t ∧
        IsConnectedRing (Q.Alg k) ∧
        IsSplitBasicAlgebra k (Q.Alg k) t ∧
        Q.cartanMatrix.det = 1 ∧
        globalDimension (Q.Alg k) = n ∧
        globalDimension (Q.Alg k)ᵐᵒᵖ = n ∧
        (∃ (S : Fin t → ModuleCat.{u} (Q.Alg k)) (p : Fin t → ℕ),
          IsCompleteSimpleFamily S ∧ IsSimplePDTuple S p ∧ ∑ i, p i = n * t - 1) ∧
        (∃ (S' : Fin t → ModuleCat.{u} (Q.Alg k)ᵐᵒᵖ) (p' : Fin t → ℕ),
          IsCompleteSimpleFamily S' ∧ IsSimplePDTuple S' p' ∧ ∑ i, p' i = n * t - 1) := by sorry

/-- The sharp minimum value `μ(n, t)` of `φ(A) + φ(Aᵐᵒᵖ)` over all connected finite-dimensional
`k`-algebras `A` with `t ≥ 2` simple modules and `globalDimension A = globalDimension Aᵐᵒᵖ = n`
(`1 ≤ n`): `t` for `n = 1`, `max 6 (t + 3)` for `n = 2`, and `4 * n + t - 4` for `n ≥ 3`. -/
def connectedTwoSidedMin (n t : ℕ) : ℕ :=
  if n = 1 then t
  else if n = 2 then max 6 (t + 3)
  else 4 * n + t - 4

/-- The set of all two-sided simple projective-dimension sums `φ(A) + φ(Aᵐᵒᵖ)` realized by
connected finite-dimensional `k`-algebras `A : Type u` (without assuming basicness or splitness)
with `globalDimension A = globalDimension Aᵐᵒᵖ = n` and complete irredundant families of `t`
simple modules on `A` and `Aᵐᵒᵖ`. -/
def connectedTwoSidedPDSums (k : Type u) [Field k] (n t : ℕ) : Set ℕ :=
  {s : ℕ | ∃ (A : Type u) (_ : Ring A) (_ : Algebra k A) (_ : Module.Finite k A),
    IsConnectedRing A ∧ globalDimension A = n ∧ globalDimension Aᵐᵒᵖ = n ∧
      ∃ (S : Fin t → ModuleCat.{u} A) (p : Fin t → ℕ)
        (S' : Fin t → ModuleCat.{u} Aᵐᵒᵖ) (p' : Fin t → ℕ),
        IsCompleteSimpleFamily S ∧ IsSimplePDTuple S p ∧
          IsCompleteSimpleFamily S' ∧ IsSimplePDTuple S' p' ∧
          s = (∑ i, p i) + (∑ i, p' i)}

section ConnectedTwoSided

/-- **Theorem D.1 (Universal sharp three-regime lower bound for connected two-sided simple
projective-dimension sums)**: for every field `k : Type u`, every `n ≥ 1`, and every connected
finite-dimensional `k`-algebra `A : Type u` (without assuming basicness or splitness) with
`globalDimension A = globalDimension Aᵐᵒᵖ = n` and complete irredundant simple families of sizes
`t` and `t'` on `A` and `Aᵐᵒᵖ`, one has `t = t'`, `2 ≤ t`, and
`connectedTwoSidedMin n t ≤ φ(A) + φ(Aᵐᵒᵖ)` (namely `t` for `n = 1`, `max 6 (t + 3)` for `n = 2`,
and `4 * n + t - 4` for `n ≥ 3`). -/
theorem connected_two_sided_sum_ge (k : Type u) [Field k] {n t t' : ℕ} (hn : 1 ≤ n)
    (A : Type u) [Ring A] [Algebra k A] [Module.Finite k A] (hconn : IsConnectedRing A)
    (hglL : globalDimension A = n) (hglR : globalDimension Aᵐᵒᵖ = n)
    {S : Fin t → ModuleCat.{u} A} {p : Fin t → ℕ}
    (hS : IsCompleteSimpleFamily S) (hp : IsSimplePDTuple S p)
    {S' : Fin t' → ModuleCat.{u} Aᵐᵒᵖ} {p' : Fin t' → ℕ}
    (hS' : IsCompleteSimpleFamily S') (hp' : IsSimplePDTuple S' p') :
    t = t' ∧ 2 ≤ t ∧ connectedTwoSidedMin n t ≤ (∑ i, p i) + (∑ j, p' j) := by sorry

/-- **Theorem D.2 (Boundary realization across all three connected two-sided regimes)**: for every
field `k : Type u`, all `n ≥ 1` and `t ≥ 2`, and every boundary pair `(sL, sR)` in
`[2 * n - 1, n * t - 1]²` with `sL + sR = connectedTwoSidedMin n t`, there exists a connected
split-basic finite-dimensional quadratic-monomial `k`-algebra `Q.Alg k` of unit Cartan determinant
with `globalDimension (Q.Alg k) = globalDimension (Q.Alg k)ᵐᵒᵖ = n`, `φ(Q.Alg k) = sL`, and
`φ((Q.Alg k)ᵐᵒᵖ) = sR`. -/
theorem connected_two_sided_boundary_realisation (k : Type u) [Field k] {n t sL sR : ℕ}
    (hn : 1 ≤ n) (ht : 2 ≤ t)
    (hsL1 : 2 * n - 1 ≤ sL) (hsL2 : sL ≤ n * t - 1)
    (hsR1 : 2 * n - 1 ≤ sR) (hsR2 : sR ≤ n * t - 1)
    (hsum : sL + sR = connectedTwoSidedMin n t) :
    ∃ (E : Type) (_ : Fintype E) (Q : QuadMonomialQuiver (Fin t) E) (_ : Finite Q.AdmPath),
      IsConnectedRing (Q.Alg k) ∧
        IsSplitBasicAlgebra k (Q.Alg k) t ∧
        Q.cartanMatrix.det = 1 ∧
        globalDimension (Q.Alg k) = n ∧
        globalDimension (Q.Alg k)ᵐᵒᵖ = n ∧
        (∃ (S : Fin t → ModuleCat.{u} (Q.Alg k)) (p : Fin t → ℕ),
          IsCompleteSimpleFamily S ∧ IsSimplePDTuple S p ∧ ∑ i, p i = sL) ∧
        (∃ (S' : Fin t → ModuleCat.{u} (Q.Alg k)ᵐᵒᵖ) (p' : Fin t → ℕ),
          IsCompleteSimpleFamily S' ∧ IsSimplePDTuple S' p' ∧ ∑ i, p' i = sR) := by sorry

/-- **Theorem D.3 (Exact connected two-sided extrema)**: for every field `k : Type u` and all
`n ≥ 1` and `t ≥ 2`, the sharp minimum of `connectedTwoSidedPDSums k n t` is
`connectedTwoSidedMin n t` and the sharp maximum is `2 * (n * t - 1)`. -/
theorem connected_two_sided_sum_extrema (k : Type u) [Field k] {n t : ℕ}
    (hn : 1 ≤ n) (ht : 2 ≤ t) :
    IsLeast (connectedTwoSidedPDSums k n t) (connectedTwoSidedMin n t) ∧
      IsGreatest (connectedTwoSidedPDSums k n t) (2 * (n * t - 1)) := by sorry

/-- **Theorem D.4 (Connected-vs-disconnected double-minimum separation)**: for every field
`k : Type u` and all `n ≥ 1` and `t ≥ 2`:
1. a connected finite-dimensional `k`-algebra `A` having
   `globalDimension A = globalDimension Aᵐᵒᵖ = n`
   and `t` simple modules attains the simultaneous lower bound `φ(A) = φ(Aᵐᵒᵖ) = 2 * n - 1` if and
   only if `t = 2` or `(n, t) = (2, 3)`;
2. dropping connectedness, the direct product of the Fibonacci algebra with `t - 2` copies of `k`
   (presented as a split-basic quadratic-monomial algebra on `Fin t` of `k`-dimension
   `F_{n+3} + t - 2` and unit Cartan determinant) achieves
   `globalDimension A = globalDimension Aᵐᵒᵖ = n`
   and `φ(A) = φ(Aᵐᵒᵖ) = 2 * n - 1` for every `n ≥ 1` and `t ≥ 2`. -/
theorem connected_double_minimum_iff_and_disconnected (k : Type u) [Field k] {n t : ℕ}
    (hn : 1 ≤ n) (ht : 2 ≤ t) :
    ((∃ (A : Type u) (_ : Ring A) (_ : Algebra k A) (_ : Module.Finite k A),
        IsConnectedRing A ∧ globalDimension A = n ∧ globalDimension Aᵐᵒᵖ = n ∧
          (∃ (S : Fin t → ModuleCat.{u} A) (p : Fin t → ℕ),
            IsCompleteSimpleFamily S ∧ IsSimplePDTuple S p ∧ ∑ i, p i = 2 * n - 1) ∧
          (∃ (S' : Fin t → ModuleCat.{u} Aᵐᵒᵖ) (p' : Fin t → ℕ),
            IsCompleteSimpleFamily S' ∧ IsSimplePDTuple S' p' ∧ ∑ i, p' i = 2 * n - 1)) ↔
      (t = 2 ∨ (n = 2 ∧ t = 3))) ∧
    (∃ (Q : QuadMonomialQuiver (Fin t) (Fin n)) (_ : Finite Q.AdmPath),
      Module.finrank k (Q.Alg k) = Nat.fib (n + 3) + (t - 2) ∧
        IsSplitBasicAlgebra k (Q.Alg k) t ∧
        Q.cartanMatrix.det = 1 ∧
        (3 ≤ t → ¬ IsConnectedRing (Q.Alg k)) ∧
        globalDimension (Q.Alg k) = n ∧
        globalDimension (Q.Alg k)ᵐᵒᵖ = n ∧
        (∃ (S : Fin t → ModuleCat.{u} (Q.Alg k)) (p : Fin t → ℕ),
          IsCompleteSimpleFamily S ∧ IsSimplePDTuple S p ∧ ∑ i, p i = 2 * n - 1) ∧
        (∃ (S' : Fin t → ModuleCat.{u} (Q.Alg k)ᵐᵒᵖ) (p' : Fin t → ℕ),
          IsCompleteSimpleFamily S' ∧ IsSimplePDTuple S' p' ∧ ∑ i, p' i = 2 * n - 1)) := by sorry

end ConnectedTwoSided

end

end Mathoverflow312427
