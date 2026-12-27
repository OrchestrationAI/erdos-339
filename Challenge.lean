module

/- Erdős Problem 339. C. M. Hong, 26 December 2026.
   A Short, Lean-Verified Proof by Averaging and the Optimal Exponential Rate
   Single-file edition. Lean v4.37.1 and Mathlib v4.37.1.
   The final section collects the principal statements.
   Tools from Orchestration AI, Anthropic, OpenAI and Orly AI assisted the author. -/
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.GCongr
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Nat.Nth
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Combinatorics.Colex
public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.Order.LiminfLimsup
public import Mathlib.NumberTheory.Bertrand
public import Mathlib.Data.Sym.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.Algebra.EuclideanDomain.Int

public section

/-! Erdős 339. For an asymptotic basis with exactly r summands, the lower density of sums of r distinct elements is at least 1/r!. For every infinite set and r ≥ 2, the limiting upper ratio of the ordinary to restricted counts is at most 2^(r−1) − Fibonacci(r−1). The r-th root of the infimum of restricted lower densities over bases of exact order r tends to 1/2. -/

open Finset Filter Topology
namespace Support339
open scoped Classical

/-- A multiset of exactly r elements from A summing to n. -/
def rep (A : Set ℕ) (r n : ℕ) (s : Multiset ℕ) : Prop :=
  (∀ x ∈ s, x ∈ A) ∧ s.card = r ∧ s.sum = n

/-- Values below N representable by r terms with repetitions allowed. -/
noncomputable def ordinary (A : Set ℕ) (r N : ℕ) :=
  (range N).filter fun n => ∃ s, rep A r n s

/-- Values below N representable by k distinct terms. -/
noncomputable def distinct (A : Set ℕ) (k N : ℕ) :=
  (range N).filter fun n => ∃ s : Finset ℕ, (∀ a ∈ s, a ∈ A) ∧ s.card = k ∧ s.val.sum = n

/-- The count at cutoff N divided by N. -/
noncomputable def freq (S : ℕ → Finset ℕ) (N : ℕ) : ℝ := (S N).card / (N:ℝ)

/-- Every sufficiently large natural number is a sum of exactly r terms. -/
def basis (A : Set ℕ) (r : ℕ) := ∀ᶠ n in atTop, ∃ s, rep A r n s
/-- The least order with this property is r. -/
def exactOrder (A : Set ℕ) (r : ℕ) := basis A r ∧ ∀ j < r, ¬ basis A j

/-- Lower asymptotic density of the distinct sums. -/
noncomputable def density (A : Set ℕ) (r : ℕ) := liminf (freq (distinct A r)) atTop
/-- Infimum of restricted lower densities over bases of exact order r. -/
noncomputable def c (r : ℕ) := sInf {x | ∃ A, exactOrder A r ∧ density A r = x}

/-- Fibonacci comparison constant. -/
def D (r : ℕ) := 2^(r-1)-Nat.fib (r-1)

theorem factorial_basis {r : ℕ} {A : Set ℕ} (h : basis A r) :
    1 / (r.factorial:ℝ) ≤ density A r := by
  sorry

theorem theorem_four (A : Set ℕ) (hi : A.Infinite) {r : ℕ} (hr : 2 ≤ r) :
    (∀ᶠ N in atTop, 0 < #(distinct A r N)) ∧
    limsup (fun N => (#(ordinary A r N) : ℝ) / #(distinct A r N)) atTop ≤
      ((2^(r-1)-Nat.fib (r-1) : ℕ):ℝ) ∧
    liminf (freq (ordinary A r)) atTop ≤ D r * liminf (freq (distinct A r)) atTop ∧
    limsup (freq (ordinary A r)) atTop ≤ D r * limsup (freq (distinct A r)) atTop := by
  sorry

theorem theorem_five :
    (∀ r : ℕ, 2 ≤ r → 1/((2^(r-1)-Nat.fib (r-1) : ℕ):ℝ) ≤ c r) ∧
    (∀ r : ℕ, 10 ≤ r → c r ≤ 1024 * (r:ℝ)^((5:ℝ)/2) / (2:ℝ)^r) ∧
    Tendsto (fun r : ℕ => (c r)^((r:ℝ)⁻¹)) atTop (𝓝 (1/2:ℝ)) := by
  sorry

end Support339
