module

public import Mathlib

@[expose] public section

/-!
# The constrained maximal minimum mean square error touches the unconstrained one only at zero

An input on `ℝⁿ` is represented by its law `P`. The observation at signal-to-noise ratio `t` is
`√t • X + Z`, where `Z` is a standard Gaussian vector independent of `X`.
The proofs are in the library `MaxMMSE`.
-/

open MeasureTheory ProbabilityTheory

namespace MaxMMSE

/-- The Euclidean space `ℝⁿ`. -/
abbrev Space (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- The joint law of the input `X ∼ P` and of the independent standard Gaussian noise `Z`. -/
noncomputable def joint {n : ℕ} (P : Measure (Space n)) : Measure (Space n × Space n) :=
  P.prod (stdGaussian (Space n))

/-- The observation `√t • X + Z`. -/
noncomputable def obs {n : ℕ} (t : ℝ) (ω : Space n × Space n) : Space n :=
  √t • ω.1 + ω.2

/-- The minimum mean square error per coordinate: `(1/n) E ‖X - E[X | √t X + Z]‖²`. -/
noncomputable def mmse {n : ℕ} (P : Measure (Space n)) (t : ℝ) : ℝ :=
  (∫ ω, ‖ω.1 - ((joint P)[Prod.fst |
    MeasurableSpace.comap (obs t) (inferInstance : MeasurableSpace (Space n))]) ω‖ ^ 2
      ∂(joint P)) / n

/-- The input laws of mean power at most one per coordinate whose minimum mean square error at
signal-to-noise ratio `s` is at most `β / (1 + s β)`. -/
structure Admissible (n : ℕ) (s β : ℝ) (P : Measure (Space n)) : Prop where
  /-- `P` is a probability measure. -/
  prob : IsProbabilityMeasure P
  /-- The input has a finite second moment. -/
  finite_power : Integrable (fun x => ‖x‖ ^ 2) P
  /-- The power constraint `E ‖X‖² ≤ n`. -/
  power : ∫ x, ‖x‖ ^ 2 ∂P ≤ n
  /-- The constraint on the error at `s`. -/
  error : mmse P s ≤ β / (1 + s * β)

/-- The largest minimum mean square error at signal-to-noise ratio `u` under the constraint at
`s`. -/
noncomputable def maxMMSE (n : ℕ) (s β u : ℝ) : ℝ :=
  sSup {m | ∃ P : Measure (Space n), Admissible n s β P ∧ m = mmse P u}

/-! ### The theorems -/

variable {n : ℕ} {s β : ℝ}

/-- An isotropic Gaussian input of power `b` has error `b / (1 + b t)`. -/
theorem mmse_gaussian (hn : n ≠ 0) {b t : ℝ} (hb : 0 ≤ b) (ht : 0 ≤ t) :
    mmse ((stdGaussian (Space n)).map (fun x => √b • x)) t = b / (1 + b * t) := by sorry

/-- `maxMMSE` is a genuine least upper bound. -/
theorem maxMMSE_isLUB (hn : n ≠ 0) (hs : 0 < s) (h0 : 0 < β) (h1 : β < 1) {u : ℝ} (hu : 0 ≤ u) :
    IsLUB {m | ∃ P : Measure (Space n), Admissible n s β P ∧ m = mmse P u} (maxMMSE n s β u) := by sorry

/-- **The profile of the constrained maximal error.** -/
theorem maxMMSE_profile (hn : n ≠ 0) (hs : 0 < s) (h0 : 0 < β) (h1 : β < 1) :
    maxMMSE n s β 0 = 1 ∧
    (∀ u, 0 < u → u < s → β / (1 + β * u) ≤ maxMMSE n s β u ∧ maxMMSE n s β u < 1 / (1 + u)) ∧
    (∀ u, s ≤ u → maxMMSE n s β u = β / (1 + β * u)) := by sorry

/-- **There is no interval of coincidence.** The constrained maximum agrees with the unconstrained
one on `[0, a]` only for `a = 0`. -/
theorem coincidence_iff (hn : n ≠ 0) (hs : 0 < s) (h0 : 0 < β) (h1 : β < 1) {a : ℝ}
    (ha : 0 ≤ a) :
    (∀ u ∈ Set.Icc 0 a, maxMMSE n s β u = 1 / (1 + u)) ↔ a = 0 := by sorry

end MaxMMSE
