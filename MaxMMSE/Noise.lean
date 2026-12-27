module

public import Mathlib
public import MaxMMSE.Basic

@[expose] public section

/-!
# Second moments and rotations of the standard Gaussian vector
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace MaxMMSE

variable {n : ℕ}

lemma memLp_std : MemLp (id : Space n → Space n) 2 (stdGaussian (Space n)) :=
  IsGaussian.memLp_two_id

lemma integrable_sq_std : Integrable (fun z => ‖z‖ ^ 2) (stdGaussian (Space n)) :=
  integrable_sq memLp_std

lemma integral_inner_sq_std (v : Space n) :
    ∫ z, ⟪v, z⟫ ^ 2 ∂(stdGaussian (Space n)) = ‖v‖ ^ 2 := by
  have h := variance_dual_stdGaussian (innerSL ℝ v)
  rw [variance_of_integral_eq_zero (by fun_prop) (integral_strongDual_stdGaussian _)] at h
  simpa using h

lemma integral_sq_std : ∫ z, ‖z‖ ^ 2 ∂(stdGaussian (Space n)) = n := by
  have h : ∀ z : Space n, ‖z‖ ^ 2 = ∑ i, ⟪EuclideanSpace.single i (1 : ℝ), z⟫ ^ 2 := by
    intro z
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [EuclideanSpace.inner_single_left]
  simp_rw [h]
  rw [integral_finsetSum]
  · simp_rw [integral_inner_sq_std]; simp
  · intro i _
    exact (memLp_std.const_inner (𝕜 := ℝ) (EuclideanSpace.single i (1 : ℝ))).integrable_sq

/-- Adding an independent centred Gaussian vector to a constant. -/
lemma lintegral_shift (c : ℝ) (w : Space n) :
    ∫⁻ z, ‖c • z + w‖ₑ ^ 2 ∂(stdGaussian (Space n)) =
      ENNReal.ofReal (c ^ 2 * n) + ‖w‖ₑ ^ 2 := by
  have hm : MemLp (fun z : Space n => c • z + w) 2 (stdGaussian (Space n)) :=
    (memLp_std.const_smul c).add (memLp_const w)
  rw [lintegral_sq_eq hm]
  have h : ∀ z : Space n, ‖c • z + w‖ ^ 2 = c ^ 2 * ‖z‖ ^ 2 + 2 * c * ⟪w, z⟫ + ‖w‖ ^ 2 := by
    intro z
    rw [norm_add_sq_real, norm_smul, real_inner_smul_left, real_inner_comm, mul_pow,
      Real.norm_eq_abs, sq_abs]
    ring
  have hi : Integrable (fun z => ⟪w, z⟫) (stdGaussian (Space n)) :=
    (memLp_std.const_inner (𝕜 := ℝ) w).integrable (by norm_num)
  have h0 : ∫ z, ⟪w, z⟫ ∂(stdGaussian (Space n)) = 0 :=
    integral_strongDual_stdGaussian (innerSL ℝ w)
  have e1 : Integrable (fun z => c ^ 2 * ‖z‖ ^ 2 + 2 * c * ⟪w, z⟫) (stdGaussian (Space n)) :=
    (integrable_sq_std.const_mul _).add (hi.const_mul _)
  simp_rw [h]
  rw [integral_add e1 (integrable_const _), integral_add (integrable_sq_std.const_mul _)
    (hi.const_mul _), integral_const_mul, integral_const_mul, h0, integral_sq_std]
  simp only [integral_const, probReal_univ, one_smul, mul_zero, add_zero]
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_pow (norm_nonneg w), ofReal_norm]

lemma lintegral_sq_std : ∫⁻ z, ‖z‖ₑ ^ 2 ∂(stdGaussian (Space n)) = n := by
  have := lintegral_shift (n := n) 1 0
  simpa using this

/-- The rotation `(x, y) ↦ (a x + b y, -b x + a y)`. -/
noncomputable def rot (a b : ℝ) (p : Space n × Space n) : Space n × Space n :=
  (a • p.1 + b • p.2, -b • p.1 + a • p.2)

@[fun_prop]
lemma measurable_rot (a b : ℝ) : Measurable (rot (n := n) a b) := by unfold rot; fun_prop

/-- A pair of independent standard Gaussian vectors is invariant under rotations. -/
lemma measurePreserving_rot {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) :
    MeasurePreserving (rot (n := n) a b)
      ((stdGaussian (Space n)).prod (stdGaussian (Space n)))
      ((stdGaussian (Space n)).prod (stdGaussian (Space n))) := by
  refine ⟨measurable_rot a b, ?_⟩
  let R : (Space n × Space n) →L[ℝ] (Space n × Space n) :=
    ContinuousLinearMap.prod (a • ContinuousLinearMap.fst ℝ _ _ + b • ContinuousLinearMap.snd ℝ _ _)
      (-b • ContinuousLinearMap.fst ℝ _ _ + a • ContinuousLinearMap.snd ℝ _ _)
  have hR : rot (n := n) a b = R := by ext p <;> simp [rot, R]
  rw [hR]
  apply Measure.ext_of_charFunDual
  ext L
  rw [charFunDual_map, charFunDual_prod, charFunDual_prod]
  simp_rw [charFunDual_stdGaussian]
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  set L1 := L.comp (ContinuousLinearMap.inl ℝ (Space n) (Space n))
  set L2 := L.comp (ContinuousLinearMap.inr ℝ (Space n) (Space n))
  obtain ⟨v1, h1⟩ := (InnerProductSpace.toDual ℝ (Space n)).surjective L1
  obtain ⟨v2, h2⟩ := (InnerProductSpace.toDual ℝ (Space n)).surjective L2
  have hL : ∀ x y, L (x, y) = L1 x + L2 y := by
    intro x y; simp [L1, L2, ← map_add]
  have e1 : (L.comp R).comp (ContinuousLinearMap.inl ℝ _ _) =
      InnerProductSpace.toDual ℝ (Space n) (a • v1 - b • v2) := by
    ext x
    have : ((L.comp R).comp (ContinuousLinearMap.inl ℝ _ _)) x = L (a • x, -b • x) := by
      simp [R]
    rw [this, hL, ← h1, ← h2]
    simp [sub_eq_add_neg, real_inner_smul_right]
  have e2 : (L.comp R).comp (ContinuousLinearMap.inr ℝ _ _) =
      InnerProductSpace.toDual ℝ (Space n) (b • v1 + a • v2) := by
    ext x
    have : ((L.comp R).comp (ContinuousLinearMap.inr ℝ _ _)) x = L (b • x, a • x) := by
      simp [R]
    rw [this, hL, ← h1, ← h2]
    simp
  rw [e1, e2, ← h1, ← h2]
  simp only [LinearIsometryEquiv.norm_map]
  have key : ‖a • v1 - b • v2‖ ^ 2 + ‖b • v1 + a • v2‖ ^ 2 = ‖v1‖ ^ 2 + ‖v2‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_add_sq_real]
    simp only [norm_smul, real_inner_smul_left, real_inner_smul_right, mul_pow, Real.norm_eq_abs,
      sq_abs]
    linear_combination (‖v1‖ ^ 2 + ‖v2‖ ^ 2) * h
  have key' : ((‖a • v1 - b • v2‖ : ℂ)) ^ 2 + (‖b • v1 + a • v2‖ : ℂ) ^ 2 =
      (‖v1‖ : ℂ) ^ 2 + (‖v2‖ : ℂ) ^ 2 := by exact_mod_cast key
  linear_combination (-1 / 2 : ℂ) * key'

lemma lintegral_rot_swap {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) (φ : Space n × Space n → ℝ≥0∞)
    (hφ : Measurable φ) :
    ∫⁻ p, φ (rot a b p) ∂((stdGaussian (Space n)).prod (stdGaussian (Space n))) =
      ∫⁻ w, ∫⁻ z, φ (z, w) ∂(stdGaussian (Space n)) ∂(stdGaussian (Space n)) := by
  rw [(measurePreserving_rot h).lintegral_comp hφ, lintegral_prod_symm _ hφ.aemeasurable]

end MaxMMSE
