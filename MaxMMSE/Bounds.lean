module

public import Mathlib
public import MaxMMSE.Noise

@[expose] public section

/-!
# Linear estimators, Gaussian inputs, and the comparison of two noise levels
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace MaxMMSE

variable {n : ℕ}

lemma err_eq_iterated (P : Measure (Space n)) [IsProbabilityMeasure P] (t : ℝ)
    {g : Space n → Space n} (hg : Measurable g) :
    err P t g = ∫⁻ x, ∫⁻ z, ‖x - g (√t • x + z)‖ₑ ^ 2 ∂(stdGaussian (Space n)) ∂P := by
  unfold err joint
  rw [lintegral_prod]
  · rfl
  · fun_prop

lemma enorm_smul_sq (c : ℝ) (x : Space n) :
    ‖c • x‖ₑ ^ 2 = ENNReal.ofReal (c ^ 2) * ‖x‖ₑ ^ 2 := by
  rw [← ofReal_norm, ← ofReal_norm, norm_smul, ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity), mul_pow,
    Real.norm_eq_abs, sq_abs]

/-- The error of a linear estimator. -/
lemma err_linear (P : Measure (Space n)) [IsProbabilityMeasure P]
    (hP : Integrable (fun x => ‖x‖ ^ 2) P) (t c : ℝ) :
    err P t (fun y => c • y) =
      ENNReal.ofReal (c ^ 2 * n + (1 - c * √t) ^ 2 * ∫ x, ‖x‖ ^ 2 ∂P) := by
  rw [err_eq_iterated P t (by fun_prop)]
  have h : ∀ x z : Space n, x - c • (√t • x + z) = (-c) • z + (1 - c * √t) • x := by
    intro x z; module
  simp_rw [h, lintegral_shift, enorm_smul_sq]
  have hL : MemLp (id : Space n → Space n) 2 P :=
    (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).2 hP
  have h2 := lintegral_sq_eq hL
  simp only [id] at h2
  rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop), h2,
    lintegral_const, measure_univ, mul_one, neg_sq,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]

lemma mmse_le_of_power (hn : n ≠ 0) (P : Measure (Space n)) [IsProbabilityMeasure P]
    (hP : Integrable (fun x => ‖x‖ ^ 2) P) {σ t : ℝ} (hσ : 0 ≤ σ) (ht : 0 ≤ t)
    (hp : ∫ x, ‖x‖ ^ 2 ∂P ≤ σ * n) : mmse P t ≤ σ / (1 + σ * t) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hD : 0 < 1 + σ * t := by positivity
  have h := ofReal_mmse_le_err hn P hP t
    (h := fun y => (σ * √t / (1 + σ * t)) • y) (by fun_prop)
  rw [err_linear P hP, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  have hs : √t ^ 2 = t := Real.sq_sqrt ht
  have e : 1 - σ * √t / (1 + σ * t) * √t = 1 / (1 + σ * t) := by
    field_simp
    linear_combination (-σ) * hs
  rw [e] at h
  have h2 : (n : ℝ) * mmse P t ≤ n * (σ / (1 + σ * t)) := by
    refine h.trans ((add_le_add_right (mul_le_mul_of_nonneg_left hp (by positivity)) _).trans_eq ?_)
    field_simp
    linear_combination (σ ^ 2) * hs
  exact le_of_mul_le_mul_left h2 hn'

/-- The isotropic Gaussian input of variance `β`. -/
noncomputable def gaussInput (n : ℕ) (β : ℝ) : Measure (Space n) :=
  (stdGaussian (Space n)).map (fun x => √β • x)

instance (β : ℝ) : IsProbabilityMeasure (gaussInput n β) := by
  unfold gaussInput; infer_instance

lemma gaussInput_sq (β : ℝ) : Integrable (fun x => ‖x‖ ^ 2) (gaussInput n β) := by
  unfold gaussInput
  rw [integrable_map_measure (by fun_prop) (by fun_prop)]
  have : ((fun x : Space n => ‖x‖ ^ 2) ∘ fun x => √β • x) = fun x => √β ^ 2 * ‖x‖ ^ 2 := by
    ext x; simp [norm_smul, mul_pow]
  rw [this]
  exact integrable_sq_std.const_mul _

lemma gaussInput_power {β : ℝ} (hβ : 0 ≤ β) : ∫ x, ‖x‖ ^ 2 ∂(gaussInput n β) = β * n := by
  unfold gaussInput
  rw [integral_map (by fun_prop) (by fun_prop)]
  have : ∀ x : Space n, ‖√β • x‖ ^ 2 = β * ‖x‖ ^ 2 := by
    intro x; rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hβ]
  simp_rw [this]
  rw [integral_const_mul, integral_sq_std]

/-- The error of every estimator for an isotropic Gaussian input. -/
lemma le_err_gaussInput {β t : ℝ} (hβ : 0 ≤ β) (ht : 0 ≤ t) {g : Space n → Space n}
    (hg : Measurable g) :
    ENNReal.ofReal (n * (β / (1 + β * t))) ≤ err (gaussInput n β) t g := by
  set D := √(1 + β * t) with hDd
  have hD : 0 < D := Real.sqrt_pos.2 (by positivity)
  have hD2 : D ^ 2 = 1 + β * t := Real.sq_sqrt (by positivity)
  have hs : √β ^ 2 = β := Real.sq_sqrt hβ
  have hst : √t ^ 2 = t := Real.sq_sqrt ht
  set a := √β * √t / D with ha
  set b := 1 / D with hb
  have hab : a ^ 2 + b ^ 2 = 1 := by
    rw [ha, hb, div_pow, div_pow, mul_pow, hs, hst, hD2]
    field_simp; ring
  let G : Space n × Space n → ℝ≥0∞ := fun q =>
    ‖(-(√β * b)) • q.2 + ((√β * a) • q.1 - g (D • q.1))‖ₑ ^ 2
  have hG : Measurable G := by unfold G; fun_prop
  have h1 : err (gaussInput n β) t g =
      ∫⁻ p, G (rot a b p) ∂((stdGaussian (Space n)).prod (stdGaussian (Space n))) := by
    rw [err_eq_iterated _ _ hg, lintegral_prod _ (by fun_prop)]
    unfold gaussInput
    rw [lintegral_map (Measurable.lintegral_prod_right' (f := fun p : Space n × Space n =>
      ‖p.1 - g (√t • p.1 + p.2)‖ₑ ^ 2) (by fun_prop)) (by fun_prop)]
    refine lintegral_congr fun x => lintegral_congr fun z => ?_
    unfold G rot
    have hDa : D * a = √t * √β := by rw [ha]; field_simp
    have hDb : D * b = 1 := by rw [hb]; field_simp
    have e1 : D • (a • x + b • z) = √t • √β • x + z := by
      rw [smul_add, smul_smul, smul_smul, smul_smul, hDa, hDb, one_smul]
    have e2 : (-(√β * b)) • (-b • x + a • z) + ((√β * a) • (a • x + b • z)) = √β • x := by
      have : √β • x = (√β * (a ^ 2 + b ^ 2)) • x := by rw [hab, mul_one]
      rw [this]; module
    simp only
    rw [e1, ← add_sub_assoc, e2]
  rw [h1, (measurePreserving_rot hab).lintegral_comp hG, lintegral_prod _ hG.aemeasurable]
  unfold G
  simp_rw [lintegral_shift]
  rw [lintegral_add_left (by fun_prop), lintegral_const, measure_univ, mul_one]
  refine le_trans (le_of_eq ?_) le_self_add
  congr 1
  rw [neg_sq, mul_pow, hs, hb, div_pow, hD2]
  field_simp

theorem mmse_gaussInput (hn : n ≠ 0) {β t : ℝ} (hβ : 0 ≤ β) (ht : 0 ≤ t) :
    mmse (gaussInput n β) t = β / (1 + β * t) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  refine le_antisymm (mmse_le_of_power hn _ (gaussInput_sq β) hβ ht (gaussInput_power hβ).le) ?_
  obtain ⟨g, hg, h⟩ := exists_err_eq hn _ (gaussInput_sq (n := n) β) t
  have h2 := le_err_gaussInput hβ ht hg
  rw [h, ENNReal.ofReal_le_ofReal_iff (mul_nonneg hn'.le (mmse_nonneg _ _))] at h2
  exact le_of_mul_le_mul_left h2 hn'

end MaxMMSE
