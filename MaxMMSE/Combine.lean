module

public import Mathlib
public import MaxMMSE.Bounds

@[expose] public section

/-!
# Combining an observation with a second independent observation
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace MaxMMSE

variable {n : ℕ}

/-- A randomised estimator is not better than the best estimator. -/
lemma le_randomised (hn : n ≠ 0) (P : Measure (Space n)) [IsProbabilityMeasure P]
    (hP : Integrable (fun x => ‖x‖ ^ 2) P) (u : ℝ) {α γ : ℝ} (hαγ : α ^ 2 + γ ^ 2 = 1)
    (T : Space n × Space n → Space n) (hT : Measurable T) :
    ENNReal.ofReal (n * mmse P u) ≤
      ∫⁻ x, ∫⁻ p, ‖x - T ((rot α γ p).2, √u • x + (rot α γ p).1)‖ₑ ^ 2
        ∂((stdGaussian (Space n)).prod (stdGaussian (Space n))) ∂P := by
  have h1 : ∀ x, ∫⁻ p, ‖x - T ((rot α γ p).2, √u • x + (rot α γ p).1)‖ₑ ^ 2
        ∂((stdGaussian (Space n)).prod (stdGaussian (Space n))) =
      ∫⁻ w, ∫⁻ z, ‖x - T (w, √u • x + z)‖ₑ ^ 2
        ∂(stdGaussian (Space n)) ∂(stdGaussian (Space n)) := fun x =>
    lintegral_rot_swap hαγ (fun q => ‖x - T (q.2, √u • x + q.1)‖ₑ ^ 2) (by fun_prop)
  rw [lintegral_congr h1, lintegral_lintegral_swap]
  · calc ENNReal.ofReal (n * mmse P u)
        = ∫⁻ _w : Space n, ENNReal.ofReal (n * mmse P u) ∂(stdGaussian (Space n)) := by simp
      _ ≤ _ := by
        refine lintegral_mono fun w => ?_
        have hTw : Measurable (fun y => T (w, y)) := by fun_prop
        refine (ofReal_mmse_le_err hn P hP u hTw).trans_eq ?_
        rw [err_eq_iterated P u hTw]
  · refine Measurable.aemeasurable ?_
    exact Measurable.lintegral_prod_right' (f := fun p : (Space n × Space n) × Space n =>
      ‖p.1.1 - T (p.1.2, √u • p.1.1 + p.2)‖ₑ ^ 2) (by fun_prop)

theorem mmse_combine (hn : n ≠ 0) (P : Measure (Space n)) [IsProbabilityMeasure P]
    (hP : Integrable (fun x => ‖x‖ ^ 2) P) {s u : ℝ} (hs : 0 < s) (hsu : s ≤ u) :
    mmse P u ≤ mmse P s / (1 + (u - s) * mmse P s) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hu : 0 < u := hs.trans_le hsu
  have hus : 0 ≤ u - s := sub_nonneg.2 hsu
  obtain ⟨g, hg, hgs⟩ := exists_err_eq hn P hP s
  set m := mmse P s with hm
  have hm0 : 0 ≤ m := mmse_nonneg P s
  set a := √(u - s) with ha
  have ha2 : a ^ 2 = u - s := Real.sq_sqrt hus
  have hD : 0 < 1 + (u - s) * m := by positivity
  set k := a * m / (1 + (u - s) * m) with hk
  set α := √(s / u) with hα
  set γ := √((u - s) / u) with hγ
  have hα2 : α ^ 2 = s / u := Real.sq_sqrt (by positivity)
  have hγ2 : γ ^ 2 = (u - s) / u := Real.sq_sqrt (by positivity)
  have hαγ : α ^ 2 + γ ^ 2 = 1 := by rw [hα2, hγ2]; field_simp; ring
  have hαu : α * √u = √s := by
    rw [hα, ← Real.sqrt_mul (by positivity)]; congr 1; field_simp
  have hγu : γ * √u = a := by
    rw [hγ, ha, ← Real.sqrt_mul (by positivity)]; congr 1; field_simp
  let T : Space n × Space n → Space n := fun q =>
    g (α • q.2 - γ • q.1) + k • ((γ • q.2 + α • q.1) - a • g (α • q.2 - γ • q.1))
  have hT : Measurable T := by unfold T; fun_prop
  -- total error of the combined estimator, computed in the first set of variables
  let F : Space n → Space n × Space n → ℝ≥0∞ := fun x p =>
    ‖(-k) • p.2 + (1 - k * a) • (x - g (√s • x + p.1))‖ₑ ^ 2
  have hFG : ∀ x p, F x p = ‖x - T ((rot α γ p).2, √u • x + (rot α γ p).1)‖ₑ ^ 2 := by
    intro x p
    unfold F T rot
    have e1 : α • (√u • x + (α • p.1 + γ • p.2)) - γ • (-γ • p.1 + α • p.2) =
        √s • x + p.1 := by
      have : √s • x + p.1 = (α * √u) • x + (α ^ 2 + γ ^ 2) • p.1 := by
        rw [hαu, hαγ, one_smul]
      rw [this]; module
    have e2 : γ • (√u • x + (α • p.1 + γ • p.2)) + α • (-γ • p.1 + α • p.2) =
        a • x + p.2 := by
      have : a • x + p.2 = (γ * √u) • x + (α ^ 2 + γ ^ 2) • p.2 := by
        rw [hγu, hαγ, one_smul]
      rw [this]; module
    simp only
    rw [e1, e2]
    congr 2
    module
  have hA : ∫⁻ x, ∫⁻ p, F x p ∂((stdGaussian (Space n)).prod (stdGaussian (Space n))) ∂P =
      ENNReal.ofReal (n * (m / (1 + (u - s) * m))) := by
    have h1 : ∀ x, ∫⁻ p, F x p ∂((stdGaussian (Space n)).prod (stdGaussian (Space n))) =
        ENNReal.ofReal (k ^ 2 * n) + ENNReal.ofReal ((1 - k * a) ^ 2) *
          ∫⁻ z, ‖x - g (√s • x + z)‖ₑ ^ 2 ∂(stdGaussian (Space n)) := by
      intro x
      rw [lintegral_prod _ (by unfold F; fun_prop)]
      unfold F
      simp_rw [lintegral_shift, neg_sq]
      rw [lintegral_add_left (by fun_prop), lintegral_const, measure_univ, mul_one,
        ← lintegral_const_mul _ (by fun_prop)]
      simp_rw [enorm_smul_sq]
    simp_rw [h1]
    have hmeas : Measurable (fun x => ∫⁻ z, ‖x - g (√s • x + z)‖ₑ ^ 2 ∂(stdGaussian (Space n))) :=
      Measurable.lintegral_prod_right' (f := fun p : Space n × Space n =>
        ‖p.1 - g (√s • p.1 + p.2)‖ₑ ^ 2) (by fun_prop)
    rw [lintegral_add_left (by fun_prop), lintegral_const, measure_univ, mul_one,
      lintegral_const_mul _ hmeas, ← err_eq_iterated P s hg, hgs,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    have e : 1 - k * a = 1 / (1 + (u - s) * m) := by
      rw [hk]; field_simp; linear_combination (-m) * ha2
    rw [e, hk]
    field_simp
    linear_combination (m ^ 2) * ha2
  have hB := le_randomised hn P hP u hαγ T hT
  simp_rw [← hFG] at hB
  rw [hA, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hB
  exact le_of_mul_le_mul_left hB hn'

end MaxMMSE
