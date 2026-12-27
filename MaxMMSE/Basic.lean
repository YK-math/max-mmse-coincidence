module

public import Mathlib
public import MaxMMSE.Defs

@[expose] public section

/-!
# Estimators and the Pythagorean identity
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace MaxMMSE

variable {n : ℕ}

instance (P : Measure (Space n)) [IsProbabilityMeasure P] : IsProbabilityMeasure (joint P) := by
  unfold joint; infer_instance

@[fun_prop]
lemma measurable_obs (t : ℝ) : Measurable (obs (n := n) t) := by unfold obs; fun_prop

/-- Total square error of the estimator `g`. -/
noncomputable def err (P : Measure (Space n)) (t : ℝ) (g : Space n → Space n) : ℝ≥0∞ :=
  ∫⁻ ω, ‖ω.1 - g (obs t ω)‖ₑ ^ 2 ∂(joint P)

section general
variable {Ω F : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [NormedAddCommGroup F]

lemma integrable_sq {f : Ω → F} (hf : MemLp f 2 μ) : Integrable (fun ω => ‖f ω‖ ^ 2) μ :=
  (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf

lemma lintegral_sq_eq {f : Ω → F} (hf : MemLp f 2 μ) :
    ∫⁻ ω, ‖f ω‖ₑ ^ 2 ∂μ = ENNReal.ofReal (∫ ω, ‖f ω‖ ^ 2 ∂μ) := by
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_sq hf) (by filter_upwards with x; positivity)]
  refine lintegral_congr fun ω => ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

lemma memLp_two_of_lintegral {f : Ω → F} (hm : AEStronglyMeasurable f μ)
    (h : ∫⁻ ω, ‖f ω‖ₑ ^ 2 ∂μ ≠ ∞) : MemLp f 2 μ := by
  rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num),
    eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num) hm]
  simpa using lt_top_iff_ne_top.2 h

lemma integrable_inner_of_memLp [InnerProductSpace ℝ F] {f g : Ω → F} (hf : MemLp f 2 μ)
    (hg : MemLp g 2 μ) : Integrable (fun ω => ⟪f ω, g ω⟫) μ := by
  refine ((integrable_sq hf).add (integrable_sq hg)).mono'
    (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable) ?_
  filter_upwards with ω
  have h1 := norm_inner_le_norm (𝕜 := ℝ) (f ω) (g ω)
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (‖f ω‖ - ‖g ω‖), sq_nonneg (‖f ω‖ + ‖g ω‖)]

end general

/-- Pythagorean identity for the conditional expectation. -/
theorem lintegral_sub_condExp {Ω F : Type*} {m m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (hle : m ≤ m0) {X D : Ω → F} (hX : MemLp X 2 μ) (hDm : StronglyMeasurable[m] D) :
    ∫⁻ ω, ‖X ω - D ω‖ₑ ^ 2 ∂μ = ENNReal.ofReal (∫ ω, ‖X ω - (μ[X | m]) ω‖ ^ 2 ∂μ) +
      ∫⁻ ω, ‖(μ[X | m]) ω - D ω‖ₑ ^ 2 ∂μ := by
  set C : Ω → F := μ[X | m] with hC
  have hCL : MemLp C 2 μ := hX.condExp (by norm_num)
  have hCm : StronglyMeasurable[m] C := stronglyMeasurable_condExp
  have hXC : MemLp (fun ω => X ω - C ω) 2 μ := hX.sub hCL
  rw [← lintegral_sq_eq hXC]
  have hdm : StronglyMeasurable[m] (fun ω => C ω - D ω) := hCm.sub hDm
  have hD : AEStronglyMeasurable (fun ω => C ω - D ω) μ := (hdm.mono hle).aestronglyMeasurable
  have hXD : AEStronglyMeasurable (fun ω => X ω - D ω) μ :=
    hX.aestronglyMeasurable.sub (hDm.mono hle).aestronglyMeasurable
  by_cases htop : ∫⁻ ω, ‖C ω - D ω‖ₑ ^ 2 ∂μ = ∞
  · rw [htop, add_top]
    by_contra hne
    have h1 : MemLp (fun ω => X ω - D ω) 2 μ := memLp_two_of_lintegral hXD hne
    have h2 : MemLp (fun ω => C ω - D ω) 2 μ := by
      refine (h1.sub hXC).congr_norm hD ?_
      filter_upwards with ω
      simp only [Pi.sub_apply]
      congr 1; abel
    rw [lintegral_sq_eq h2] at htop
    exact ENNReal.ofReal_ne_top htop
  · have h2 : MemLp (fun ω => C ω - D ω) 2 μ := memLp_two_of_lintegral hD htop
    have h3 : MemLp (fun ω => X ω - D ω) 2 μ := by
      refine (hXC.add h2).congr_norm hXD ?_
      filter_upwards with ω
      simp only [Pi.add_apply]
      congr 1; abel
    rw [lintegral_sq_eq hXC, lintegral_sq_eq h2, lintegral_sq_eq h3,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    have hin : Integrable (fun ω => ⟪X ω - C ω, C ω - D ω⟫) μ := integrable_inner_of_memLp hXC h2
    have horth : ∫ ω, ⟪X ω - C ω, C ω - D ω⟫ ∂μ = 0 := by
      have hpull := condExp_bilin_of_stronglyMeasurable_right (μ := μ) (m := m)
        (innerSL ℝ (E := F)) (f := fun ω => X ω - C ω)
        (g := fun ω => C ω - D ω) hdm hin
        (hXC.integrable (by norm_num))
      have hz : μ[fun ω => X ω - C ω | m] =ᵐ[μ] 0 := by
        have h4 := condExp_sub (μ := μ) (hX.integrable (by norm_num))
          (hCL.integrable (by norm_num)) m
        have h5 : μ[C | m] = C :=
          condExp_of_stronglyMeasurable hle hCm (hCL.integrable (by norm_num))
        refine h4.trans ?_
        rw [h5]
        filter_upwards with ω
        simp [hC]
      rw [← integral_condExp hle, integral_eq_zero_of_ae]
      have hpull' : μ[fun ω => ⟪X ω - C ω, C ω - D ω⟫ | m] =ᵐ[μ]
          fun ω => ⟪(μ[fun ω => X ω - C ω | m]) ω, C ω - D ω⟫ := by
        exact hpull
      filter_upwards [hpull', hz] with ω h6 h7
      rw [h6, h7]; simp
    have : ∀ ω, ‖X ω - D ω‖ ^ 2 =
        ‖X ω - C ω‖ ^ 2 + 2 * ⟪X ω - C ω, C ω - D ω⟫ + ‖C ω - D ω‖ ^ 2 := by
      intro ω
      rw [← norm_add_sq_real]; congr 2; abel
    simp_rw [this]
    have e1 : Integrable (fun ω => ‖X ω - C ω‖ ^ 2 + 2 * ⟪X ω - C ω, C ω - D ω⟫) μ :=
      (integrable_sq hXC).add (hin.const_mul 2)
    rw [integral_add e1 (integrable_sq h2),
      integral_add (integrable_sq hXC) (hin.const_mul 2), integral_const_mul, horth]
    ring

lemma memLp_fst {P : Measure (Space n)} [IsProbabilityMeasure P]
    (hP : Integrable (fun x => ‖x‖ ^ 2) P) :
    MemLp (Prod.fst : Space n × Space n → Space n) 2 (joint P) := by
  have h : MemLp (id : Space n → Space n) 2 P :=
    (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).2 hP
  exact h.comp_measurePreserving (measurePreserving_fst (μ := P) (ν := stdGaussian (Space n)))

/-- The Pythagorean identity: there is a best estimator `g`, and the error of any other estimator
exceeds the least error by the square distance to `g`. -/
theorem exists_best (hn : n ≠ 0) (P : Measure (Space n)) [IsProbabilityMeasure P]
    (hP : Integrable (fun x => ‖x‖ ^ 2) P) (t : ℝ) :
    ∃ g : Space n → Space n, Measurable g ∧ ∀ h : Space n → Space n, Measurable h →
      err P t h = ENNReal.ofReal (n * mmse P t) +
        ∫⁻ ω, ‖g (obs t ω) - h (obs t ω)‖ₑ ^ 2 ∂(joint P) := by
  have hle := (measurable_obs (n := n) t).comap_le
  have hCm := stronglyMeasurable_condExp (μ := joint P) (f := Prod.fst)
    (m := MeasurableSpace.comap (obs t) (inferInstance : MeasurableSpace (Space n)))
  obtain ⟨g, hg, hgC⟩ := hCm.measurable.exists_eq_measurable_comp
  refine ⟨g, hg, fun h hh => ?_⟩
  have hmm : (n : ℝ) * mmse P t = ∫ ω, ‖ω.1 - ((joint P)[Prod.fst |
      MeasurableSpace.comap (obs t) (inferInstance : MeasurableSpace (Space n))]) ω‖ ^ 2
      ∂(joint P) := by
    unfold mmse
    have : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    field_simp
  have key := lintegral_sub_condExp hle (memLp_fst hP) (D := fun ω => h (obs t ω))
    (hh.comp (comap_measurable (obs t))).stronglyMeasurable
  rw [hmm, err, key]
  simp_rw [hgC]
  rfl

lemma mmse_nonneg (P : Measure (Space n)) (t : ℝ) : 0 ≤ mmse P t := by
  unfold mmse; positivity

lemma ofReal_mmse_le_err (hn : n ≠ 0) (P : Measure (Space n)) [IsProbabilityMeasure P]
    (hP : Integrable (fun x => ‖x‖ ^ 2) P) (t : ℝ) {h : Space n → Space n} (hh : Measurable h) :
    ENNReal.ofReal (n * mmse P t) ≤ err P t h := by
  obtain ⟨g, -, hg⟩ := exists_best hn P hP t
  rw [hg h hh]; exact le_self_add

lemma exists_err_eq (hn : n ≠ 0) (P : Measure (Space n)) [IsProbabilityMeasure P]
    (hP : Integrable (fun x => ‖x‖ ^ 2) P) (t : ℝ) :
    ∃ g : Space n → Space n, Measurable g ∧ err P t g = ENNReal.ofReal (n * mmse P t) := by
  obtain ⟨g, hg, h⟩ := exists_best hn P hP t
  exact ⟨g, hg, by rw [h g hg]; simp⟩

end MaxMMSE
