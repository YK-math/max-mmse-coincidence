module

public import Mathlib
public import MaxMMSE.Bounds

@[expose] public section

/-!
# The minimum mean square error through the density of the observation

The error at a positive signal-to-noise ratio is written as an integral over the observation. This
gives lower semicontinuity of the error under weak convergence of the input law.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace MaxMMSE

variable {n : ℕ}

/-- The normalising constant of the Gaussian density. -/
noncomputable def kap (n : ℕ) : ℝ := (∫ v : Space n, Real.exp (-‖v‖ ^ 2 / 2))⁻¹

/-- The Gaussian density. -/
noncomputable def dens (z : Space n) : ℝ := kap n * Real.exp (-‖z‖ ^ 2 / 2)

lemma integral_cexp_shift (t : Space n) :
    ∫ v : Space n, Complex.exp (-(1 / 2 : ℂ) * ‖v‖ ^ 2 + Complex.I * ⟪t, v⟫) =
      (∫ v : Space n, Complex.exp (-(1 / 2 : ℂ) * ‖v‖ ^ 2)) * Complex.exp (-‖t‖ ^ 2 / 2) := by
  have hb : 0 < ((1 / 2 : ℂ)).re := by norm_num
  rw [GaussianFourier.integral_cexp_neg_mul_sq_norm_add hb,
    GaussianFourier.integral_cexp_neg_mul_sq_norm hb]
  congr 2
  rw [Complex.I_sq]; ring

lemma cexp_eq (v : Space n) :
    Complex.exp (-(1 / 2 : ℂ) * ‖v‖ ^ 2) = ((Real.exp (-‖v‖ ^ 2 / 2) : ℝ) : ℂ) := by
  push_cast; congr 1; ring

lemma gauss_integral_ne : (∫ v : Space n, Real.exp (-‖v‖ ^ 2 / 2)) ≠ 0 := by
  intro h
  have hb : 0 < ((1 / 2 : ℂ)).re := by norm_num
  have h1 := GaussianFourier.integral_cexp_neg_mul_sq_norm (V := Space n) hb
  simp_rw [cexp_eq] at h1
  rw [integral_complex_ofReal, h] at h1
  have h2 : ((Real.pi : ℂ) / (1 / 2)) ≠ 0 := by
    simp [Real.pi_ne_zero]
  rw [Complex.cpow_def_of_ne_zero h2] at h1
  exact Complex.exp_ne_zero _ (h1.symm.trans Complex.ofReal_zero)

lemma gauss_integrable : Integrable (fun v : Space n => Real.exp (-‖v‖ ^ 2 / 2)) := by
  by_contra h
  exact gauss_integral_ne (integral_undef h)

lemma kap_pos : 0 < kap n := by
  unfold kap
  refine inv_pos.2 (lt_of_le_of_ne (by positivity) (Ne.symm gauss_integral_ne))

lemma dens_pos (z : Space n) : 0 < dens z := mul_pos kap_pos (Real.exp_pos _)

@[fun_prop]
lemma continuous_dens : Continuous (dens (n := n)) := by unfold dens; fun_prop

lemma stdGaussian_eq_withDensity :
    stdGaussian (Space n) = (volume : Measure (Space n)).withDensity
      (fun z => ENNReal.ofReal (dens z)) := by
  have hint : Integrable (dens (n := n)) := gauss_integrable.const_mul _
  have : IsFiniteMeasure ((volume : Measure (Space n)).withDensity
      (fun z => ENNReal.ofReal (dens z))) :=
    isFiniteMeasure_withDensity_ofReal hint.2
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_stdGaussian, charFun_apply,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp)]
  have h : ∀ x : Space n, (ENNReal.ofReal (dens x)).toReal • Complex.exp (⟪x, t⟫ * Complex.I) =
      (kap n : ℂ) * Complex.exp (-(1 / 2 : ℂ) * ‖x‖ ^ 2 + Complex.I * ⟪t, x⟫) := by
    intro x
    rw [ENNReal.toReal_ofReal (dens_pos x).le, Complex.exp_add, cexp_eq, dens,
      real_inner_comm, mul_comm Complex.I]
    simp only [Complex.real_smul, Complex.ofReal_mul]
    ring
  simp_rw [h]
  rw [integral_const_mul, integral_cexp_shift]
  simp_rw [cexp_eq]
  rw [integral_complex_ofReal, ← mul_assoc, ← Complex.ofReal_mul, kap,
    inv_mul_cancel₀ gauss_integral_ne]
  simp

/-- The weight of the input `x` given the observation `y`. -/
noncomputable def wt (t : ℝ) (y x : Space n) : ℝ := dens (y - √t • x)

lemma wt_pos (t : ℝ) (y x : Space n) : 0 < wt t y x := dens_pos _

lemma wt_le (t : ℝ) (y x : Space n) : wt t y x ≤ kap n := by
  unfold wt dens
  have : Real.exp (-‖y - √t • x‖ ^ 2 / 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]; have := sq_nonneg ‖y - √t • x‖; linarith
  nlinarith [kap_pos (n := n)]

lemma wt_sq_le {t : ℝ} (ht : 0 < t) (y x : Space n) :
    wt t y x * ‖x‖ ^ 2 ≤ kap n * (2 * (‖y‖ ^ 2 + 2) / t) := by
  set w := y - √t • x with hw
  have h1 : t * ‖x‖ ^ 2 ≤ 2 * (‖y‖ ^ 2 + ‖w‖ ^ 2) := by
    have h2 : √t • x = y - w := by rw [hw]; abel
    have h3 : ‖√t • x‖ ^ 2 = t * ‖x‖ ^ 2 := by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt ht.le]
    rw [← h3, h2]
    have h4 := norm_sub_le y w
    nlinarith [norm_nonneg (y - w), norm_nonneg y, norm_nonneg w, sq_nonneg (‖y‖ - ‖w‖)]
  have h5 : Real.exp (-‖w‖ ^ 2 / 2) * ‖w‖ ^ 2 ≤ 2 := by
    have h6 := Real.add_one_le_exp (‖w‖ ^ 2 / 2)
    have h7 : Real.exp (-‖w‖ ^ 2 / 2) * Real.exp (‖w‖ ^ 2 / 2) = 1 := by
      rw [← Real.exp_add]; ring_nf; simp
    have h8 := Real.exp_pos (-‖w‖ ^ 2 / 2)
    nlinarith
  have h9 : Real.exp (-‖w‖ ^ 2 / 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]; have := sq_nonneg ‖w‖; linarith
  have h10 : Real.exp (-‖w‖ ^ 2 / 2) * ‖x‖ ^ 2 ≤ 2 * (‖y‖ ^ 2 + 2) / t := by
    rw [le_div_iff₀ ht]
    have h8 := Real.exp_pos (-‖w‖ ^ 2 / 2)
    nlinarith [mul_le_mul_of_nonneg_left h1 h8.le, sq_nonneg ‖y‖]
  unfold wt dens
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h10 kap_pos.le

lemma continuous_wt (t : ℝ) (y : Space n) : Continuous (wt t y) := by unfold wt; fun_prop

lemma measurable_wt (t : ℝ) : Measurable (fun p : Space n × Space n => wt t p.1 p.2) := by
  unfold wt; fun_prop

section moments
variable (P : Measure (Space n)) [IsProbabilityMeasure P] {t : ℝ}

/-- The density of the observation. -/
noncomputable def m0 (P : Measure (Space n)) (t : ℝ) (y : Space n) : ℝ := ∫ x, wt t y x ∂P
/-- The weighted first moment. -/
noncomputable def m1 (P : Measure (Space n)) (t : ℝ) (y : Space n) : Space n :=
  ∫ x, wt t y x • x ∂P
/-- The weighted second moment. -/
noncomputable def m2 (P : Measure (Space n)) (t : ℝ) (y : Space n) : ℝ :=
  ∫ x, wt t y x * ‖x‖ ^ 2 ∂P

/-- The density of the error at the observation `y`. -/
noncomputable def errDens (P : Measure (Space n)) (t : ℝ) (y : Space n) : ℝ :=
  m2 P t y - ‖m1 P t y‖ ^ 2 / m0 P t y

lemma int0 (t : ℝ) (y : Space n) : Integrable (wt t y) P :=
  Integrable.of_bound (continuous_wt t y).aestronglyMeasurable (kap n) (by
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_pos (wt_pos t y x)]; exact wt_le t y x)

lemma int2 (ht : 0 < t) (y : Space n) : Integrable (fun x => wt t y x * ‖x‖ ^ 2) P :=
  Integrable.of_bound
    ((continuous_wt t y).mul (by fun_prop)).aestronglyMeasurable
    (kap n * (2 * (‖y‖ ^ 2 + 2) / t)) (by
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (wt_pos t y x).le (by positivity))]
      exact wt_sq_le ht y x)

lemma int1 (ht : 0 < t) (y : Space n) : Integrable (fun x => wt t y x • x) P := by
  refine ((int0 P t y).add (int2 P ht y)).mono'
    ((continuous_wt t y).smul continuous_id).aestronglyMeasurable ?_
  filter_upwards with x
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (wt_pos t y x)]
  simp only [Pi.add_apply]
  nlinarith [wt_pos t y x, mul_nonneg (wt_pos t y x).le (sq_nonneg (‖x‖ - 1)),
    mul_nonneg (wt_pos t y x).le (sq_nonneg (‖x‖ + 1))]

lemma m0_pos (y : Space n) : 0 < m0 P t y := by
  unfold m0
  rw [integral_pos_iff_support_of_nonneg (fun x => (wt_pos t y x).le) (int0 P t y)]
  have : Function.support (wt t y) = Set.univ := by
    ext x; simp [(wt_pos t y x).ne']
  rw [this]; simp

lemma quad_eq (ht : 0 < t) (y v : Space n) :
    ∫ x, wt t y x * ‖x - v‖ ^ 2 ∂P =
      m2 P t y - 2 * ⟪v, m1 P t y⟫ + ‖v‖ ^ 2 * m0 P t y := by
  have h : ∀ x, wt t y x * ‖x - v‖ ^ 2 =
      wt t y x * ‖x‖ ^ 2 - 2 * ⟪v, wt t y x • x⟫ + ‖v‖ ^ 2 * wt t y x := by
    intro x
    rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm]; ring
  have hi : Integrable (fun x => ⟪v, wt t y x • x⟫) P := (int1 P ht y).const_inner v
  have e1 : Integrable (fun x => wt t y x * ‖x‖ ^ 2 - 2 * ⟪v, wt t y x • x⟫) P :=
    (int2 P ht y).sub (hi.const_mul 2)
  simp_rw [h]
  rw [integral_add e1 ((int0 P t y).const_mul _), integral_sub (int2 P ht y) (hi.const_mul 2),
    integral_const_mul, integral_const_mul, integral_inner (int1 P ht y)]
  rfl

lemma errDens_le (ht : 0 < t) (y v : Space n) :
    errDens P t y ≤ ∫ x, wt t y x * ‖x - v‖ ^ 2 ∂P := by
  rw [quad_eq P ht, errDens]
  have hp := m0_pos P (t := t) y
  have h1 := real_inner_le_norm v (m1 P t y)
  have h2 : 0 ≤ (‖m1 P t y‖ - ‖v‖ * m0 P t y) ^ 2 / m0 P t y := by positivity
  have h3 : (‖m1 P t y‖ - ‖v‖ * m0 P t y) ^ 2 / m0 P t y =
      ‖m1 P t y‖ ^ 2 / m0 P t y - 2 * (‖v‖ * ‖m1 P t y‖) + ‖v‖ ^ 2 * m0 P t y := by
    field_simp; ring
  linarith

lemma errDens_eq (ht : 0 < t) (y : Space n) :
    ∫ x, wt t y x * ‖x - (m0 P t y)⁻¹ • m1 P t y‖ ^ 2 ∂P = errDens P t y := by
  rw [quad_eq P ht, errDens]
  have hp := m0_pos P (t := t) y
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs]
  field_simp; ring

lemma measurable_m0 : Measurable (m0 P t) :=
  (measurable_wt t).stronglyMeasurable.integral_prod_right'.measurable

lemma measurable_m1 : Measurable (m1 P t) := by
  have : Measurable (fun p : Space n × Space n => wt t p.1 p.2 • p.2) :=
    (measurable_wt t).smul measurable_snd
  exact this.stronglyMeasurable.integral_prod_right'.measurable

lemma measurable_m2 : Measurable (m2 P t) := by
  have : Measurable (fun p : Space n × Space n => wt t p.1 p.2 * ‖p.2‖ ^ 2) :=
    (measurable_wt t).mul (by fun_prop)
  exact this.stronglyMeasurable.integral_prod_right'.measurable

lemma measurable_errDens : Measurable (errDens P t) :=
  (measurable_m2 P).sub (((measurable_m1 P).norm.pow_const 2).div (measurable_m0 P))

lemma err_eq_density (hP : Integrable (fun x => ‖x‖ ^ 2) P)
    {g : Space n → Space n} (hg : Measurable g) :
    err P t g = ∫⁻ y, ENNReal.ofReal (∫ x, wt t y x * ‖x - g y‖ ^ 2 ∂P) := by
  rw [err_eq_iterated P t hg]
  have h1 : ∀ x, ∫⁻ z, ‖x - g (√t • x + z)‖ₑ ^ 2 ∂(stdGaussian (Space n)) =
      ∫⁻ y, ENNReal.ofReal (wt t y x) * ‖x - g y‖ₑ ^ 2 := by
    intro x
    rw [stdGaussian_eq_withDensity, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop)
      (by fun_prop)]
    rw [← lintegral_sub_right_eq_self _ (√t • x)]
    refine lintegral_congr fun y => ?_
    simp [wt]
  have hm : Measurable (fun p : Space n × Space n =>
      ENNReal.ofReal (wt t p.2 p.1) * ‖p.1 - g p.2‖ₑ ^ 2) := by
    have := (measurable_wt (n := n) t).comp measurable_swap
    exact this.ennreal_ofReal.mul (by fun_prop)
  rw [lintegral_congr h1, lintegral_lintegral_swap hm.aemeasurable]
  refine lintegral_congr fun y => ?_
  have hi : Integrable (fun x => wt t y x * ‖x - g y‖ ^ 2) P := by
    have h2 : MemLp (id : Space n → Space n) 2 P :=
      (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).2 hP
    have h3 : Integrable (fun x => ‖x - g y‖ ^ 2) P :=
      integrable_sq (h2.sub (memLp_const (g y)))
    refine (h3.const_mul (kap n)).mono'
      ((continuous_wt t y).mul (by fun_prop)).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (wt_pos t y x).le (by positivity))]
    exact mul_le_mul_of_nonneg_right (wt_le t y x) (by positivity)
  rw [ofReal_integral_eq_lintegral_ofReal hi (by
    filter_upwards with x; exact mul_nonneg (wt_pos t y x).le (by positivity))]
  refine lintegral_congr fun x => ?_
  rw [ENNReal.ofReal_mul (wt_pos t y x).le, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- The least error is the integral of the error density. -/
theorem ofReal_mmse_eq (hn : n ≠ 0) (hP : Integrable (fun x => ‖x‖ ^ 2) P) (ht : 0 < t) :
    ENNReal.ofReal (n * mmse P t) = ∫⁻ y, ENNReal.ofReal (errDens P t y) := by
  apply le_antisymm
  · have hg : Measurable (fun y => (m0 P t y)⁻¹ • m1 P t y) :=
      (measurable_m0 P).inv.smul (measurable_m1 P)
    refine (ofReal_mmse_le_err hn P hP t hg).trans_eq ?_
    rw [err_eq_density P hP hg]
    simp_rw [errDens_eq P ht]
  · obtain ⟨g, hg, h⟩ := exists_err_eq hn P hP t
    rw [← h, err_eq_density P hP hg]
    exact lintegral_mono fun y => ENNReal.ofReal_le_ofReal (errDens_le P ht y (g y))

end moments

lemma tendsto_integral_of_bound {Pk : ℕ → ProbabilityMeasure (Space n)}
    {P : ProbabilityMeasure (Space n)} (h : Tendsto Pk atTop (𝓝 P)) {f : Space n → ℝ}
    (hf : Continuous f) (C : ℝ) (hC : ∀ x, ‖f x‖ ≤ C) :
    Tendsto (fun k => ∫ x, f x ∂(Pk k : Measure (Space n))) atTop
      (𝓝 (∫ x, f x ∂(P : Measure (Space n)))) := by
  have := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 h)
    (BoundedContinuousFunction.ofNormedAddCommGroup f hf C hC)
  simpa using this

lemma norm_m1_sq (P : Measure (Space n)) [IsProbabilityMeasure P] {t : ℝ} (ht : 0 < t)
    (y : Space n) : ‖m1 P t y‖ ^ 2 = ∑ i, (∫ x, wt t y x * x i ∂P) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  have := (EuclideanSpace.proj (𝕜 := ℝ) i : Space n →L[ℝ] ℝ).integral_comp_comm (int1 P ht y)
  simpa [m1] using this.symm

lemma tendsto_errDens {Pk : ℕ → ProbabilityMeasure (Space n)}
    {P : ProbabilityMeasure (Space n)} (h : Tendsto Pk atTop (𝓝 P)) {t : ℝ} (ht : 0 < t)
    (y : Space n) :
    Tendsto (fun k => errDens (Pk k : Measure (Space n)) t y) atTop
      (𝓝 (errDens (P : Measure (Space n)) t y)) := by
  unfold errDens
  simp_rw [norm_m1_sq _ ht]
  have b0 : ∀ x, ‖wt t y x‖ ≤ kap n := fun x => by
    rw [Real.norm_eq_abs, abs_of_pos (wt_pos t y x)]; exact wt_le t y x
  have b2 : ∀ x, ‖wt t y x * ‖x‖ ^ 2‖ ≤ kap n * (2 * (‖y‖ ^ 2 + 2) / t) := fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (wt_pos t y x).le (by positivity))]
    exact wt_sq_le ht y x
  have b1 : ∀ i x, ‖wt t y x * x i‖ ≤ kap n + kap n * (2 * (‖y‖ ^ 2 + 2) / t) := fun i x => by
    have h1 := b0 x
    have h2 := b2 x
    have h3 : ‖x i‖ ≤ ‖x‖ := PiLp.norm_apply_le x i
    rw [norm_mul] at h2 ⊢
    have h4 : ‖x i‖ ≤ 1 + ‖‖x‖ ^ 2‖ := by
      rw [Real.norm_eq_abs (‖x‖ ^ 2), abs_of_nonneg (by positivity)]
      nlinarith [sq_nonneg (‖x‖ - 1), norm_nonneg x]
    nlinarith [mul_le_mul_of_nonneg_left h4 (norm_nonneg (wt t y x))]
  refine Tendsto.sub ?_ (Tendsto.div ?_ ?_ (m0_pos _ y).ne')
  · exact tendsto_integral_of_bound h ((continuous_wt t y).mul (by fun_prop)) _ b2
  · exact tendsto_finsetSum _ fun i _ =>
      (tendsto_integral_of_bound h ((continuous_wt t y).mul (by fun_prop)) _ (b1 i)).pow 2
  · exact tendsto_integral_of_bound h (continuous_wt t y) _ b0

/-- Lower semicontinuity of the error under weak convergence. -/
theorem mmse_le_of_tendsto (hn : n ≠ 0) {Pk : ℕ → ProbabilityMeasure (Space n)}
    {P : ProbabilityMeasure (Space n)} (h : Tendsto Pk atTop (𝓝 P)) {t C : ℝ} (ht : 0 < t)
    (hPk : ∀ k, Integrable (fun x => ‖x‖ ^ 2) (Pk k : Measure (Space n)))
    (hP : Integrable (fun x => ‖x‖ ^ 2) (P : Measure (Space n)))
    (hC : ∀ k, mmse (Pk k : Measure (Space n)) t ≤ C) :
    mmse (P : Measure (Space n)) t ≤ C := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hC0 : 0 ≤ C := (mmse_nonneg _ _).trans (hC 0)
  have h1 : ENNReal.ofReal (n * mmse (P : Measure (Space n)) t) ≤ ENNReal.ofReal (n * C) := by
    rw [ofReal_mmse_eq _ hn hP ht]
    calc ∫⁻ y, ENNReal.ofReal (errDens (P : Measure (Space n)) t y)
        = ∫⁻ y, liminf (fun k => ENNReal.ofReal (errDens (Pk k : Measure (Space n)) t y))
            atTop := by
          refine lintegral_congr fun y => ?_
          exact ((ENNReal.continuous_ofReal.tendsto _).comp
            (tendsto_errDens h ht y)).liminf_eq.symm
      _ ≤ liminf (fun k => ∫⁻ y, ENNReal.ofReal (errDens (Pk k : Measure (Space n)) t y))
            atTop :=
          lintegral_liminf_le fun k => (measurable_errDens _).ennreal_ofReal
      _ ≤ ENNReal.ofReal (n * C) := by
          refine liminf_le_of_frequently_le' (Frequently.of_forall fun k => ?_)
          rw [← ofReal_mmse_eq _ hn (hPk k) ht]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hC k) hn'.le)
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  exact le_of_mul_le_mul_left h1 hn'

end MaxMMSE
