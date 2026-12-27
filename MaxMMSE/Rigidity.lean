module

public import Mathlib
public import MaxMMSE.Bounds

@[expose] public section

/-!
# Inputs whose error is almost maximal have an almost Gaussian characteristic function
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace MaxMMSE

variable {n : ℕ}

set_option maxHeartbeats 800000 in
/-- Differentiation of a one-dimensional characteristic function. -/
lemma hasDerivAt_char {ν : Measure (Space n)} [IsProbabilityMeasure ν] {ℓ : Space n → ℝ}
    (hℓ : Integrable ℓ ν) (hm : Measurable ℓ) (θ : ℝ) :
    HasDerivAt (fun θ : ℝ => ∫ x, Complex.exp (θ * ℓ x * Complex.I) ∂ν)
      (∫ x, (ℓ x * Complex.I) * Complex.exp (θ * ℓ x * Complex.I) ∂ν) θ := by
  have hn1 : ∀ (θ : ℝ) x, ‖Complex.exp (θ * ℓ x * Complex.I)‖ = 1 := by
    intro θ x
    rw [← Complex.ofReal_mul]; exact Complex.norm_exp_ofReal_mul_I _
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν) (s := Set.univ)
    (F := fun (θ : ℝ) x => Complex.exp (θ * ℓ x * Complex.I))
    (F' := fun (θ : ℝ) x => (ℓ x * Complex.I) * Complex.exp (θ * ℓ x * Complex.I))
    (x₀ := θ) (bound := fun x => |ℓ x|) Filter.univ_mem ?_ ?_ ?_ ?_ hℓ.abs ?_).2
  · exact Eventually.of_forall fun θ => by fun_prop
  · exact Integrable.of_bound (by fun_prop) 1 (by filter_upwards with x; rw [hn1])
  · fun_prop
  · filter_upwards with x θ _
    rw [norm_mul, hn1, norm_mul]; simp
  · filter_upwards with x θ _
    have h1 : HasDerivAt (fun θ : ℝ => (θ : ℂ) * ℓ x * Complex.I) (ℓ x * Complex.I) θ := by
      have := ((Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const (ℓ x : ℂ)).mul_const Complex.I
      simpa using this
    simpa [mul_comm] using h1.cexp

/-- The excess of the linear estimator controls the correlation of its error with every bounded
function of the observation. -/
lemma sq_corr_le (hn : n ≠ 0) (P : Measure (Space n)) [IsProbabilityMeasure P]
    (hP : Integrable (fun x => ‖x‖ ^ 2) P) (hp : ∫ x, ‖x‖ ^ 2 ∂P ≤ n) {t : ℝ} (ht : 0 ≤ t)
    (w : Space n → Space n) (hw : Measurable w) {W : ℝ} (hW : 0 < W) (hwW : ∀ y, ‖w y‖ ≤ W) :
    (∫ ω, ⟪w (obs t ω), ω.1 - (√t / (1 + t)) • obs t ω⟫ ∂(joint P)) ^ 2 ≤
      n * (1 / (1 + t) - mmse P t) * W ^ 2 := by
  set c := √t / (1 + t) with hc
  set I := ∫ ω, ⟪w (obs t ω), ω.1 - c • obs t ω⟫ ∂(joint P) with hI
  have hX := memLp_fst hP
  have hZ : MemLp (Prod.snd : Space n × Space n → Space n) 2 (joint P) :=
    memLp_std.comp_measurePreserving (measurePreserving_snd (μ := P))
  have hY : MemLp (obs (n := n) t) 2 (joint P) := (hX.const_smul √t).add hZ
  have hV : MemLp (fun ω : Space n × Space n => ω.1 - c • obs t ω) 2 (joint P) :=
    hX.sub (hY.const_smul c)
  have hwL : MemLp (fun ω : Space n × Space n => w (obs t ω)) 2 (joint P) :=
    MemLp.of_bound (hw.comp (measurable_obs t)).aestronglyMeasurable W (by filter_upwards with ω; exact hwW _)
  have hin := integrable_inner_of_memLp hwL hV
  have hlin : ∫ ω, ‖ω.1 - c • obs t ω‖ ^ 2 ∂(joint P) ≤ n / (1 + t) := by
    have h1 := err_linear P hP t c
    unfold err at h1
    rw [lintegral_sq_eq hV, ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)] at h1
    rw [h1]
    have hs : √t ^ 2 = t := Real.sq_sqrt ht
    have e : 1 - c * √t = 1 / (1 + t) := by
      rw [hc]; field_simp; linear_combination (-1 : ℝ) * hs
    rw [e]
    refine (add_le_add_right (mul_le_mul_of_nonneg_left hp (by positivity)) _).trans_eq ?_
    rw [hc]; field_simp; linear_combination hs
  have key : ∀ l : ℝ, (n : ℝ) * mmse P t ≤ n / (1 + t) - 2 * l * I + l ^ 2 * W ^ 2 := by
    intro l
    have h1 := ofReal_mmse_le_err hn P hP t (h := fun y => c • y + l • w y) (by fun_prop)
    have hU : MemLp (fun ω : Space n × Space n => ω.1 - (c • obs t ω + l • w (obs t ω))) 2
        (joint P) := hX.sub ((hY.const_smul c).add (hwL.const_smul l))
    unfold err at h1
    rw [lintegral_sq_eq hU, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
    refine h1.trans ?_
    have h2 : ∀ ω : Space n × Space n, ‖ω.1 - (c • obs t ω + l • w (obs t ω))‖ ^ 2 =
        ‖ω.1 - c • obs t ω‖ ^ 2 - 2 * l * ⟪w (obs t ω), ω.1 - c • obs t ω⟫ +
          l ^ 2 * ‖w (obs t ω)‖ ^ 2 := by
      intro ω
      rw [← sub_sub, norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow,
        Real.norm_eq_abs, sq_abs, real_inner_comm]
      ring
    simp_rw [h2]
    have e1 : Integrable (fun ω : Space n × Space n => ‖ω.1 - c • obs t ω‖ ^ 2 -
        2 * l * ⟪w (obs t ω), ω.1 - c • obs t ω⟫) (joint P) :=
      (integrable_sq hV).sub (hin.const_mul _)
    rw [integral_add e1 ((integrable_sq hwL).const_mul _),
      integral_sub (integrable_sq hV) (hin.const_mul _), integral_const_mul, integral_const_mul]
    have h3 : ∫ ω, ‖w (obs t ω)‖ ^ 2 ∂(joint P) ≤ W ^ 2 := by
      have := integral_mono (integrable_sq hwL) (integrable_const (W ^ 2) (μ := joint P))
        (fun ω => pow_le_pow_left₀ (norm_nonneg _) (hwW (obs t ω)) 2)
      simpa using this
    have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg l)
    linarith
  have h5 := key (I / W ^ 2)
  have h6 : 2 * (I / W ^ 2) * I = 2 * (I ^ 2 / W ^ 2) := by ring
  have h7 : (I / W ^ 2) ^ 2 * W ^ 2 = I ^ 2 / W ^ 2 := by field_simp
  rw [h6, h7] at h5
  rw [← div_le_iff₀ (by positivity)]
  have h8 : (n : ℝ) * (1 / (1 + t) - mmse P t) = n / (1 + t) - n * mmse P t := by ring
  rw [h8]; linarith

set_option maxHeartbeats 1000000 in
/-- The same estimate for a character of the observation. -/
lemma norm_corr_char_le (hn : n ≠ 0) (P : Measure (Space n)) [IsProbabilityMeasure P]
    (hP : Integrable (fun x => ‖x‖ ^ 2) P) (hp : ∫ x, ‖x‖ ^ 2 ∂P ≤ n) {t : ℝ} (ht : 0 ≤ t)
    {ξ : Space n} (hξ : ξ ≠ 0) (θ : ℝ) :
    ‖∫ ω, ((⟪ξ, ω.1 - (√t / (1 + t)) • obs t ω⟫ : ℝ) : ℂ) *
        Complex.exp (θ * ⟪ξ, obs t ω⟫ * Complex.I) ∂(joint P)‖ ≤
      2 * (√(n * (1 / (1 + t) - mmse P t)) * ‖ξ‖) := by
  set c := √t / (1 + t)
  have hξ' : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
  have hX := memLp_fst hP
  have hZ : MemLp (Prod.snd : Space n × Space n → Space n) 2 (joint P) :=
    memLp_std.comp_measurePreserving (measurePreserving_snd (μ := P))
  have hY : MemLp (obs (n := n) t) 2 (joint P) := (hX.const_smul √t).add hZ
  have hV : MemLp (fun ω : Space n × Space n => ω.1 - c • obs t ω) 2 (joint P) :=
    hX.sub (hY.const_smul c)
  have hR : Integrable (fun ω : Space n × Space n => ⟪ξ, ω.1 - c • obs t ω⟫) (joint P) :=
    (hV.const_inner (𝕜 := ℝ) ξ).integrable (by norm_num)
  have bound : ∀ φ : ℝ → ℝ, Measurable φ → (∀ r, |φ r| ≤ 1) →
      |∫ ω, ⟪ξ, ω.1 - c • obs t ω⟫ * φ (θ * ⟪ξ, obs t ω⟫) ∂(joint P)| ≤
        √(n * (1 / (1 + t) - mmse P t)) * ‖ξ‖ := by
    intro φ hφ hφ1
    have h1 := sq_corr_le hn P hP hp ht (fun y => φ (θ * ⟪ξ, y⟫) • ξ) (by fun_prop) hξ'
      (fun y => by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) (hφ1 _))
    simp_rw [real_inner_smul_left] at h1
    have h2 : ∀ ω : Space n × Space n, φ (θ * ⟪ξ, obs t ω⟫) * ⟪ξ, ω.1 - c • obs t ω⟫ =
      ⟪ξ, ω.1 - c • obs t ω⟫ * φ (θ * ⟪ξ, obs t ω⟫) := fun ω => mul_comm _ _
    have h3 := Real.abs_le_sqrt h1
    rw [Real.sqrt_mul' _ (by positivity), Real.sqrt_sq hξ'.le] at h3
    calc _ = _ := by congr 1; exact integral_congr_ae (by filter_upwards with ω; rw [← h2])
      _ ≤ _ := h3
  have hbd : ∀ φ : ℝ → ℝ, Measurable φ → (∀ r, |φ r| ≤ 1) →
      Integrable (fun ω : Space n × Space n => ⟪ξ, ω.1 - c • obs t ω⟫ * φ (θ * ⟪ξ, obs t ω⟫))
        (joint P) := by
    intro φ hφ hφ1
    have hφm : Measurable (fun ω : Space n × Space n => φ (θ * ⟪ξ, obs t ω⟫)) :=
      hφ.comp (by fun_prop)
    refine hR.mul_bdd (c := 1) hφm.aestronglyMeasurable ?_
    filter_upwards with ω
    exact hφ1 _
  have hcos := hbd Real.cos Real.measurable_cos Real.abs_cos_le_one
  have hsin := hbd Real.sin Real.measurable_sin Real.abs_sin_le_one
  have e : ∀ ω : Space n × Space n, ((⟪ξ, ω.1 - c • obs t ω⟫ : ℝ) : ℂ) *
      Complex.exp (θ * ⟪ξ, obs t ω⟫ * Complex.I) =
      ((⟪ξ, ω.1 - c • obs t ω⟫ * Real.cos (θ * ⟪ξ, obs t ω⟫) : ℝ) : ℂ) +
      ((⟪ξ, ω.1 - c • obs t ω⟫ * Real.sin (θ * ⟪ξ, obs t ω⟫) : ℝ) : ℂ) * Complex.I := by
    intro ω
    rw [Complex.exp_mul_I]; push_cast; ring
  simp_rw [e]
  rw [integral_add hcos.ofReal (hsin.ofReal.mul_const _), integral_mul_const,
    integral_complex_ofReal, integral_complex_ofReal]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, two_mul]
  exact add_le_add (bound _ Real.measurable_cos Real.abs_cos_le_one)
    (bound _ Real.measurable_sin Real.abs_sin_le_one)

/-- The first two integrals of a character against the Gaussian noise. -/
lemma std_char (ξ : Space n) (θ : ℝ) :
    ∫ z, Complex.exp (θ * (⟪ξ, z⟫ : ℝ) * Complex.I) ∂(stdGaussian (Space n)) =
      Complex.exp (-(θ ^ 2 * ‖ξ‖ ^ 2) / 2) := by
  have h := charFun_stdGaussian (θ • ξ)
  rw [charFun_apply] at h
  have h1 : ∀ z : Space n, Complex.exp (θ * (⟪ξ, z⟫ : ℝ) * Complex.I) =
      Complex.exp ((⟪z, θ • ξ⟫ : ℝ) * Complex.I) := by
    intro z
    rw [real_inner_smul_right, real_inner_comm]; push_cast; rfl
  simp_rw [h1]
  rw [h]
  congr 2
  rw [norm_smul, Real.norm_eq_abs]
  have : (|θ| * ‖ξ‖) ^ 2 = θ ^ 2 * ‖ξ‖ ^ 2 := by rw [mul_pow, sq_abs]
  exact_mod_cast congrArg Neg.neg this

lemma std_char_deriv (ξ : Space n) (θ : ℝ) :
    ∫ z, ((⟪ξ, z⟫ : ℝ) : ℂ) * Complex.exp (θ * (⟪ξ, z⟫ : ℝ) * Complex.I)
        ∂(stdGaussian (Space n)) =
      Complex.I * θ * ‖ξ‖ ^ 2 * Complex.exp (-(θ ^ 2 * ‖ξ‖ ^ 2) / 2) := by
  have hi : Integrable (fun z : Space n => ⟪ξ, z⟫) (stdGaussian (Space n)) :=
    (memLp_std.const_inner (𝕜 := ℝ) ξ).integrable (by norm_num)
  have h1 := hasDerivAt_char hi (by fun_prop) θ
  simp_rw [std_char] at h1
  have h2 : HasDerivAt (fun θ : ℝ => Complex.exp (-((θ : ℂ) ^ 2 * ‖ξ‖ ^ 2) / 2))
      (Complex.exp (-((θ : ℂ) ^ 2 * ‖ξ‖ ^ 2) / 2) * (-(θ * ‖ξ‖ ^ 2))) θ := by
    have h3 : HasDerivAt (fun θ : ℝ => (-((θ : ℂ) ^ 2 * (‖ξ‖ : ℂ) ^ 2) / 2 : ℂ))
        (-((θ : ℂ) * (‖ξ‖ : ℂ) ^ 2)) θ := by
      have h4 := (((Complex.ofRealCLM.hasDerivAt (x := θ)).pow 2).mul_const
        ((‖ξ‖ : ℂ) ^ 2)).neg.div_const 2
      refine (h4.congr_deriv ?_)
      simp; ring
    exact h3.cexp
  have h5 := h1.unique h2
  have h6 : ∫ z, (((⟪ξ, z⟫ : ℝ) : ℂ) * Complex.I) * Complex.exp (θ * (⟪ξ, z⟫ : ℝ) * Complex.I)
        ∂(stdGaussian (Space n)) = Complex.I *
      ∫ z, ((⟪ξ, z⟫ : ℝ) : ℂ) * Complex.exp (θ * (⟪ξ, z⟫ : ℝ) * Complex.I)
        ∂(stdGaussian (Space n)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    ring
  rw [h6] at h5
  linear_combination (-Complex.I) * h5 + (∫ z, ((⟪ξ, z⟫ : ℝ) : ℂ) *
    Complex.exp (θ * (⟪ξ, z⟫ : ℝ) * Complex.I) ∂(stdGaussian (Space n))) * Complex.I_sq

lemma norm_char (r : ℝ) (θ : ℝ) : ‖Complex.exp (θ * r * Complex.I)‖ = 1 := by
  rw [← Complex.ofReal_mul]; exact Complex.norm_exp_ofReal_mul_I _

lemma integrable_char (ν : Measure (Space n)) [IsProbabilityMeasure ν] {ℓ : Space n → ℝ}
    (hm : Measurable ℓ) (θ : ℝ) :
    Integrable (fun x => Complex.exp (θ * ℓ x * Complex.I)) ν :=
  Integrable.of_bound (by fun_prop) 1 (by filter_upwards with x; rw [norm_char])

lemma integrable_mul_char {ν : Measure (Space n)} [IsProbabilityMeasure ν] {ℓ₁ ℓ : Space n → ℝ}
    (hi : Integrable ℓ₁ ν) (hm : Measurable ℓ) (θ : ℝ) :
    Integrable (fun x => (ℓ₁ x : ℂ) * Complex.exp (θ * ℓ x * Complex.I)) ν :=
  hi.ofReal.mul_bdd (c := 1) (by fun_prop) (by filter_upwards with x; rw [norm_char])

/-- The correlation in terms of the characteristic function of the input. -/
lemma corr_char_eq (P : Measure (Space n)) [IsProbabilityMeasure P]
    (hP : Integrable (fun x => ‖x‖ ^ 2) P) {t : ℝ} (ht : 0 < t) (ξ : Space n) (θ : ℝ) :
    (∫ ω, ((⟪ξ, ω.1 - (√t / (1 + t)) • obs t ω⟫ : ℝ) : ℂ) *
        Complex.exp (θ * ⟪ξ, obs t ω⟫ * Complex.I) ∂(joint P)) * (Complex.I * ((1 + t) * √t : ℝ)) =
      Complex.exp (-(θ ^ 2 * ‖ξ‖ ^ 2) / 2) *
      ((∫ x, (((√t * ⟪ξ, x⟫ : ℝ) : ℂ) * Complex.I) *
          Complex.exp (θ * (√t * ⟪ξ, x⟫ : ℝ) * Complex.I) ∂P)
        + t * θ * ‖ξ‖ ^ 2 * ∫ x, Complex.exp (θ * (√t * ⟪ξ, x⟫ : ℝ) * Complex.I) ∂P) := by
  have hs : √t ^ 2 = t := Real.sq_sqrt ht.le
  have hs0 : 0 < √t := Real.sqrt_pos.2 ht
  have h1t : 0 < 1 + t := by linarith
  have hPL : MemLp (id : Space n → Space n) 2 P :=
    (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).2 hP
  have hiP : Integrable (fun x : Space n => ⟪ξ, x⟫) P :=
    (hPL.const_inner (𝕜 := ℝ) ξ).integrable (by norm_num)
  have hiZ : Integrable (fun z : Space n => ⟪ξ, z⟫) (stdGaussian (Space n)) :=
    (memLp_std.const_inner (𝕜 := ℝ) ξ).integrable (by norm_num)
  have hm1 : Measurable (fun x : Space n => √t * ⟪ξ, x⟫) := by fun_prop
  have hm2 : Measurable (fun x : Space n => ⟪ξ, x⟫) := by fun_prop
  set f1 : Space n → ℂ := fun x =>
    ((⟪ξ, x⟫ : ℝ) : ℂ) * Complex.exp (θ * (√t * ⟪ξ, x⟫ : ℝ) * Complex.I) with hf1
  set f0 : Space n → ℂ := fun x => Complex.exp (θ * (√t * ⟪ξ, x⟫ : ℝ) * Complex.I) with hf0
  set g1 : Space n → ℂ := fun z =>
    ((⟪ξ, z⟫ : ℝ) : ℂ) * Complex.exp (θ * (⟪ξ, z⟫ : ℝ) * Complex.I) with hg1
  set g0 : Space n → ℂ := fun z => Complex.exp (θ * (⟪ξ, z⟫ : ℝ) * Complex.I) with hg0
  have if1 : Integrable f1 P := integrable_mul_char hiP hm1 θ
  have if0 : Integrable f0 P := integrable_char P hm1 θ
  have ig1 : Integrable g1 (stdGaussian (Space n)) := integrable_mul_char hiZ hm2 θ
  have ig0 : Integrable g0 (stdGaussian (Space n)) := integrable_char _ hm2 θ
  have e : ∀ ω : Space n × Space n, ((⟪ξ, ω.1 - (√t / (1 + t)) • obs t ω⟫ : ℝ) : ℂ) *
        Complex.exp (θ * ⟪ξ, obs t ω⟫ * Complex.I) =
      ((1 / (1 + t) : ℝ) : ℂ) * (f1 ω.1 * g0 ω.2) -
        ((√t / (1 + t) : ℝ) : ℂ) * (f0 ω.1 * g1 ω.2) := by
    intro ω
    have h1 : ⟪ξ, obs t ω⟫ = √t * ⟪ξ, ω.1⟫ + ⟪ξ, ω.2⟫ := by
      unfold obs; rw [inner_add_right, real_inner_smul_right]
    have h2 : ⟪ξ, ω.1 - (√t / (1 + t)) • obs t ω⟫ =
        1 / (1 + t) * ⟪ξ, ω.1⟫ - √t / (1 + t) * ⟪ξ, ω.2⟫ := by
      rw [inner_sub_right, real_inner_smul_right, h1]
      field_simp
      linear_combination (-⟪ξ, ω.1⟫) * hs
    have h3 : Complex.exp (θ * ⟪ξ, obs t ω⟫ * Complex.I) = f0 ω.1 * g0 ω.2 := by
      rw [h1, hf0, hg0]; simp only; rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [h3, h2, hf1, hg1]
    simp only [hf0, hg0]; push_cast; ring
  simp_rw [e]
  unfold joint
  rw [integral_sub ((if1.mul_prod ig0).const_mul _) ((if0.mul_prod ig1).const_mul _),
    integral_const_mul, integral_const_mul, integral_prod_mul, integral_prod_mul, hg0, hg1,
    std_char, std_char_deriv]
  have h7 : ∫ x, (((√t * ⟪ξ, x⟫ : ℝ) : ℂ) * Complex.I) *
      Complex.exp (θ * (√t * ⟪ξ, x⟫ : ℝ) * Complex.I) ∂P = (√t : ℂ) * Complex.I * ∫ x, f1 x ∂P := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [hf1]; push_cast; ring
  rw [h7]
  have hc : (√t : ℂ) ^ 2 = t := by exact_mod_cast hs
  have h1tc : (1 + t : ℂ) ≠ 0 := by exact_mod_cast h1t.ne'
  push_cast
  field_simp
  linear_combination (-(∫ x, f0 x ∂P) * θ * ‖ξ‖ ^ 2 * (√t : ℂ) ^ 2) * Complex.I_sq +
    ((∫ x, f0 x ∂P) * θ * ‖ξ‖ ^ 2) * hc

/-- An input with almost maximal error has an almost Gaussian characteristic function. -/
theorem norm_charFun_sub_le (hn : n ≠ 0) (P : Measure (Space n)) [IsProbabilityMeasure P]
    (hP : Integrable (fun x => ‖x‖ ^ 2) P) (hp : ∫ x, ‖x‖ ^ 2 ∂P ≤ n) {t : ℝ} (ht : 0 < t)
    (ξ : Space n) :
    ‖charFun P (√t • ξ) * Complex.exp (t * ‖ξ‖ ^ 2 / 2) - 1‖ ≤
      Real.exp ((1 + t) * ‖ξ‖ ^ 2 / 2) * ((1 + t) * √t) *
        (2 * (√(n * (1 / (1 + t) - mmse P t)) * ‖ξ‖)) := by
  by_cases hξ : ξ = 0
  · simp [hξ]
  have hPL : MemLp (id : Space n → Space n) 2 P :=
    (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).2 hP
  have hiP : Integrable (fun x : Space n => √t * ⟪ξ, x⟫) P :=
    ((hPL.const_inner (𝕜 := ℝ) ξ).integrable (by norm_num)).const_mul _
  set ψ : ℝ → ℂ := fun θ => ∫ x, Complex.exp (θ * (√t * ⟪ξ, x⟫ : ℝ) * Complex.I) ∂P with hψ
  set ψ' : ℝ → ℂ := fun θ => ∫ x, (((√t * ⟪ξ, x⟫ : ℝ) : ℂ) * Complex.I) *
    Complex.exp (θ * (√t * ⟪ξ, x⟫ : ℝ) * Complex.I) ∂P with hψ'
  have hd : ∀ θ, HasDerivAt ψ (ψ' θ) θ := fun θ => hasDerivAt_char hiP (by fun_prop) θ
  set E : ℝ → ℂ := fun θ => Complex.exp (t * (θ ^ 2 * ‖ξ‖ ^ 2) / 2) with hE
  have hEd : ∀ θ, HasDerivAt E (E θ * (t * θ * ‖ξ‖ ^ 2)) θ := by
    intro θ
    have h3 : HasDerivAt (fun θ : ℝ => ((t : ℂ) * ((θ : ℂ) ^ 2 * (‖ξ‖ : ℂ) ^ 2) / 2 : ℂ))
        ((t : ℂ) * θ * (‖ξ‖ : ℂ) ^ 2) θ := by
      have h4 := ((((Complex.ofRealCLM.hasDerivAt (x := θ)).pow 2).mul_const
        ((‖ξ‖ : ℂ) ^ 2)).const_mul (t : ℂ)).div_const 2
      refine (h4.congr_deriv ?_)
      simp; ring
    exact h3.cexp
  have hf := fun θ => (hd θ).mul (hEd θ)
  have h01 := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (C := Real.exp ((1 + t) * ‖ξ‖ ^ 2 / 2) * ((1 + t) * √t) *
        (2 * (√(n * (1 / (1 + t) - mmse P t)) * ‖ξ‖)))
    (fun θ _ => (hf θ).hasDerivWithinAt) (by
      intro θ hθ
      have h5 := corr_char_eq P hP ht ξ θ
      have h6 := norm_corr_char_le hn P hP hp ht.le hξ θ
      set J := ∫ ω, ((⟪ξ, ω.1 - (√t / (1 + t)) • obs t ω⟫ : ℝ) : ℂ) *
        Complex.exp (θ * ⟪ξ, obs t ω⟫ * Complex.I) ∂(joint P)
      have h7 : ψ' θ * E θ + ψ θ * (E θ * (t * θ * ‖ξ‖ ^ 2)) =
          ((Real.exp ((1 + t) * (θ ^ 2 * ‖ξ‖ ^ 2) / 2) : ℝ) : ℂ) *
            (J * (Complex.I * ((1 + t) * √t : ℝ))) := by
        rw [h5]
        change _ = _ * (_ * (ψ' θ + t * θ * ‖ξ‖ ^ 2 * ψ θ))
        have h8 : ((Real.exp ((1 + t) * (θ ^ 2 * ‖ξ‖ ^ 2) / 2) : ℝ) : ℂ) *
            Complex.exp (-(θ ^ 2 * ‖ξ‖ ^ 2) / 2) = E θ := by
          rw [hE, Complex.ofReal_exp, ← Complex.exp_add]
          congr 1; push_cast; ring
        linear_combination (-(ψ' θ + t * θ * ‖ξ‖ ^ 2 * ψ θ)) * h8
      rw [h7, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
        abs_of_nonneg (by positivity), mul_comm ‖J‖, ← mul_assoc]
      have h9 : Real.exp ((1 + t) * (θ ^ 2 * ‖ξ‖ ^ 2) / 2) ≤
          Real.exp ((1 + t) * ‖ξ‖ ^ 2 / 2) := by
        rw [Real.exp_le_exp]
        have h10 : θ ^ 2 ≤ 1 := by nlinarith [hθ.1, hθ.2]
        have h11 : θ ^ 2 * ‖ξ‖ ^ 2 ≤ ‖ξ‖ ^ 2 := mul_le_of_le_one_left (by positivity) h10
        have h12 := mul_le_mul_of_nonneg_left h11 (by positivity : (0 : ℝ) ≤ 1 + t)
        linarith
      gcongr)
  have e1 : ψ 1 = charFun P (√t • ξ) := by
    rw [charFun_apply, hψ]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [real_inner_smul_right, real_inner_comm]
    push_cast; ring_nf
  have e0 : ψ 0 = 1 := by simp [hψ]
  have E1 : E 1 = Complex.exp (t * ‖ξ‖ ^ 2 / 2) := by simp [hE]
  have E0 : E 0 = 1 := by simp [hE]
  simpa [e1, e0, E1, E0] using h01

end MaxMMSE
