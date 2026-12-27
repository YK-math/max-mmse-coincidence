module

public import Mathlib
public import MaxMMSE.Bounds

@[expose] public section

/-!
# The value at signal-to-noise ratio zero
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace MaxMMSE

variable {n : ℕ}

/-- Without information the error is the variance. -/
theorem mmse_zero (hn : n ≠ 0) (P : Measure (Space n)) [IsProbabilityMeasure P]
    (hP : Integrable (fun x => ‖x‖ ^ 2) P) (hp : ∫ x, ‖x‖ ^ 2 ∂P = n) (h0 : ∫ x, x ∂P = 0) :
    mmse P 0 = 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  apply le_antisymm
  · have := mmse_le_of_power hn P hP (σ := 1) zero_le_one le_rfl (by rw [hp, one_mul])
    simpa using this
  obtain ⟨g, hg, h⟩ := exists_err_eq hn P hP 0
  have hX : MemLp (id : Space n → Space n) 2 P :=
    (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).2 hP
  have key : ∀ w : Space n, ENNReal.ofReal n ≤ ∫⁻ x, ‖x - w‖ₑ ^ 2 ∂P := by
    intro w
    have h1 : MemLp (fun x : Space n => x - w) 2 P := hX.sub (memLp_const w)
    rw [lintegral_sq_eq h1]
    apply ENNReal.ofReal_le_ofReal
    have h2 : ∀ x : Space n, ‖x - w‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪w, x⟫ + ‖w‖ ^ 2 := by
      intro x; rw [norm_sub_sq_real, real_inner_comm]
    have hi : Integrable (fun x => ⟪w, x⟫) P :=
      (hX.const_inner (𝕜 := ℝ) w).integrable (by norm_num)
    have h3 : ∫ x, ⟪w, x⟫ ∂P = 0 := by
      have := integral_inner (𝕜 := ℝ) (hX.integrable (by norm_num)) w
      simp only [id] at this
      rw [this, h0, inner_zero_right]
    have e1 : Integrable (fun x => ‖x‖ ^ 2 - 2 * ⟪w, x⟫) P := hP.sub (hi.const_mul 2)
    simp_rw [h2]
    rw [integral_add e1 (integrable_const _), integral_sub hP (hi.const_mul 2),
      integral_const_mul, h3, hp]
    simp
  have h4 : ENNReal.ofReal n ≤ err P 0 g := by
    rw [err_eq_iterated P 0 hg, lintegral_lintegral_swap (by fun_prop)]
    calc ENNReal.ofReal (n : ℝ)
        = ∫⁻ _z : Space n, ENNReal.ofReal n ∂(stdGaussian (Space n)) := by simp
      _ ≤ _ := lintegral_mono fun z => by simpa using key (g z)
  rw [h, ENNReal.ofReal_le_ofReal_iff (mul_nonneg hn'.le (mmse_nonneg _ _))] at h4
  exact le_of_mul_le_mul_left (by linarith) hn'

/-- The input which is `R e` or `-R e` with probability `q` each, and zero otherwise. -/
noncomputable def spike (e : Space n) (R q : ℝ) : Measure (Space n) :=
  ENNReal.ofReal (1 - 2 * q) • Measure.dirac 0 +
    (ENNReal.ofReal q • Measure.dirac (R • e) + ENNReal.ofReal q • Measure.dirac (-(R • e)))

section spike
variable {e : Space n} {R q : ℝ}

lemma spike_prob (h0 : 0 ≤ q) (h1 : 2 * q ≤ 1) : IsProbabilityMeasure (spike e R q) := by
  constructor
  simp only [spike, _root_.add_apply, _root_.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add h0 h0, ← ENNReal.ofReal_add (by linarith) (by linarith),
    ← ENNReal.ofReal_one]
  congr 1; ring

lemma spike_integrable {F : Type*} [NormedAddCommGroup F] (f : Space n → F) :
    Integrable f (spike e R q) := by
  unfold spike
  have h : ∀ a : Space n, Integrable f (Measure.dirac a) := fun a => integrable_dirac (by simp)
  exact ((h _).smul_measure ENNReal.ofReal_ne_top).add_measure
    (((h _).smul_measure ENNReal.ofReal_ne_top).add_measure
      ((h _).smul_measure ENNReal.ofReal_ne_top))

lemma spike_integral (h0 : 0 ≤ q) (h1 : 2 * q ≤ 1) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (f : Space n → F) :
    ∫ x, f x ∂(spike e R q) = (1 - 2 * q) • f 0 + (q • f (R • e) + q • f (-(R • e))) := by
  unfold spike
  have h : ∀ a : Space n, Integrable f (Measure.dirac a) := fun a => integrable_dirac (by simp)
  rw [integral_add_measure ((h _).smul_measure ENNReal.ofReal_ne_top)
    (((h _).smul_measure ENNReal.ofReal_ne_top).add_measure
      ((h _).smul_measure ENNReal.ofReal_ne_top)),
    integral_add_measure ((h _).smul_measure ENNReal.ofReal_ne_top)
      ((h _).smul_measure ENNReal.ofReal_ne_top)]
  simp only [integral_smul_measure, integral_dirac]
  rw [ENNReal.toReal_ofReal h0, ENNReal.toReal_ofReal (by linarith)]

/-- The threshold estimator. -/
noncomputable def thr (e : Space n) (R τ : ℝ) (y : Space n) : Space n :=
  if τ < ⟪e, y⟫ then R • e else if ⟪e, y⟫ < -τ then -(R • e) else 0

lemma measurable_thr (e : Space n) (R τ : ℝ) : Measurable (thr e R τ) := by
  unfold thr
  refine Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) (by fun_prop) ?_
  exact Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop)

/-- The threshold estimator errs only if the noise is large. -/
lemma thr_error (he : ‖e‖ = 1) {s : ℝ} (hs : 0 < s) (hR : 0 < R) {x : Space n}
    (hx : x = 0 ∨ x = R • e ∨ x = -(R • e)) (z : Space n) :
    ‖x - thr e R (√s * R / 2) (√s • x + z)‖ ^ 2 ≤ 64 / (s ^ 2 * R ^ 2) * ⟪e, z⟫ ^ 4 := by
  set τ := √s * R / 2 with hτ
  have hss : 0 < √s := Real.sqrt_pos.2 hs
  have hs2 : √s ^ 2 = s := Real.sq_sqrt hs.le
  have hτ0 : 0 < τ := by positivity
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  have hbig : τ ≤ |⟪e, z⟫| → 4 * R ^ 2 ≤ 64 / (s ^ 2 * R ^ 2) * ⟪e, z⟫ ^ 4 := by
    intro h
    have h1 : τ ^ 4 ≤ ⟪e, z⟫ ^ 4 := by
      have := pow_le_pow_left₀ hτ0.le h 4
      rwa [← abs_pow, abs_of_nonneg (by positivity)] at this
    have h2 : τ ^ 4 = s ^ 2 * R ^ 4 / 16 := by
      have : τ ^ 4 = (√s ^ 2) ^ 2 * R ^ 4 / 16 := by rw [hτ]; ring
      rw [this, hs2]
    calc 4 * R ^ 2 = 64 / (s ^ 2 * R ^ 2) * (s ^ 2 * R ^ 4 / 16) := by field_simp; norm_num
      _ ≤ _ := by rw [← h2]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hnn : 0 ≤ 64 / (s ^ 2 * R ^ 2) * ⟪e, z⟫ ^ 4 := by positivity
  have hRe : ‖R • e‖ = R := by rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_pos hR]
  have hR2 : 0 < R ^ 2 := by positivity
  have hsR : √s * R = 2 * τ := by rw [hτ]; ring
  have n0 : ‖(0 : Space n)‖ ^ 2 ≤ 64 / (s ^ 2 * R ^ 2) * ⟪e, z⟫ ^ 4 := by simpa using hnn
  have n1 : ∀ v : Space n, ‖v‖ ≤ 2 * R → τ ≤ |⟪e, z⟫| →
      ‖v‖ ^ 2 ≤ 64 / (s ^ 2 * R ^ 2) * ⟪e, z⟫ ^ 4 := by
    intro v hv h
    refine le_trans ?_ (hbig h)
    nlinarith [norm_nonneg v]
  have hdd : ‖R • e + R • e‖ ≤ 2 * R := by
    refine (norm_add_le _ _).trans ?_; rw [hRe]; linarith
  rcases hx with rfl | rfl | rfl
  · have hy : ⟪e, √s • (0 : Space n) + z⟫ = ⟪e, z⟫ := by simp
    unfold thr; rw [hy]
    split_ifs with h1 h2
    · refine n1 _ (by rw [zero_sub, norm_neg, hRe]; linarith) (h1.le.trans (le_abs_self _))
    · refine n1 _ (by rw [zero_sub, neg_neg, hRe]; linarith) ?_
      rw [abs_of_neg (by linarith)]; linarith
    · simpa using hnn
  · have hy : ⟪e, √s • (R • e) + z⟫ = 2 * τ + ⟪e, z⟫ := by
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hee, ← hsR]; ring
    unfold thr; rw [hy]
    split_ifs with h1 h2
    · rw [sub_self]; exact n0
    · refine n1 _ (by rw [sub_neg_eq_add]; exact hdd) ?_
      rw [abs_of_neg (by linarith)]; linarith
    · refine n1 _ (by rw [sub_zero, hRe]; linarith) ?_
      rw [abs_of_neg (by linarith)]; linarith
  · have hy : ⟪e, √s • (-(R • e)) + z⟫ = -(2 * τ) + ⟪e, z⟫ := by
      rw [inner_add_right, real_inner_smul_right, inner_neg_right, real_inner_smul_right, hee,
        ← hsR]; ring
    unfold thr; rw [hy]
    split_ifs with h1 h2
    · refine n1 _ (by rw [← neg_add', norm_neg]; exact hdd) ?_
      rw [abs_of_pos (by linarith)]; linarith
    · rw [sub_self]; exact n0
    · refine n1 _ (by rw [sub_zero, norm_neg, hRe]; linarith) ?_
      rw [abs_of_pos (by linarith)]; linarith

end spike

/-- There are centred inputs of full power whose error at `s` is as small as desired. -/
theorem exists_spike (hn : n ≠ 0) {s B : ℝ} (hs : 0 < s) (hB : 0 < B) :
    ∃ P : Measure (Space n), IsProbabilityMeasure P ∧ Integrable (fun x => ‖x‖ ^ 2) P ∧
      ∫ x, ‖x‖ ^ 2 ∂P = n ∧ ∫ x, x ∂P = 0 ∧ mmse P s ≤ B := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  let e : Space n := EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero hn⟩ 1
  have he : ‖e‖ = 1 := by simp [e]
  set K := ∫ z, ⟪e, z⟫ ^ 4 ∂(stdGaussian (Space n)) with hK
  have hK0 : 0 ≤ K := integral_nonneg fun z => by positivity
  have hKi : Integrable (fun z => ⟪e, z⟫ ^ 4) (stdGaussian (Space n)) := by
    have h1 : MemLp (id : Space n → Space n) 4 (stdGaussian (Space n)) :=
      IsGaussian.memLp_id _ 4 (by simp)
    have h2 := (h1.const_inner (𝕜 := ℝ) e).integrable_norm_pow (p := 4) (by norm_num)
    refine h2.congr ?_
    filter_upwards with z
    simp only [id, Real.norm_eq_abs, ← abs_pow]
    exact abs_of_nonneg (by positivity)
  -- choose the size of the spikes
  set R := √(n + 64 * K / (s ^ 2 * (n * B))) with hR
  have hR2 : R ^ 2 = n + 64 * K / (s ^ 2 * (n * B)) := Real.sq_sqrt (by positivity)
  have hR0 : 0 < R := Real.sqrt_pos.2 (by positivity)
  set q := n / (2 * R ^ 2) with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : 2 * q ≤ 1 := by
    have : 2 * q = n / R ^ 2 := by rw [hq]; field_simp
    rw [this, div_le_one (by positivity), hR2]
    have : 0 ≤ 64 * K / (s ^ 2 * (n * B)) := by positivity
    linarith
  have := spike_prob (e := e) (R := R) hq0 hq1
  have hRe : ‖R • e‖ = R := by rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_pos hR0]
  refine ⟨spike e R q, inferInstance, spike_integrable _, ?_, ?_, ?_⟩
  · rw [spike_integral hq0 hq1]
    simp only [norm_zero, norm_neg, hRe, smul_eq_mul]
    rw [hq]; field_simp; ring
  · rw [spike_integral hq0 hq1]; simp
  · have hm := measurable_thr e R (√s * R / 2)
    have h1 := ofReal_mmse_le_err hn (spike e R q) (spike_integrable _) s hm
    rw [err_eq_iterated _ _ hm] at h1
    have h2 : ∀ x : Space n, (x = 0 ∨ x = R • e ∨ x = -(R • e)) →
        ∫⁻ z, ‖x - thr e R (√s * R / 2) (√s • x + z)‖ₑ ^ 2 ∂(stdGaussian (Space n)) ≤
          ENNReal.ofReal (64 / (s ^ 2 * R ^ 2) * K) := by
      intro x hx
      rw [hK, ← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hKi.const_mul _)
        (by filter_upwards with z; positivity)]
      refine lintegral_mono fun z => ?_
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (thr_error he hs hR0 hx z)
    have h3 : ∫⁻ x, ∫⁻ z, ‖x - thr e R (√s * R / 2) (√s • x + z)‖ₑ ^ 2
        ∂(stdGaussian (Space n)) ∂(spike e R q) ≤ ENNReal.ofReal (64 / (s ^ 2 * R ^ 2) * K) := by
      have hae : ∀ᵐ x ∂(spike e R q), x = 0 ∨ x = R • e ∨ x = -(R • e) := by
        unfold spike
        rw [ae_add_measure_iff, ae_add_measure_iff]
        refine ⟨Measure.ae_smul_measure ?_ _, Measure.ae_smul_measure ?_ _,
          Measure.ae_smul_measure ?_ _⟩ <;> simp [ae_dirac_eq]
      refine (lintegral_mono_ae (hae.mono h2)).trans ?_
      simp
    have h4 := h1.trans h3
    rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h4
    have h5 : 64 / (s ^ 2 * R ^ 2) * K ≤ n * B := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have h6 : 64 * K = n * B * (s ^ 2 * (64 * K / (s ^ 2 * (n * B)))) := by field_simp
      rw [h6]
      have h7 : 64 * K / (s ^ 2 * (n * B)) ≤ R ^ 2 := by rw [hR2]; linarith
      gcongr
    exact le_of_mul_le_mul_left (h4.trans h5) hn'

end MaxMMSE
