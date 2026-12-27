module

public import Mathlib
public import MaxMMSE.Origin
public import MaxMMSE.Combine
public import MaxMMSE.Density
public import MaxMMSE.Rigidity

@[expose] public section

/-!
# The constrained maximal minimum mean square error touches the unconstrained one only at zero
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace

namespace MaxMMSE

variable {n : ℕ} {s β : ℝ}

lemma mmse_mono_bound {m B d : ℝ} (hm : 0 ≤ m) (hmB : m ≤ B) (hd : 0 ≤ d) :
    m / (1 + d * m) ≤ B / (1 + d * B) := by
  have hB := hm.trans hmB
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

lemma admissible_gauss (hn : n ≠ 0) (hs : 0 < s) (h0 : 0 < β) (h1 : β < 1) :
    Admissible n s β (gaussInput n β) where
  prob := inferInstance
  finite_power := gaussInput_sq β
  power := by
    rw [gaussInput_power h0.le]
    exact mul_le_of_le_one_left (Nat.cast_nonneg n) h1.le
  error := by rw [mmse_gaussInput hn h0.le hs.le, mul_comm]

lemma values_nonempty (hn : n ≠ 0) (hs : 0 < s) (h0 : 0 < β) (h1 : β < 1) (u : ℝ) :
    {m | ∃ P : Measure (Space n), Admissible n s β P ∧ m = mmse P u}.Nonempty :=
  ⟨_, gaussInput n β, admissible_gauss hn hs h0 h1, rfl⟩

lemma le_of_admissible (hn : n ≠ 0) {P : Measure (Space n)} (hP : Admissible n s β P) {u : ℝ}
    (hu : 0 ≤ u) : mmse P u ≤ 1 / (1 + u) := by
  have := hP.prob
  simpa using mmse_le_of_power hn P hP.finite_power zero_le_one hu (by simpa using hP.power)

lemma values_bddAbove (hn : n ≠ 0) {u : ℝ} (hu : 0 ≤ u) :
    BddAbove {m | ∃ P : Measure (Space n), Admissible n s β P ∧ m = mmse P u} :=
  ⟨1 / (1 + u), by rintro m ⟨P, hP, rfl⟩; exact le_of_admissible hn hP hu⟩

/-- `maxMMSE` is a genuine least upper bound. -/
theorem maxMMSE_isLUB (hn : n ≠ 0) (hs : 0 < s) (h0 : 0 < β) (h1 : β < 1) {u : ℝ} (hu : 0 ≤ u) :
    IsLUB {m | ∃ P : Measure (Space n), Admissible n s β P ∧ m = mmse P u} (maxMMSE n s β u) :=
  isLUB_csSup (values_nonempty hn hs h0 h1 u) (values_bddAbove hn hu)

theorem gauss_le_maxMMSE (hn : n ≠ 0) (hs : 0 < s) (h0 : 0 < β) (h1 : β < 1) {u : ℝ}
    (hu : 0 ≤ u) : β / (1 + β * u) ≤ maxMMSE n s β u := by
  rw [← mmse_gaussInput hn h0.le hu]
  exact (maxMMSE_isLUB hn hs h0 h1 hu).1 ⟨_, admissible_gauss hn hs h0 h1, rfl⟩

theorem maxMMSE_zero (hn : n ≠ 0) (hs : 0 < s) (h0 : 0 < β) (h1 : β < 1) :
    maxMMSE n s β 0 = 1 := by
  have h := maxMMSE_isLUB hn hs h0 h1 le_rfl
  apply le_antisymm
  · refine h.2 ?_
    rintro m ⟨P, hP, rfl⟩
    simpa using le_of_admissible hn hP le_rfl
  · obtain ⟨P, hP, h2, hp, hz, hB⟩ :=
      exists_spike hn hs (B := β / (1 + s * β)) (by positivity)
    rw [← mmse_zero hn P h2 hp hz]
    exact h.1 ⟨P, ⟨hP, h2, hp.le, hB⟩, rfl⟩

theorem maxMMSE_of_le (hn : n ≠ 0) (hs : 0 < s) (h0 : 0 < β) (h1 : β < 1) {u : ℝ}
    (hu : s ≤ u) : maxMMSE n s β u = β / (1 + β * u) := by
  have hu0 : 0 ≤ u := hs.le.trans hu
  refine le_antisymm ((maxMMSE_isLUB hn hs h0 h1 hu0).2 ?_) (gauss_le_maxMMSE hn hs h0 h1 hu0)
  rintro m ⟨P, hP, rfl⟩
  have := hP.prob
  refine (mmse_combine hn P hP.finite_power hs hu).trans
    ((mmse_mono_bound (mmse_nonneg _ _) hP.error (sub_nonneg.2 hu)).trans (le_of_eq ?_))
  have h2 : 0 < 1 + s * β := by positivity
  have h3 : 0 < 1 + β * u := by positivity
  have h4 : 1 + (u - s) * (β / (1 + s * β)) = (1 + β * u) / (1 + s * β) := by
    field_simp; ring
  rw [h4]; field_simp

/-- Inputs whose error is asymptotically maximal converge weakly to the standard Gaussian law. -/
theorem tendsto_gaussian (hn : n ≠ 0) {u : ℝ} (hu : 0 < u) (Pk : ℕ → ProbabilityMeasure (Space n))
    (h2 : ∀ k, Integrable (fun x => ‖x‖ ^ 2) (Pk k : Measure (Space n)))
    (hp : ∀ k, ∫ x, ‖x‖ ^ 2 ∂(Pk k : Measure (Space n)) ≤ n)
    (hlim : Tendsto (fun k => mmse (Pk k : Measure (Space n)) u) atTop (𝓝 (1 / (1 + u)))) :
    Tendsto Pk atTop (𝓝 ⟨stdGaussian (Space n), inferInstance⟩) := by
  apply ProbabilityMeasure.tendsto_of_tendsto_charFun
  intro η
  have hsu : 0 < √u := Real.sqrt_pos.2 hu
  set ξ : Space n := (√u)⁻¹ • η with hξ
  have hη : √u • ξ = η := by rw [hξ, smul_smul, mul_inv_cancel₀ hsu.ne', one_smul]
  have hnorm : u * ‖ξ‖ ^ 2 = ‖η‖ ^ 2 := by
    have h := norm_smul (√u) ξ
    rw [hη] at h
    rw [h, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hu.le]
  set C := Real.exp ((1 + u) * ‖ξ‖ ^ 2 / 2) * ((1 + u) * √u)
  have hbound : Tendsto (fun k => C *
      (2 * (√(n * (1 / (1 + u) - mmse (Pk k : Measure (Space n)) u)) * ‖ξ‖))) atTop (𝓝 0) := by
    have h3 : Tendsto (fun k => (n : ℝ) * (1 / (1 + u) - mmse (Pk k : Measure (Space n)) u))
        atTop (𝓝 0) := by
      simpa using (hlim.const_sub (1 / (1 + u))).const_mul (n : ℝ)
    have h4 := (((Real.continuous_sqrt.tendsto _).comp h3).mul_const ‖ξ‖).const_mul 2
    simpa [Function.comp_def] using h4.const_mul C
  have h5 : Tendsto (fun k => charFun (Pk k : Measure (Space n)) (√u • ξ) *
      Complex.exp (u * ‖ξ‖ ^ 2 / 2) - 1) atTop (𝓝 0) :=
    squeeze_zero_norm (fun k => norm_charFun_sub_le hn _ (h2 k) (hp k) hu ξ) hbound
  have h6 := (h5.add_const 1).mul_const (Complex.exp (-(u * ‖ξ‖ ^ 2 / 2)))
  have h7 : (u : ℂ) * ‖ξ‖ ^ 2 = ‖η‖ ^ 2 := by exact_mod_cast hnorm
  have h8 : charFun (stdGaussian (Space n)) η = Complex.exp (-(u * ‖ξ‖ ^ 2 / 2)) := by
    rw [charFun_stdGaussian, h7]; congr 1; ring
  change Tendsto _ _ (𝓝 (charFun (stdGaussian (Space n)) η))
  rw [h8]
  simp only [sub_add_cancel, zero_add, one_mul, hη] at h6
  refine h6.congr fun k => ?_
  rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]

theorem maxMMSE_lt (hn : n ≠ 0) (hs : 0 < s) (h0 : 0 < β) (h1 : β < 1) {u : ℝ} (hu : 0 < u) :
    maxMMSE n s β u < 1 / (1 + u) := by
  have hle : maxMMSE n s β u ≤ 1 / (1 + u) := (maxMMSE_isLUB hn hs h0 h1 hu.le).2 (by
    rintro m ⟨P, hP, rfl⟩; exact le_of_admissible hn hP hu.le)
  refine lt_of_le_of_ne hle fun heq => ?_
  obtain ⟨m, -, hm, hmem⟩ := exists_seq_tendsto_sSup (values_nonempty hn hs h0 h1 u)
    (values_bddAbove (s := s) (β := β) hn hu.le)
  choose P hP hPm using hmem
  change Tendsto m atTop (𝓝 (maxMMSE n s β u)) at hm
  rw [heq] at hm
  let Pk : ℕ → ProbabilityMeasure (Space n) := fun k => ⟨P k, (hP k).prob⟩
  have hw := tendsto_gaussian hn hu Pk (fun k => (hP k).finite_power) (fun k => (hP k).power)
    (hm.congr hPm)
  have h2 := mmse_le_of_tendsto hn hw hs (fun k => (hP k).finite_power) integrable_sq_std
    (fun k => (hP k).error)
  have h3 : gaussInput n 1 = stdGaussian (Space n) := by
    unfold gaussInput; simp
  have h4 := mmse_gaussInput (n := n) hn zero_le_one hs.le
  rw [h3] at h4
  change mmse (stdGaussian (Space n)) s ≤ _ at h2
  rw [h4, div_le_div_iff₀ (by positivity) (by positivity)] at h2
  nlinarith

/-- An isotropic Gaussian input of power `b` has error `b / (1 + b t)`. -/
theorem mmse_gaussian (hn : n ≠ 0) {b t : ℝ} (hb : 0 ≤ b) (ht : 0 ≤ t) :
    mmse ((stdGaussian (Space n)).map (fun x => √b • x)) t = b / (1 + b * t) :=
  mmse_gaussInput hn hb ht

/-- **The profile of the constrained maximal error.** -/
theorem maxMMSE_profile (hn : n ≠ 0) (hs : 0 < s) (h0 : 0 < β) (h1 : β < 1) :
    maxMMSE n s β 0 = 1 ∧
    (∀ u, 0 < u → u < s → β / (1 + β * u) ≤ maxMMSE n s β u ∧ maxMMSE n s β u < 1 / (1 + u)) ∧
    (∀ u, s ≤ u → maxMMSE n s β u = β / (1 + β * u)) :=
  ⟨maxMMSE_zero hn hs h0 h1,
    fun _ hu _ => ⟨gauss_le_maxMMSE hn hs h0 h1 hu.le, maxMMSE_lt hn hs h0 h1 hu⟩,
    fun _ hu => maxMMSE_of_le hn hs h0 h1 hu⟩

/-- **There is no interval of coincidence.** The constrained maximum agrees with the unconstrained
one on `[0, a]` only for `a = 0`. -/
theorem coincidence_iff (hn : n ≠ 0) (hs : 0 < s) (h0 : 0 < β) (h1 : β < 1) {a : ℝ}
    (ha : 0 ≤ a) :
    (∀ u ∈ Set.Icc 0 a, maxMMSE n s β u = 1 / (1 + u)) ↔ a = 0 := by
  constructor
  · intro h
    by_contra hne
    exact (maxMMSE_lt hn hs h0 h1 (lt_of_le_of_ne ha (Ne.symm hne))).ne (h a ⟨ha, le_rfl⟩)
  · rintro rfl u hu
    have : u = 0 := le_antisymm hu.2 hu.1
    rw [this, maxMMSE_zero hn hs h0 h1]; simp

end MaxMMSE
