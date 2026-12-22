import GammaKaltonWeis.BoundedFamilies

/-!
# The symbol `iξ (iξ + A)⁻¹`

`A` is an unbounded operator on a complex normed space, given as a linear map on a subspace.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology ComplexConjugate

namespace GammaKaltonWeis

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- `R` is the bounded inverse of `z + A`. -/
def IsResolventAt (A : X →ₗ.[ℂ] X) (z : ℂ) (R : X →L[ℂ] X) : Prop :=
  (∀ y, ∃ h : R y ∈ A.domain, z • R y + A ⟨R y, h⟩ = y) ∧
    ∀ x : A.domain, R (z • (x : X) + A x) = x

/-- The resolvent identity. -/
theorem IsResolventAt.sub_eq {A : X →ₗ.[ℂ] X} {z w : ℂ} {R T : X →L[ℂ] X}
    (hR : IsResolventAt A z R) (hT : IsResolventAt A w T) : R - T = (w - z) • (R * T) := by
  ext y
  obtain ⟨h, hy⟩ := hT.1 y
  have h1 := hR.2 ⟨T y, h⟩
  have h2 : y = (z • T y + A ⟨T y, h⟩) + (w - z) • T y := by
    conv_lhs => rw [← hy]
    rw [sub_smul]; abel
  have h3 : R y = T y + (w - z) • R (T y) := by
    conv_lhs => rw [h2, map_add, map_smul]
    rw [h1]
  change R y - T y = (w - z) • R (T y)
  rw [h3]; abel

theorem IsResolventAt.unique {A : X →ₗ.[ℂ] X} {z : ℂ} {R T : X →L[ℂ] X}
    (hR : IsResolventAt A z R) (hT : IsResolventAt A z T) : R = T := by
  have := hR.sub_eq hT
  rwa [sub_self, zero_smul, sub_eq_zero] at this

variable {A : X →ₗ.[ℂ] X} {R : ℝ → X →L[ℂ] X}

/-- The symbol `M(ξ) = iξ (iξ + A)⁻¹`. -/
noncomputable def symbol (R : ℝ → X →L[ℂ] X) (ξ : ℝ) : X →L[ℂ] X := (Complex.I * ξ) • R ξ

theorem continuousAt_resolvent (hR : ∀ ξ : ℝ, ξ ≠ 0 → IsResolventAt A (Complex.I * ξ) (R ξ))
    {ξ : ℝ} (hξ : ξ ≠ 0) : ContinuousAt R ξ := by
  set c : ℝ := ‖R ξ‖ with hc
  have hc0 : 0 ≤ c := norm_nonneg _
  have key : ∀ᶠ η in 𝓝 ξ, ‖R η - R ξ‖ ≤ |η - ξ| * (2 * c * c) := by
    have h1 : ∀ᶠ η in 𝓝 ξ, |η - ξ| < 1 / (2 * (c + 1)) := by
      have : Tendsto (fun η : ℝ => |η - ξ|) (𝓝 ξ) (𝓝 0) := by
        have h : Continuous fun η : ℝ => |η - ξ| := by fun_prop
        simpa using h.tendsto ξ
      exact this.eventually_lt_const (by positivity)
    filter_upwards [h1, isOpen_ne.mem_nhds hξ] with η hη hη0
    have h2 := (hR η hη0).sub_eq (hR ξ hξ)
    have h3 : ‖R η - R ξ‖ ≤ |η - ξ| * (‖R η‖ * c) := by
      rw [h2, norm_smul, ← mul_sub, norm_mul, Complex.norm_I, one_mul, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
      gcongr
      exact norm_mul_le _ _
    have h4 : ‖R η‖ ≤ 2 * c := by
      have h5 : ‖R η‖ ≤ c + ‖R η - R ξ‖ := by
        have := norm_add_le (R ξ) (R η - R ξ)
        simpa using this
      have h6 : |η - ξ| * c ≤ 1 / 2 := by
        calc |η - ξ| * c ≤ 1 / (2 * (c + 1)) * (c + 1) := by gcongr; linarith
          _ = 1 / 2 := by field_simp
      nlinarith [norm_nonneg (R η)]
    refine h3.trans ?_
    gcongr
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun η => norm_nonneg _) key ?_
  have h : Continuous fun η : ℝ => |η - ξ| * (2 * c * c) := by fun_prop
  simpa using h.tendsto ξ

theorem hasDerivAt_resolvent (hR : ∀ ξ : ℝ, ξ ≠ 0 → IsResolventAt A (Complex.I * ξ) (R ξ))
    {ξ : ℝ} (hξ : ξ ≠ 0) : HasDerivAt R (-(Complex.I • (R ξ * R ξ))) ξ := by
  rw [hasDerivAt_iff_tendsto_slope]
  have h1 : Tendsto (fun η => -(Complex.I • (R η * R ξ))) (𝓝[≠] ξ)
      (𝓝 (-(Complex.I • (R ξ * R ξ)))) :=
    ((((continuousAt_resolvent hR hξ).mul continuousAt_const).const_smul Complex.I).neg).mono_left
      nhdsWithin_le_nhds
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds hξ)]
    with η hη hη0
  have h2 := (hR η hη0).sub_eq (hR ξ hξ)
  have hne : ((η - ξ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast sub_ne_zero.2 hη
  rw [slope_def_module, h2, ← Complex.coe_smul, smul_smul, ← neg_smul]
  congr 1
  push_cast at hne ⊢
  field_simp
  ring

/-- **The derivative of the symbol**: `ξ M'(ξ) = M(ξ) (1 - M(ξ))`. -/
theorem symbol_deriv (hR : ∀ ξ : ℝ, ξ ≠ 0 → IsResolventAt A (Complex.I * ξ) (R ξ))
    {ξ : ℝ} (hξ : ξ ≠ 0) : DifferentiableAt ℝ (symbol R) ξ ∧
      ξ • deriv (symbol R) ξ = symbol R ξ * (1 - symbol R ξ) := by
  have h1 : HasDerivAt (fun ξ : ℝ => Complex.I * (ξ : ℂ)) (Complex.I * 1) ξ :=
    (Complex.ofRealCLM.hasDerivAt (x := ξ)).const_mul Complex.I
  have h2 : HasDerivAt (symbol R) ((Complex.I * ξ) • (-(Complex.I • (R ξ * R ξ))) +
      (Complex.I * 1) • R ξ) ξ := h1.smul (hasDerivAt_resolvent hR hξ)
  refine ⟨h2.differentiableAt, ?_⟩
  rw [h2.deriv, ← Complex.coe_smul, symbol, mul_sub, mul_one, smul_mul_smul_comm, smul_add,
    smul_neg, smul_smul, smul_neg, smul_smul, smul_smul, mul_one, add_comm, sub_eq_add_neg]
  congr 1
  · congr 1; ring
  · congr 2; ring

/-- **Bounds for the symbol.** Let `K` be a random bound of `{M(ξ) : ξ ≠ 0}`, with respect to an
arbitrary law `ν` of the coefficients. Then `K (1 + K)` is a random bound of
`{ξ M'(ξ) : ξ ≠ 0}`. -/
theorem symbol_deriv_bound (hR : ∀ ξ : ℝ, ξ ≠ 0 → IsResolventAt A (Complex.I * ξ) (R ξ))
    {ν : Measure ℂ} {K : ℝ≥0∞} (hK : BoundedBy ν K {T | ∃ ξ : ℝ, ξ ≠ 0 ∧ T = symbol R ξ}) :
    BoundedBy ν (K * (1 + K)) {T | ∃ ξ : ℝ, ξ ≠ 0 ∧ T = ξ • deriv (symbol R) ξ} := by
  refine (hK.comp ((boundedBy_one (X := X)).sub hK)).mono ?_ le_rfl
  rintro T ⟨ξ, hξ, rfl⟩
  exact ⟨symbol R ξ, ⟨ξ, hξ, rfl⟩, 1 - symbol R ξ,
    ⟨1, rfl, symbol R ξ, ⟨ξ, hξ, rfl⟩, rfl⟩, (symbol_deriv hR hξ).2⟩

/-- Perturbation of the resolvent: if `|w| ‖z (z + A)⁻¹‖ < 1`, then `z (1 + w) + A` has a bounded
inverse. -/
theorem exists_resolvent_near [CompleteSpace X] {z w : ℂ} {T : X →L[ℂ] X}
    (hT : IsResolventAt A z T) (hw : ‖w‖ * ‖z • T‖ < 1) :
    ∃ V, IsResolventAt A (z * (1 + w)) V := by
  have ht : ‖-(w • (z • T))‖ < 1 := by rwa [norm_neg, norm_smul]
  let U := Units.oneSub _ ht
  have hU : (U : X →L[ℂ] X) = 1 + w • (z • T) := by simp [U]
  have h1 : (U : X →L[ℂ] X) * (↑U⁻¹ : X →L[ℂ] X) = 1 := U.mul_inv
  have h2 : (↑U⁻¹ : X →L[ℂ] X) * (U : X →L[ℂ] X) = 1 := U.inv_mul
  have hc : (U : X →L[ℂ] X) * T = T * U := by
    rw [hU, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
      mul_smul_comm]
  have hc2 : T * (↑U⁻¹ : X →L[ℂ] X) = (↑U⁻¹ : X →L[ℂ] X) * T := by
    calc T * (↑U⁻¹ : X →L[ℂ] X) = (↑U⁻¹ * ↑U) * T * (↑U⁻¹ : X →L[ℂ] X) := by rw [h2, one_mul]
      _ = ↑U⁻¹ * T * (↑U * ↑U⁻¹) := by rw [mul_assoc _ _ T, hc]; simp only [mul_assoc]
      _ = _ := by rw [h1, mul_one]
  refine ⟨T * ↑U⁻¹, fun y => ?_, fun x => ?_⟩
  · obtain ⟨h, hy⟩ := hT.1 ((↑U⁻¹ : X →L[ℂ] X) y)
    refine ⟨h, ?_⟩
    change (z * (1 + w)) • T ((↑U⁻¹ : X →L[ℂ] X) y) + A ⟨T ((↑U⁻¹ : X →L[ℂ] X) y), h⟩ = y
    have h3 : (U : X →L[ℂ] X) ((↑U⁻¹ : X →L[ℂ] X) y) = y :=
      congrArg (fun T : X →L[ℂ] X => T y) h1
    rw [hU] at h3
    calc _ = (z • T ((↑U⁻¹ : X →L[ℂ] X) y) + A ⟨T ((↑U⁻¹ : X →L[ℂ] X) y), h⟩) +
          w • z • T ((↑U⁻¹ : X →L[ℂ] X) y) := by
          rw [mul_add, mul_one, add_smul, smul_smul, mul_comm z w]; abel
      _ = (↑U⁻¹ : X →L[ℂ] X) y + w • z • T ((↑U⁻¹ : X →L[ℂ] X) y) := by rw [hy]
      _ = y := h3
  · rw [hc2]
    change (↑U⁻¹ : X →L[ℂ] X) (T ((z * (1 + w)) • (x : X) + A x)) = x
    have h3 : T ((z * (1 + w)) • (x : X) + A x) = (U : X →L[ℂ] X) x := by
      have h4 : (z * (1 + w)) • (x : X) + A x = (z • (x : X) + A x) + (z * w) • (x : X) := by
        rw [mul_add, mul_one, add_smul]; abel
      rw [h4, map_add, hT.2, map_smul, hU]
      simp [smul_smul, mul_comm z w]
    rw [h3]
    exact congrArg (fun T : X →L[ℂ] X => T (x : X)) h2

/-- **Extension of the γ-bound to discs.** If `K` is a γ-bound on the imaginary axis and `r K < 1`,
then the operators `λ (λ + A)⁻¹` with `λ = iξ (1 + w)`, `|w| ≤ r`, have the γ-bound
`(1 + r) K / (1 - r K)`. -/
theorem disc_bound (hR : ∀ ξ : ℝ, ξ ≠ 0 → IsResolventAt A (Complex.I * ξ) (R ξ)) {K : ℝ≥0}
    (hK : BoundedBy (gauss ℂ) K {T | ∃ ξ : ℝ, ξ ≠ 0 ∧ T = symbol R ξ}) {r : ℝ≥0}
    (hr : r * K < 1) :
    BoundedBy (gauss ℂ) (((1 + r) * K / (1 - r * K) : ℝ≥0) : ℝ≥0∞)
      {T | ∃ (ξ : ℝ) (w : ℂ) (V : X →L[ℂ] X), ξ ≠ 0 ∧ ‖w‖ ≤ r ∧
        IsResolventAt A (Complex.I * ξ * (1 + w)) V ∧ T = (Complex.I * ξ * (1 + w)) • V} := by
  intro n T x hT
  choose ξ w V hξ hw hV hTV using hT
  have h1 : ∀ i y, T i y = symbol R (ξ i) ((1 + w i) • y) + -symbol R (ξ i) (w i • T i y) := by
    intro i y
    have h2' := (hR _ (hξ i)).sub_eq (hV i)
    have h3 : R (ξ i) y - V i y = (Complex.I * ξ i * (1 + w i) - Complex.I * ξ i) •
        R (ξ i) (V i y) := congrArg (fun T : X →L[ℂ] X => T y) h2'
    have h4 : V i y = R (ξ i) y - (Complex.I * ξ i * (1 + w i) - Complex.I * ξ i) •
        R (ξ i) (V i y) := by rw [← h3]; abel
    rw [hTV i]
    simp only [ContinuousLinearMap.smul_apply, symbol, map_smul]
    conv_lhs => rw [h4]
    rw [smul_sub, smul_smul, smul_smul, smul_smul, smul_smul, sub_eq_add_neg]
    congr 1
    · congr 1; ring
    · congr 2; ring
  have hr1 : ((r : ℝ≥0∞) * K) ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top
  set u := gNorm ℂ 2 fun i => T i (x i) with hu
  set g := gNorm ℂ 2 x with hg
  have hufin : u ≠ ⊤ := gNorm_ne_top _
  have hgfin : g ≠ ⊤ := gNorm_ne_top _
  have h5 : u ≤ K * ((1 + r : ℝ≥0) * g) + K * (r * u) := by
    have h6 : (fun i => T i (x i)) = (fun i => symbol R (ξ i) ((1 + w i) • x i)) +
        -fun i => symbol R (ξ i) (w i • T i (x i)) := by
      funext i; exact h1 i (x i)
    refine (congrArg (gNorm ℂ 2) h6).le.trans
      ((rNorm_add_le _ (by norm_num) _ _).trans (add_le_add ?_ ?_))
    · refine (hK n (fun i => symbol R (ξ i)) _ fun i => ⟨ξ i, hξ i, rfl⟩).trans ?_
      gcongr
      have := gNorm_smul_le (𝕜 := ℂ) (p := 2) (by norm_num) (c := fun i => 1 + w i)
        (r := ((1 + r : ℝ≥0) : ℝ)) (NNReal.coe_nonneg _) (fun i => by
          push_cast
          exact (norm_add_le _ _).trans (by rw [norm_one]; gcongr; exact hw i)) x
      rw [ENNReal.ofReal_coe_nnreal] at this
      exact this
    · rw [rNorm_neg]
      refine (hK n (fun i => symbol R (ξ i)) _ fun i => ⟨ξ i, hξ i, rfl⟩).trans ?_
      gcongr
      have := gNorm_smul_le (𝕜 := ℂ) (p := 2) (by norm_num) (c := w)
        (r := (r : ℝ)) (NNReal.coe_nonneg _) hw fun i => T i (x i)
      rw [ENNReal.ofReal_coe_nnreal] at this
      exact this
  change u ≤ _ * g
  lift u to ℝ≥0 using hufin with u'
  lift g to ℝ≥0 using hgfin with g'
  have h7 : u' ≤ K * ((1 + r) * g') + K * (r * u') := by exact_mod_cast h5
  have h8 : u' ≤ (1 + r) * K / (1 - r * K) * g' := by
    have h9 : 0 < 1 - r * K := tsub_pos_of_lt hr
    rw [div_mul_eq_mul_div, le_div_iff₀ h9]
    have h10 : ((1 - r * K : ℝ≥0) : ℝ) = 1 - r * K := by
      rw [NNReal.coe_sub hr.le]; push_cast; ring
    have h11 : (u' : ℝ) ≤ K * ((1 + r) * g') + K * (r * u') := by exact_mod_cast h7
    have h12 : (u' : ℝ) * ((1 - r * K : ℝ≥0) : ℝ) ≤ (1 + r) * K * g' := by
      rw [h10]; nlinarith
    exact_mod_cast h12
  exact_mod_cast h8

/-- **Quadratic growth is necessary.** For `0 < c ≤ 1` there is a complex number `a` with
`Re a = c` such that the scalar symbol `m(ξ) = iξ / (iξ + a)` satisfies `|m| ≤ K = 1/c` on the real
line, while `|m(1) (1 - m(1))| ≥ K²/2`. -/
theorem scalar_symbol_growth {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    ∃ a : ℂ, a.re = c ∧ ‖a‖ = 1 ∧ (∀ ξ : ℝ, Complex.I * ξ + a ≠ 0 ∧
      ‖Complex.I * ξ / (Complex.I * ξ + a)‖ ≤ 1 / c) ∧
      (1 / c) ^ 2 / 2 ≤ ‖Complex.I / (Complex.I + a) * (1 - Complex.I / (Complex.I + a))‖ := by
  set s := Real.sqrt (1 - c ^ 2) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 1 - c ^ 2 := Real.sq_sqrt (by nlinarith)
  let a : ℂ := ⟨c, -s⟩
  have hre : ∀ ξ : ℝ, (Complex.I * ξ + a).re = c := fun ξ => by simp [a]
  have him : ∀ ξ : ℝ, (Complex.I * ξ + a).im = ξ - s := fun ξ => by simp [a]; ring
  have hne : ∀ ξ : ℝ, Complex.I * ξ + a ≠ 0 := fun ξ h => by
    have := hre ξ
    rw [h, Complex.zero_re] at this; exact hc.ne this
  have hnsq : ∀ ξ : ℝ, ‖Complex.I * ξ + a‖ ^ 2 = c ^ 2 + (ξ - s) ^ 2 := fun ξ => by
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]; ring
  have ha : ‖a‖ = 1 := by
    have h1 := hnsq 0
    simp only [Complex.ofReal_zero, mul_zero, zero_add] at h1
    have h2 : ‖a‖ ^ 2 = 1 := by rw [h1]; nlinarith
    have h3 : (‖a‖ - 1) * (‖a‖ + 1) = 0 := by linear_combination h2
    rcases mul_eq_zero.1 h3 with h | h <;> linarith [norm_nonneg a]
  refine ⟨a, rfl, ha, fun ξ => ⟨hne ξ, ?_⟩, ?_⟩
  · have hp : 0 < ‖Complex.I * ξ + a‖ := norm_pos_iff.2 (hne ξ)
    rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      div_le_div_iff₀ hp hc, one_mul]
    refine abs_le_of_sq_le_sq' ?_ hp.le |>.2
    rw [mul_pow, sq_abs, hnsq]
    nlinarith [sq_nonneg (1 - ξ * s)]
  · have h1 := hne 1
    have h2 := hnsq 1
    rw [Complex.ofReal_one, mul_one] at h1 h2
    have h3 : Complex.I / (Complex.I + a) * (1 - Complex.I / (Complex.I + a)) =
        Complex.I * a / (Complex.I + a) ^ 2 := by field_simp; ring
    rw [h3, norm_div, norm_mul, Complex.norm_I, one_mul, ha, norm_pow, h2]
    have h4 : 0 < c ^ 2 + (1 - s) ^ 2 := by positivity
    rw [one_div, inv_pow, div_le_div_iff₀ two_pos h4, inv_mul_le_iff₀ (by positivity)]
    nlinarith

/-- **Boundedness on the imaginary axis does not give sectoriality.** For `A = -1` on `ℂ` the
operators `iξ (iξ + A)⁻¹`, `ξ ∈ ℝ`, exist and have the γ-bound one, but `1 + A` is not
invertible. -/
theorem neg_one_example : ∃ R : ℝ → ℂ →L[ℂ] ℂ,
    (∀ ξ : ℝ, IsResolventAt ((-1 : ℂ →ₗ[ℂ] ℂ).toPMap ⊤) (Complex.I * ξ) (R ξ)) ∧
    BoundedBy (gauss ℂ) 1 {T | ∃ ξ : ℝ, ξ ≠ 0 ∧ T = symbol R ξ} ∧
    ∀ V, ¬IsResolventAt ((-1 : ℂ →ₗ[ℂ] ℂ).toPMap ⊤) 1 V := by
  have hne : ∀ ξ : ℝ, Complex.I * ξ - 1 ≠ 0 := fun ξ h => by
    have := congrArg Complex.re h
    simp at this
  refine ⟨fun ξ => (Complex.I * ξ - 1)⁻¹ • (1 : ℂ →L[ℂ] ℂ), fun ξ => ⟨fun y => ⟨trivial, ?_⟩,
    fun x => ?_⟩, boundedBy_of_hilbert ?_, fun V hV => ?_⟩
  · have := hne ξ
    change (Complex.I * ξ) * ((Complex.I * ξ - 1)⁻¹ * y) + -((Complex.I * ξ - 1)⁻¹ * y) = y
    field_simp
    ring
  · have := hne ξ
    change (Complex.I * ξ - 1)⁻¹ * ((Complex.I * ξ) * (x : ℂ) + -(x : ℂ)) = x
    field_simp
    ring
  · rintro T ⟨ξ, _, rfl⟩ x
    rw [one_mul, ← ofReal_norm, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    change ‖(Complex.I * ξ) * ((Complex.I * ξ - 1)⁻¹ * x)‖ ≤ ‖x‖
    rw [← mul_assoc, norm_mul]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    rw [norm_mul, norm_inv, ← div_eq_mul_inv, div_le_one (norm_pos_iff.2 (hne ξ))]
    refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp
  · have h := hV.2 ⟨1, trivial⟩
    have h2 : (1 : ℂ) • ((⟨1, trivial⟩ : (⊤ : Submodule ℂ ℂ)) : ℂ) +
        ((-1 : ℂ →ₗ[ℂ] ℂ).toPMap ⊤) ⟨1, trivial⟩ = 0 := by
      change (1 : ℂ) * 1 + -(1 : ℂ) = 0
      ring
    rw [h2, map_zero] at h
    exact zero_ne_one h

end GammaKaltonWeis
