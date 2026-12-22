import GammaKaltonWeis.CovarianceDomination
import GammaKaltonWeis.BoundedFamilies

/-!
# Operator-valued multipliers on spaces of square functions

A function `F ∈ L²(μ; X)` defines the operator `kernelOp 𝕜 F : g ↦ ∫ g F dμ` from `L²(μ)` to `X`.
For an operator-valued function `N` we compare the Gaussian norms of the operators of `N F` and
of `F`.
-/

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology ComplexConjugate InnerProductSpace

namespace GammaKaltonWeis

section averages

variable {S : Type*} [MeasurableSpace S] {μ : Measure S} {Z Z' : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  [NormedAddCommGroup Z'] [NormedSpace ℝ Z'] [CompleteSpace Z']

theorem integrableOn_of_memLp {f : S → Z} (hf : MemLp f 2 μ) {A : Set S} (hA : μ A ≠ ⊤) :
    IntegrableOn f A μ := by
  haveI : IsFiniteMeasure (μ.restrict A) := ⟨by simpa using hA.lt_top⟩
  exact (hf.restrict A).integrable (by norm_num)

theorem average_clm (L : Z →L[ℝ] Z') {f : S → Z} {A : Set S} (hf : IntegrableOn f A μ) :
    ⨍ s in A, L (f s) ∂μ = L (⨍ s in A, f s ∂μ) := by
  rw [setAverage_eq, setAverage_eq, L.integral_comp_comm hf, map_smul]

omit [CompleteSpace Z] in
/-- The Cauchy–Schwarz inequality for averages. -/
theorem eNorm_average_sq_le {f : S → Z} {A : Set S} (hf : AEStronglyMeasurable f (μ.restrict A))
    (h0 : μ A ≠ 0) (ht : μ A ≠ ⊤) :
    μ A * ‖⨍ s in A, f s ∂μ‖ₑ ^ 2 ≤ ∫⁻ s in A, ‖f s‖ₑ ^ 2 ∂μ := by
  set a := μ A with ha
  set J := ∫⁻ s in A, ‖f s‖ₑ ∂μ with hJ
  set K := ∫⁻ s in A, ‖f s‖ₑ ^ 2 ∂μ with hK
  have h1 : ‖⨍ s in A, f s ∂μ‖ₑ ≤ a⁻¹ * J := by
    rw [setAverage_eq, eNorm_smul]
    have h2 : ‖(μ.real A)⁻¹‖ₑ = a⁻¹ := by
      have hpos : 0 < μ.real A := ENNReal.toReal_pos h0 ht
      rw [← ofReal_norm, Real.norm_of_nonneg (by positivity), ENNReal.ofReal_inv_of_pos hpos,
        measureReal_def, ENNReal.ofReal_toReal ht]
    rw [h2]
    gcongr
    exact eNorm_integral_le_lintegral_eNorm _
  have h2 : J ^ 2 ≤ a * K := by
    have h3 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) (by norm_num) hf
    rw [eLpNorm_one_eq_lintegral_eNorm hf, Measure.restrict_apply_univ] at h3
    calc J ^ 2 ≤ (eLpNorm f 2 (μ.restrict A) *
          a ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal)) ^ 2 := by gcongr
      _ = K * a := by
        rw [mul_pow, eLpNorm_two_sq hf, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        norm_num
        rfl
      _ = a * K := mul_comm _ _
  calc a * ‖⨍ s in A, f s ∂μ‖ₑ ^ 2 ≤ a * (a⁻¹ * J) ^ 2 := by gcongr
    _ = (a * a⁻¹) * a⁻¹ * J ^ 2 := by ring
    _ ≤ (a * a⁻¹) * a⁻¹ * (a * K) := by gcongr
    _ = (a * a⁻¹) * (a * a⁻¹) * K := by ring
    _ = K := by rw [ENNReal.mul_inv_cancel h0 ht, one_mul, one_mul]

variable {ι : Type*} [Fintype ι]

omit [MeasurableSpace S] in
theorem sum_indicator_of_mem {M : Type*} [AddCommMonoid M] {A : ι → Set S}
    (hd : Pairwise (Disjoint on A)) (z : ι → S → M) {s : S} {k : ι} (hs : s ∈ A k) :
    ∑ l, (A l).indicator (z l) s = z k s := by
  classical
  rw [Finset.sum_eq_single k (fun l _ hl => ?_) (by simp), indicator_of_mem hs]
  exact indicator_of_notMem (fun h => (Set.disjoint_left.1 (hd hl) h hs)) _

omit [NormedSpace ℝ Z] [CompleteSpace Z] in
theorem lintegral_step_sq {A : ι → Set S} (hA : ∀ k, MeasurableSet (A k))
    (hd : Pairwise (Disjoint on A)) (z : ι → Z) :
    ∫⁻ s, ‖∑ k, (A k).indicator (fun _ => z k) s‖ₑ ^ 2 ∂μ = ∑ k, μ (A k) * ‖z k‖ₑ ^ 2 := by
  have h : ∀ s, ‖∑ k, (A k).indicator (fun _ => z k) s‖ₑ ^ 2 =
      ∑ k, (A k).indicator (fun _ => ‖z k‖ₑ ^ 2) s := by
    intro s
    by_cases hs : ∃ k, s ∈ A k
    · obtain ⟨k, hk⟩ := hs
      rw [sum_indicator_of_mem hd (fun k _ => z k) hk,
        sum_indicator_of_mem hd (fun k _ => ‖z k‖ₑ ^ 2) hk]
    · push Not at hs
      simp [indicator_of_notMem (hs _)]
  simp only [h]
  rw [lintegral_finsetSum _ fun k _ => measurable_const.indicator (hA k)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [lintegral_indicator (hA k), setLIntegral_const, mul_comm]

/-- Averaging over finitely many disjoint cells is a contraction of `L²(μ; Z)`. -/
theorem eLpNorm_average_le {A : ι → Set S} (hA : ∀ k, MeasurableSet (A k))
    (hd : Pairwise (Disjoint on A)) (h0 : ∀ k, μ (A k) ≠ 0 ∧ μ (A k) ≠ ⊤) {f : S → Z}
    (hf : AEStronglyMeasurable f μ) :
    eLpNorm (fun s => ∑ k, (A k).indicator (fun _ => ⨍ t in A k, f t ∂μ) s) 2 μ ≤
      eLpNorm f 2 μ := by
  refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
  have hm : AEStronglyMeasurable (fun s => ∑ k, (A k).indicator (fun _ => ⨍ t in A k, f t ∂μ) s) μ :=
    Finset.aestronglyMeasurable_fun_sum _ fun k _ => aestronglyMeasurable_const.indicator (hA k)
  rw [eLpNorm_two_sq hm, eLpNorm_two_sq hf, lintegral_step_sq hA hd]
  calc ∑ k, μ (A k) * ‖⨍ t in A k, f t ∂μ‖ₑ ^ 2
      ≤ ∑ k, ∫⁻ s in A k, ‖f s‖ₑ ^ 2 ∂μ :=
        Finset.sum_le_sum fun k _ => eNorm_average_sq_le hf.restrict (h0 k).1 (h0 k).2
    _ = ∫⁻ s in ⋃ k ∈ Finset.univ, A k, ‖f s‖ₑ ^ 2 ∂μ :=
        (lintegral_biUnion_finset (fun a _ b _ hab => hd hab) (fun k _ => hA k) _).symm
    _ ≤ _ := setLIntegral_le_lintegral _ _

/-- Functions in `L²(μ; Z)` are approximated by their averages over finitely many disjoint cells of
positive finite measure. -/
theorem exists_average_approx {f : S → Z} (hf : MemLp f 2 μ) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ (n : ℕ) (A : Fin n → Set S), (∀ k, MeasurableSet (A k)) ∧ Pairwise (Disjoint on A) ∧
      (∀ k, μ (A k) ≠ 0 ∧ μ (A k) ≠ ⊤) ∧
      eLpNorm (fun s => f s - ∑ k, (A k).indicator (fun _ => ⨍ t in A k, f t ∂μ) s) 2 μ ≤ ε := by
  classical
  obtain ⟨g, hg, hgm⟩ := hf.exists_simpleFunc_eLpNorm_sub_lt ENNReal.ofNat_ne_top
    (ENNReal.half_pos hε).ne'
  let J : Finset Z := g.range.filter fun y => y ≠ 0 ∧ μ (g ⁻¹' {y}) ≠ 0
  let e := J.equivFin.symm
  let A : Fin J.card → Set S := fun k => g ⁻¹' {(e k : Z)}
  have hA : ∀ k, MeasurableSet (A k) := fun k => g.measurableSet_fiber _
  have hd : Pairwise (Disjoint on A) := by
    intro k l hkl
    refine Set.disjoint_left.2 fun s hs hs' => hkl ?_
    have h1 : g s = e k := hs
    have h2 : g s = e l := hs'
    exact e.injective (Subtype.ext (h1.symm.trans h2))
  have h0 : ∀ k, μ (A k) ≠ 0 ∧ μ (A k) ≠ ⊤ := by
    intro k
    have hk := (Finset.mem_filter.1 (e k).2).2
    exact ⟨hk.2, (SimpleFunc.measure_preimage_lt_top_of_memLp two_ne_zero ENNReal.ofNat_ne_top g
      hgm _ hk.1).ne⟩
  refine ⟨J.card, A, hA, hd, h0, ?_⟩
  have hgA : ∀ᵐ s ∂μ, g s = ∑ k, (A k).indicator (fun _ => (e k : Z)) s := by
    have h1 : ∀ᵐ s ∂μ, ∀ y ∈ g.range.filter (fun y => μ (g ⁻¹' {y}) = 0), g s ≠ y := by
      refine (Finset.eventually_all _).2 fun y hy => ?_
      have := (Finset.mem_filter.1 hy).2
      exact measure_eq_zero_iff_ae_notMem.1 this
    filter_upwards [h1] with s hs
    by_cases hz : g s = 0
    · rw [hz]
      symm
      refine Finset.sum_eq_zero fun k _ => indicator_of_notMem (fun hk => ?_) _
      have hk' : g s = e k := hk
      exact (Finset.mem_filter.1 (e k).2).2.1 (hk'.symm.trans hz)
    · have hm : g s ∈ J := Finset.mem_filter.2 ⟨g.mem_range_self s, hz, fun h =>
        hs (g s) (Finset.mem_filter.2 ⟨g.mem_range_self s, h⟩) rfl⟩
      have hk : s ∈ A (J.equivFin ⟨g s, hm⟩) := by
        change g s = (e (J.equivFin ⟨g s, hm⟩) : Z)
        simp [e]
      rw [sum_indicator_of_mem hd (fun k _ => (e k : Z)) hk]
      exact hk
  have hav : ∀ k, ⨍ t in A k, (g t - f t) ∂μ = e k - ⨍ t in A k, f t ∂μ := by
    intro k
    have hpos : μ.real (A k) ≠ 0 := (ENNReal.toReal_pos (h0 k).1 (h0 k).2).ne'
    have h1 : ∫ t in A k, g t ∂μ = μ.real (A k) • (e k : Z) := by
      rw [setIntegral_congr_fun (g := fun _ => (e k : Z)) (hA k) fun t ht => ht, setIntegral_const]
    rw [setAverage_eq, setAverage_eq, integral_sub (integrableOn_of_memLp hgm (h0 k).2)
      (integrableOn_of_memLp hf (h0 k).2), h1, smul_sub, inv_smul_smul₀ hpos]
  have hfg : AEStronglyMeasurable (fun s => g s - f s) μ :=
    hgm.aestronglyMeasurable.sub hf.aestronglyMeasurable
  have h3 : (fun s => f s - ∑ k, (A k).indicator (fun _ => ⨍ t in A k, f t ∂μ) s) =ᵐ[μ]
      (f - ⇑g) + fun s => ∑ k, (A k).indicator (fun _ => ⨍ t in A k, (g t - f t) ∂μ) s := by
    filter_upwards [hgA] with s hs
    simp only [hav, Pi.add_apply, Pi.sub_apply]
    have : ∑ k, (A k).indicator (fun _ => (e k : Z) - ⨍ t in A k, f t ∂μ) s =
        ∑ k, (A k).indicator (fun _ => (e k : Z)) s -
          ∑ k, (A k).indicator (fun _ => ⨍ t in A k, f t ∂μ) s := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : s ∈ A k <;> simp [hk]
    rw [this, ← hs]; abel
  rw [eLpNorm_congr_ae h3]
  have h4 : eLpNorm (fun s => g s - f s) 2 μ = eLpNorm (f - ⇑g) 2 μ := by
    rw [← eLpNorm_neg]; congr 1; funext s; simp
  calc _ ≤ eLpNorm (f - ⇑g) 2 μ + eLpNorm (fun s => ∑ k, (A k).indicator
        (fun _ => ⨍ t in A k, (g t - f t) ∂μ) s) 2 μ := eLpNorm_add_le (by norm_num)
    _ ≤ ε / 2 + ε / 2 := add_le_add hg.le ((eLpNorm_average_le hA hd h0 hfg).trans
        (h4.le.trans hg.le))
    _ = ε := ENNReal.add_halves ε

end averages

variable {𝕜 : Type*} [RCLike 𝕜] {S : Type*} [MeasurableSpace S] {μ : Measure S} {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X]
  [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [NormedSpace ℝ Y] [IsScalarTower ℝ 𝕜 Y]
  [CompleteSpace Y]

/-- The operator `g ↦ ∫ g F dμ` from `L²(μ)` to `X` defined by a function `F ∈ L²(μ; X)`. -/
noncomputable def kernelOp (𝕜 : Type*) [RCLike 𝕜] {S : Type*} [MeasurableSpace S] {μ : Measure S}
    {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X]
    [CompleteSpace X] (F : Lp X 2 μ) : Lp 𝕜 2 μ →L[𝕜] X :=
  ((ContinuousLinearMap.lsmul 𝕜 𝕜 : 𝕜 →L[𝕜] X →L[𝕜] X).lpPairing μ 2 2).flip F

theorem kernelOp_apply (F : Lp X 2 μ) (g : Lp 𝕜 2 μ) : kernelOp 𝕜 F g = ∫ s, g s • F s ∂μ := by
  rw [kernelOp, ContinuousLinearMap.flip_apply, ContinuousLinearMap.lpPairing_eq_integral]
  rfl

theorem kernelOp_sub (F G : Lp X 2 μ) : kernelOp 𝕜 (F - G) = kernelOp 𝕜 F - kernelOp 𝕜 G := by
  simp [kernelOp]

theorem norm_kernelOp_apply_le (F : Lp X 2 μ) (g : Lp 𝕜 2 μ) :
    ‖kernelOp 𝕜 F g‖ ≤ ‖F‖ * ‖g‖ := by
  let B := (ContinuousLinearMap.lsmul 𝕜 𝕜 : 𝕜 →L[𝕜] X →L[𝕜] X)
  have h1 : kernelOp 𝕜 F g = L1.integral (B.holder 1 g F) := by
    rw [L1.integral_eq_integral, kernelOp_apply]
    exact integral_congr_ae ((B.coeFn_holder (r := 1) g F).mono fun s hs => hs.symm)
  rw [h1]
  calc _ ≤ ‖B.holder 1 g F‖ := L1.norm_integral_le _
    _ ≤ ‖B‖ * ‖g‖ * ‖F‖ := B.norm_holder_apply_apply_le g F
    _ ≤ 1 * ‖g‖ * ‖F‖ := by gcongr; exact ContinuousLinearMap.opNorm_lsmul_le
    _ = _ := by ring

section cells

variable {ι : Type*} [Fintype ι] {A : ι → Set S}

/-- The step function with value `z_k` on the cell `A_k`, as an element of `L²`. -/
noncomputable def stepLp {ι : Type*} [Fintype ι] {A : ι → Set S} (hA : ∀ k, MeasurableSet (A k))
    (h0 : ∀ k, μ (A k) ≠ 0 ∧ μ (A k) ≠ ⊤) {Z : Type*} [NormedAddCommGroup Z] (z : ι → Z) :
    Lp Z 2 μ := ∑ k, indicatorConstLp 2 (hA k) (h0 k).2 (z k)

theorem coeFn_stepLp (hA : ∀ k, MeasurableSet (A k)) (h0 : ∀ k, μ (A k) ≠ 0 ∧ μ (A k) ≠ ⊤)
    {Z : Type*} [NormedAddCommGroup Z] (z : ι → Z) :
    ∀ᵐ s ∂μ, stepLp hA h0 z s = ∑ k, (A k).indicator (fun _ => z k) s := by
  have h1 : ∀ᵐ s ∂μ, ∀ k, indicatorConstLp 2 (hA k) (h0 k).2 (z k) s =
      (A k).indicator (fun _ => z k) s := ae_all_iff.2 fun k => indicatorConstLp_coeFn
  filter_upwards [h1, Lp.coeFn_finsetSum (p := 2) Finset.univ
    fun k => indicatorConstLp 2 (hA k) (h0 k).2 (z k)] with s hs hs2
  rw [stepLp, hs2, Finset.sum_apply]
  exact Finset.sum_congr rfl fun k _ => hs k

/-- The normalised indicator functions of the cells. -/
noncomputable def cellVec (𝕜 : Type*) [RCLike 𝕜] {ι : Type*} {A : ι → Set S}
    (hA : ∀ k, MeasurableSet (A k)) (h0 : ∀ k, μ (A k) ≠ 0 ∧ μ (A k) ≠ ⊤) (k : ι) : Lp 𝕜 2 μ :=
  indicatorConstLp 2 (hA k) (h0 k).2 (((Real.sqrt (μ.real (A k)))⁻¹ : ℝ) : 𝕜)

omit [Fintype ι] in
theorem inner_cellVec (hA : ∀ k, MeasurableSet (A k)) (h0 : ∀ k, μ (A k) ≠ 0 ∧ μ (A k) ≠ ⊤)
    (k : ι) (g : Lp 𝕜 2 μ) : ⟪cellVec 𝕜 hA h0 k, g⟫_𝕜 =
      (((Real.sqrt (μ.real (A k)))⁻¹ : ℝ) : 𝕜) * ∫ s in A k, g s ∂μ := by
  rw [cellVec, L2.inner_indicatorConstLp_eq_inner_setIntegral, RCLike.inner_apply,
    RCLike.conj_ofReal, mul_comm]

omit [Fintype ι] in
theorem measureReal_cell_pos (h0 : ∀ k, μ (A k) ≠ 0 ∧ μ (A k) ≠ ⊤) (k : ι) : 0 < μ.real (A k) :=
  ENNReal.toReal_pos (h0 k).1 (h0 k).2

omit [Fintype ι] in
theorem orthonormal_cellVec (hA : ∀ k, MeasurableSet (A k)) (hd : Pairwise (Disjoint on A))
    (h0 : ∀ k, μ (A k) ≠ 0 ∧ μ (A k) ≠ ⊤) : Orthonormal 𝕜 (cellVec 𝕜 hA h0) := by
  classical
  rw [orthonormal_iff_ite]
  intro k l
  rw [inner_cellVec, cellVec, setIntegral_indicatorConstLp (hA k)]
  have hp := measureReal_cell_pos h0 k
  by_cases hkl : k = l
  · subst hkl
    rw [Set.inter_self, ite_eq_left rfl, RCLike.real_smul_eq_coe_mul]
    norm_cast
    have := Real.mul_self_sqrt hp.le
    have h2 : Real.sqrt (μ.real (A k)) ≠ 0 := (Real.sqrt_pos.2 hp).ne'
    field_simp
    nlinarith
  · have : A l ∩ A k = ∅ := (Set.disjoint_iff_inter_eq_empty.1 (hd (Ne.symm hkl)))
    rw [this, ite_eq_right hkl]; simp

omit [Fintype ι] in
theorem kernelOp_cellVec (hA : ∀ k, MeasurableSet (A k)) (h0 : ∀ k, μ (A k) ≠ 0 ∧ μ (A k) ≠ ⊤)
    (F : Lp X 2 μ) (k : ι) : kernelOp 𝕜 F (cellVec 𝕜 hA h0 k) =
      ((Real.sqrt (μ.real (A k))) : 𝕜) • ⨍ s in A k, F s ∂μ := by
  have hp := measureReal_cell_pos h0 k
  have h2 : Real.sqrt (μ.real (A k)) ≠ 0 := (Real.sqrt_pos.2 hp).ne'
  rw [kernelOp_apply]
  have h1 : ∀ᵐ s ∂μ, cellVec 𝕜 hA h0 k s • F s = (A k).indicator
      (fun s => (((Real.sqrt (μ.real (A k)))⁻¹ : ℝ) : 𝕜) • F s) s := by
    filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hA k) (hμs := (h0 k).2)
      (c := (((Real.sqrt (μ.real (A k)))⁻¹ : ℝ) : 𝕜))] with s hs
    rw [cellVec, hs]
    by_cases hk : s ∈ A k <;> simp [hk]
  rw [integral_congr_ae h1, integral_indicator (hA k), integral_smul, setAverage_eq,
    RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_smul]
  congr 1
  norm_cast
  have := Real.mul_self_sqrt hp.le
  field_simp
  nlinarith

/-- The Gaussian norm of the operator of a step function. -/
theorem gammaNorm_stepLp (hA : ∀ k, MeasurableSet (A k)) (hd : Pairwise (Disjoint on A))
    (h0 : ∀ k, μ (A k) ≠ 0 ∧ μ (A k) ≠ ⊤) (z : ι → X) :
    gammaNorm (kernelOp 𝕜 (stepLp hA h0 z)) =
      gNorm 𝕜 2 fun k => ((Real.sqrt (μ.real (A k))) : 𝕜) • z k := by
  have hon := orthonormal_cellVec (𝕜 := 𝕜) hA hd h0
  have hstep := coeFn_stepLp hA h0 z
  refine le_antisymm (gammaNorm_le fun n e he => ?_) ?_
  · have h1 : (fun i => kernelOp 𝕜 (stepLp hA h0 z) (e i)) = fun i => ∑ k,
        ⟪cellVec 𝕜 hA h0 k, e i⟫_𝕜 • (((Real.sqrt (μ.real (A k))) : 𝕜) • z k) := by
      funext i
      rw [kernelOp_apply]
      have h2 : ∀ᵐ s ∂μ, e i s • stepLp hA h0 z s =
          ∑ k, (A k).indicator (fun s => e i s • z k) s := by
        filter_upwards [hstep] with s hs
        rw [hs, Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : s ∈ A k <;> simp [hk]
      have hint : ∀ k, IntegrableOn (fun s => e i s) (A k) μ := fun k =>
        integrableOn_of_memLp (Lp.memLp (e i)) (h0 k).2
      rw [integral_congr_ae h2, integral_finsetSum _ fun k _ =>
        IntegrableOn.integrable_indicator (show IntegrableOn (fun s => e i s • z k) (A k) μ from
          Integrable.smul_const (hint k) (z k)) (hA k)]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hp := measureReal_cell_pos h0 k
      have h3 : Real.sqrt (μ.real (A k)) ≠ 0 := (Real.sqrt_pos.2 hp).ne'
      rw [integral_indicator (hA k), integral_smul_const, inner_cellVec, smul_smul]
      congr 1
      have h4 : (((Real.sqrt (μ.real (A k)))⁻¹ : ℝ) : 𝕜) * ((Real.sqrt (μ.real (A k)) : ℝ) : 𝕜) = 1 := by
        rw [← RCLike.ofReal_mul, inv_mul_cancel₀ h3, RCLike.ofReal_one]
      rw [mul_right_comm, h4, one_mul]
    rw [h1]
    have h := gNorm_matrix_le (𝕜 := 𝕜) (p := 2) (by norm_num)
      (fun i k => ⟪cellVec 𝕜 hA h0 k, e i⟫_𝕜) zero_le_one
      (sum_inner_matrix_le hon fun c => by rw [norm_sq_sum_orthonormal he]; simp)
      (fun k => ((Real.sqrt (μ.real (A k))) : 𝕜) • z k)
    simpa using h
  · refine le_trans (le_of_eq ?_) (gNorm_le_gammaNorm _ hon)
    congr 1; funext k
    rw [kernelOp_cellVec]
    congr 1
    rw [setAverage_congr_fun (g := fun _ => z k) (hA k) (by
      filter_upwards [hstep] with s hs hk
      rw [hs, sum_indicator_of_mem hd (fun k _ => z k) hk]), setAverage_const (h0 k).1 (h0 k).2]

end cells

/-- For strongly measurable `N` and `F` the function `N F` is strongly measurable. -/
theorem aestronglyMeasurable_apply {N : S → X →L[𝕜] Y}
    (hN : ∀ x, AEStronglyMeasurable (fun s => N s x) μ) {F : S → X}
    (hF : AEStronglyMeasurable F μ) : AEStronglyMeasurable (fun s => N s (F s)) μ := by
  classical
  have h1 : ∀ φ : SimpleFunc S X, AEStronglyMeasurable (fun s => N s (φ s)) μ := by
    intro φ
    have h2 : (fun s => N s (φ s)) =
        fun s => ∑ y ∈ φ.range, (φ ⁻¹' {y}).indicator (fun s => N s y) s := by
      funext s
      rw [Finset.sum_eq_single (φ s) (fun y _ hy => ?_) fun h => absurd (φ.mem_range_self s) h]
      · simp
      · exact indicator_of_notMem (fun h => hy (Eq.symm h)) _
    rw [h2]
    exact Finset.aestronglyMeasurable_fun_sum _ fun y _ => (hN y).indicator (φ.measurableSet_fiber y)
  have h3 : AEStronglyMeasurable (fun s => N s (hF.mk F s)) μ := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (fun n => h1 (hF.stronglyMeasurable_mk.approx n)) (Eventually.of_forall fun s => ?_)
    exact ((N s).continuous.tendsto _).comp (hF.stronglyMeasurable_mk.tendsto_approx s)
  refine h3.congr ?_
  filter_upwards [hF.ae_eq_mk] with s hs
  rw [← hs]

theorem exists_product {N : S → X →L[𝕜] Y} (hN : ∀ x, AEStronglyMeasurable (fun s => N s x) μ)
    {B : ℝ} (hB : ∀ᵐ s ∂μ, ‖N s‖ ≤ B) (F : Lp X 2 μ) :
    ∃ G : Lp Y 2 μ, ∀ᵐ s ∂μ, G s = N s (F s) := by
  have h : MemLp (fun s => N s (F s)) 2 μ := by
    refine MemLp.of_le_mul (c := B) (Lp.memLp F)
      (aestronglyMeasurable_apply hN (Lp.aestronglyMeasurable F)) ?_
    filter_upwards [hB] with s hs
    exact ((N s).le_opNorm _).trans (by gcongr)
  exact ⟨h.toLp, h.coeFn_toLp⟩

theorem norm_sub_le_of_ae {Z Z' : Type*} [NormedAddCommGroup Z] [NormedAddCommGroup Z']
    (f f' : Lp Z 2 μ) {Ψ : S → Z'} {δ : ℝ} (hδ : 0 ≤ δ) (hΨ : eLpNorm Ψ 2 μ ≤ ENNReal.ofReal δ)
    (h : ∀ᵐ s ∂μ, ‖f s - f' s‖ ≤ ‖Ψ s‖) : ‖f - f'‖ ≤ δ := by
  rw [Lp.norm_def]
  refine ENNReal.toReal_le_of_le_ofReal hδ (le_trans ?_ hΨ)
  refine eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_
  filter_upwards [h, Lp.coeFn_sub f f'] with s hs hs2
  rw [hs2]; exact hs

/-- The averages `x ↦ ⨍_E N x` over the measurable sets of positive finite measure form a
γ-bounded family with constant `Γ`; sets may be repeated and may overlap. -/
def AverageBound (N : S → X →L[𝕜] Y) (μ : Measure S) (Γ : ℝ≥0∞) : Prop :=
  ∀ (n : ℕ) (E : Fin n → Set S) (x : Fin n → X), (∀ k, MeasurableSet (E k)) →
    (∀ k, μ (E k) ≠ 0 ∧ μ (E k) ≠ ⊤) →
    gNorm 𝕜 2 (fun k => ⨍ s in E k, N s (x k) ∂μ) ≤ Γ * gNorm 𝕜 2 x

/-- A function with γ-bounded range has γ-bounded averages, with the same constant. -/
theorem averageBound_of_range {N : S → X →L[𝕜] Y}
    (hN : ∀ x, AEStronglyMeasurable (fun s => N s x) μ) {𝒯 : Set (X →L[𝕜] Y)} {Γ : ℝ≥0}
    (hT : BoundedBy (gauss 𝕜) Γ 𝒯) (hr : ∀ᵐ s ∂μ, N s ∈ 𝒯) : AverageBound N μ Γ := by
  intro n E x hE h0
  refine gNorm_le_of_mem_closure_convexHull (A := fun k => {y | ∃ T ∈ 𝒯, y = T (x k)})
    (fun u hu => ?_) fun k => ?_
  · choose T hT1 hT2 using hu
    have : u = fun k => T k (x k) := funext hT2
    rw [this]
    exact hT n T x hT1
  · refine (convex_convexHull ℝ _).set_average_mem_closure (h0 k).1 (h0 k).2 ?_ ?_
    · filter_upwards [ae_restrict_of_ae hr] with s hs
      exact subset_convexHull ℝ _ ⟨N s, hs, rfl⟩
    · refine Measure.integrableOn_of_bounded (M := Γ * ‖x k‖) (h0 k).2 (hN (x k)) ?_
      filter_upwards [ae_restrict_of_ae hr] with s hs
      have h1 := hT.eNorm_apply_le hs (x k)
      simp only [eNorm_eq_nnNorm] at h1
      exact_mod_cast h1

/-- **The multiplier theorem**, stated with the averages of `N`: if these are γ-bounded with
constant `Γ`, then `F ↦ N F` is bounded with constant `Γ` for the Gaussian norms. -/
theorem multiplier_bound_of_averages {N : S → X →L[𝕜] Y}
    (hN : ∀ x, AEStronglyMeasurable (fun s => N s x) μ) {B : ℝ} (hB : ∀ᵐ s ∂μ, ‖N s‖ ≤ B)
    {Γ : ℝ≥0∞} (hΓ : AverageBound N μ Γ) (F : Lp X 2 μ) (G : Lp Y 2 μ)
    (hG : ∀ᵐ s ∂μ, G s = N s (F s)) :
    gammaNorm (kernelOp 𝕜 G) ≤ Γ * gammaNorm (kernelOp 𝕜 F) := by
  classical
  refine gammaNorm_le fun n e he => ?_
  set B' : ℝ := max B 0 with hB'
  have hB'0 : 0 ≤ B' := le_max_right _ _
  have hNB : ∀ᵐ s ∂μ, ‖N s‖ ≤ B' := hB.mono fun s hs => hs.trans (le_max_left _ _)
  set D : ℝ := n * (‖G‖ + B' * 2) with hD
  have hD0 : 0 ≤ D := by positivity
  suffices H : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → gNorm 𝕜 2 (fun i => kernelOp 𝕜 G (e i)) ≤
      Γ * gammaNorm (kernelOp 𝕜 F) + ENNReal.ofReal (D * δ) by
    have h1 : Tendsto (fun δ : ℝ => Γ * gammaNorm (kernelOp 𝕜 F) + ENNReal.ofReal (D * δ))
        (𝓝[>] 0) (𝓝 (Γ * gammaNorm (kernelOp 𝕜 F) + ENNReal.ofReal (D * 0))) := by
      refine tendsto_const_nhds.add ((ENNReal.continuous_ofReal.tendsto _).comp ?_)
      exact (tendsto_id.const_mul D).mono_left nhdsWithin_le_nhds
    rw [mul_zero, ENNReal.ofReal_zero, add_zero] at h1
    refine ge_of_tendsto h1 ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with δ hδ
    exact H δ hδ.1 hδ.2.le
  intro δ hδ hδ1
  -- a common averaging for `F` and the `e i`
  let Φ : S → X × (Fin n → 𝕜) := fun s => (F s, fun i => e i s)
  have hΦ : MemLp Φ 2 μ := by
    have h1 : MemLp (fun s => ContinuousLinearMap.inl ℝ X (Fin n → 𝕜) (F s)) 2 μ :=
      (ContinuousLinearMap.inl ℝ X (Fin n → 𝕜)).comp_memLp' (Lp.memLp F)
    have h2 : ∀ i, MemLp (fun s => ((ContinuousLinearMap.inr ℝ X (Fin n → 𝕜)).comp
        (ContinuousLinearMap.single ℝ (fun _ : Fin n => 𝕜) i)) (e i s)) 2 μ := fun i =>
      ((ContinuousLinearMap.inr ℝ X (Fin n → 𝕜)).comp
        (ContinuousLinearMap.single ℝ (fun _ : Fin n => 𝕜) i)).comp_memLp' (Lp.memLp (e i))
    have h3 := h1.add (memLp_finsetSum Finset.univ fun i _ => h2 i)
    convert h3 using 1
    funext s
    refine Prod.ext ?_ ?_
    · simp [Φ, Prod.fst_sum]
    · funext i
      simp [Φ, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  obtain ⟨m, A, hA, hd, h0, happ⟩ := exists_average_approx hΦ
    (ε := ENNReal.ofReal δ) (by simpa using hδ)
  have hΦi : ∀ k, IntegrableOn Φ (A k) μ := fun k => integrableOn_of_memLp hΦ (h0 k).2
  let x : Fin m → X := fun k => ⨍ s in A k, F s ∂μ
  let c : Fin n → Fin m → 𝕜 := fun i k => ⨍ s in A k, e i s ∂μ
  have hx : ∀ k, (⨍ s in A k, Φ s ∂μ).1 = x k := fun k =>
    (average_clm (ContinuousLinearMap.fst ℝ X (Fin n → 𝕜)) (hΦi k)).symm
  have hc : ∀ i k, (⨍ s in A k, Φ s ∂μ).2 i = c i k := fun i k =>
    (average_clm ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => 𝕜) i).comp
      (ContinuousLinearMap.snd ℝ X (Fin n → 𝕜))) (hΦi k)).symm
  let F' : Lp X 2 μ := stepLp hA h0 x
  let e' : Fin n → Lp 𝕜 2 μ := fun i => stepLp hA h0 (c i)
  have hF' : ‖F - F'‖ ≤ δ := by
    refine norm_sub_le_of_ae F F' hδ.le happ ?_
    filter_upwards [coeFn_stepLp hA h0 x] with s hs
    have h1 : F s - F' s =
        (Φ s - ∑ k, (A k).indicator (fun _ => ⨍ t in A k, Φ t ∂μ) s).1 := by
      rw [show F' s = _ from hs, Prod.fst_sub, Prod.fst_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : s ∈ A k <;> simp [hk, hx]
    rw [h1]; exact norm_fst_le _
  have he' : ∀ i, ‖e i - e' i‖ ≤ δ := by
    intro i
    refine norm_sub_le_of_ae (e i) (e' i) hδ.le happ ?_
    filter_upwards [coeFn_stepLp hA h0 (c i)] with s hs
    have h1 : e i s - e' i s =
        (Φ s - ∑ k, (A k).indicator (fun _ => ⨍ t in A k, Φ t ∂μ) s).2 i := by
      rw [show e' i s = _ from hs, Prod.snd_sub, Prod.snd_sum, Pi.sub_apply, Finset.sum_apply]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : s ∈ A k <;> simp [hk, hc]
    rw [h1]
    exact (norm_le_pi_norm _ i).trans (norm_snd_le _)
  obtain ⟨G', hG'⟩ := exists_product hN hB F'
  have hGG' : ‖G - G'‖ ≤ B' * δ := by
    refine (Lp.norm_le_mul_norm_of_ae_le_mul (g := F - F') ?_).trans (by gcongr)
    filter_upwards [hG, hG', hNB, Lp.coeFn_sub G G', Lp.coeFn_sub F F'] with s h1 h2 h3 h4 h5
    rw [h4, h5, Pi.sub_apply, Pi.sub_apply, h1, h2, ← map_sub]
    exact ((N s).le_opNorm _).trans (by gcongr)
  have herr : ∀ i, ‖kernelOp 𝕜 G (e i) - kernelOp 𝕜 G' (e' i)‖ ≤ (‖G‖ + B' * 2) * δ := by
    intro i
    have h1 : kernelOp 𝕜 G (e i) - kernelOp 𝕜 G' (e' i) =
        kernelOp 𝕜 G (e i - e' i) + kernelOp 𝕜 (G - G') (e' i) := by
      rw [kernelOp_sub, map_sub, ContinuousLinearMap.sub_apply]; abel
    have h2 : ‖e' i‖ ≤ 2 := by
      have h3 : ‖e' i‖ ≤ ‖e i‖ + ‖e i - e' i‖ := by
        have := norm_sub_le (e i) (e i - e' i)
        simpa using this
      have h4 : ‖e i‖ = 1 := he.1 i
      linarith [he' i]
    calc _ ≤ ‖kernelOp 𝕜 G (e i - e' i)‖ + ‖kernelOp 𝕜 (G - G') (e' i)‖ := by
          rw [h1]; exact norm_add_le _ _
      _ ≤ ‖G‖ * δ + B' * δ * 2 := add_le_add
          ((norm_kernelOp_apply_le _ _).trans (by gcongr; exact he' i))
          ((norm_kernelOp_apply_le _ _).trans (by gcongr))
      _ = _ := by ring
  have hsum : ∑ i, ‖kernelOp 𝕜 G (e i) - kernelOp 𝕜 G' (e' i)‖ₑ ≤ ENNReal.ofReal (D * δ) := by
    calc _ ≤ ∑ _i : Fin n, ENNReal.ofReal ((‖G‖ + B' * 2) * δ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (herr i)
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hD, mul_assoc,
            ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast]
  refine (gNorm_le_add_sum (𝕜 := 𝕜) _ fun i => kernelOp 𝕜 G' (e' i)).trans (add_le_add ?_ hsum)
  -- the finite-dimensional estimate
  let r : Fin m → 𝕜 := fun k => ((Real.sqrt (μ.real (A k)) : ℝ) : 𝕜)
  have hNint : ∀ k, IntegrableOn (fun s => N s (x k)) (A k) μ := by
    intro k
    refine Measure.integrableOn_of_bounded (M := B' * ‖x k‖) (h0 k).2 (hN (x k)) ?_
    filter_upwards [ae_restrict_of_ae hNB] with s hs
    exact ((N s).le_opNorm _).trans (by gcongr)
  have hz : (fun i => kernelOp 𝕜 G' (e' i)) = fun i => ∑ k,
      ⟪cellVec 𝕜 hA h0 k, e i⟫_𝕜 • ⨍ s in A k, N s (r k • x k) ∂μ := by
    funext i
    rw [kernelOp_apply]
    have h2 : ∀ᵐ s ∂μ, e' i s • G' s =
        ∑ k, (A k).indicator (fun s => c i k • N s (x k)) s := by
      filter_upwards [coeFn_stepLp hA h0 (c i), coeFn_stepLp hA h0 x, hG'] with s h3 h4 h5
      rw [h5, show e' i s = _ from h3, show F' s = _ from h4]
      by_cases hs : ∃ k, s ∈ A k
      · obtain ⟨k, hk⟩ := hs
        rw [sum_indicator_of_mem hd (fun k _ => c i k) hk, sum_indicator_of_mem hd (fun k _ => x k) hk,
          sum_indicator_of_mem hd (fun k s => c i k • N s (x k)) hk]
      · push Not at hs
        simp [indicator_of_notMem (hs _)]
    rw [integral_congr_ae h2, integral_finsetSum _ fun k _ =>
      IntegrableOn.integrable_indicator (show IntegrableOn (fun s => c i k • N s (x k)) (A k) μ from
        Integrable.smul (c i k) (hNint k)) (hA k)]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hp := measureReal_cell_pos h0 k
    have h3 : Real.sqrt (μ.real (A k)) ≠ 0 := (Real.sqrt_pos.2 hp).ne'
    have h6 : ∀ v : Y, (μ.real (A k))⁻¹ • v = (((μ.real (A k))⁻¹ : ℝ) : 𝕜) • v := fun v =>
      RCLike.real_smul_eq_coe_smul (K := 𝕜) _ v
    simp only [map_smul]
    rw [integral_indicator (hA k), integral_smul, inner_cellVec, setAverage_eq, integral_smul,
      h6, smul_smul, smul_smul]
    congr 1
    simp only [c, r]
    rw [setAverage_eq, RCLike.real_smul_eq_coe_mul]
    have h7 : (((μ.real (A k))⁻¹ : ℝ) : 𝕜) = (((Real.sqrt (μ.real (A k)))⁻¹ : ℝ) : 𝕜) *
        ((((μ.real (A k))⁻¹ : ℝ) : 𝕜) * ((Real.sqrt (μ.real (A k)) : ℝ) : 𝕜)) := by
      rw [← RCLike.ofReal_mul, ← RCLike.ofReal_mul]
      congr 1
      field_simp
    conv_lhs => rw [h7]
    ring
  rw [hz]
  have hon := orthonormal_cellVec (𝕜 := 𝕜) hA hd h0
  have h5 := gNorm_matrix_le (𝕜 := 𝕜) (p := 2) (by norm_num)
    (fun i k => ⟪cellVec 𝕜 hA h0 k, e i⟫_𝕜) zero_le_one
    (sum_inner_matrix_le hon fun c => by rw [norm_sq_sum_orthonormal he]; simp)
    (fun k => ⨍ s in A k, N s (r k • x k) ∂μ)
  rw [ENNReal.ofReal_one, one_mul] at h5
  refine h5.trans ((hΓ m A (fun k => r k • x k) hA h0).trans ?_)
  gcongr
  refine le_trans (le_of_eq ?_) (gNorm_le_gammaNorm (kernelOp 𝕜 F) hon)
  congr 1; funext k
  rw [kernelOp_cellVec]

/-- **The Kalton–Weis multiplier theorem for kernels in `L²(μ; X)`.** Let `N` be strongly measurable with values almost
everywhere in a γ-bounded family with constant `Γ`. Then
`‖N F‖_γ ≤ Γ ‖F‖_γ` for all `F ∈ L²(μ; X)`. -/
theorem multiplier_bound {N : S → X →L[𝕜] Y} (hN : ∀ x, AEStronglyMeasurable (fun s => N s x) μ)
    {𝒯 : Set (X →L[𝕜] Y)} {Γ : ℝ≥0} (hT : BoundedBy (gauss 𝕜) Γ 𝒯) (hr : ∀ᵐ s ∂μ, N s ∈ 𝒯)
    (F : Lp X 2 μ) (G : Lp Y 2 μ) (hG : ∀ᵐ s ∂μ, G s = N s (F s)) :
    gammaNorm (kernelOp 𝕜 G) ≤ Γ * gammaNorm (kernelOp 𝕜 F) := by
  refine multiplier_bound_of_averages hN (B := Γ) ?_ (averageBound_of_range hN hT hr) F G hG
  filter_upwards [hr] with s hs
  refine (N s).opNorm_le_bound Γ.2 fun x => ?_
  have h1 := hT.eNorm_apply_le hs x
  simp only [eNorm_eq_nnNorm] at h1
  exact_mod_cast h1

/-- **Necessity on disjoint cells.** A multiplier bound on `L²(μ)` controls the averages of `N`
over disjoint cells, each of them being used once. -/
theorem cell_averages_of_multiplier {N : S → X →L[𝕜] Y}
    (hN : ∀ x, AEStronglyMeasurable (fun s => N s x) μ) {B : ℝ} (hB : ∀ᵐ s ∂μ, ‖N s‖ ≤ B)
    {Γ : ℝ≥0∞} (hM : ∀ (F : Lp X 2 μ) (G : Lp Y 2 μ), (∀ᵐ s ∂μ, G s = N s (F s)) →
      gammaNorm (kernelOp 𝕜 G) ≤ Γ * gammaNorm (kernelOp 𝕜 F))
    {ι : Type*} [Fintype ι] {A : ι → Set S} (hA : ∀ k, MeasurableSet (A k))
    (hd : Pairwise (Disjoint on A)) (h0 : ∀ k, μ (A k) ≠ 0 ∧ μ (A k) ≠ ⊤) (x : ι → X) :
    gNorm 𝕜 2 (fun k => ⨍ s in A k, N s (x k) ∂μ) ≤ Γ * gNorm 𝕜 2 x := by
  let r : ι → 𝕜 := fun k => ((Real.sqrt (μ.real (A k)) : ℝ) : 𝕜)
  have hr : ∀ k, r k ≠ 0 := fun k => by
    have := (Real.sqrt_pos.2 (measureReal_cell_pos h0 k)).ne'
    simpa [r] using this
  let F : Lp X 2 μ := stepLp hA h0 fun k => (r k)⁻¹ • x k
  obtain ⟨G, hG⟩ := exists_product hN hB F
  have h1 := hM F G hG
  have h2 : gammaNorm (kernelOp 𝕜 F) = gNorm 𝕜 2 x := by
    rw [gammaNorm_stepLp hA hd h0]
    congr 1; funext k
    exact smul_inv_smul₀ (hr k) _
  rw [h2] at h1
  refine le_trans (le_of_eq ?_) ((gNorm_le_gammaNorm (kernelOp 𝕜 G)
    (orthonormal_cellVec (𝕜 := 𝕜) hA hd h0)).trans h1)
  congr 1; funext k
  rw [kernelOp_cellVec]
  have h3 : ⨍ s in A k, G s ∂μ = ⨍ s in A k, (r k)⁻¹ • N s (x k) ∂μ := by
    refine setAverage_congr_fun (hA k) ?_
    filter_upwards [hG, coeFn_stepLp hA h0 fun k => (r k)⁻¹ • x k] with s h4 h5 hk
    rw [h4, show F s = _ from h5, sum_indicator_of_mem hd (fun k _ => (r k)⁻¹ • x k) hk, map_smul]
  rw [h3, setAverage_eq, setAverage_eq, integral_smul, smul_comm _ (r k)⁻¹]
  exact (smul_inv_smul₀ (hr k) _).symm

section amplification

variable [SFinite μ] {n : ℕ}

theorem integral_prod_singleton (E : Set S) (k : Fin n) (f : S → Y) :
    ∫ p in E ×ˢ {k}, f p.1 ∂μ.prod (Measure.count : Measure (Fin n)) = ∫ s in E, f s ∂μ := by
  rw [← Measure.prod_restrict]
  have h := integral_fun_fst (μ := μ.restrict E)
    (ν := (Measure.count : Measure (Fin n)).restrict {k}) f
  rw [h]; simp [measureReal_def]

theorem measure_prod_singleton (E : Set S) (k : Fin n) :
    μ.prod (Measure.count : Measure (Fin n)) (E ×ˢ {k}) = μ E := by
  rw [Measure.prod_prod]; simp

/-- **Necessity.** If the multiplier bound holds on `L²(μ × count)` for all finite counting
measures, then all averages of `N` form a γ-bounded family with the same constant. -/
theorem averageBound_of_multiplier {N : S → X →L[𝕜] Y}
    (hN : ∀ x, AEStronglyMeasurable (fun s => N s x) μ) {B : ℝ} (hB : ∀ᵐ s ∂μ, ‖N s‖ ≤ B)
    {Γ : ℝ≥0∞} (hM : ∀ (n : ℕ) (F : Lp X 2 (μ.prod (Measure.count : Measure (Fin n))))
      (G : Lp Y 2 (μ.prod (Measure.count : Measure (Fin n)))),
      (∀ᵐ p ∂μ.prod (Measure.count : Measure (Fin n)), G p = N p.1 (F p)) →
      gammaNorm (kernelOp 𝕜 G) ≤ Γ * gammaNorm (kernelOp 𝕜 F)) : AverageBound N μ Γ := by
  intro n E x hE h0
  let ν := μ.prod (Measure.count : Measure (Fin n))
  have hd : Pairwise (Disjoint on fun k : Fin n => E k ×ˢ ({k} : Set (Fin n))) := by
    intro k l hkl
    refine Set.disjoint_left.2 fun p hp hp' => hkl ?_
    exact (mem_singleton_iff.1 hp.2).symm.trans (mem_singleton_iff.1 hp'.2)
  have h := cell_averages_of_multiplier (μ := ν) (N := fun p => N p.1)
    (fun x => (hN x).comp_fst)
    (Measure.quasiMeasurePreserving_fst.ae hB) (hM n)
    (A := fun k => E k ×ˢ ({k} : Set (Fin n)))
    (fun k => (hE k).prod (measurableSet_singleton k)) hd
    (fun k => by rw [measure_prod_singleton]; exact h0 k) x
  refine le_trans (le_of_eq ?_) h
  congr 1; funext k
  rw [setAverage_eq, setAverage_eq, measureReal_def, measureReal_def, measure_prod_singleton,
    integral_prod_singleton (E k) k fun s => N s (x k)]

/-- The averages of `N` over subsets of `S × {1, …, n}` are convex combinations of averages over
subsets of `S`. -/
theorem AverageBound.prod {N : S → X →L[𝕜] Y}
    (hN : ∀ x, AEStronglyMeasurable (fun s => N s x) μ) {B : ℝ} (hB : ∀ᵐ s ∂μ, ‖N s‖ ≤ B)
    {Γ : ℝ≥0∞} (h : AverageBound N μ Γ) :
    AverageBound (fun p : S × Fin n => N p.1) (μ.prod (Measure.count : Measure (Fin n))) Γ := by
  classical
  intro m E x hE h0
  let ν := μ.prod (Measure.count : Measure (Fin n))
  refine gNorm_le_of_mem_closure_convexHull (A := fun k => {y | ∃ E' : Set S, MeasurableSet E' ∧
    (μ E' ≠ 0 ∧ μ E' ≠ ⊤) ∧ y = ⨍ s in E', N s (x k) ∂μ}) (fun u hu => ?_) fun k => ?_
  · choose E' h1 h2 h3 using hu
    have : u = fun k => ⨍ s in E' k, N s (x k) ∂μ := funext h3
    rw [this]
    exact h m E' x h1 h2
  refine subset_closure ?_
  let Q : Fin n → Set S := fun a => (fun s => (s, a)) ⁻¹' E k
  have hQ : ∀ a, MeasurableSet (Q a) := fun a => measurable_prodMk_right (hE k)
  have hU : E k = ⋃ a, Q a ×ˢ ({a} : Set (Fin n)) := by
    ext ⟨s, a⟩; simp [Q]
  have hQd : Pairwise (Disjoint on fun a => Q a ×ˢ ({a} : Set (Fin n))) := by
    intro k l hkl
    refine Set.disjoint_left.2 fun p hp hp' => hkl ?_
    exact (mem_singleton_iff.1 hp.2).symm.trans (mem_singleton_iff.1 hp'.2)
  have hQm : ∀ a, MeasurableSet (Q a ×ˢ ({a} : Set (Fin n))) := fun a =>
    (hQ a).prod (measurableSet_singleton a)
  have hle : ∀ a, μ (Q a) ≤ ν (E k) := fun a => by
    rw [← measure_prod_singleton (μ := μ) (Q a) a]
    refine measure_mono ?_
    rw [hU]; exact subset_iUnion (fun a => Q a ×ˢ ({a} : Set (Fin n))) a
  have hfin : ∀ a, μ (Q a) ≠ ⊤ := fun a => ne_top_of_le_ne_top (h0 k).2 (hle a)
  have hνE : ν.real (E k) = ∑ a, μ.real (Q a) := by
    have h1 : ν (E k) = ∑ a, μ (Q a) := by
      conv_lhs => rw [hU]
      rw [measure_iUnion hQd hQm, tsum_fintype]
      exact Finset.sum_congr rfl fun a _ => measure_prod_singleton _ _
    rw [measureReal_def, h1, ENNReal.toReal_sum fun a _ => hfin a]; rfl
  have hpos : 0 < ν.real (E k) := ENNReal.toReal_pos (h0 k).1 (h0 k).2
  have hint : ∫ p in E k, N p.1 (x k) ∂ν = ∑ a, ∫ s in Q a, N s (x k) ∂μ := by
    conv_lhs => rw [hU]
    rw [integral_iUnion_fintype hQm hQd fun a => ?_]
    · exact Finset.sum_congr rfl fun a _ => integral_prod_singleton (Q a) a fun s => N s (x k)
    · refine Measure.integrableOn_of_bounded (M := B * ‖x k‖)
        (by rw [measure_prod_singleton]; exact hfin a) (hN (x k)).comp_fst ?_
      filter_upwards [ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae hB)] with p hp
      exact ((N p.1).le_opNorm _).trans (by gcongr)
  have hform : ⨍ p in E k, N p.1 (x k) ∂ν = ∑ a ∈ Finset.univ.filter (fun a => μ (Q a) ≠ 0),
      (μ.real (Q a) / ν.real (E k)) • ⨍ s in Q a, N s (x k) ∂μ := by
    rw [setAverage_eq, hint, Finset.smul_sum]
    symm
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : μ (Q a) = 0
    · rw [ite_eq_right (by simpa using ha), Measure.restrict_eq_zero.2 ha]; simp
    · have hp : μ.real (Q a) ≠ 0 := (ENNReal.toReal_pos ha (hfin a)).ne'
      rw [ite_eq_left ha, setAverage_eq, smul_smul]
      congr 1
      field_simp
  rw [hform]
  refine (convex_convexHull ℝ _).sum_mem (fun a _ => by positivity) ?_ fun a ha =>
    subset_convexHull ℝ _ ⟨Q a, hQ a, ⟨(Finset.mem_filter.1 ha).2, hfin a⟩, rfl⟩
  rw [← Finset.sum_div, div_eq_one_iff_eq hpos.ne', hνE, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : μ (Q a) = 0
  · simp [ha, measureReal_def]
  · simp [ha]

/-- **Characterisation of multipliers.** For a bounded strongly measurable `N` the multiplier bound
with constant `Γ` holds on `L²(μ × count)` for all finite counting measures if and only if the
averages of `N` are γ-bounded with constant `Γ`. -/
theorem multiplier_iff_averageBound {N : S → X →L[𝕜] Y}
    (hN : ∀ x, AEStronglyMeasurable (fun s => N s x) μ) {B : ℝ} (hB : ∀ᵐ s ∂μ, ‖N s‖ ≤ B)
    {Γ : ℝ≥0∞} : (∀ (n : ℕ) (F : Lp X 2 (μ.prod (Measure.count : Measure (Fin n))))
      (G : Lp Y 2 (μ.prod (Measure.count : Measure (Fin n)))),
      (∀ᵐ p ∂μ.prod (Measure.count : Measure (Fin n)), G p = N p.1 (F p)) →
      gammaNorm (kernelOp 𝕜 G) ≤ Γ * gammaNorm (kernelOp 𝕜 F)) ↔ AverageBound N μ Γ :=
  ⟨averageBound_of_multiplier hN hB, fun h n F G hG =>
    multiplier_bound_of_averages (N := fun p : S × Fin n => N p.1) (fun x => (hN x).comp_fst)
      (Measure.quasiMeasurePreserving_fst.ae hB) (h.prod hN hB) F G hG⟩

end amplification

section scalar

/-- For scalar functions the Gaussian norm is the norm of `L²(μ)`. -/
theorem gammaNorm_kernelOp_scalar (F : Lp 𝕜 2 μ) : gammaNorm (kernelOp 𝕜 F) = ‖F‖ₑ := by
  let C : Lp 𝕜 2 μ := (RCLike.conjCLE (K := 𝕜) : 𝕜 →L[ℝ] 𝕜).compLp F
  have hC : ∀ᵐ s ∂μ, C s = conj (F s) :=
    ((RCLike.conjCLE (K := 𝕜) : 𝕜 →L[ℝ] 𝕜).coeFn_compLp F).mono fun s hs => by rw [hs]; simp
  have hCn : ‖C‖ = ‖F‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
    filter_upwards [hC] with s hs
    rw [hs, RCLike.norm_conj]
  have hin : ∀ g : Lp 𝕜 2 μ, kernelOp 𝕜 F g = ⟪C, g⟫_𝕜 := by
    intro g
    rw [kernelOp_apply, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hC] with s hs
    rw [hs, RCLike.inner_apply, RCLike.conj_conj, smul_eq_mul]
  refine le_antisymm (gammaNorm_le fun n e he => ?_) ?_
  · refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
    rw [gNorm_scalar_sq]
    have h1 := he.sum_inner_products_le (x := C) (s := Finset.univ)
    have h2 : ∀ i, ‖kernelOp 𝕜 F (e i)‖ₑ ^ 2 = ENNReal.ofReal (‖⟪e i, C⟫_𝕜‖ ^ 2) := by
      intro i
      rw [hin, ← norm_inner_symm, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    simp only [h2]
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _, ← ofReal_norm,
      ← ENNReal.ofReal_pow (norm_nonneg _), ← hCn]
    exact ENNReal.ofReal_le_ofReal h1
  · by_cases hF : F = 0
    · rw [hF, eNorm_zero]; exact zero_le
    have h1 := eNorm_le_gammaNorm (kernelOp 𝕜 F) C
    have h2 : ‖kernelOp 𝕜 F C‖ₑ = ‖F‖ₑ * ‖F‖ₑ := by
      rw [hin, ← ofReal_norm, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
        abs_of_nonneg (norm_nonneg _), hCn, sq, ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]
    have h3 : ‖C‖ₑ = ‖F‖ₑ := by rw [← ofReal_norm, hCn, ofReal_norm]
    rw [h2, h3] at h1
    exact (ENNReal.mul_le_mul_iff_left (by simpa using hF) eNorm_ne_top).1 h1

/-- **Scalar multipliers.** On a σ-finite measure space the multiplier `F ↦ a F` has the bound `Γ`
for the Gaussian norms if and only if `|a| ≤ Γ` almost everywhere. -/
theorem scalar_multiplier_iff [SigmaFinite μ] {a : S → 𝕜} (ha : StronglyMeasurable a) {B : ℝ}
    (hB : ∀ s, ‖a s‖ ≤ B) {Γ : ℝ} (hΓ : 0 ≤ Γ) :
    (∀ F G : Lp 𝕜 2 μ, (∀ᵐ s ∂μ, G s = a s * F s) →
      gammaNorm (kernelOp 𝕜 G) ≤ ENNReal.ofReal Γ * gammaNorm (kernelOp 𝕜 F)) ↔
    ∀ᵐ s ∂μ, ‖a s‖ ≤ Γ := by
  constructor
  · intro h
    have key : ∀ j k : ℕ, μ ({s | Γ + 1 / ((j : ℝ) + 1) ≤ ‖a s‖} ∩ spanningSets μ k) = 0 := by
      intro j k
      set E := {s | Γ + 1 / ((j : ℝ) + 1) ≤ ‖a s‖} ∩ spanningSets μ k with hE
      have hEm : MeasurableSet E :=
        (measurableSet_le measurable_const ha.norm.measurable).inter (measurableSet_spanningSets μ k)
      have hEt : μ E ≠ ⊤ :=
        ((measure_mono inter_subset_right).trans_lt (measure_spanningSets_lt_top μ k)).ne
      let F : Lp 𝕜 2 μ := indicatorConstLp 2 hEm hEt 1
      have hGm : MemLp (fun s => a s * F s) 2 μ := by
        refine MemLp.of_le_mul (c := B) (Lp.memLp F)
          (ha.aestronglyMeasurable.mul (Lp.aestronglyMeasurable F)) (Eventually.of_forall fun s => ?_)
        rw [norm_mul]; gcongr; exact hB s
      let G := hGm.toLp
      have h1 := h F G hGm.coeFn_toLp
      rw [gammaNorm_kernelOp_scalar, gammaNorm_kernelOp_scalar, ← ofReal_norm, ← ofReal_norm,
        ← ENNReal.ofReal_mul hΓ, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
      have h2 : (Γ + 1 / ((j : ℝ) + 1)) * ‖F‖ ≤ ‖G‖ := by
        have hq : 0 < Γ + 1 / ((j : ℝ) + 1) := by positivity
        have h3 : ‖F‖ ≤ (Γ + 1 / ((j : ℝ) + 1))⁻¹ * ‖G‖ := by
          refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
          filter_upwards [hGm.coeFn_toLp, indicatorConstLp_coeFn (p := 2) (hs := hEm) (hμs := hEt)
            (c := (1 : 𝕜))] with s h4 h5
          rw [show G s = _ from h4, show F s = _ from h5]
          by_cases hs : s ∈ E
          · rw [indicator_of_mem hs, mul_one, norm_one, inv_mul_eq_div, one_le_div hq]
            exact hs.1
          · simp [indicator_of_notMem hs]
        rwa [inv_mul_eq_div, le_div_iff₀ hq, mul_comm] at h3
      have h6 : ‖F‖ = 0 := by
        have hj : 0 < 1 / ((j : ℝ) + 1) := by positivity
        have := norm_nonneg F
        nlinarith
      have h7 : ‖F‖ = μ.real E ^ (1 / (2 : ℝ≥0∞).toReal) := by
        simp only [F]
        rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top]; simp
      rw [h7, Real.rpow_eq_zero measureReal_nonneg (by norm_num)] at h6
      exact (measureReal_eq_zero_iff hEt).1 h6
    have h8 : μ (⋃ j : ℕ, ⋃ k : ℕ,
        {s | Γ + 1 / ((j : ℝ) + 1) ≤ ‖a s‖} ∩ spanningSets μ k) = 0 :=
      measure_iUnion_null fun j => measure_iUnion_null fun k => key j k
    refine measure_mono_null (fun s hs => ?_) h8
    have hs' : Γ < ‖a s‖ := not_le.1 hs
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt (sub_pos.2 hs')
    obtain ⟨k, hk⟩ := mem_iUnion.1 ((iUnion_spanningSets μ).symm ▸ mem_univ s :
      s ∈ ⋃ k, spanningSets μ k)
    refine mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨k, ?_, hk⟩⟩
    change Γ + 1 / ((j : ℝ) + 1) ≤ ‖a s‖
    linarith
  · intro h F G hG
    rw [gammaNorm_kernelOp_scalar, gammaNorm_kernelOp_scalar, ← ofReal_norm, ← ofReal_norm,
      ← ENNReal.ofReal_mul hΓ]
    refine ENNReal.ofReal_le_ofReal (Lp.norm_le_mul_norm_of_ae_le_mul ?_)
    filter_upwards [h, hG] with s h1 h2
    rw [h2, norm_mul]; gcongr

end scalar

end GammaKaltonWeis
