import GammaKaltonWeis.CovarianceDomination
import GammaKaltonWeis.BoundedFamilies

/-!
# Trace duality and the pairing of square functions
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology ComplexConjugate InnerProductSpace

namespace GammaKaltonWeis

variable {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι] {X Y Z Z' : Type*}
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] [NormedAddCommGroup Z'] [NormedSpace 𝕜 Z']

theorem memLp_coord (i : ι) :
    MemLp (fun g : ι → 𝕜 => g i) 2 (Measure.pi fun _ : ι => gauss 𝕜) :=
  (memLp_gauss (𝕜 := 𝕜)).comp_measurePreserving (measurePreserving_eval (fun _ : ι => gauss 𝕜) i)

theorem continuous_conj_coord (j : ι) : Continuous fun g : ι → 𝕜 => conj (g j) :=
  RCLike.continuous_conj.comp (continuous_apply j)

theorem continuous_conj_sum (x : ι → X) : Continuous fun g : ι → 𝕜 => ∑ i, conj (g i) • x i :=
  continuous_finsetSum _ fun j _ => (continuous_conj_coord j).smul continuous_const

theorem integrable_coord_mul_conj (i j : ι) :
    Integrable (fun g : ι → 𝕜 => g i * conj (g j)) (Measure.pi fun _ : ι => gauss 𝕜) := by
  have h : MemLp (fun g : ι → 𝕜 => conj (g j)) 2 (Measure.pi fun _ : ι => gauss 𝕜) :=
    MemLp.of_le (memLp_coord j) (continuous_conj_coord j).aestronglyMeasurable (Eventually.of_forall fun g => by simp)
  exact (memLp_coord i).integrable_mul h

/-- The coordinates of a standard Gaussian vector are orthonormal. -/
theorem integral_coord_mul_conj [DecidableEq ι] (i j : ι) :
    ∫ g : ι → 𝕜, g i * conj (g j) ∂(Measure.pi fun _ : ι => gauss 𝕜) = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst h
    rw [ite_eq_left rfl]
    have h1 : ∀ g : ι → 𝕜, g i * conj (g i) = ((‖g i‖ ^ 2 : ℝ) : 𝕜) := fun g => by
      rw [RCLike.mul_conj]; push_cast; rfl
    simp only [h1]
    rw [integral_ofReal]
    have h2 := (measurePreserving_eval (fun _ : ι => gauss 𝕜) i).map_eq
    have h3 : ∫ z, ‖z‖ ^ 2 ∂((Measure.pi fun _ : ι => gauss 𝕜).map (Function.eval i)) =
        ∫ g : ι → 𝕜, ‖g i‖ ^ 2 ∂Measure.pi fun _ : ι => gauss 𝕜 :=
      integral_map (measurable_pi_apply i).aemeasurable (by fun_prop)
    rw [← h3, h2, integral_norm_sq_gauss, RCLike.ofReal_one]
  · rw [ite_eq_right h]
    let s : ι → 𝕜 := fun k => if k = i then -1 else 1
    let D : ι → ι → 𝕜 := fun k l => if k = l then s k else 0
    have hD : ∀ k l, ∑ m, D k m * conj (D l m) =
        ∑ m, (if k = m then (1 : 𝕜) else 0) * conj (if l = m then (1 : 𝕜) else 0) := by
      intro k l
      by_cases hkl : k = l
      · subst hkl
        by_cases hk : k = i <;> simp [D, s, hk]
      · simp [D, hkl, Ne.symm hkl]
    have h2 : ∀ g k, matMap D g k = s k * g k := by
      intro g k
      rw [matMap_apply, Finset.sum_eq_single k (fun l _ hl => by simp [D, Ne.symm hl]) (by simp)]
      simp [D]
    have h0 : (matMap (fun k m : ι => if k = m then (1 : 𝕜) else 0) : (ι → 𝕜) → (ι → 𝕜)) = id := by
      funext g k; simp [matMap_apply]
    have h1 : (Measure.pi fun _ : ι => gauss 𝕜).map (matMap D) = Measure.pi fun _ : ι => gauss 𝕜 := by
      rw [map_gauss_eq _ _ hD, h0, Measure.map_id]
    have hm : AEStronglyMeasurable (fun g : ι → 𝕜 => g i * conj (g j))
        ((Measure.pi fun _ : ι => gauss 𝕜).map (matMap D)) :=
      ((continuous_apply i).mul (continuous_conj_coord j)).aestronglyMeasurable
    have h3 : ∫ g : ι → 𝕜, g i * conj (g j) ∂(Measure.pi fun _ : ι => gauss 𝕜) =
        ∫ g : ι → 𝕜, -(g i * conj (g j)) ∂(Measure.pi fun _ : ι => gauss 𝕜) := by
      conv_lhs => rw [← h1]
      rw [integral_map (matMap D).continuous.aemeasurable hm]
      refine integral_congr_ae (Eventually.of_forall fun g => ?_)
      simp [h2, s, Ne.symm h]
    rw [integral_neg] at h3
    exact self_eq_neg.1 h3

/-- The norm of a Gaussian sum does not change if the coefficients are conjugated. -/
theorem eLpNorm_conj_sum (p : ℝ≥0∞) (x : ι → X) :
    eLpNorm (fun g : ι → 𝕜 => ∑ i, conj (g i) • x i) p (Measure.pi fun _ : ι => gauss 𝕜) =
      gNorm 𝕜 p x := by
  have hc : Continuous fun g : ι → 𝕜 => fun i => conj (g i) :=
    continuous_pi fun i => continuous_conj_coord i
  rw [gNorm, rNorm]
  conv_rhs => rw [← map_conj_gauss]
  rw [eLpNorm_map_measure (continuous_rSum 𝕜 x).aestronglyMeasurable hc.aemeasurable]
  rfl

/-- The Cauchy–Schwarz inequality for lower integrals. -/
theorem lintegral_mul_le_eLpNorm {α E F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedAddCommGroup F] {f : α → E} {g : α → F}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    ∫⁻ a, ‖f a‖ₑ * ‖g a‖ₑ ∂μ ≤ eLpNorm f 2 μ * eLpNorm g 2 μ := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hf.eNorm hg.eNorm
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hg]
  simpa using h

/-- **Trace duality.** For vectors `x_i ∈ X` and functionals `φ_i ∈ X*` one has
`|∑ φ_i(x_i)| ≤ ‖∑ g_i x_i‖_{L²(X)} ‖∑ g_i φ_i‖_{L²(X*)}`. -/
theorem trace_duality (x : ι → X) (φ : ι → StrongDual 𝕜 X) :
    ‖∑ i, φ i (x i)‖ₑ ≤ gNorm 𝕜 2 x * gNorm 𝕜 2 φ := by
  classical
  have h1 : ∑ i, φ i (x i) = ∫ g : ι → 𝕜, (∑ j, conj (g j) • φ j) (∑ i, g i • x i) ∂(Measure.pi fun _ : ι => gauss 𝕜) := by
    have h2 : ∀ g : ι → 𝕜, (∑ j, conj (g j) • φ j) (∑ i, g i • x i) =
        ∑ i, ∑ j, (g i * conj (g j)) * φ j (x i) := by
      intro g
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, _root_.sum_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ContinuousLinearMap.smul_apply, smul_eq_mul]; ring
    have hi : ∀ i j, Integrable (fun g : ι → 𝕜 => (g i * conj (g j)) * φ j (x i))
        (Measure.pi fun _ : ι => gauss 𝕜) := fun i j => (integrable_coord_mul_conj i j).mul_const _
    have hs : ∀ i, Integrable (fun g : ι → 𝕜 => ∑ j, (g i * conj (g j)) * φ j (x i))
        (Measure.pi fun _ : ι => gauss 𝕜) := fun i => integrable_finsetSum _ fun j _ => hi i j
    have h3 : ∀ i j, ∫ g : ι → 𝕜, (g i * conj (g j)) * φ j (x i)
        ∂(Measure.pi fun _ : ι => gauss 𝕜) = (if i = j then 1 else 0) * φ j (x i) := fun i j => by
      rw [integral_mul_const, integral_coord_mul_conj]
    rw [integral_congr_ae (Eventually.of_forall h2), integral_finsetSum _ fun i _ => hs i]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => hi i j]
    simp [h3]
  rw [h1]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  calc _ ≤ ∫⁻ g : ι → 𝕜, ‖∑ i, g i • x i‖ₑ * ‖∑ j, conj (g j) • φ j‖ₑ ∂(Measure.pi fun _ : ι => gauss 𝕜) := by
        refine lintegral_mono fun g => ?_
        rw [mul_comm]; exact ContinuousLinearMap.le_opENorm _ _
    _ ≤ eLpNorm (fun g : ι → 𝕜 => ∑ i, g i • x i) 2 (Measure.pi fun _ : ι => gauss 𝕜) *
        eLpNorm (fun g : ι → 𝕜 => ∑ j, conj (g j) • φ j) 2 (Measure.pi fun _ : ι => gauss 𝕜) :=
        lintegral_mul_le_eLpNorm (continuous_rSum 𝕜 x).aestronglyMeasurable
          (continuous_conj_sum φ).aestronglyMeasurable
    _ = _ := by rw [eLpNorm_conj_sum, gNorm, rNorm]; rfl

/-- **The pairing of square functions.** The operators `F_k` belong to a γ-bounded family, `Q_k`
acts first and `P_k` last, and the square function of the `P_k` is formed on the dual side. -/
theorem pairing_le {ν : ℝ≥0∞} {𝒯 : Set (Z →L[𝕜] Z')} (h𝒯 : BoundedBy (gauss 𝕜) ν 𝒯)
    {Q : ι → X →L[𝕜] Z} {F : ι → Z →L[𝕜] Z'} {P : ι → Z' →L[𝕜] Y} (hF : ∀ k, F k ∈ 𝒯)
    (x : X) (φ : StrongDual 𝕜 Y) :
    ‖φ (∑ k, P k (F k (Q k x)))‖ₑ ≤
      ν * gNorm 𝕜 2 (fun k => Q k x) * gNorm 𝕜 2 fun k => φ.comp (P k) := by
  have h1 := trace_duality (fun k => F k (Q k x)) fun k => φ.comp (P k)
  rw [map_sum]
  refine h1.trans ?_
  gcongr
  exact h𝒯.fintype F (fun k => Q k x) hF

/-- The bound for the operator `∑ P_k F_k Q_k` under upper square function estimates for `Q_k` on
`X` and for the adjoints of `P_k` on `Y*`. -/
theorem norm_sum_comp_le {Γ M M' : ℝ≥0} {𝒯 : Set (Z →L[𝕜] Z')} (h𝒯 : BoundedBy (gauss 𝕜) Γ 𝒯)
    {Q : ι → X →L[𝕜] Z} {F : ι → Z →L[𝕜] Z'} {P : ι → Z' →L[𝕜] Y} (hF : ∀ k, F k ∈ 𝒯)
    (hQ : ∀ x, gNorm 𝕜 2 (fun k => Q k x) ≤ M * ‖x‖ₑ)
    (hP : ∀ φ : StrongDual 𝕜 Y, gNorm 𝕜 2 (fun k => φ.comp (P k)) ≤ M' * ‖φ‖ₑ) (x : X) :
    ‖∑ k, P k (F k (Q k x))‖ ≤ Γ * M * M' * ‖x‖ := by
  refine NormedSpace.norm_le_dual_bound 𝕜 _ (by positivity) fun φ => ?_
  have h := (pairing_le h𝒯 hF x φ).trans
    (mul_le_mul' (mul_le_mul' le_rfl (hQ x)) (hP φ))
  simp only [eNorm_eq_nnNorm] at h
  have h2 : ‖φ (∑ k, P k (F k (Q k x)))‖ ≤ Γ * (M * ‖x‖) * (M' * ‖φ‖) := by exact_mod_cast h
  exact h2.trans (le_of_eq (by ring))

/-- **Transference to the functional calculus.** Suppose that `x = ∑ P_k Φ_k Q_k x` for all `x`,
that `B` commutes with all `P_k`, that the operators `B Φ_k` are γ-bounded with constant `Γ`, and
that the upper square function estimates hold with constants `M` and `M'`. Then
`‖B‖ ≤ Γ M M'`. -/
theorem norm_le_of_reproducing {τ : Type*} {Γ M M' : ℝ≥0} {Q Φ P : τ → X →L[𝕜] X}
    {B : X →L[𝕜] X} (hB : ∀ k, B.comp (P k) = (P k).comp B)
    (hrep : ∀ x, HasSum (fun k => P k (Φ k (Q k x))) x)
    (hΓ : BoundedBy (gauss 𝕜) Γ (Set.range fun k => B.comp (Φ k)))
    (hQ : ∀ (s : Finset τ) x, gNorm 𝕜 2 (fun k : s => Q k x) ≤ M * ‖x‖ₑ)
    (hP : ∀ (s : Finset τ) (φ : StrongDual 𝕜 X),
      gNorm 𝕜 2 (fun k : s => φ.comp (P k)) ≤ M' * ‖φ‖ₑ) : ‖B‖ ≤ Γ * M * M' := by
  refine B.opNorm_le_bound (by positivity) fun x => ?_
  have h1 : HasSum (fun k => P k ((B.comp (Φ k)) (Q k x))) (B x) := by
    have h2 := (hrep x).mapL B
    have h3 : (fun k => B (P k (Φ k (Q k x)))) = fun k => P k ((B.comp (Φ k)) (Q k x)) :=
      funext fun k => congrArg (fun T : X →L[𝕜] X => T (Φ k (Q k x))) (hB k)
    rwa [h3] at h2
  refine le_of_tendsto (Tendsto.norm h1) (Eventually.of_forall fun s => ?_)
  rw [← Finset.sum_coe_sort s fun k => P k ((B.comp (Φ k)) (Q k x))]
  exact norm_sum_comp_le (ι := s) (Q := fun k => Q k) (F := fun k => B.comp (Φ k))
    (P := fun k => P k) hΓ (fun k => ⟨k, rfl⟩) (hQ s) (hP s) x

/-- An upper estimate on the dual side gives a lower square function estimate. -/
theorem norm_le_square_function {τ : Type*} {M' : ℝ≥0} {Q P : τ → X →L[𝕜] X}
    (hrep : ∀ x, HasSum (fun k => P k (Q k x)) x)
    (hP : ∀ (s : Finset τ) (φ : StrongDual 𝕜 X),
      gNorm 𝕜 2 (fun k : s => φ.comp (P k)) ≤ M' * ‖φ‖ₑ) (x : X) :
    ‖x‖ₑ ≤ M' * ⨆ s : Finset τ, gNorm 𝕜 2 fun k : s => Q k x := by
  set G := ⨆ s : Finset τ, gNorm 𝕜 2 fun k : s => Q k x
  have key : ∀ φ : StrongDual 𝕜 X, ‖φ x‖ₑ ≤ M' * G * ‖φ‖ₑ := by
    intro φ
    have h1 : HasSum (fun k => φ (P k (Q k x))) (φ x) := (hrep x).mapL φ
    refine le_of_tendsto ((continuous_eNorm.tendsto _).comp h1) (Eventually.of_forall fun s => ?_)
    change ‖∑ k ∈ s, φ (P k (Q k x))‖ₑ ≤ _
    rw [← Finset.sum_coe_sort s fun k => φ (P k (Q k x))]
    refine (trace_duality (fun k : s => Q k x) fun k : s => φ.comp (P k)).trans ?_
    calc _ ≤ G * (M' * ‖φ‖ₑ) := mul_le_mul'
          (le_iSup (fun s : Finset τ => gNorm 𝕜 2 fun k : s => Q k x) s) (hP s φ)
      _ = _ := by ring
  by_cases hG : (M' : ℝ≥0∞) * G = ⊤
  · rw [hG]; exact le_top
  · lift (M' : ℝ≥0∞) * G to ℝ≥0 using hG with D hD
    have h2 : ‖x‖ ≤ D := NormedSpace.norm_le_dual_bound 𝕜 _ D.2 fun φ => by
      have h := key φ
      simp only [eNorm_eq_nnNorm] at h
      exact_mod_cast h
    rw [eNorm_eq_nnNorm]; exact_mod_cast h2

section hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Gaussian sums in the dual of a Hilbert space. -/
theorem gNorm_dual_hilbert_sq (φ : ι → StrongDual 𝕜 H) :
    gNorm 𝕜 2 φ ^ 2 = ∑ i, ‖φ i‖ₑ ^ 2 := by
  let J := InnerProductSpace.toDual 𝕜 H
  have h1 : ∀ g : ι → 𝕜, ‖∑ i, conj (g i) • φ i‖ₑ = ‖∑ i, g i • J.symm (φ i)‖ₑ := by
    intro g
    have h2 : ∑ i, conj (g i) • φ i = J (∑ i, g i • J.symm (φ i)) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smulₛₗ, J.apply_symm_apply]
    rw [h2, ← ofReal_norm, J.norm_map, ofReal_norm]
  have h3 : gNorm 𝕜 2 φ = gNorm 𝕜 2 fun i => J.symm (φ i) := by
    rw [← eLpNorm_conj_sum, gNorm, rNorm]
    refine eLpNorm_congr_eNorm_ae (continuous_conj_sum φ).aestronglyMeasurable
      (continuous_rSum 𝕜 _).aestronglyMeasurable (Eventually.of_forall h1)
  rw [h3, gNorm_hilbert_sq]
  exact Finset.sum_congr rfl fun i _ => by rw [← ofReal_norm, J.symm.norm_map, ofReal_norm]

end hilbert

section coordinates

variable [DecidableEq ι]

/-- The coordinate projection `x ↦ x_k e_k` of `𝕜^ι` with the Euclidean norm. -/
noncomputable def coordProj (𝕜 : Type*) [RCLike 𝕜] {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ι) :
    EuclideanSpace 𝕜 ι →L[𝕜] EuclideanSpace 𝕜 ι :=
  (EuclideanSpace.proj k : EuclideanSpace 𝕜 ι →L[𝕜] 𝕜).smulRight (EuclideanSpace.single k 1)

theorem coordProj_apply (k : ι) (x : EuclideanSpace 𝕜 ι) :
    coordProj 𝕜 k x = x k • EuclideanSpace.single k 1 := by
  simp [coordProj]

theorem sum_coordProj (x : EuclideanSpace 𝕜 ι) : ∑ k, coordProj 𝕜 k x = x := by
  ext j
  simp [coordProj_apply, Finset.sum_apply, Pi.single_apply]

theorem norm_eq_sum_coord (x : EuclideanSpace 𝕜 ι) : ‖x‖ₑ ^ 2 = ∑ k, ‖x k‖ₑ ^ 2 := by
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _]
  exact Finset.sum_congr rfl fun i _ => by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]

theorem norm_single_one (k : ι) : ‖(EuclideanSpace.single k (1 : 𝕜) : EuclideanSpace 𝕜 ι)‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := 𝕜) (ι := ι)).1 k

/-- The square function of the coordinate projections is the norm. -/
theorem gNorm_coordProj (x : EuclideanSpace 𝕜 ι) :
    gNorm 𝕜 2 (fun k => coordProj 𝕜 k x) = ‖x‖ₑ := by
  refine sq_inj_ennreal ?_
  rw [gNorm_hilbert_sq, norm_eq_sum_coord]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coordProj_apply, eNorm_smul]
  congr 1
  rw [← ofReal_norm (EuclideanSpace.single k (1 : 𝕜)), norm_single_one]; simp

/-- The dual square function of the coordinate projections is the norm. -/
theorem gNorm_dual_coordProj (φ : StrongDual 𝕜 (EuclideanSpace 𝕜 ι)) :
    gNorm 𝕜 2 (fun k => φ.comp (coordProj 𝕜 k)) = ‖φ‖ₑ := by
  refine sq_inj_ennreal ?_
  let v := (InnerProductSpace.toDual 𝕜 (EuclideanSpace 𝕜 ι)).symm φ
  have hφ : φ = InnerProductSpace.toDual 𝕜 (EuclideanSpace 𝕜 ι) v :=
    ((InnerProductSpace.toDual 𝕜 (EuclideanSpace 𝕜 ι)).apply_symm_apply φ).symm
  have h1 : ∀ k, φ.comp (coordProj 𝕜 k) =
      InnerProductSpace.toDual 𝕜 (EuclideanSpace 𝕜 ι) (coordProj 𝕜 k v) := by
    intro k
    ext x
    rw [ContinuousLinearMap.comp_apply, hφ, InnerProductSpace.toDual_apply_apply,
      InnerProductSpace.toDual_apply_apply, coordProj_apply, coordProj_apply, inner_smul_right,
      inner_smul_left, EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_left]
    simp [mul_comm]
  rw [gNorm_dual_hilbert_sq]
  have h2 : ∀ k, ‖φ.comp (coordProj 𝕜 k)‖ₑ = ‖coordProj 𝕜 k v‖ₑ := by
    intro k
    rw [h1, ← ofReal_norm, LinearIsometryEquiv.norm_map, ofReal_norm]
  have h3 : ‖φ‖ₑ = ‖v‖ₑ := by
    rw [← ofReal_norm, hφ, LinearIsometryEquiv.norm_map, ofReal_norm]
  simp only [h2]
  rw [h3, ← gNorm_hilbert_sq (𝕜 := 𝕜), gNorm_coordProj]

/-- **The order of the factors matters.** On `𝕜^{n+1}` with the Euclidean norm the coordinate
projections satisfy both square function estimates with constant one, the operators
`F_k x = x_k e_0` are γ-bounded with constant one, but a bound for `∑ F_k P_k Q_k` with
`P_k = Q_k = coordProj k` is at least `√(n+1)`. -/
theorem order_counterexample (n : ℕ) :
    ∃ F : Fin (n + 1) → EuclideanSpace 𝕜 (Fin (n + 1)) →L[𝕜] EuclideanSpace 𝕜 (Fin (n + 1)),
      BoundedBy (gauss 𝕜) 1 (Set.range F) ∧
      ∀ C : ℝ, (∀ x, ‖∑ k, F k (coordProj 𝕜 k (coordProj 𝕜 k x))‖ ≤ C * ‖x‖) →
        Real.sqrt (n + 1) ≤ C := by
  refine ⟨fun k => (EuclideanSpace.proj k : EuclideanSpace 𝕜 (Fin (n + 1)) →L[𝕜] 𝕜).smulRight
    (EuclideanSpace.single 0 1), boundedBy_of_hilbert ?_, fun C hC => ?_⟩
  · rintro T ⟨k, rfl⟩ x
    rw [one_mul, ← ofReal_norm, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [ContinuousLinearMap.smulRight_apply, norm_smul, norm_single_one, mul_one]
    exact PiLp.norm_apply_le x k
  · let x : EuclideanSpace 𝕜 (Fin (n + 1)) := WithLp.toLp 2 fun _ => 1
    have h1 : ‖x‖ = Real.sqrt (n + 1) := by
      rw [EuclideanSpace.norm_eq]; simp [x]
    have h2 : ∑ k, ((EuclideanSpace.proj k : EuclideanSpace 𝕜 (Fin (n + 1)) →L[𝕜] 𝕜).smulRight
        (EuclideanSpace.single 0 1 : EuclideanSpace 𝕜 (Fin (n + 1))))
          (coordProj 𝕜 k (coordProj 𝕜 k x)) = ((n + 1 : ℕ) : 𝕜) • EuclideanSpace.single 0 1 := by
      simp [coordProj_apply, x]
      rw [← Nat.cast_smul_eq_nsmul 𝕜]; push_cast; rfl
    have h3 := hC x
    rw [h2, norm_smul, norm_single_one, mul_one, h1, RCLike.norm_natCast] at h3
    have h4 : (0 : ℝ) < Real.sqrt (n + 1) := Real.sqrt_pos.2 (by positivity)
    have h5 : Real.sqrt (n + 1) * Real.sqrt (n + 1) = n + 1 :=
      Real.mul_self_sqrt (by positivity)
    push_cast at h3
    refine le_of_mul_le_mul_right ?_ h4
    rw [h5]
    exact h3

end coordinates

end GammaKaltonWeis
