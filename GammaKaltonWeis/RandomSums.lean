import Mathlib

/-!
# Random sums and standard Gaussian sums

For a probability measure `ν` on the scalar field `𝕜 = ℝ` or `ℂ` we consider the sums
`∑ ω_i x_i`, where the coefficients are independent with law `ν`. The standard Gaussian law of `𝕜`
has mean zero and `E |g|² = 1`: for `𝕜 = ℝ` it is the usual one, for `𝕜 = ℂ` it is the law of
`(g + i h) / √2` with independent real standard Gaussian variables `g`, `h`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ComplexConjugate ComplexOrder

namespace GammaKaltonWeis

section general

variable (𝕜 : Type*) [RCLike 𝕜] {ι κ X Y : Type*} [Fintype ι] [Fintype κ]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- The random sum `∑ ω_i x_i`. -/
def rSum (x : ι → X) (ω : ι → 𝕜) : X := ∑ i, ω i • x i

@[fun_prop]
theorem continuous_rSum (x : ι → X) : Continuous (rSum 𝕜 x) := by
  unfold rSum; fun_prop

variable {𝕜}

/-- The `L^p` norm of a random sum whose coefficients are independent with law `ν`. -/
noncomputable def rNorm (ν : Measure 𝕜) (p : ℝ≥0∞) (x : ι → X) : ℝ≥0∞ :=
  eLpNorm (rSum 𝕜 x) p (Measure.pi fun _ : ι => ν)

variable (ν : Measure 𝕜) {p : ℝ≥0∞}

theorem rNorm_add_le (hp : 1 ≤ p) (x y : ι → X) :
    rNorm ν p (x + y) ≤ rNorm ν p x + rNorm ν p y := by
  have : rSum 𝕜 (x + y) = rSum 𝕜 x + rSum 𝕜 y := by
    funext ω; simp [rSum, Finset.sum_add_distrib]
  rw [rNorm, this]
  exact eLpNorm_add_le hp

theorem rNorm_smul (c : 𝕜) (x : ι → X) : rNorm ν p (c • x) = ‖c‖ₑ * rNorm ν p x := by
  have : rSum 𝕜 (c • x) = c • rSum 𝕜 x := by
    funext ω; simp [rSum, Finset.smul_sum, smul_comm c]
  rw [rNorm, this, eLpNorm_const_smul, rNorm]

theorem rNorm_neg (x : ι → X) : rNorm ν p (-x) = rNorm ν p x := by
  have h := rNorm_smul ν (p := p) (-1 : 𝕜) x
  simpa using h

theorem rNorm_zero : rNorm ν p (0 : ι → X) = 0 := by
  have : rSum 𝕜 (0 : ι → X) = 0 := by funext ω; simp [rSum]
  rw [rNorm, this, eLpNorm_zero]

theorem rNorm_comp_le (B : X →L[𝕜] Y) (x : ι → X) :
    rNorm ν p (fun i => B (x i)) ≤ ‖B‖ₑ * rNorm ν p x := by
  have h : rSum 𝕜 (fun i => B (x i)) = fun ω => B (rSum 𝕜 x ω) := by
    funext ω; simp [rSum, map_sum]
  rw [rNorm, h, rNorm]
  exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' p
    (B.continuous.comp (continuous_rSum 𝕜 x)).aestronglyMeasurable
    (Eventually.of_forall fun ω => B.le_opENorm _)

variable [IsProbabilityMeasure ν]

/-- The norm of a random sum does not depend on the enumeration. -/
theorem rNorm_reindex (e : ι ≃ κ) (x : κ → X) : rNorm ν p (fun i => x (e i)) = rNorm ν p x := by
  have hm := measurePreserving_piCongrLeft (fun _ : κ => ν) e
  have h : rSum 𝕜 (fun i => x (e i)) =
      rSum 𝕜 x ∘ (MeasurableEquiv.piCongrLeft (fun _ : κ => 𝕜) e) := by
    funext ω
    simp only [rSum, Function.comp_apply]
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    exact (Equiv.piCongrLeft_apply_apply (fun _ : κ => 𝕜) e ω i).symm
  rw [rNorm, h, eLpNorm_comp_measurePreserving (continuous_rSum 𝕜 x).aestronglyMeasurable hm,
    rNorm]

theorem rNorm_unique [Unique ι] (x : ι → X) :
    rNorm ν p x = eLpNorm (id : 𝕜 → 𝕜) p ν * ‖x default‖ₑ := by
  have h : rSum 𝕜 x = (fun t : 𝕜 => t • x default) ∘ Function.eval (default : ι) := by
    funext ω; simp [rSum]
  have hm : MeasurePreserving (Function.eval (default : ι)) (Measure.pi fun _ : ι => ν) ν :=
    measurePreserving_eval (fun _ : ι => ν) default
  have hsm : AEStronglyMeasurable (fun t : 𝕜 => t • x default) ν := by fun_prop
  rw [rNorm, h, eLpNorm_comp_measurePreserving hsm hm]
  have h2 : eLpNorm (fun t : 𝕜 => t • x default) p ν =
      eLpNorm (fun t : 𝕜 => ‖x default‖ • t) p ν := by
    refine eLpNorm_congr_norm_ae (by fun_prop) (by fun_prop) (Eventually.of_forall fun t => ?_)
    simp [norm_smul, mul_comm]
  rw [h2, show (fun t : 𝕜 => ‖x default‖ • t) = ‖x default‖ • (id : 𝕜 → 𝕜) from rfl,
    eLpNorm_const_smul, mul_comm, eNorm_norm]

theorem rNorm_ne_top (hν : MemLp (id : 𝕜 → 𝕜) p ν) (x : ι → X) : rNorm ν p x ≠ ⊤ := by
  have h : MemLp (rSum 𝕜 x) p (Measure.pi fun _ : ι => ν) := by
    unfold rSum
    refine memLp_finsetSum _ fun i _ => ?_
    have hm : MeasurePreserving (Function.eval i) (Measure.pi fun _ : ι => ν) ν :=
      measurePreserving_eval (fun _ : ι => ν) i
    have h1 : MemLp (fun ω : ι → 𝕜 => ω i) p (Measure.pi fun _ : ι => ν) :=
      hν.comp_measurePreserving hm
    exact ((ContinuousLinearMap.id 𝕜 𝕜).smulRight (x i)).comp_memLp' h1
  exact h.eLpNorm_lt_top.ne

/-- The random norm is Lipschitz with respect to the sum of the norms. -/
theorem rNorm_le_sum (hp : 1 ≤ p) (x : ι → X) :
    rNorm ν p x ≤ eLpNorm (id : 𝕜 → 𝕜) p ν * ∑ i, ‖x i‖ₑ := by
  have h : rSum 𝕜 x = ∑ i, fun ω : ι → 𝕜 => ω i • x i := by
    funext ω; simp [rSum]
  rw [rNorm, h, Finset.mul_sum]
  refine (eLpNorm_sum_le hp).trans (Finset.sum_le_sum fun i _ => ?_)
  have hm : MeasurePreserving (Function.eval i) (Measure.pi fun _ : ι => ν) ν :=
    measurePreserving_eval (fun _ : ι => ν) i
  have h1 : (fun ω : ι → 𝕜 => ω i • x i) = (fun t : 𝕜 => t • x i) ∘ Function.eval i := rfl
  have hsm : AEStronglyMeasurable (fun t : 𝕜 => t • x i) ν := by fun_prop
  rw [h1, eLpNorm_comp_measurePreserving hsm hm]
  have h2 := rNorm_unique (ι := Unit) (p := p) ν (fun _ => x i)
  rw [← h2, rNorm]
  have h3 : rSum 𝕜 (fun _ : Unit => x i) = (fun t : 𝕜 => t • x i) ∘ Function.eval () := by
    funext ω; simp [rSum]
  rw [h3, eLpNorm_comp_measurePreserving hsm (measurePreserving_eval (fun _ : Unit => ν) ())]

end general

section gaussian

variable (𝕜 : Type*) [RCLike 𝕜]

/-- The number `d = 1 + |I|²`, equal to `1` for `𝕜 = ℝ` and to `2` for `𝕜 = ℂ`. -/
noncomputable def scalarDim : ℝ := 1 + ‖(RCLike.I : 𝕜)‖ ^ 2

theorem scalarDim_pos : 0 < scalarDim 𝕜 := by unfold scalarDim; positivity

theorem scalarDim_real : scalarDim ℝ = 1 := by simp [scalarDim]

theorem scalarDim_complex : scalarDim ℂ = 2 := by simp [scalarDim]; norm_num

/-- The map `(s, t) ↦ (s + t I) / √d`. -/
noncomputable def gaussCoord : ℝ × ℝ →L[ℝ] 𝕜 :=
  (Real.sqrt (scalarDim 𝕜))⁻¹ • ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (1 : 𝕜) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (RCLike.I : 𝕜))

theorem gaussCoord_apply (z : ℝ × ℝ) :
    gaussCoord 𝕜 z = (Real.sqrt (scalarDim 𝕜))⁻¹ • ((z.1 : 𝕜) + (z.2 : 𝕜) * RCLike.I) := by
  simp [gaussCoord, RCLike.real_smul_eq_coe_mul]

/-- The standard Gaussian law of `𝕜`, normalised by `E |g|² = 1`. -/
noncomputable def gauss : Measure 𝕜 :=
  ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (gaussCoord 𝕜)

instance gauss_isProbabilityMeasure : IsProbabilityMeasure (gauss 𝕜) := by
  unfold gauss; infer_instance

/-- For real scalars the law is the usual standard Gaussian law. -/
theorem gauss_real : gauss ℝ = gaussianReal 0 1 := by
  have h : (gaussCoord ℝ : ℝ × ℝ → ℝ) = Prod.fst := by
    funext z; rw [gaussCoord_apply, scalarDim_real]; simp
  rw [gauss, h, Measure.map_fst_prod]; simp

/-- For complex scalars the law is that of `(g + i h) / √2`. -/
theorem gauss_complex : gauss ℂ = ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
    fun z : ℝ × ℝ => ((Real.sqrt 2)⁻¹ : ℝ) • ((z.1 : ℂ) + z.2 * Complex.I) := by
  rw [gauss]
  congr 1
  funext z
  rw [gaussCoord_apply, scalarDim_complex]; rfl

theorem charFunDual_gaussianReal (L : StrongDual ℝ ℝ) :
    charFunDual (gaussianReal 0 1) L = Complex.exp (((-(L 1 ^ 2) / 2 : ℝ)) : ℂ) := by
  have h1 : ∀ v : ℝ, L v = L 1 * v := by
    intro v
    have : v = v • (1 : ℝ) := by simp
    conv_lhs => rw [this, map_smul, smul_eq_mul, mul_comm]
  have h2 := charFun_gaussianReal (μ := 0) (v := 1) (L 1)
  rw [charFun_apply_real] at h2
  rw [charFunDual_apply]
  rw [integral_congr_ae (Eventually.of_forall fun v => by rw [h1 v])]
  push_cast at h2 ⊢
  rw [h2]
  congr 1; ring

theorem re_sq_add_re_mul_I_sq (c : 𝕜) :
    RCLike.re c ^ 2 + RCLike.re (c * RCLike.I) ^ 2 = ‖c‖ ^ 2 := by
  have h : RCLike.re (c * RCLike.I) = -RCLike.im c := by
    simp [RCLike.mul_re]
  rw [h, RCLike.norm_sq_eq_def]; ring

theorem charFunDual_gauss (L : StrongDual ℝ 𝕜) (c : 𝕜) (h : ∀ z, L z = RCLike.re (c * z)) :
    charFunDual (gauss 𝕜) L =
      Complex.exp (((-(‖c‖ ^ 2) / (2 * scalarDim 𝕜) : ℝ)) : ℂ) := by
  have hd := scalarDim_pos 𝕜
  rw [gauss, charFunDual_map, charFunDual_prod, charFunDual_gaussianReal, charFunDual_gaussianReal,
    ← Complex.exp_add, ← Complex.ofReal_add]
  congr 2
  have e1 : ((L.comp (gaussCoord 𝕜)).comp (.inl ℝ ℝ ℝ)) 1 =
      (Real.sqrt (scalarDim 𝕜))⁻¹ * RCLike.re c := by
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, gaussCoord_apply,
      map_smul, smul_eq_mul]
    congr 1; rw [h]; simp
  have e2 : ((L.comp (gaussCoord 𝕜)).comp (.inr ℝ ℝ ℝ)) 1 =
      (Real.sqrt (scalarDim 𝕜))⁻¹ * RCLike.re (c * RCLike.I) := by
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, gaussCoord_apply,
      map_smul, smul_eq_mul]
    congr 1; rw [h]; simp
  rw [e1, e2, mul_pow, mul_pow, inv_pow, Real.sq_sqrt hd.le, ← re_sq_add_re_mul_I_sq 𝕜 c]
  field_simp
  ring

variable {𝕜} {ι ι' κ : Type*} [Fintype ι] [Fintype ι'] [Fintype κ] {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

theorem charFunDual_pi_gauss (L : StrongDual ℝ (ι → 𝕜)) (c : ι → 𝕜)
    (h : ∀ v, L v = RCLike.re (∑ i, c i * v i)) :
    charFunDual (Measure.pi fun _ : ι => gauss 𝕜) L =
      Complex.exp (((-(∑ i, ‖c i‖ ^ 2) / (2 * scalarDim 𝕜) : ℝ)) : ℂ) := by
  classical
  rw [charFunDual_pi]
  have h1 : ∀ i, charFunDual (gauss 𝕜) (L.comp (.single ℝ (fun _ : ι => 𝕜) i)) =
      Complex.exp (((-(‖c i‖ ^ 2) / (2 * scalarDim 𝕜) : ℝ)) : ℂ) := by
    intro i
    refine charFunDual_gauss 𝕜 _ (c i) fun z => ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.single_apply, h]
    simp [Pi.single_apply]
  simp only [h1]
  rw [← Complex.exp_sum, ← Complex.ofReal_sum, ← Finset.sum_div, Finset.sum_neg_distrib]

/-- Every real functional on `𝕜^ι` has the form `v ↦ Re ∑ c_i v_i`. -/
theorem exists_coeff (L : StrongDual ℝ (ι → 𝕜)) :
    ∃ c : ι → 𝕜, ∀ v, L v = RCLike.re (∑ i, c i * v i) := by
  classical
  let ℓ : StrongDual 𝕜 (ι → 𝕜) := L.extendRCLike
  refine ⟨fun i => ℓ (Pi.single i 1), fun v => ?_⟩
  have h1 : ℓ v = ∑ i, ℓ (Pi.single i 1) * v i := by
    conv_lhs => rw [show v = ∑ k, v k • (Pi.single k 1 : ι → 𝕜) by
      funext j; simp [Finset.sum_apply, Pi.single_apply]]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
  rw [← h1]
  exact (StrongDual.re_extendRCLike_apply L v).symm

/-- The linear map with matrix `A`. -/
noncomputable def matMap (A : κ → ι → 𝕜) : (ι → 𝕜) →L[𝕜] (κ → 𝕜) :=
  ContinuousLinearMap.pi fun k => ∑ i, A k i • ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ => 𝕜) i

omit [Fintype κ] in
theorem matMap_apply (A : κ → ι → 𝕜) (g : ι → 𝕜) (k : κ) : matMap A g k = ∑ i, A k i * g i := by
  simp [matMap, _root_.sum_apply]

theorem sum_norm_sq_eq_gram (A : κ → ι → 𝕜) (c : κ → 𝕜) :
    ((∑ i, ‖∑ k, c k * A k i‖ ^ 2 : ℝ) : 𝕜) =
      ∑ k, ∑ l, c k * conj (c l) * ∑ i, A k i * conj (A l i) := by
  push_cast
  have h : ∀ i, ((‖∑ k, c k * A k i‖ : ℝ) : 𝕜) ^ 2 =
      ∑ k, ∑ l, c k * conj (c l) * (A k i * conj (A l i)) := by
    intro i
    rw [← RCLike.mul_conj, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul]; ring
  simp only [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => (Finset.mul_sum _ _ _).symm

theorem charFunDual_map_gauss (A : κ → ι → 𝕜) (L : StrongDual ℝ (κ → 𝕜)) (c : κ → 𝕜)
    (h : ∀ v, L v = RCLike.re (∑ i, c i * v i)) :
    charFunDual ((Measure.pi fun _ : ι => gauss 𝕜).map (matMap A)) L =
      Complex.exp (((-(∑ i, ‖∑ k, c k * A k i‖ ^ 2) / (2 * scalarDim 𝕜) : ℝ)) : ℂ) := by
  have h1 := charFunDual_map (μ := Measure.pi fun _ : ι => gauss 𝕜)
    ((matMap A).restrictScalars ℝ) L
  rw [ContinuousLinearMap.coe_restrictScalars'] at h1
  rw [h1]
  refine charFunDual_pi_gauss _ _ fun v => ?_
  rw [ContinuousLinearMap.comp_apply, h]
  congr 1
  simp only [ContinuousLinearMap.coe_restrictScalars', matMap_apply, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

/-- Two linear images of standard Gaussian vectors with the same covariance have the same law. -/
theorem map_gauss_eq (A : κ → ι → 𝕜) (B : κ → ι' → 𝕜)
    (h : ∀ k l, ∑ i, A k i * conj (A l i) = ∑ i, B k i * conj (B l i)) :
    (Measure.pi fun _ : ι => gauss 𝕜).map (matMap A) =
      (Measure.pi fun _ : ι' => gauss 𝕜).map (matMap B) := by
  refine Measure.ext_of_charFunDual ?_
  funext L
  obtain ⟨c, hc⟩ := exists_coeff L
  rw [charFunDual_map_gauss A L c hc, charFunDual_map_gauss B L c hc]
  have e : (∑ i, ‖∑ k, c k * A k i‖ ^ 2 : ℝ) = ∑ i, ‖∑ k, c k * B k i‖ ^ 2 := by
    have : ((∑ i, ‖∑ k, c k * A k i‖ ^ 2 : ℝ) : 𝕜) = ((∑ i, ‖∑ k, c k * B k i‖ ^ 2 : ℝ) : 𝕜) := by
      rw [sum_norm_sq_eq_gram, sum_norm_sq_eq_gram]
      simp only [h]
    exact_mod_cast this
  rw [e]

/-- **Rotational invariance**: a unitary matrix preserves the standard Gaussian law of `𝕜^ι`. -/
theorem map_gauss_unitary [DecidableEq ι] (U : Matrix ι ι 𝕜)
    (hU : U ∈ Matrix.unitaryGroup ι 𝕜) :
    (Measure.pi fun _ : ι => gauss 𝕜).map (matMap U) = Measure.pi fun _ : ι => gauss 𝕜 := by
  have h1 : (Measure.pi fun _ : ι => gauss 𝕜).map
      (matMap fun k i : ι => if k = i then (1 : 𝕜) else 0) = Measure.pi fun _ : ι => gauss 𝕜 := by
    have : (matMap (fun k i : ι => if k = i then (1 : 𝕜) else 0) : (ι → 𝕜) → (ι → 𝕜)) = id := by
      funext g k; simp [matMap_apply]
    rw [this, Measure.map_id]
  conv_rhs => rw [← h1]
  refine map_gauss_eq _ _ fun k l => ?_
  have h2 := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.1 hU) k) l
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, RCLike.star_def] at h2
  rw [h2]
  by_cases hkl : k = l
  · subst hkl; simp
  · simp [hkl]

/-- Complex conjugation of all coordinates preserves the standard Gaussian law. -/
theorem map_conj_gauss : (Measure.pi fun _ : ι => gauss 𝕜).map
    (fun g : ι → 𝕜 => fun i => conj (g i)) = Measure.pi fun _ : ι => gauss 𝕜 := by
  let J : (ι → 𝕜) →L[ℝ] (ι → 𝕜) := ContinuousLinearMap.pi fun i =>
    (RCLike.conjCLE (K := 𝕜) : 𝕜 →L[ℝ] 𝕜).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => 𝕜) i)
  have hJ : (fun g : ι → 𝕜 => fun i => conj (g i)) = J := by
    funext g i; simp [J]
  rw [hJ]
  refine Measure.ext_of_charFunDual ?_
  funext L
  obtain ⟨c, hc⟩ := exists_coeff L
  rw [charFunDual_map, charFunDual_pi_gauss L c hc,
    charFunDual_pi_gauss (L.comp J) (fun i => conj (c i)) fun v => ?_]
  · simp
  · rw [ContinuousLinearMap.comp_apply, hc, ← RCLike.conj_re]
    congr 1
    simp [J, map_sum]

/-- The `L^p` norm of the Gaussian sum `∑ g_i x_i`. -/
noncomputable def gNorm (𝕜 : Type*) [RCLike 𝕜] {ι X : Type*} [Fintype ι] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (p : ℝ≥0∞) (x : ι → X) : ℝ≥0∞ := rNorm (gauss 𝕜) p x

variable {p : ℝ≥0∞}

omit [Fintype ι'] in
theorem rSum_matMap (C : κ → ι → 𝕜) (y : κ → X) :
    rSum 𝕜 (fun i => ∑ k, C k i • y k) = rSum 𝕜 y ∘ matMap C := by
  funext g
  simp only [rSum, Function.comp_apply, matMap_apply, Finset.smul_sum, Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by
    rw [smul_smul, mul_comm]

/-- The norm of a Gaussian sum depends only on the covariance matrix of the coefficients. -/
theorem gNorm_eq_of_gram (A : κ → ι → 𝕜) (B : κ → ι' → 𝕜)
    (h : ∀ k l, ∑ i, A k i * conj (A l i) = ∑ i, B k i * conj (B l i)) (y : κ → X) :
    gNorm 𝕜 p (fun i => ∑ k, A k i • y k) = gNorm 𝕜 p fun i => ∑ k, B k i • y k := by
  have hA : gNorm 𝕜 p (fun i => ∑ k, A k i • y k) =
      eLpNorm (rSum 𝕜 y) p ((Measure.pi fun _ : ι => gauss 𝕜).map (matMap A)) := by
    rw [gNorm, rNorm, rSum_matMap A y, eLpNorm_map_measure (continuous_rSum 𝕜 y).aestronglyMeasurable
      (matMap A).continuous.aemeasurable]
  have hB : gNorm 𝕜 p (fun i => ∑ k, B k i • y k) =
      eLpNorm (rSum 𝕜 y) p ((Measure.pi fun _ : ι' => gauss 𝕜).map (matMap B)) := by
    rw [gNorm, rNorm, rSum_matMap B y, eLpNorm_map_measure (continuous_rSum 𝕜 y).aestronglyMeasurable
      (matMap B).continuous.aemeasurable]
  rw [hA, hB, map_gauss_eq A B h]

/-- Unitary invariance of the norms of Gaussian sums. -/
theorem gNorm_unitary [DecidableEq ι] (U : Matrix ι ι 𝕜) (hU : U ∈ Matrix.unitaryGroup ι 𝕜)
    (x : ι → X) : gNorm 𝕜 p (fun i => ∑ k, U k i • x k) = gNorm 𝕜 p x := by
  have h := gNorm_eq_of_gram (p := p) U (fun k i : ι => if k = i then (1 : 𝕜) else 0) (fun k l => by
    have h2 := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.1 hU) k) l
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, RCLike.star_def] at h2
    rw [h2]
    by_cases hkl : k = l
    · subst hkl; simp
    · simp [hkl]) x
  simpa using h

theorem half_eNorm : ‖(1 / 2 : 𝕜)‖ₑ * (2 : ℝ≥0∞) = 1 := by
  have e : (2 : ℝ≥0∞) = ‖(2 : 𝕜)‖ₑ := by rw [← ofReal_norm]; simp
  rw [e, ← eNorm_mul]; norm_num

/-- Omitting some of the terms does not increase the norm of a Gaussian sum. -/
theorem gNorm_inl_le (hp : 1 ≤ p) (z : ι ⊕ κ → X) :
    gNorm 𝕜 p (fun i => z (Sum.inl i)) ≤ gNorm 𝕜 p z := by
  classical
  let s : ι ⊕ κ → 𝕜 := Sum.elim (fun _ => 1) (fun _ => -1)
  let t : ι ⊕ κ → 𝕜 := Sum.elim (fun _ => 1) (fun _ => 0)
  have h1 : gNorm 𝕜 p (fun i => s i • z i) = gNorm 𝕜 p z := by
    have h := gNorm_eq_of_gram (p := p) (fun k i : ι ⊕ κ => if k = i then s i else 0)
      (fun k i : ι ⊕ κ => if k = i then (1 : 𝕜) else 0) (by
        intro k l
        by_cases hkl : k = l
        · subst hkl; rcases k with k | k <;> simp [s]
        · simp [hkl, Ne.symm hkl]) z
    simpa using h
  have h2 : gNorm 𝕜 p (fun i => t i • z i) = gNorm 𝕜 p fun i => z (Sum.inl i) := by
    have h := gNorm_eq_of_gram (p := p) (fun k i : ι ⊕ κ => if k = i then t i else 0)
      (fun (k : ι ⊕ κ) (i : ι) => if k = Sum.inl i then (1 : 𝕜) else 0) (by
        intro k l
        by_cases hkl : k = l
        · subst hkl; rcases k with k | k <;> simp [t]
        · have : ∀ i : ι, (if k = Sum.inl i then (1 : 𝕜) else 0) *
              conj (if l = Sum.inl i then (1 : 𝕜) else 0) = 0 := by
            intro i
            by_cases h1 : k = Sum.inl i
            · have : l ≠ Sum.inl i := fun h2 => hkl (h1.trans h2.symm)
              simp [this]
            · simp [h1]
          simp only [this, Finset.sum_const_zero]
          refine Finset.sum_eq_zero fun i _ => ?_
          by_cases h1 : k = i
          · have h2 : l ≠ i := fun h2 => hkl (h1.trans h2.symm)
            simp [h2]
          · simp [h1]) z
    simpa using h
  have h3 : (fun i => t i • z i) = (1 / 2 : 𝕜) • (z + fun i => s i • z i) := by
    funext i
    rcases i with i | i
    · simp only [t, s, Sum.elim_inl, one_smul, Pi.smul_apply, Pi.add_apply]
      rw [← two_smul 𝕜, smul_smul]; norm_num
    · simp [t, s]
  rw [← h2, h3, gNorm, rNorm_smul]
  calc ‖(1 / 2 : 𝕜)‖ₑ * rNorm (gauss 𝕜) p (z + fun i => s i • z i)
      ≤ ‖(1 / 2 : 𝕜)‖ₑ * (rNorm (gauss 𝕜) p z + rNorm (gauss 𝕜) p z) := by
        gcongr
        exact (rNorm_add_le _ hp _ _).trans (by rw [show rNorm (gauss 𝕜) p (fun i => s i • z i) =
          rNorm (gauss 𝕜) p z from h1])
    _ = ‖(1 / 2 : 𝕜)‖ₑ * 2 * rNorm (gauss 𝕜) p z := by rw [← two_mul, mul_assoc]
    _ = gNorm 𝕜 p z := by rw [half_eNorm, one_mul, gNorm]

/-- **Matrix bound.** A matrix `W` with `‖W c‖ ≤ M ‖c‖` for the Euclidean norms acts on the
coefficients of Gaussian sums with norm at most `M`. -/
theorem gNorm_matrix_le (hp : 1 ≤ p) (W : ι → κ → 𝕜) {M : ℝ} (hM : 0 ≤ M)
    (hW : ∀ c : κ → 𝕜, ∑ i, ‖∑ j, W i j * c j‖ ^ 2 ≤ M ^ 2 * ∑ j, ‖c j‖ ^ 2) (y : κ → X) :
    gNorm 𝕜 p (fun i => ∑ j, W i j • y j) ≤ ENNReal.ofReal M * gNorm 𝕜 p y := by
  classical
  let V : Matrix ι κ 𝕜 := Matrix.of W
  have hmv : ∀ c : κ → 𝕜, star (V.mulVec c) ⬝ᵥ V.mulVec c =
      ((∑ i, ‖∑ j, W i j * c j‖ ^ 2 : ℝ) : 𝕜) := by
    intro c
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.star_apply, RCLike.star_def, RCLike.conj_mul]
    rfl
  have hcc : ∀ c : κ → 𝕜, star c ⬝ᵥ c = ((∑ j, ‖c j‖ ^ 2 : ℝ) : 𝕜) := by
    intro c
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.star_apply, RCLike.star_def, RCLike.conj_mul]
  let P : Matrix κ κ 𝕜 := ((M ^ 2 : ℝ) : 𝕜) • (1 : Matrix κ κ 𝕜) - V.conjTranspose * V
  have hP : P.PosSemidef := by
    refine .of_dotProduct_mulVec_nonneg ?_ fun c => ?_
    · refine Matrix.IsHermitian.sub ?_ (Matrix.isHermitian_conjTranspose_mul_self V)
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
        RCLike.star_def, RCLike.conj_ofReal]
    · have : star c ⬝ᵥ P.mulVec c = ((M ^ 2 * ∑ j, ‖c j‖ ^ 2 -
          ∑ i, ‖∑ j, W i j * c j‖ ^ 2 : ℝ) : 𝕜) := by
        rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
          dotProduct_smul, hcc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          ← Matrix.star_mulVec, hmv, smul_eq_mul]
        push_cast; ring
      rw [this]
      exact_mod_cast sub_nonneg.2 (hW c)
  obtain ⟨m, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.1 hP
  let D : Fin m → κ → 𝕜 := fun r k => conj (v r k)
  have hgram : ∀ k l : κ, ∑ s : ι ⊕ Fin m, Sum.elim (fun i => W i k) (fun r => D r k) s *
      conj (Sum.elim (fun i => W i l) (fun r => D r l) s) =
      ∑ i : κ, (if k = i then (M : 𝕜) else 0) * conj (if l = i then (M : 𝕜) else 0) := by
    intro k l
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    have h1 := congrFun (congrFun hv l) k
    simp only [P, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, RCLike.star_def, V, Matrix.of_apply, smul_eq_mul,
      Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.star_apply] at h1
    have h2 : ∑ i, W i k * conj (W i l) = ∑ i, conj (W i l) * W i k :=
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    have h3 : ∑ r, D r k * conj (D r l) = ∑ r, v r l * conj (v r k) :=
      Finset.sum_congr rfl fun i _ => by simp only [D, RCLike.conj_conj]; exact mul_comm _ _
    rw [h2, h3, ← h1]
    by_cases hkl : k = l
    · subst hkl
      simp [sq]
    · simp [hkl, Ne.symm hkl]
  have h := gNorm_eq_of_gram (p := p) (fun (k : κ) (s : ι ⊕ Fin m) =>
    Sum.elim (fun i => W i k) (fun r => D r k) s) (fun k i : κ => if k = i then (M : 𝕜) else 0)
    hgram y
  have h4 : (fun i : κ => ∑ k, (if k = i then (M : 𝕜) else 0) • y k) = (M : 𝕜) • y := by
    funext i; simp [ite_smul]
  rw [h4] at h
  have h5 := gNorm_inl_le (𝕜 := 𝕜) hp
    (fun s : ι ⊕ Fin m => ∑ k, Sum.elim (fun i => W i k) (fun r => D r k) s • y k)
  simp only [Sum.elim_inl] at h5
  refine h5.trans (h.le.trans (le_of_eq ?_))
  rw [gNorm, rNorm_smul, gNorm]
  congr 1
  rw [← ofReal_norm, RCLike.norm_ofReal, abs_of_nonneg hM]

/-- Selecting a subfamily does not increase the norm of a Gaussian sum. -/
theorem gNorm_comp_injective_le (hp : 1 ≤ p) {f : ι → κ} (hf : Function.Injective f) (x : κ → X) :
    gNorm 𝕜 p (fun i => x (f i)) ≤ gNorm 𝕜 p x := by
  classical
  have h := gNorm_matrix_le (𝕜 := 𝕜) hp (fun (i : ι) (j : κ) => if j = f i then (1 : 𝕜) else 0)
    zero_le_one (fun c => by
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        one_pow]
      rw [← Finset.sum_image (f := fun j => ‖c j‖ ^ 2) (s := Finset.univ) (g := f)
        fun a _ b _ h => hf h]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun _ _ _ => sq_nonneg _) x
  simpa using h

/-- Multiplication of the terms by scalars of modulus at most `r`. -/
theorem gNorm_smul_le (hp : 1 ≤ p) {c : ι → 𝕜} {r : ℝ} (hr : 0 ≤ r) (hc : ∀ i, ‖c i‖ ≤ r)
    (x : ι → X) : gNorm 𝕜 p (fun i => c i • x i) ≤ ENNReal.ofReal r * gNorm 𝕜 p x := by
  classical
  have h := gNorm_matrix_le (𝕜 := 𝕜) hp (fun i j : ι => if i = j then c i else 0) hr
    (fun a => by
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_mul, mul_pow]
      gcongr
      exact hc i) x
  simpa using h

theorem integral_sq_gaussianReal : ∫ x, x ^ 2 ∂gaussianReal 0 1 = 1 := by
  have hv := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_of_integral_eq_zero aemeasurable_id' (by simp)] at hv
  simpa using hv

theorem norm_gaussCoord_sq (z : ℝ × ℝ) : ‖gaussCoord 𝕜 z‖ ^ 2 =
    (scalarDim 𝕜)⁻¹ * (z.1 ^ 2 + ‖(RCLike.I : 𝕜)‖ ^ 2 * z.2 ^ 2) := by
  have hd := scalarDim_pos 𝕜
  rw [gaussCoord_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hd.le]
  congr 1
  rcases RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜) with h | h
  · simp [h]
  · have h0 : RCLike.re (RCLike.I : 𝕜) = 0 := RCLike.I_re
    have h1 : ‖(RCLike.I : 𝕜)‖ ^ 2 = 1 := by rw [RCLike.norm_sq_eq_def, h0, h]; norm_num
    rw [h1, RCLike.norm_sq_eq_def]
    simp [h]
    ring

theorem memLp_gauss : MemLp (id : 𝕜 → 𝕜) 2 (gauss 𝕜) := by
  rw [gauss, memLp_map_measure_iff aestronglyMeasurable_id
    (gaussCoord 𝕜).continuous.aemeasurable]
  have h1 : MemLp (fun z : ℝ × ℝ => z.1) 2 ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    (memLp_id_gaussianReal 2).comp_measurePreserving measurePreserving_fst
  have h2 : MemLp (fun z : ℝ × ℝ => z.2) 2 ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    (memLp_id_gaussianReal 2).comp_measurePreserving measurePreserving_snd
  have h3 := (((ContinuousLinearMap.id ℝ ℝ).smulRight (1 : 𝕜)).comp_memLp' h1).add
    (((ContinuousLinearMap.id ℝ ℝ).smulRight (RCLike.I : 𝕜)).comp_memLp' h2)
  have h4 := h3.const_smul (Real.sqrt (scalarDim 𝕜))⁻¹
  convert h4 using 1
  funext z
  simp [gaussCoord]

/-- The normalisation `E |g|² = 1`. -/
theorem integral_norm_sq_gauss : ∫ z, ‖z‖ ^ 2 ∂gauss 𝕜 = 1 := by
  have hd := scalarDim_pos 𝕜
  rw [gauss, integral_map (gaussCoord 𝕜).continuous.aemeasurable (by fun_prop)]
  simp only [norm_gaussCoord_sq]
  have hi : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 2).integrable_sq
  have h1 : Integrable (fun z : ℝ × ℝ => z.1 ^ 2) ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    hi.comp_fst _
  have h2 : Integrable (fun z : ℝ × ℝ => z.2 ^ 2) ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    hi.comp_snd _
  rw [integral_const_mul, integral_add h1 (h2.const_mul _), integral_const_mul]
  have e1 : ∫ z : ℝ × ℝ, z.1 ^ 2 ∂(gaussianReal 0 1).prod (gaussianReal 0 1) = 1 := by
    rw [integral_fun_fst (f := fun x : ℝ => x ^ 2), integral_sq_gaussianReal]; simp
  have e2 : ∫ z : ℝ × ℝ, z.2 ^ 2 ∂(gaussianReal 0 1).prod (gaussianReal 0 1) = 1 := by
    rw [integral_fun_snd (f := fun x : ℝ => x ^ 2), integral_sq_gaussianReal]; simp
  rw [e1, e2, mul_one, ← scalarDim, inv_mul_cancel₀ hd.ne']

theorem lintegral_sq_gauss : ∫⁻ z, ‖z‖ₑ ^ 2 ∂gauss 𝕜 = 1 := by
  have h3 : ∀ z : 𝕜, ‖z‖ₑ ^ 2 = ENNReal.ofReal (‖z‖ ^ 2) := by
    intro z; rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  simp only [h3]
  have h2 : Integrable (fun z : 𝕜 => ‖z‖ ^ 2) (gauss 𝕜) :=
    (memLp_gauss (𝕜 := 𝕜)).integrable_norm_pow two_ne_zero
  rw [← ofReal_integral_eq_lintegral_ofReal h2 (Eventually.of_forall fun x => sq_nonneg _),
    integral_norm_sq_gauss, ENNReal.ofReal_one]

theorem eLpNorm_two_sq {α E : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E]
    {f : α → E} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  have h := eLpNorm_eq_lintegral_rpow_eNorm_toReal (μ := μ) (f := f)
    two_ne_zero ENNReal.ofNat_ne_top hf
  rw [h, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

theorem sq_inj_ennreal {a b : ℝ≥0∞} (h : a ^ 2 = b ^ 2) : a = b :=
  (ENNReal.pow_right_strictMono two_ne_zero).injective h

theorem eLpNorm_gauss_two : eLpNorm (id : 𝕜 → 𝕜) 2 (gauss 𝕜) = 1 := by
  refine sq_inj_ennreal ?_
  rw [eLpNorm_two_sq aestronglyMeasurable_id]
  simpa using lintegral_sq_gauss (𝕜 := 𝕜)

theorem gNorm_ne_top (x : ι → X) : gNorm 𝕜 2 x ≠ ⊤ := rNorm_ne_top _ memLp_gauss x

theorem gNorm_two_sq (x : ι → X) : gNorm 𝕜 2 x ^ 2 =
    ∫⁻ g, ‖∑ i, g i • x i‖ₑ ^ 2 ∂Measure.pi fun _ : ι => gauss 𝕜 :=
  eLpNorm_two_sq (continuous_rSum 𝕜 x).aestronglyMeasurable

theorem gNorm_unique [Unique ι] (x : ι → X) : gNorm 𝕜 2 x = ‖x default‖ₑ := by
  rw [gNorm, rNorm_unique, eLpNorm_gauss_two, one_mul]

theorem gNorm_le_add_sum (x y : ι → X) :
    gNorm 𝕜 2 x ≤ gNorm 𝕜 2 y + ∑ i, ‖x i - y i‖ₑ := by
  have h : x = y + (x - y) := by simp
  conv_lhs => rw [h]
  refine (rNorm_add_le _ (by norm_num) _ _).trans (add_le_add le_rfl ?_)
  have := rNorm_le_sum (gauss 𝕜) (p := 2) (by norm_num) (x - y)
  rwa [eLpNorm_gauss_two, one_mul] at this

/-- Scalar Gaussian sums. -/
theorem gNorm_scalar_sq (a : ι → 𝕜) : gNorm 𝕜 2 a ^ 2 = ∑ i, ‖a i‖ₑ ^ 2 := by
  have h0 : 0 ≤ ∑ i, ‖a i‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h := gNorm_eq_of_gram (p := 2) (fun (_ : Unit) (i : ι) => a i)
    (fun _ _ : Unit => ((Real.sqrt (∑ i, ‖a i‖ ^ 2) : ℝ) : 𝕜)) (by
      intro k l
      simp only [Finset.univ_unique, Finset.sum_singleton, RCLike.mul_conj, RCLike.norm_ofReal,
        abs_of_nonneg (Real.sqrt_nonneg _)]
      rw [← RCLike.ofReal_pow, Real.sq_sqrt h0]
      push_cast; rfl) (fun _ => (1 : 𝕜))
  have e1 : (fun i => ∑ _k : Unit, a i • (1 : 𝕜)) = a := by funext i; simp
  rw [e1] at h
  rw [h, gNorm_unique (𝕜 := 𝕜) (fun _ : Unit =>
    ∑ _k : Unit, ((Real.sqrt (∑ i, ‖a i‖ ^ 2) : ℝ) : 𝕜) • (1 : 𝕜))]
  simp only [Finset.univ_unique, Finset.sum_singleton, smul_eq_mul, mul_one]
  rw [← ofReal_norm, RCLike.norm_ofReal, abs_of_nonneg (Real.sqrt_nonneg _),
    ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt h0,
    ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]

/-- In a Hilbert space the Gaussian norm is the `ℓ²` norm of the coefficients. -/
theorem gNorm_hilbert_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] (x : ι → E) :
    gNorm 𝕜 2 x ^ 2 = ∑ i, ‖x i‖ₑ ^ 2 := by
  classical
  let V : Submodule 𝕜 E := Submodule.span 𝕜 (Set.range x)
  haveI : FiniteDimensional 𝕜 V := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range x)
  let y : ι → V := fun i => ⟨x i, Submodule.subset_span ⟨i, rfl⟩⟩
  let b := stdOrthonormalBasis 𝕜 V
  have hn : ∀ v : V, ‖v‖ₑ ^ 2 = ∑ k, ‖b.repr v k‖ₑ ^ 2 := by
    intro v
    have h1 : ‖v‖ ^ 2 = ∑ k, ‖b.repr v k‖ ^ 2 := by
      rw [← b.repr.norm_map v, EuclideanSpace.norm_sq_eq]
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), h1,
      ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  have h1 : ∀ g : ι → 𝕜, ‖∑ i, g i • x i‖ₑ ^ 2 = ∑ k, ‖∑ i, g i • b.repr (y i) k‖ₑ ^ 2 := by
    intro g
    have e : ∑ i, g i • x i = ((∑ i, g i • y i : V) : E) := by simp [y]
    have e2 : ‖((∑ i, g i • y i : V) : E)‖ₑ = ‖(∑ i, g i • y i : V)‖ₑ := by
      rw [← ofReal_norm, ← ofReal_norm]; rfl
    rw [e, e2, hn]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 2
    simp [map_sum, _root_.sum_apply]
  rw [gNorm_two_sq]
  simp only [h1]
  rw [lintegral_finsetSum _ fun k _ => by fun_prop]
  have h2 : ∀ k, ∫⁻ g : ι → 𝕜, ‖∑ i, g i • b.repr (y i) k‖ₑ ^ 2 ∂Measure.pi (fun _ => gauss 𝕜) =
      ∑ i, ‖b.repr (y i) k‖ₑ ^ 2 := fun k => by
    rw [← gNorm_scalar_sq (𝕜 := 𝕜) fun i => b.repr (y i) k, gNorm_two_sq]
  simp only [h2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hn (y i), ← ofReal_norm, ← ofReal_norm]; rfl

end gaussian

end GammaKaltonWeis
