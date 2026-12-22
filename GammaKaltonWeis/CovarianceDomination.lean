import GammaKaltonWeis.RandomSums

/-!
# The Gaussian norm of an operator, covariance domination and the ideal property

For an operator `T` from an inner product space `H` into a normed space `X`, `gammaNorm 𝕜 T` is the
supremum of the `L²` norms of `∑ g_i T e_i` over all finite orthonormal systems `(e_i)` of `H`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ComplexConjugate InnerProductSpace

namespace GammaKaltonWeis

variable {𝕜 : Type*} [RCLike 𝕜] {ι κ : Type*} [Fintype ι] [Fintype κ]
  {H H₀ H₁ H₂ : Type*}
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedAddCommGroup H₀] [InnerProductSpace 𝕜 H₀]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂]
  {X Y : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- The Gaussian norm of an operator, with values in `[0, ∞]`. -/
noncomputable def gammaNorm (T : H →L[𝕜] X) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (e : Fin n → H) (_ : Orthonormal 𝕜 e), gNorm 𝕜 2 fun i => T (e i)

theorem gNorm_le_gammaNorm (T : H →L[𝕜] X) {e : ι → H} (he : Orthonormal 𝕜 e) :
    gNorm 𝕜 2 (fun i => T (e i)) ≤ gammaNorm T := by
  let f := (Fintype.equivFin ι).symm
  rw [gNorm, ← rNorm_reindex (gauss 𝕜) f fun i => T (e i)]
  exact le_iSup_of_le _ (le_iSup_of_le (fun i => e (f i))
    (le_iSup_of_le (he.comp f f.injective) le_rfl))

theorem gammaNorm_le {T : H →L[𝕜] X} {C : ℝ≥0∞}
    (h : ∀ (n : ℕ) (e : Fin n → H), Orthonormal 𝕜 e → gNorm 𝕜 2 (fun i => T (e i)) ≤ C) :
    gammaNorm T ≤ C := iSup_le fun n => iSup_le fun e => iSup_le fun he => h n e he

/-- The norm of a linear combination of orthonormal vectors. -/
theorem norm_sq_sum_orthonormal {e : ι → H} (he : Orthonormal 𝕜 e) (c : ι → 𝕜) :
    ‖∑ i, c i • e i‖ ^ 2 = ∑ i, ‖c i‖ ^ 2 := by
  have h := he.inner_sum c c Finset.univ
  rw [inner_self_eq_norm_sq_to_K] at h
  have h2 : ((‖∑ i, c i • e i‖ ^ 2 : ℝ) : 𝕜) = ((∑ i, ‖c i‖ ^ 2 : ℝ) : 𝕜) := by
    push_cast
    rw [h]
    exact Finset.sum_congr rfl fun i _ => by rw [RCLike.conj_mul]
  exact_mod_cast h2

/-- Duality between synthesis and analysis for a finite family of vectors. -/
theorem sum_norm_inner_sq_le {w : ι → H} {M : ℝ}
    (hw : ∀ c : ι → 𝕜, ‖∑ i, c i • w i‖ ^ 2 ≤ M ^ 2 * ∑ i, ‖c i‖ ^ 2) (u : H) :
    ∑ i, ‖⟪u, w i⟫_𝕜‖ ^ 2 ≤ M ^ 2 * ‖u‖ ^ 2 := by
  set s : ℝ := ∑ i, ‖⟪u, w i⟫_𝕜‖ ^ 2 with hs
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun i _ => sq_nonneg _
  set v : H := ∑ i, ⟪w i, u⟫_𝕜 • w i with hv
  have h1 : ⟪u, v⟫_𝕜 = (s : 𝕜) := by
    rw [hv, inner_sum, hs]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_smul_right, ← inner_conj_symm (w i) u, RCLike.conj_mul]
  have h2 : ‖v‖ ^ 2 ≤ M ^ 2 * s := by
    refine (hw _).trans (le_of_eq ?_)
    rw [hs]; congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [norm_inner_symm]
  have h3 : s ≤ ‖u‖ * ‖v‖ := by
    have h := norm_inner_le_norm (𝕜 := 𝕜) u v
    rwa [h1, RCLike.norm_ofReal, abs_of_nonneg hs0] at h
  by_cases hz : s = 0
  · rw [hz]; positivity
  have hpos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hz)
  have h4 : s ^ 2 ≤ ‖u‖ ^ 2 * (M ^ 2 * s) := by
    calc s ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 := by gcongr
      _ = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by ring
      _ ≤ _ := by gcongr
  nlinarith

/-- The matrix `(⟪b_j, w_i⟫)`, with `b` orthonormal and `w` as above, has norm at most `M`. -/
theorem sum_inner_matrix_le {b : κ → H} (hb : Orthonormal 𝕜 b) {w : ι → H} {M : ℝ}
    (hw : ∀ c : ι → 𝕜, ‖∑ i, c i • w i‖ ^ 2 ≤ M ^ 2 * ∑ i, ‖c i‖ ^ 2) (c : κ → 𝕜) :
    ∑ i, ‖∑ j, ⟪b j, w i⟫_𝕜 * c j‖ ^ 2 ≤ M ^ 2 * ∑ j, ‖c j‖ ^ 2 := by
  have h2 : ∀ i, ∑ j, ⟪b j, w i⟫_𝕜 * c j = ⟪∑ j, conj (c j) • b j, w i⟫_𝕜 := by
    intro i
    rw [sum_inner]
    exact Finset.sum_congr rfl fun j _ => by rw [inner_smul_left, RCLike.conj_conj, mul_comm]
  simp only [h2]
  refine (sum_norm_inner_sq_le hw _).trans (le_of_eq ?_)
  rw [norm_sq_sum_orthonormal hb]
  simp

/-- If the vectors `w_i` are combinations of the orthonormal vectors `b_j`, the Gaussian sum with
terms `T w_i` is controlled by the one with terms `T b_j`. -/
theorem gNorm_apply_le_of_orthonormal (T : H →L[𝕜] X) {b : κ → H} (hb : Orthonormal 𝕜 b)
    {w : ι → H} (hwb : ∀ i, w i = ∑ j, ⟪b j, w i⟫_𝕜 • b j) {M : ℝ} (hM : 0 ≤ M)
    (hw : ∀ c : ι → 𝕜, ‖∑ i, c i • w i‖ ^ 2 ≤ M ^ 2 * ∑ i, ‖c i‖ ^ 2) :
    gNorm 𝕜 2 (fun i => T (w i)) ≤ ENNReal.ofReal M * gNorm 𝕜 2 fun j => T (b j) := by
  have h1 : (fun i => T (w i)) = fun i => ∑ j, ⟪b j, w i⟫_𝕜 • T (b j) := by
    funext i
    conv_lhs => rw [hwb i]
    simp [map_sum]
  rw [h1]
  exact gNorm_matrix_le (by norm_num) (fun i j => ⟪b j, w i⟫_𝕜) hM (sum_inner_matrix_le hb hw) _

/-- The Gaussian sum with terms `T w_i` for a family `w` whose synthesis operator has norm at
most `M`. -/
theorem gNorm_apply_le (T : H →L[𝕜] X) {w : ι → H} {M : ℝ} (hM : 0 ≤ M)
    (hw : ∀ c : ι → 𝕜, ‖∑ i, c i • w i‖ ^ 2 ≤ M ^ 2 * ∑ i, ‖c i‖ ^ 2) :
    gNorm 𝕜 2 (fun i => T (w i)) ≤ ENNReal.ofReal M * gammaNorm T := by
  let V : Submodule 𝕜 H := Submodule.span 𝕜 (Set.range w)
  haveI : FiniteDimensional 𝕜 V := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range w)
  let b := stdOrthonormalBasis 𝕜 V
  have hb : Orthonormal 𝕜 fun j => (b j : H) := b.orthonormal.comp_linearIsometry V.subtypeₗᵢ
  refine (gNorm_apply_le_of_orthonormal T hb (fun i => ?_) hM hw).trans
    (by gcongr; exact gNorm_le_gammaNorm T hb)
  have h := congrArg Subtype.val (b.sum_repr ⟨w i, Submodule.subset_span ⟨i, rfl⟩⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul, b.repr_apply_apply, Submodule.coe_inner] at h
  exact h.symm

/-- **Right ideal property.** -/
theorem gammaNorm_comp_right_le (T : H₁ →L[𝕜] X) (A : H₀ →L[𝕜] H₁) :
    gammaNorm (T.comp A) ≤ gammaNorm T * ‖A‖ₑ := by
  refine gammaNorm_le fun n e he => ?_
  have h := gNorm_apply_le T (w := fun i => A (e i)) (norm_nonneg A) fun c => by
    have h1 : ∑ i, c i • A (e i) = A (∑ i, c i • e i) := by simp [map_sum]
    rw [h1, ← norm_sq_sum_orthonormal he, ← mul_pow]
    gcongr
    exact A.le_opNorm _
  rw [ofReal_norm, mul_comm] at h
  exact h

/-- **Left ideal property.** -/
theorem gammaNorm_comp_left_le (B : X →L[𝕜] Y) (T : H →L[𝕜] X) :
    gammaNorm (B.comp T) ≤ ‖B‖ₑ * gammaNorm T :=
  gammaNorm_le fun n e he => (rNorm_comp_le (gauss 𝕜) B fun i => T (e i)).trans
    (by gcongr; exact gNorm_le_gammaNorm T he)

/-- **Two-sided ideal property.** -/
theorem gammaNorm_ideal (B : X →L[𝕜] Y) (T : H₁ →L[𝕜] X) (A : H₀ →L[𝕜] H₁) :
    gammaNorm (B.comp (T.comp A)) ≤ ‖B‖ₑ * gammaNorm T * ‖A‖ₑ := by
  refine (gammaNorm_comp_left_le B _).trans ?_
  rw [mul_assoc]
  gcongr
  exact gammaNorm_comp_right_le T A

theorem eNorm_le_gammaNorm (T : H →L[𝕜] X) (h : H) : ‖T h‖ₑ ≤ gammaNorm T * ‖h‖ₑ := by
  have h1 := gNorm_apply_le T (w := fun _ : Unit => h) (norm_nonneg h) fun c => by
    simp [norm_smul, mul_pow, mul_comm]
  rw [gNorm_unique, ofReal_norm, mul_comm] at h1
  exact h1

section factorisation

variable [CompleteSpace H₂]

/-- A Hilbert space is reflexive. -/
theorem exists_eval_eq (g : StrongDual 𝕜 (StrongDual 𝕜 H₂)) :
    ∃ w : H₂, (∀ φ, g φ = φ w) ∧ ‖w‖ ≤ ‖g‖ := by
  let ψ : StrongDual 𝕜 H₂ := LinearMap.mkContinuous
    { toFun := fun h => conj (g (InnerProductSpace.toDual 𝕜 H₂ h))
      map_add' := fun a b => by simp [map_add]
      map_smul' := fun c a => by simp [map_smulₛₗ] } ‖g‖ (fun h => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, RCLike.norm_conj]
        exact (g.le_opNorm _).trans (by rw [LinearIsometryEquiv.norm_map]))
  obtain ⟨w, hwψ⟩ : ∃ w, w = (InnerProductSpace.toDual 𝕜 H₂).symm ψ := ⟨_, rfl⟩
  have h1 : ∀ φ, g φ = φ w := by
    intro φ
    obtain ⟨h, rfl⟩ := (InnerProductSpace.toDual 𝕜 H₂).surjective φ
    have h2 : ⟪w, h⟫_𝕜 = conj (g (InnerProductSpace.toDual 𝕜 H₂ h)) := by
      rw [hwψ]; exact InnerProductSpace.toDual_symm_apply
    rw [InnerProductSpace.toDual_apply_apply, ← inner_conj_symm, h2, RCLike.conj_conj]
  refine ⟨w, h1, ?_⟩
  have h2 : ‖w‖ ^ 2 ≤ ‖g‖ * ‖w‖ := by
    have h3 := g.le_opNorm (InnerProductSpace.toDual 𝕜 H₂ w)
    rw [h1, InnerProductSpace.toDual_apply_apply, inner_self_eq_norm_sq_to_K,
      LinearIsometryEquiv.norm_map] at h3
    have h4 : ‖((‖w‖ : 𝕜)) ^ 2‖ = ‖w‖ ^ 2 := by
      rw [norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
    rwa [h4] at h3
  by_cases hw : ‖w‖ = 0
  · rw [hw]; exact norm_nonneg _
  · have : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hw)
    nlinarith

theorem exists_preimage {S : H₁ →L[𝕜] X} {T : H₂ →L[𝕜] X} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ φ : StrongDual 𝕜 X, ‖φ.comp S‖ ≤ M * ‖φ.comp T‖) (a : H₁) :
    ∃ w : H₂, T w = S a ∧ ‖w‖ ≤ M * ‖a‖ := by
  let P : StrongDual 𝕜 X →ₗ[𝕜] StrongDual 𝕜 H₂ :=
    { toFun := fun φ => φ.comp T
      map_add' := fun a b => ContinuousLinearMap.add_comp a b T
      map_smul' := fun c a => ContinuousLinearMap.smul_comp c a T }
  have wd : ∀ φ : StrongDual 𝕜 X, ‖φ (S a)‖ ≤ M * ‖a‖ * ‖P φ‖ := by
    intro φ
    calc ‖φ (S a)‖ = ‖(φ.comp S) a‖ := rfl
      _ ≤ ‖φ.comp S‖ * ‖a‖ := (φ.comp S).le_opNorm a
      _ ≤ M * ‖φ.comp T‖ * ‖a‖ := by gcongr; exact h φ
      _ = M * ‖a‖ * ‖P φ‖ := by simp only [P, LinearMap.coe_mk, AddHom.coe_mk]; ring
  have wd2 : ∀ φ φ' : StrongDual 𝕜 X, P φ = P φ' → φ (S a) = φ' (S a) := by
    intro φ φ' he
    have := wd (φ - φ')
    rw [map_sub, he, sub_self, norm_zero, mul_zero] at this
    have h0 := norm_le_zero_iff.1 this
    rwa [ContinuousLinearMap.sub_apply, sub_eq_zero] at h0
  let p : Submodule 𝕜 (StrongDual 𝕜 H₂) := LinearMap.range P
  have hc : ∀ μ : p, ∃ φ, P φ = μ := fun μ => μ.2
  choose q hq using hc
  let f : StrongDual 𝕜 p := LinearMap.mkContinuous
    { toFun := fun μ => q μ (S a)
      map_add' := fun μ ν => by
        have : P (q (μ + ν)) = P (q μ + q ν) := by rw [map_add, hq, hq, hq]; rfl
        rw [wd2 _ _ this]; rfl
      map_smul' := fun c μ => by
        have : P (q (c • μ)) = P (c • q μ) := by rw [map_smul, hq, hq]; rfl
        rw [wd2 _ _ this]; rfl } (M * ‖a‖) (fun μ => by
        have := wd (q μ)
        rwa [hq] at this)
  obtain ⟨g, hg, hgn⟩ := exists_extension_norm_eq p f
  obtain ⟨w, hw, hwn⟩ := exists_eval_eq g
  refine ⟨w, ?_, hwn.trans (hgn.le.trans (LinearMap.mkContinuous_norm_le _ (by positivity) _))⟩
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := 𝕜)).2 fun φ => ?_
  have h1 : φ (T w) = g (P φ) := (hw (P φ)).symm
  have h2 : g (P φ) = f ⟨P φ, φ, rfl⟩ := hg ⟨P φ, φ, rfl⟩
  rw [h1, h2]
  exact wd2 _ _ (hq ⟨P φ, φ, rfl⟩)

/-- **Factorisation.** If `‖S* φ‖ ≤ M ‖T* φ‖` for all functionals `φ`, then `S = T V` with an
operator `V` of norm at most `M`. No restriction on the kernels or ranges is needed. -/
theorem exists_factorisation {S : H₁ →L[𝕜] X} {T : H₂ →L[𝕜] X} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ φ : StrongDual 𝕜 X, ‖φ.comp S‖ ≤ M * ‖φ.comp T‖) :
    ∃ V : H₁ →L[𝕜] H₂, ‖V‖ ≤ M ∧ S = T.comp V := by
  let K : Submodule 𝕜 H₂ := LinearMap.ker (T : H₂ →ₗ[𝕜] X)
  haveI : CompleteSpace K := T.isClosed_ker.completeSpace_coe
  have h1 : ∀ a : H₁, ∃ w : H₂, w ∈ Kᗮ ∧ T w = S a ∧ ‖w‖ ≤ M * ‖a‖ := by
    intro a
    obtain ⟨w, hw, hwn⟩ := exists_preimage hM h a
    refine ⟨Kᗮ.starProjection w, Submodule.starProjection_apply_mem _ _, ?_,
      (Submodule.norm_starProjection_apply_le _ _).trans hwn⟩
    have h2 : w - Kᗮ.starProjection w ∈ K := by
      have := K.starProjection_add_starProjection_orthogonal w
      have h3 : w - Kᗮ.starProjection w = K.starProjection w := by
        rw [sub_eq_iff_eq_add]; exact this.symm
      rw [h3]; exact Submodule.starProjection_apply_mem _ _
    have h3 : T (w - Kᗮ.starProjection w) = 0 := h2
    rw [map_sub, sub_eq_zero] at h3
    rw [← h3, hw]
  choose v hv1 hv2 hv3 using h1
  have uniq : ∀ a b : H₂, a ∈ Kᗮ → b ∈ Kᗮ → T a = T b → a = b := by
    intro a b ha hb hab
    have h2 : a - b ∈ K := by
      change T (a - b) = 0
      rw [map_sub, hab, sub_self]
    have h3 : a - b ∈ Kᗮ := Kᗮ.sub_mem ha hb
    have h4 : ⟪a - b, a - b⟫_𝕜 = 0 := (Submodule.mem_orthogonal K _).1 h3 _ h2
    exact sub_eq_zero.1 (inner_self_eq_zero.1 h4)
  let V : H₁ →L[𝕜] H₂ := LinearMap.mkContinuous
    { toFun := v
      map_add' := fun a b => uniq _ _ (hv1 _) (Kᗮ.add_mem (hv1 _) (hv1 _)) (by
        rw [map_add, hv2, hv2, hv2, map_add])
      map_smul' := fun c a => uniq _ _ (hv1 _) (Kᗮ.smul_mem _ (hv1 _)) (by
        rw [RingHom.id_apply, map_smul, hv2, hv2, map_smul]) } M hv3
  exact ⟨V, LinearMap.mkContinuous_norm_le _ hM _, ContinuousLinearMap.ext fun a => (hv2 a).symm⟩

/-- **Covariance domination.** Let `S : H₁ → X` and `T : H₂ → X` satisfy
`‖S* φ‖ ≤ M ‖T* φ‖` for all functionals `φ`. Then the Gaussian norm of `S` is at most `M` times
that of `T`. -/
theorem covariance_domination {S : H₁ →L[𝕜] X} {T : H₂ →L[𝕜] X} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ φ : StrongDual 𝕜 X, ‖φ.comp S‖ ≤ M * ‖φ.comp T‖) :
    gammaNorm S ≤ ENNReal.ofReal M * gammaNorm T := by
  obtain ⟨V, hV, rfl⟩ := exists_factorisation hM h
  refine (gammaNorm_comp_right_le T V).trans ?_
  rw [mul_comm]
  gcongr
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal hV

end factorisation

/-- The operator `c ↦ ∑ c_i x_i` on `𝕜^ι` with the Euclidean norm. -/
noncomputable def synthesis (𝕜 : Type*) [RCLike 𝕜] {ι X : Type*} [Fintype ι]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (x : ι → X) : EuclideanSpace 𝕜 ι →L[𝕜] X :=
  ∑ i, (EuclideanSpace.proj i : EuclideanSpace 𝕜 ι →L[𝕜] 𝕜).smulRight (x i)

theorem synthesis_apply (x : ι → X) (c : EuclideanSpace 𝕜 ι) :
    synthesis 𝕜 x c = ∑ i, c i • x i := by
  simp [synthesis, _root_.sum_apply]

theorem synthesis_single [DecidableEq ι] (x : ι → X) (i : ι) :
    synthesis 𝕜 x (EuclideanSpace.single i 1) = x i := by
  simp [synthesis_apply, ite_smul, Pi.single_apply]

/-- For a finite orthonormal basis `b` of `H` the Gaussian norm of `T` is the norm of
`∑ g_i T b_i`; in particular the latter does not depend on the basis. -/
theorem gammaNorm_eq_basis (b : OrthonormalBasis ι 𝕜 H) (T : H →L[𝕜] X) :
    gammaNorm T = gNorm 𝕜 2 fun i => T (b i) := by
  refine le_antisymm (gammaNorm_le fun n e he => ?_) (gNorm_le_gammaNorm T b.orthonormal)
  have h := gNorm_apply_le_of_orthonormal T b.orthonormal (w := e)
    (fun i => by
      conv_lhs => rw [← b.sum_repr (e i)]
      simp only [b.repr_apply_apply]) zero_le_one
    (fun c => by rw [norm_sq_sum_orthonormal he]; simp)
  simpa using h

theorem gNorm_basis_eq (b : OrthonormalBasis ι 𝕜 H) (b' : OrthonormalBasis κ 𝕜 H)
    (T : H →L[𝕜] X) : gNorm 𝕜 2 (fun i => T (b i)) = gNorm 𝕜 2 fun i => T (b' i) := by
  rw [← gammaNorm_eq_basis b T, gammaNorm_eq_basis b' T]

theorem gammaNorm_synthesis (x : ι → X) : gammaNorm (synthesis 𝕜 x) = gNorm 𝕜 2 x := by
  classical
  rw [gammaNorm_eq_basis (EuclideanSpace.basisFun ι 𝕜)]
  congr 1; funext i
  rw [EuclideanSpace.basisFun_apply, synthesis_single]

theorem norm_comp_synthesis_sq (φ : StrongDual 𝕜 X) (x : ι → X) :
    ‖φ.comp (synthesis 𝕜 x)‖ ^ 2 = ∑ i, ‖φ (x i)‖ ^ 2 := by
  let v : EuclideanSpace 𝕜 ι := WithLp.toLp 2 fun i => conj (φ (x i))
  have h : φ.comp (synthesis 𝕜 x) = InnerProductSpace.toDual 𝕜 _ v := by
    ext c
    rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, ContinuousLinearMap.comp_apply,
      synthesis_apply, map_sum]
    exact Finset.sum_congr rfl fun i _ => by simp [v]
  rw [h, LinearIsometryEquiv.norm_map, EuclideanSpace.norm_sq_eq]
  simp [v]

/-- **Covariance domination for finite Gaussian sums**, for every exponent `1 ≤ p`. -/
theorem gNorm_covariance_domination {p : ℝ≥0∞} (hp : 1 ≤ p) {x : ι → X} {y : κ → X} {M : ℝ}
    (hM : 0 ≤ M)
    (h : ∀ φ : StrongDual 𝕜 X, ∑ i, ‖φ (x i)‖ ^ 2 ≤ M ^ 2 * ∑ j, ‖φ (y j)‖ ^ 2) :
    gNorm 𝕜 p x ≤ ENNReal.ofReal M * gNorm 𝕜 p y := by
  classical
  obtain ⟨V, hV, hS⟩ := exists_factorisation (S := synthesis 𝕜 x) (T := synthesis 𝕜 y) hM
    fun φ => by
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      rw [mul_pow, norm_comp_synthesis_sq, norm_comp_synthesis_sq]
      exact h φ
  let w : ι → EuclideanSpace 𝕜 κ := fun i => V (EuclideanSpace.single i 1)
  have h1 : x = fun i => ∑ j, w i j • y j := by
    funext i
    rw [← synthesis_apply, ← synthesis_single (𝕜 := 𝕜) x i, hS]; rfl
  have hw : ∀ c : ι → 𝕜, ‖∑ i, c i • w i‖ ^ 2 ≤ M ^ 2 * ∑ i, ‖c i‖ ^ 2 := by
    intro c
    have h2 : ∑ i, c i • w i = V (∑ i, c i • EuclideanSpace.single i (1 : 𝕜)) := by
      simp [w, map_sum]
    have h3 : ‖∑ i, c i • EuclideanSpace.single i (1 : 𝕜)‖ ^ 2 = ∑ i, ‖c i‖ ^ 2 :=
      norm_sq_sum_orthonormal (EuclideanSpace.orthonormal_single (𝕜 := 𝕜) (ι := ι)) c
    rw [h2, ← h3, ← mul_pow]
    gcongr
    exact (V.le_opNorm _).trans (by gcongr)
  rw [h1]
  refine gNorm_matrix_le hp (fun i j => w i j) hM (fun c => ?_) y
  have h4 := sum_norm_inner_sq_le hw (WithLp.toLp 2 fun j => conj (c j) : EuclideanSpace 𝕜 κ)
  refine le_trans (le_of_eq ?_) (h4.trans (le_of_eq ?_))
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [PiLp.inner_apply]
    simp
  · rw [EuclideanSpace.norm_sq_eq]; simp

/-- Equality of the covariances implies equality of the norms. -/
theorem gNorm_eq_of_covariance_eq {p : ℝ≥0∞} (hp : 1 ≤ p) {x : ι → X} {y : κ → X}
    (h : ∀ φ : StrongDual 𝕜 X, ∑ i, ‖φ (x i)‖ ^ 2 = ∑ j, ‖φ (y j)‖ ^ 2) :
    gNorm 𝕜 p x = gNorm 𝕜 p y := by
  refine le_antisymm ?_ ?_
  · simpa using gNorm_covariance_domination hp zero_le_one fun φ => by rw [h φ]; simp
  · simpa using gNorm_covariance_domination hp zero_le_one fun φ => by rw [← h φ]; simp

/-- For a Hilbert basis `b` of `H` the Gaussian norm is the supremum over the finite subsets of the
basis. -/
theorem gammaNorm_eq_iSup_hilbertBasis {τ : Type*} (b : HilbertBasis τ 𝕜 H) (T : H →L[𝕜] X) :
    gammaNorm T = ⨆ s : Finset τ, gNorm 𝕜 2 fun i : s => T (b i) := by
  classical
  have hbs : ∀ s : Finset τ, Orthonormal 𝕜 fun i : s => b i := fun s =>
    b.orthonormal.comp _ Subtype.val_injective
  refine le_antisymm (gammaNorm_le fun n e he => ?_)
    (iSup_le fun s => gNorm_le_gammaNorm T (hbs s))
  let P : Finset τ → H → H := fun s u => ∑ j ∈ s, ⟪b j, u⟫_𝕜 • b j
  have hP : ∀ u, Tendsto (fun s => P s u) atTop (𝓝 u) := by
    intro u
    have h := b.hasSum_repr u
    simp only [b.repr_apply_apply, HasSum, SummationFilter.unconditional_filter] at h
    exact h
  have hcoe : ∀ (s : Finset τ) u, P s u = ∑ j : s, ⟪b j, u⟫_𝕜 • b j := fun s u =>
    (Finset.sum_coe_sort s fun j => ⟪b j, u⟫_𝕜 • b j).symm
  have h1 : ∀ s, gNorm 𝕜 2 (fun i => T (P s (e i))) ≤ ⨆ s : Finset τ, gNorm 𝕜 2 fun i : s => T (b i) := by
    intro s
    have h := gNorm_apply_le_of_orthonormal T (hbs s) (w := fun i => P s (e i)) (fun i => by
        conv_lhs => rw [hcoe]
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 1
        rw [hcoe, inner_sum]
        have : ∀ k : s, ⟪b j, ⟪b k, e i⟫_𝕜 • b k⟫_𝕜 = if j = k then ⟪b k, e i⟫_𝕜 else 0 := by
          intro k
          rw [inner_smul_right, (orthonormal_iff_ite.1 (hbs s)) j k]
          simp
        simp [this]) zero_le_one (fun c => by
        have h2 : ∑ i, c i • P s (e i) = P s (∑ i, c i • e i) := by
          simp only [P, inner_sum, inner_smul_right, Finset.smul_sum, Finset.sum_smul, smul_smul]
          rw [Finset.sum_comm]
        rw [h2, hcoe, norm_sq_sum_orthonormal (hbs s), ← norm_sq_sum_orthonormal he, one_pow,
          one_mul]
        exact Orthonormal.sum_inner_products_le (s := Finset.univ) _ (hbs s))
    rw [ENNReal.ofReal_one, one_mul] at h
    exact h.trans (le_iSup (fun s : Finset τ => gNorm 𝕜 2 fun i : s => T (b i)) s)
  have h2 : Tendsto (fun s => (⨆ s : Finset τ, gNorm 𝕜 2 fun i : s => T (b i)) +
      ∑ i, ‖T (e i) - T (P s (e i))‖ₑ) atTop
      (𝓝 ((⨆ s : Finset τ, gNorm 𝕜 2 fun i : s => T (b i)) + ∑ _i : Fin n, 0)) := by
    refine tendsto_const_nhds.add (tendsto_finsetSum _ fun i _ => ?_)
    have h3 : Tendsto (fun s => T (e i) - T (P s (e i))) atTop (𝓝 0) := by
      have := ((T.continuous.tendsto _).comp (hP (e i))).const_sub (T (e i))
      simpa using this
    simpa using h3.eNorm
  rw [Finset.sum_const_zero, add_zero] at h2
  exact ge_of_tendsto' h2 fun s => (gNorm_le_add_sum (𝕜 := 𝕜) _ fun i => T (P s (e i))).trans
    (by gcongr; exact h1 s)

/-- **Hilbert–Schmidt coincidence.** For an operator between Hilbert spaces the square of the
Gaussian norm is `∑ ‖T b_i‖²`, for every Hilbert basis `b` of the domain. Both sides may be
infinite. -/
theorem gammaNorm_sq_eq_hilbertSchmidt {E τ : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (b : HilbertBasis τ 𝕜 H) (T : H →L[𝕜] E) :
    gammaNorm T ^ 2 = ∑' i, ‖T (b i)‖ₑ ^ 2 := by
  have h : gammaNorm T ^ 2 = ⨆ s : Finset τ, (gNorm 𝕜 2 fun i : s => T (b i)) ^ 2 := by
    rw [gammaNorm_eq_iSup_hilbertBasis b T]
    exact (pow_left_mono 2).map_iSup_of_continuousAt
      (ENNReal.continuous_pow 2).continuousAt (by simp)
  rw [h, ENNReal.tsum_eq_iSup_sum]
  refine iSup_congr fun s => ?_
  rw [gNorm_hilbert_sq, Finset.sum_coe_sort s fun i => ‖T (b i)‖ₑ ^ 2]

end GammaKaltonWeis
