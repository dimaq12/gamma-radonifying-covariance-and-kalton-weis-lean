import GammaKaltonWeis.RandomSums

/-!
# Families of operators that are bounded in the random or in the Gaussian sense

`BoundedBy ν C 𝒯` means that `E ‖∑ ω_i T_i x_i‖² ≤ C² E ‖∑ ω_i x_i‖²` for all finite families of
operators `T_i ∈ 𝒯` (with repetitions) and vectors `x_i`, where the `ω_i` are independent with law
`ν`. For `ν = gauss 𝕜` this is γ-boundedness, for the symmetric law on `{1, -1}` it is
R-boundedness.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology ComplexConjugate

namespace GammaKaltonWeis

variable {𝕜 : Type*} [RCLike 𝕜] {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
  {ν : Measure 𝕜}

/-- `C` is a random bound of the family `𝒯` with respect to the law `ν` of the coefficients. -/
def BoundedBy (ν : Measure 𝕜) (C : ℝ≥0∞) (𝒯 : Set (X →L[𝕜] Y)) : Prop :=
  ∀ (n : ℕ) (T : Fin n → X →L[𝕜] Y) (x : Fin n → X), (∀ i, T i ∈ 𝒯) →
    rNorm ν 2 (fun i => T i (x i)) ≤ C * rNorm ν 2 x

/-- The symmetric law on `{1, -1}`. -/
noncomputable def signLaw (𝕜 : Type*) [RCLike 𝕜] : Measure 𝕜 :=
  (2⁻¹ : ℝ≥0∞) • (Measure.dirac 1 + Measure.dirac (-1))

instance signLaw_isProbabilityMeasure : IsProbabilityMeasure (signLaw 𝕜) := by
  refine ⟨?_⟩
  simp only [signLaw, Measure.smul_apply, Measure.add_apply, measure_univ, smul_eq_mul]
  rw [one_add_one_eq_two, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]

theorem BoundedBy.fintype [IsProbabilityMeasure ν] {C : ℝ≥0∞} {𝒯 : Set (X →L[𝕜] Y)}
    (h : BoundedBy ν C 𝒯) {ι : Type*} [Fintype ι] (T : ι → X →L[𝕜] Y) (x : ι → X)
    (hT : ∀ i, T i ∈ 𝒯) : rNorm ν 2 (fun i => T i (x i)) ≤ C * rNorm ν 2 x := by
  have e := (Fintype.equivFin ι).symm
  rw [← rNorm_reindex ν e fun i => T i (x i), ← rNorm_reindex ν e x]
  exact h _ (fun i => T (e i)) (fun i => x (e i)) fun i => hT _

theorem BoundedBy.mono {C D : ℝ≥0∞} {𝒮 𝒯 : Set (X →L[𝕜] Y)} (h : BoundedBy ν C 𝒯) (hs : 𝒮 ⊆ 𝒯)
    (hCD : C ≤ D) : BoundedBy ν D 𝒮 :=
  fun n T x hT => (h n T x fun i => hs (hT i)).trans (by gcongr)

theorem BoundedBy.sub {C D : ℝ≥0∞} {𝒮 𝒯 : Set (X →L[𝕜] Y)} (hS : BoundedBy ν C 𝒮)
    (hT : BoundedBy ν D 𝒯) : BoundedBy ν (C + D) {R | ∃ S ∈ 𝒮, ∃ T ∈ 𝒯, R = S - T} := by
  intro n R x hR
  choose S hS' T hT' hRe using hR
  have : (fun i => R i (x i)) = (fun i => S i (x i)) + -fun i => T i (x i) := by
    funext i; simp [hRe, sub_eq_add_neg]
  rw [this, add_mul]
  refine (rNorm_add_le ν (by norm_num) _ _).trans (add_le_add (hS n S x hS') ?_)
  rw [rNorm_neg]
  exact hT n T x hT'

theorem BoundedBy.comp {C D : ℝ≥0∞} {𝒮 : Set (Y →L[𝕜] Z)} {𝒯 : Set (X →L[𝕜] Y)}
    (hS : BoundedBy ν C 𝒮) (hT : BoundedBy ν D 𝒯) :
    BoundedBy ν (C * D) {R | ∃ S ∈ 𝒮, ∃ T ∈ 𝒯, R = S.comp T} := by
  intro n R x hR
  choose S hS' T hT' hRe using hR
  have : (fun i => R i (x i)) = fun i => S i (T i (x i)) := by funext i; simp [hRe]
  rw [this, mul_assoc]
  exact (hS n S _ hS').trans (by gcongr; exact hT n T x hT')

theorem boundedBy_one : BoundedBy ν 1 {(1 : X →L[𝕜] X)} := by
  intro n T x hT
  have : (fun i => T i (x i)) = x := by
    funext i; rw [mem_singleton_iff.1 (hT i)]; rfl
  rw [this, one_mul]

/-- γ-bounded families are uniformly bounded by the same constant. -/
theorem BoundedBy.eNorm_apply_le {C : ℝ≥0∞} {𝒯 : Set (X →L[𝕜] Y)}
    (h : BoundedBy (gauss 𝕜) C 𝒯) {T : X →L[𝕜] Y} (hT : T ∈ 𝒯) (x : X) :
    ‖T x‖ₑ ≤ C * ‖x‖ₑ := by
  have h1 := h.fintype (fun _ : Unit => T) (fun _ => x) fun _ => hT
  have h2 := gNorm_unique (𝕜 := 𝕜) fun _ : Unit => T x
  have h3 := gNorm_unique (𝕜 := 𝕜) fun _ : Unit => x
  rw [gNorm] at h2 h3
  rwa [h2, h3] at h1

/-- In Hilbert spaces a uniformly bounded family is γ-bounded with the same constant. -/
theorem boundedBy_of_hilbert {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] {𝒯 : Set (E →L[𝕜] F)} {C : ℝ≥0∞}
    (h : ∀ T ∈ 𝒯, ∀ x, ‖T x‖ₑ ≤ C * ‖x‖ₑ) : BoundedBy (gauss 𝕜) C 𝒯 := by
  intro n T x hT
  refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
  have h1 := gNorm_hilbert_sq (𝕜 := 𝕜) fun i => T i (x i)
  have h2 := gNorm_hilbert_sq (𝕜 := 𝕜) x
  rw [gNorm] at h1 h2
  rw [mul_pow, h1, h2, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_pow]
  gcongr
  exact h _ (hT i) _

section convexity

variable [NormedSpace ℝ Y] [IsScalarTower ℝ 𝕜 Y] {ι : Type*} [Fintype ι]

/-- An estimate for all selections `u_i ∈ A_i` passes to the closed convex hulls. -/
theorem gNorm_le_of_mem_closure_convexHull {A : ι → Set Y} {C : ℝ≥0∞}
    (h : ∀ u : ι → Y, (∀ i, u i ∈ A i) → gNorm 𝕜 2 u ≤ C) {z : ι → Y}
    (hz : ∀ i, z i ∈ closure (convexHull ℝ (A i))) : gNorm 𝕜 2 z ≤ C := by
  let D : Set (ι → Y) := {u | gNorm 𝕜 2 u ≤ C}
  have hr : ∀ (t : ℝ), 0 ≤ t → ∀ u : ι → Y,
      gNorm 𝕜 2 (t • u) = ENNReal.ofReal t * gNorm 𝕜 2 u := by
    intro t ht u
    have : t • u = (t : 𝕜) • u := by
      funext i; exact RCLike.real_smul_eq_coe_smul (K := 𝕜) t (u i)
    rw [this, gNorm, rNorm_smul, gNorm, ← ofReal_norm, RCLike.norm_ofReal, abs_of_nonneg ht]
  have hD : Convex ℝ D := by
    intro a ha b hb s t hs ht hst
    calc gNorm 𝕜 2 (s • a + t • b) ≤ ENNReal.ofReal s * gNorm 𝕜 2 a +
          ENNReal.ofReal t * gNorm 𝕜 2 b := by
          rw [← hr s hs, ← hr t ht]; exact rNorm_add_le _ (by norm_num) _ _
      _ ≤ ENNReal.ofReal s * C + ENNReal.ofReal t * C := by gcongr <;> assumption
      _ = C := by rw [← add_mul, ← ENNReal.ofReal_add hs ht, hst, ENNReal.ofReal_one, one_mul]
  have hc : IsClosed D := by
    refine isClosed_of_closure_subset fun u hu => ?_
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    have h1 : Tendsto (fun v : ι → Y => ∑ i, ‖u i - v i‖ₑ) (𝓝 u) (𝓝 0) := by
      have : Continuous fun v : ι → Y => ∑ i, ‖u i - v i‖ₑ := by fun_prop
      simpa using this.tendsto u
    have h2 : ∀ᶠ v in 𝓝 u, ∑ i, ‖u i - v i‖ₑ < ε :=
      h1.eventually_lt_const (by exact_mod_cast hε)
    obtain ⟨v, hv, hvD⟩ := (mem_closure_iff_frequently.1 hu).and_eventually h2 |>.exists
    exact (gNorm_le_add_sum u v).trans (add_le_add hv hvD.le)
  have h1 : (univ : Set ι).pi A ⊆ D := fun u hu => h u fun i => hu i (mem_univ i)
  have h2 : convexHull ℝ ((univ : Set ι).pi A) ⊆ D := convexHull_min h1 hD
  have h3 : closure ((univ : Set ι).pi fun i => convexHull ℝ (A i)) ⊆ D := by
    rw [← convexHull_pi]; exact closure_minimal h2 hc
  rw [closure_pi_set] at h3
  exact h3 fun i _ => hz i

end convexity

end GammaKaltonWeis
