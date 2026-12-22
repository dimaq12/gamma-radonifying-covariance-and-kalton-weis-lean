import GammaKaltonWeis.ResolventSymbol

/-!
# An example on `ℓ¹_N`

Operators on `ℓ¹_N` that are diagonal with respect to the coordinates given by the tail sums. The
symbols `iξ (iξ + A)⁻¹` have norm at most two, while their γ-bounds are at least a constant multiple
of `√N`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology ComplexConjugate

namespace GammaKaltonWeis

variable {N : ℕ}

/-- The space `ℓ¹_N`. -/
abbrev EllOne (N : ℕ) := PiLp 1 fun _ : Fin N => ℂ

/-- The tail sum `∑_{j ≥ n} x_j`. -/
noncomputable def tail (x : EllOne N) (n : ℕ) : ℂ := ∑ j : Fin N, if n ≤ j then x j else 0

theorem tail_of_le (x : EllOne N) {n : ℕ} (hn : N ≤ n) : tail x n = 0 :=
  Finset.sum_eq_zero fun j _ => ite_eq_right (not_le.2 (j.2.trans_le hn))

theorem tail_sub_succ (x : EllOne N) (k : Fin N) : tail x k - tail x (k + 1) = x k := by
  rw [tail, tail, ← Finset.sum_sub_distrib, Finset.sum_eq_single k (fun j _ hj => ?_) (by simp)]
  · simp
  · have h : (j : ℕ) ≠ k := fun h => hj (Fin.ext h)
    by_cases h1 : (k : ℕ) ≤ j
    · have h2 : (k : ℕ) + 1 ≤ j := by omega
      simp [h1, h2]
    · have h2 : ¬(k : ℕ) + 1 ≤ j := by omega
      simp [h1, h2]

/-- The operator that multiplies the `n`-th tail sum by `d_n`. -/
noncomputable def triOp (N : ℕ) (d : ℕ → ℂ) : EllOne N →L[ℂ] EllOne N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 1 fun k : Fin N => d k * tail x k - d (k + 1) * tail x (k + 1)
      map_add' := fun x y => by
        have h : ∀ n, tail (x + y) n = tail x n + tail y n := fun n => by
          simp only [tail, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
        ext k; simp only [h, PiLp.add_apply]; ring
      map_smul' := fun c x => by
        have h : ∀ n, tail (c • x) n = c * tail x n := fun n => by
          simp only [tail, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
        ext k; simp only [h, PiLp.smul_apply, RingHom.id_apply, smul_eq_mul]; ring }

theorem triOp_apply (d : ℕ → ℂ) (x : EllOne N) (k : Fin N) :
    triOp N d x k = d k * tail x k - d (k + 1) * tail x (k + 1) := rfl

theorem sum_range_telescope (f : ℕ → ℂ) (n : ℕ) : ∀ N, n ≤ N →
    ∑ j ∈ Finset.range N, (if n ≤ j then f j - f (j + 1) else 0) = f n - f N := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base =>
    rw [sub_self]
    exact Finset.sum_eq_zero fun j hj => ite_eq_right (not_le.2 (Finset.mem_range.1 hj))
  | succ N hN ih => rw [Finset.sum_range_succ, ih, ite_eq_left hN]; ring

theorem tail_triOp (d : ℕ → ℂ) (x : EllOne N) (n : ℕ) : tail (triOp N d x) n = d n * tail x n := by
  by_cases hn : n ≤ N
  · have h := Fin.sum_univ_eq_sum_range (fun j => if n ≤ j then
      d j * tail x j - d (j + 1) * tail x (j + 1) else 0) N
    have h2 := sum_range_telescope (fun j => d j * tail x j) n N hn
    rw [tail]
    simp only [triOp_apply]
    rw [h, h2, tail_of_le x le_rfl, mul_zero, sub_zero]
  · rw [tail_of_le _ (not_le.1 hn).le, tail_of_le _ (not_le.1 hn).le, mul_zero]

theorem triOp_triOp (d e : ℕ → ℂ) (x : EllOne N) :
    triOp N d (triOp N e x) = triOp N (fun n => d n * e n) x := by
  ext k; simp only [triOp_apply, tail_triOp]; ring

theorem triOp_one (x : EllOne N) : triOp N (fun _ => 1) x = x := by
  ext k; rw [triOp_apply, one_mul, one_mul, tail_sub_succ]

theorem triOp_affine (z : ℂ) (d : ℕ → ℂ) (x : EllOne N) :
    z • x + triOp N d x = triOp N (fun n => z + d n) x := by
  ext k
  rw [PiLp.add_apply, PiLp.smul_apply, triOp_apply, triOp_apply, ← tail_sub_succ x k, smul_eq_mul]
  ring

theorem smul_triOp (z : ℂ) (d : ℕ → ℂ) : z • triOp N d = triOp N fun n => z * d n := by
  ext x k
  rw [ContinuousLinearMap.smul_apply, PiLp.smul_apply, triOp_apply, triOp_apply, smul_eq_mul]
  ring

/-- The norm of `triOp N d` on `ℓ¹_N` is controlled by the variation of `d`. -/
theorem norm_triOp_apply_le {d : ℕ → ℂ} {V : ℝ}
    (hV : ∀ j, ‖d j‖ + ∑ k ∈ Finset.range j, ‖d k - d (k + 1)‖ ≤ V) (x : EllOne N) :
    ‖triOp N d x‖ ≤ V * ‖x‖ := by
  rw [PiLp.norm_eq_of_L1, PiLp.norm_eq_of_L1]
  have h1 : ∀ k : Fin N, ‖triOp N d x k‖ ≤ ‖d k‖ * ‖x k‖ +
      ∑ j : Fin N, if (k : ℕ) + 1 ≤ j then ‖d k - d (k + 1)‖ * ‖x j‖ else 0 := by
    intro k
    have h2 : triOp N d x k = d k * x k + (d k - d (k + 1)) * tail x (k + 1) := by
      rw [triOp_apply, ← tail_sub_succ x k]; ring
    rw [h2]
    refine (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) ?_)
    rw [tail, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    split_ifs <;> simp
  refine (Finset.sum_le_sum fun k _ => h1 k).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_comm, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have h3 : ∑ k : Fin N, (if (k : ℕ) + 1 ≤ j then ‖d k - d (k + 1)‖ * ‖x j‖ else 0) =
      (∑ k ∈ Finset.range j, ‖d k - d (k + 1)‖) * ‖x j‖ := by
    rw [Fin.sum_univ_eq_sum_range (fun k => if k + 1 ≤ (j : ℕ) then
      ‖d k - d (k + 1)‖ * ‖x j‖ else 0) N, ← Finset.sum_filter, Finset.sum_mul]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    have := j.2
    omega
  rw [h3, ← add_mul]
  gcongr
  exact hV j

/-- The operator `A` on `ℓ¹_N` with eigenvalues `4^k`, `0 ≤ k < N`. -/
noncomputable def exampleOp (N : ℕ) : EllOne N →ₗ.[ℂ] EllOne N :=
  ((triOp N fun k => 4 ^ k : EllOne N →L[ℂ] EllOne N) : EllOne N →ₗ[ℂ] EllOne N).toPMap ⊤

/-- Its resolvents on the imaginary axis. -/
noncomputable def exampleRes (N : ℕ) (ξ : ℝ) : EllOne N →L[ℂ] EllOne N :=
  triOp N fun k => (Complex.I * ξ + 4 ^ k)⁻¹

theorem denom_re (ξ : ℝ) (k : ℕ) : (Complex.I * ξ + (4 : ℂ) ^ k).re = 4 ^ k := by
  have h : ((4 : ℂ) ^ k) = (((4 : ℝ) ^ k : ℝ) : ℂ) := by push_cast; rfl
  rw [h, Complex.add_re, Complex.ofReal_re]; simp

theorem denom_im (ξ : ℝ) (k : ℕ) : (Complex.I * ξ + (4 : ℂ) ^ k).im = ξ := by
  have h : ((4 : ℂ) ^ k) = (((4 : ℝ) ^ k : ℝ) : ℂ) := by push_cast; rfl
  rw [h, Complex.add_im, Complex.ofReal_im]; simp

theorem denom_ne_zero (ξ : ℝ) (k : ℕ) : Complex.I * ξ + (4 : ℂ) ^ k ≠ 0 := fun h => by
  have := denom_re ξ k
  rw [h, Complex.zero_re] at this
  exact (pow_pos (by norm_num : (0 : ℝ) < 4) k).ne this

theorem isResolventAt_example (N : ℕ) (ξ : ℝ) :
    IsResolventAt (exampleOp N) (Complex.I * ξ) (exampleRes N ξ) := by
  refine ⟨fun y => ⟨trivial, ?_⟩, fun x => ?_⟩
  · change (Complex.I * ξ) • exampleRes N ξ y + triOp N (fun k => 4 ^ k) (exampleRes N ξ y) = y
    rw [triOp_affine, exampleRes, triOp_triOp]
    conv_rhs => rw [← triOp_one y]
    congr 2; funext k
    exact mul_inv_cancel₀ (denom_ne_zero ξ k)
  · change exampleRes N ξ ((Complex.I * ξ) • (x : EllOne N) + triOp N (fun k => 4 ^ k) x) = x
    rw [triOp_affine, exampleRes, triOp_triOp]
    conv_rhs => rw [← triOp_one (x : EllOne N)]
    congr 2; funext k
    exact inv_mul_cancel₀ (denom_ne_zero ξ k)

/-- The multiplier sequence `iξ / (iξ + 4^k)`. -/
noncomputable def exampleSeq (ξ : ℝ) (k : ℕ) : ℂ := Complex.I * ξ * (Complex.I * ξ + 4 ^ k)⁻¹

theorem symbol_example (N : ℕ) (ξ : ℝ) :
    symbol (exampleRes N) ξ = triOp N (exampleSeq ξ) := by
  rw [symbol, exampleRes, smul_triOp]; rfl

theorem norm_denom_ge (ξ : ℝ) (k : ℕ) :
    (|ξ| + 4 ^ k) ^ 2 / 2 ≤ ‖Complex.I * ξ + (4 : ℂ) ^ k‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, denom_re, denom_im]
  nlinarith [sq_nonneg (|ξ| - 4 ^ k), sq_abs ξ]

theorem exampleSeq_sub (ξ : ℝ) (k : ℕ) : exampleSeq ξ k - exampleSeq ξ (k + 1) =
    Complex.I * ξ * (3 * 4 ^ k) *
      ((Complex.I * ξ + 4 ^ k)⁻¹ * (Complex.I * ξ + 4 ^ (k + 1))⁻¹) := by
  have h1 := denom_ne_zero ξ k
  have h2 := denom_ne_zero ξ (k + 1)
  rw [exampleSeq, exampleSeq]
  rw [pow_succ] at h2 ⊢
  field_simp
  ring

/-- The operators `iξ (iξ + A)⁻¹` have norm at most `2` on `ℓ¹_N`, for all `N` and `ξ`. -/
theorem norm_symbol_example_le (N : ℕ) (ξ : ℝ) (x : EllOne N) :
    ‖symbol (exampleRes N) ξ x‖ ≤ 2 * ‖x‖ := by
  rw [symbol_example]
  refine norm_triOp_apply_le (fun j => ?_) x
  by_cases hξ : ξ = 0
  · have : ∀ k, exampleSeq ξ k = 0 := fun k => by simp [exampleSeq, hξ]
    simp [this]
  have hx : 0 < |ξ| := abs_pos.2 hξ
  let g : ℕ → ℝ := fun k => |ξ| / (|ξ| + 4 ^ k)
  have hp : ∀ k : ℕ, (0 : ℝ) < |ξ| + 4 ^ k := fun k => by positivity
  have hq : ∀ k : ℕ, 0 < ‖Complex.I * ξ + (4 : ℂ) ^ k‖ := fun k => norm_pos_iff.2 (denom_ne_zero ξ k)
  have h1 : ∀ k, ‖exampleSeq ξ k‖ ≤ 2 * g k := by
    intro k
    have h2 : |ξ| + 4 ^ k ≤ 2 * ‖Complex.I * ξ + (4 : ℂ) ^ k‖ := by
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      nlinarith [norm_denom_ge ξ k, sq_nonneg (|ξ| + (4 : ℝ) ^ k)]
    rw [exampleSeq, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, norm_inv, ← div_eq_mul_inv, ← mul_div_assoc,
      div_le_div_iff₀ (hq k) (hp k)]
    nlinarith
  have h2 : ∀ k, ‖exampleSeq ξ k - exampleSeq ξ (k + 1)‖ ≤ 2 * (g k - g (k + 1)) := by
    intro k
    have h3 : (|ξ| + 4 ^ k) * (|ξ| + 4 ^ (k + 1)) ≤
        2 * (‖Complex.I * ξ + (4 : ℂ) ^ k‖ * ‖Complex.I * ξ + (4 : ℂ) ^ (k + 1)‖) := by
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      have h4 := mul_le_mul (norm_denom_ge ξ k) (norm_denom_ge ξ (k + 1)) (by positivity)
        (by positivity)
      nlinarith
    have h5 : ‖(3 * (4 : ℂ) ^ k)‖ = 3 * 4 ^ k := by simp
    have h6 : g k - g (k + 1) = |ξ| * (3 * 4 ^ k) / ((|ξ| + 4 ^ k) * (|ξ| + 4 ^ (k + 1))) := by
      have := (hp k).ne'
      have := (hp (k + 1)).ne'
      simp only [g]
      rw [div_sub_div _ _ (hp k).ne' (hp (k + 1)).ne']
      congr 1; rw [pow_succ]; ring
    rw [exampleSeq_sub, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, h5, norm_mul, norm_inv, norm_inv, h6, ← mul_inv, ← div_eq_mul_inv,
      ← mul_div_assoc, div_le_div_iff₀ (mul_pos (hq k) (hq (k + 1))) (mul_pos (hp k) (hp (k + 1)))]
    have h7 : 0 ≤ |ξ| * (3 * 4 ^ k) := by positivity
    nlinarith
  have h3 : ∑ k ∈ Finset.range j, ‖exampleSeq ξ k - exampleSeq ξ (k + 1)‖ ≤ 2 * (g 0 - g j) := by
    refine (Finset.sum_le_sum fun k _ => h2 k).trans ?_
    rw [← Finset.mul_sum, Finset.sum_range_sub']
  have h4 : g 0 ≤ 1 := by
    simp only [g]
    rw [div_le_one (hp 0)]
    simp
  linarith [h1 j]

/-- The mean value `√(2/π)` of the absolute value of a real standard Gaussian variable. -/
theorem integral_abs_gaussianReal : ∫ x, |x| ∂gaussianReal 0 1 = Real.sqrt (2 / Real.pi) := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have h1 : ∀ x : ℝ, gaussianPDFReal 0 1 x • |x| =
      (fun y : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp (-(1 / 2) * y ^ 2) * y)) |x| := by
    intro x
    simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one, smul_eq_mul, sq_abs]
    rw [mul_assoc]; congr 3; ring
  simp only [h1]
  rw [integral_comp_abs (f := fun y : ℝ =>
    (Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp (-(1 / 2) * y ^ 2) * y)), integral_const_mul]
  have h2 := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 1) (b := 1 / 2) two_pos
    (by norm_num) (by norm_num)
  have h3 : ∫ y in Ioi (0 : ℝ), Real.exp (-(1 / 2) * y ^ 2) * y = 1 := by
    have h4 : ∫ y in Ioi (0 : ℝ), Real.exp (-(1 / 2) * y ^ 2) * y =
        ∫ y in Ioi (0 : ℝ), y ^ (1 : ℝ) * Real.exp (-(1 / 2) * y ^ (2 : ℝ)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
      simp only [Real.rpow_one, Real.rpow_two]; ring
    rw [h4, h2]
    norm_num [Real.Gamma_one]
  rw [h3, mul_one, Real.sqrt_mul two_pos.le, Real.sqrt_div two_pos.le]
  have h5 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt two_pos.le
  have h6 : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  field_simp
  nlinarith

/-- A lower bound for the first absolute moment of the complex standard Gaussian law. -/
theorem first_moment_gauss_ge :
    ENNReal.ofReal (Real.sqrt (2 / Real.pi)) ≤ eLpNorm (id : ℂ → ℂ) 1 (gauss ℂ) := by
  let P := (gaussianReal 0 1).prod (gaussianReal 0 1)
  have hi : Integrable (fun x : ℝ => |x|) (gaussianReal 0 1) :=
    ((memLp_id_gaussianReal 1).integrable le_rfl).abs
  have h1 : Integrable (fun z : ℝ × ℝ => (|z.1| + |z.2|) / 2) P :=
    ((hi.comp_fst _).add (hi.comp_snd _)).div_const 2
  have h2 : ∫ z : ℝ × ℝ, (|z.1| + |z.2|) / 2 ∂P = Real.sqrt (2 / Real.pi) := by
    rw [integral_div, integral_add (hi.comp_fst _) (hi.comp_snd _),
      integral_fun_fst (f := fun x : ℝ => |x|), integral_fun_snd (f := fun x : ℝ => |x|),
      integral_abs_gaussianReal]
    simp
  rw [eLpNorm_one_eq_lintegral_eNorm aestronglyMeasurable_id, gauss,
    lintegral_map (by fun_prop) (gaussCoord ℂ).continuous.measurable, ← h2,
    ofReal_integral_eq_lintegral_ofReal h1 (Eventually.of_forall fun z => by positivity)]
  refine lintegral_mono fun z => ?_
  rw [id, ← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ?_
  refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
  rw [norm_gaussCoord_sq, scalarDim_complex]
  simp only [RCLike.I_to_complex, Complex.norm_I]
  nlinarith [sq_nonneg (|z.1| - |z.2|), sq_abs z.1, sq_abs z.2]

/-- The first moment of a Gaussian sum in `ℓ¹_N`. -/
theorem gNorm_one_ellOne {ι : Type*} [Fintype ι] (x : ι → EllOne N) :
    gNorm ℂ 1 x = ∑ k, gNorm ℂ 1 fun i => x i k := by
  have h1 : ∀ v : EllOne N, ‖v‖ₑ = ∑ k, ‖v k‖ₑ := by
    intro v
    rw [← ofReal_norm, PiLp.norm_eq_of_L1, ENNReal.ofReal_sum_of_nonneg fun i _ => norm_nonneg _]
    exact Finset.sum_congr rfl fun k _ => ofReal_norm _
  have h2 : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (y : ι → E), gNorm ℂ 1 y =
      ∫⁻ g, ‖∑ i, g i • y i‖ₑ ∂Measure.pi fun _ : ι => gauss ℂ := fun y =>
    eLpNorm_one_eq_lintegral_eNorm (continuous_rSum ℂ y).aestronglyMeasurable
  rw [h2]
  simp only [h1, h2]
  rw [lintegral_finsetSum _ fun k _ => by fun_prop]
  refine Finset.sum_congr rfl fun k _ => lintegral_congr fun g => ?_
  congr 1
  simp

/-- The last unit vector of `ℓ¹_{n+1}`. -/
noncomputable def lastVec (n : ℕ) : EllOne (n + 1) := WithLp.toLp 1 (Pi.single (Fin.last n) 1)

theorem tail_lastVec (n m : ℕ) : tail (lastVec n) m = if m ≤ n then 1 else 0 := by
  rw [tail, Finset.sum_eq_single (Fin.last n) (fun j _ hj => ?_) (by simp)]
  · simp [lastVec]
  · simp [lastVec, Pi.single_apply, hj]

theorem example_entry_ge (n : ℕ) (k : Fin (n + 1)) :
    3 / 5 ≤ ‖symbol (exampleRes (n + 1)) (2 * 4 ^ (k : ℕ)) (lastVec n) k‖ := by
  rw [symbol_example, triOp_apply, tail_lastVec, tail_lastVec,
    ite_eq_left (Nat.lt_succ_iff.1 k.2), mul_one]
  have h4 : ((4 : ℂ) ^ (k : ℕ)) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hI : (1 + 2 * Complex.I) ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this
  by_cases hk : (k : ℕ) + 1 ≤ n
  · rw [ite_eq_left hk, mul_one, exampleSeq_sub]
    have h5 : Complex.I * ((2 * 4 ^ (k : ℕ) : ℝ) : ℂ) * (3 * 4 ^ (k : ℕ)) *
        ((Complex.I * ((2 * 4 ^ (k : ℕ) : ℝ) : ℂ) + 4 ^ (k : ℕ))⁻¹ *
          (Complex.I * ((2 * 4 ^ (k : ℕ) : ℝ) : ℂ) + 4 ^ ((k : ℕ) + 1))⁻¹) = 3 / 5 := by
      have h1 := denom_ne_zero (2 * 4 ^ (k : ℕ)) k
      have h2 := denom_ne_zero (2 * 4 ^ (k : ℕ)) ((k : ℕ) + 1)
      rw [← mul_inv, ← div_eq_mul_inv, div_eq_div_iff (mul_ne_zero h1 h2) (by norm_num)]
      push_cast
      rw [pow_succ]
      ring_nf
      rw [Complex.I_sq]; ring
    rw [h5]; norm_num
  · rw [ite_eq_right hk, mul_zero, sub_zero]
    have h5 : exampleSeq (2 * 4 ^ (k : ℕ)) k = 2 * Complex.I / (1 + 2 * Complex.I) := by
      rw [exampleSeq, ← div_eq_mul_inv, div_eq_div_iff (denom_ne_zero _ _) hI]
      push_cast; ring
    rw [h5]
    refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
    have h6 : ‖(2 * Complex.I : ℂ)‖ = 2 := by simp
    have h7 : ‖(1 + 2 * Complex.I : ℂ)‖ ^ 2 = 5 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; norm_num
    rw [norm_div, h6, div_pow (2 : ℝ), h7]
    norm_num

/-- **Uniform bounds do not give γ-bounds.** Every γ-bound of the family
`{iξ (iξ + A)⁻¹ : ξ ≠ 0}` on `ℓ¹_{n+1}` is at least `(3/5) √(2/π) √(n+1)`, while the operators have
norm at most `2`. -/
theorem gammaBound_example_ge (n : ℕ) {Γ : ℝ≥0∞}
    (hΓ : BoundedBy (gauss ℂ) Γ {T | ∃ ξ : ℝ, ξ ≠ 0 ∧ T = symbol (exampleRes (n + 1)) ξ}) :
    ENNReal.ofReal (3 / 5 * Real.sqrt (2 / Real.pi) * Real.sqrt (n + 1)) ≤ Γ := by
  let T : Fin (n + 1) → EllOne (n + 1) →L[ℂ] EllOne (n + 1) := fun k =>
    symbol (exampleRes (n + 1)) (2 * 4 ^ (k : ℕ))
  let m := eLpNorm (id : ℂ → ℂ) 1 (gauss ℂ)
  have h1 := hΓ (n + 1) T (fun _ => lastVec n) fun k => ⟨2 * 4 ^ (k : ℕ), by positivity, rfl⟩
  have h2 : ((n + 1 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (3 / 5) * m) ≤
      rNorm (gauss ℂ) 2 fun k => T k (lastVec n) := by
    have h3 : gNorm ℂ 1 (fun k => T k (lastVec n)) ≤ rNorm (gauss ℂ) 2 fun k => T k (lastVec n) :=
      eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)
    refine le_trans ?_ h3
    rw [gNorm_one_ellOne]
    have h4 : ∀ k : Fin (n + 1), ENNReal.ofReal (3 / 5) * m ≤
        gNorm ℂ 1 fun i => T i (lastVec n) k := by
      intro k
      have h5 := gNorm_comp_injective_le (𝕜 := ℂ) (p := 1) le_rfl (f := fun _ : Unit => k)
        (fun _ _ _ => rfl) fun i => T i (lastVec n) k
      refine le_trans ?_ h5
      rw [gNorm, rNorm_unique, mul_comm]
      gcongr
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (example_entry_ge n k)
    calc _ = ∑ _k : Fin (n + 1), ENNReal.ofReal (3 / 5) * m := by simp
      _ ≤ _ := Finset.sum_le_sum fun k _ => h4 k
  have h6 : rNorm (gauss ℂ) 2 (fun _ : Fin (n + 1) => lastVec n) ≤
      ENNReal.ofReal (Real.sqrt (n + 1)) := by
    let B : ℂ →L[ℂ] EllOne (n + 1) := (ContinuousLinearMap.id ℂ ℂ).smulRight (lastVec n)
    have h7 := rNorm_comp_le (gauss ℂ) (p := 2) B fun _ : Fin (n + 1) => (1 : ℂ)
    have h8 : (fun _ : Fin (n + 1) => B 1) = fun _ => lastVec n := by funext i; simp [B]
    have h9 : ‖B‖ₑ ≤ 1 := by
      have : ‖B‖ ≤ 1 := by
        refine B.opNorm_le_bound zero_le_one fun z => ?_
        have : ‖lastVec n‖ = 1 := by
          rw [PiLp.norm_eq_of_L1, Finset.sum_eq_single (Fin.last n)] <;>
            simp +contextual [lastVec, Pi.single_apply]
        simp [B, norm_smul, this]
      rw [← ofReal_norm]
      simpa using ENNReal.ofReal_le_ofReal this
    have h10 : gNorm ℂ 2 (fun _ : Fin (n + 1) => (1 : ℂ)) = ENNReal.ofReal (Real.sqrt (n + 1)) := by
      refine sq_inj_ennreal ?_
      rw [gNorm_scalar_sq, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
        Real.sq_sqrt (by positivity)]
      rw [ENNReal.ofReal_add (Nat.cast_nonneg n) zero_le_one]
      simp
    rw [h8] at h7
    calc _ ≤ 1 * gNorm ℂ 2 (fun _ : Fin (n + 1) => (1 : ℂ)) := h7.trans (by gcongr; rfl)
      _ = _ := by rw [one_mul, h10]
  have h11 : ((n + 1 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (3 / 5) * m) ≤
      Γ * ENNReal.ofReal (Real.sqrt (n + 1)) := h2.trans (h1.trans (by gcongr))
  have hs : 0 < Real.sqrt (n + 1) := Real.sqrt_pos.2 (by positivity)
  have h12 : ENNReal.ofReal (3 / 5 * Real.sqrt (2 / Real.pi) * Real.sqrt (n + 1)) *
      ENNReal.ofReal (Real.sqrt (n + 1)) ≤ Γ * ENNReal.ofReal (Real.sqrt (n + 1)) := by
    refine le_trans ?_ h11
    have h13 : ENNReal.ofReal (3 / 5 * Real.sqrt (2 / Real.pi) * Real.sqrt (n + 1)) *
        ENNReal.ofReal (Real.sqrt (n + 1)) =
        ((n + 1 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (3 / 5) * ENNReal.ofReal (Real.sqrt (2 / Real.pi))) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have := Real.mul_self_sqrt (show (0 : ℝ) ≤ n + 1 by positivity)
      push_cast
      rw [mul_assoc, this]; ring
    rw [h13]
    gcongr
    exact first_moment_gauss_ge
  exact (ENNReal.mul_le_mul_iff_left (by simpa using hs) ENNReal.ofReal_ne_top).1 h12

end GammaKaltonWeis
