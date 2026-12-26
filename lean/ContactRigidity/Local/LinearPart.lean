-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ContactRigidity.Defs.Anosov
public import ContactRigidity.Local.NormalFormStep

/-!
# The linear part of a hyperbolic symplectic germ

Eigenvalues of a linear contraction and of an expansion, and the symplectic coordinates in which
the linear part of the germ is given by a block matrix with the weights as rates.
-/

@[expose] public section

open Module Filter Topology
open scoped ContDiff

namespace ContactRigidity

/-- The real and the imaginary part of a complex eigenvector. -/
def IsEigPair {V : Type*} [AddCommGroup V] [Module ℝ V] (T : V → V) (z : ℂ) (x y : V) : Prop :=
  T x = z.re • x - z.im • y ∧ T y = z.im • x + z.re • y

theorem exists_eigPair {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (T : V →ₗ[ℝ] V) {z : ℂ} (hz : (T.charpoly.map (algebraMap ℝ ℂ)).IsRoot z) :
    ∃ x y : V, (x ≠ 0 ∨ y ≠ 0) ∧ IsEigPair T z x y := by
  let b := Module.finBasis ℝ V
  rw [← LinearMap.charpoly_toMatrix T b, isRoot_map_charpoly_iff] at hz
  obtain ⟨v, hv, h⟩ := hz
  have hT : ∀ a, T (b.equivFun.symm a) =
      b.equivFun.symm ((LinearMap.toMatrix b b T).mulVec a) := by
    intro a
    apply b.equivFun.injective
    rw [LinearEquiv.apply_symm_apply]
    have h1 := LinearMap.toMatrix_mulVec_repr b b T (b.equivFun.symm a)
    have h2 : ⇑(b.repr (b.equivFun.symm a)) = a := by
      rw [← b.equivFun_apply, LinearEquiv.apply_symm_apply]
    rw [h2] at h1
    rw [h1, b.equivFun_apply]
  have hre : (LinearMap.toMatrix b b T).mulVec (fun i => (v i).re) =
      z.re • (fun i => (v i).re) - z.im • fun i => (v i).im := by
    funext i
    have h1 := congrArg Complex.re (congrFun h i)
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.re_sum, Pi.smul_apply,
      smul_eq_mul, Complex.mul_re, Complex.coe_algebraMap, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] at h1
    simpa [Matrix.mulVec, dotProduct] using h1
  have him : (LinearMap.toMatrix b b T).mulVec (fun i => (v i).im) =
      z.im • (fun i => (v i).re) + z.re • fun i => (v i).im := by
    funext i
    have h1 := congrArg Complex.im (congrFun h i)
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.im_sum, Pi.smul_apply,
      smul_eq_mul, Complex.mul_im, Complex.coe_algebraMap, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero] at h1
    simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [h1]
    ring
  refine ⟨b.equivFun.symm fun i => (v i).re, b.equivFun.symm fun i => (v i).im, ?_, ?_, ?_⟩
  · by_contra h1
    push Not at h1
    refine hv (funext fun i => Complex.ext ?_ ?_)
    · exact congrFun ((LinearEquiv.map_eq_zero_iff _).1 h1.1) i
    · exact congrFun ((LinearEquiv.map_eq_zero_iff _).1 h1.2) i
  · rw [hT, hre, map_sub, map_smul, map_smul]
  · rw [hT, him, map_add, map_smul, map_smul]

variable {d : ℕ}

theorem IsEigPair.norm_lt_one {S : Model d →L[ℝ] Model d} {n : ℕ} (hS : ‖S ^ n‖ < 1) {z : ℂ}
    {x y : Model d} (hxy : x ≠ 0 ∨ y ≠ 0) (h : IsEigPair S z x y) : ‖z‖ < 1 := by
  have h1 : ∀ k : ℕ, IsEigPair (S ^ k) (z ^ k) x y := by
    intro k
    induction k with
    | zero => simp [IsEigPair]
    | succ k ih =>
      obtain ⟨h2, h3⟩ := ih
      constructor
      · rw [pow_succ', mul_apply_eq_comp, h2, map_sub, map_smul, map_smul, h.1, h.2, pow_succ',
          Complex.mul_re, Complex.mul_im]
        module
      · rw [pow_succ', mul_apply_eq_comp, h3, map_add, map_smul, map_smul, h.1, h.2, pow_succ',
          Complex.mul_re, Complex.mul_im]
        module
  obtain ⟨h2, h3⟩ := h1 n
  set a := (z ^ n).re
  set b := (z ^ n).im
  have hpos : 0 < ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
    rcases hxy with h4 | h4
    · have := norm_pos_iff.2 h4
      positivity
    · have := norm_pos_iff.2 h4
      positivity
  have h4 : ‖(S ^ n) x‖ ^ 2 + ‖(S ^ n) y‖ ^ 2 = (a ^ 2 + b ^ 2) * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
    rw [h2, h3, norm_sub_sq_real, norm_add_sq_real, norm_smul, norm_smul, norm_smul, norm_smul,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right]
    simp only [mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  have h5 : ‖(S ^ n) x‖ ^ 2 ≤ ‖S ^ n‖ ^ 2 * ‖x‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.le_opNorm _ _) 2
  have h6 : ‖(S ^ n) y‖ ^ 2 ≤ ‖S ^ n‖ ^ 2 * ‖y‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.le_opNorm _ _) 2
  have h7 : a ^ 2 + b ^ 2 = (‖z‖ ^ n) ^ 2 := by
    rw [← norm_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have h8 : (‖z‖ ^ n) ^ 2 ≤ ‖S ^ n‖ ^ 2 := by
    rw [← h7]
    refine le_of_mul_le_mul_right ?_ hpos
    rw [← h4]
    linarith
  have h9 : ‖z‖ ^ n < 1 := (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero |>.1
    h8).trans_lt hS
  by_contra h10
  exact absurd (one_le_pow₀ (not_lt.1 h10)) (not_le.2 h9)

theorem IsEigPair.ne_zero {S : Model d → Model d} (hS : ∀ x, S x = 0 → x = 0) {z : ℂ}
    {x y : Model d} (hxy : x ≠ 0 ∨ y ≠ 0) (h : IsEigPair S z x y) : z ≠ 0 := by
  rintro rfl
  obtain ⟨h1, h2⟩ := h
  simp only [Complex.zero_re, Complex.zero_im, zero_smul, sub_self, add_zero] at h1 h2
  exact hxy.elim (fun h3 => h3 (hS _ h1)) fun h3 => h3 (hS _ h2)

theorem IsEigPair.inv {U V : Model d →L[ℝ] Model d} (hVU : ∀ x, V (U x) = x) {z : ℂ} (hz : z ≠ 0)
    {x y : Model d} (h : IsEigPair U z x y) : IsEigPair V z⁻¹ x y := by
  have h1 : x = z.re • V x - z.im • V y := by
    conv_lhs => rw [← hVU x, h.1, map_sub, map_smul, map_smul]
  have h2 : y = z.im • V x + z.re • V y := by
    conv_lhs => rw [← hVU y, h.2, map_add, map_smul, map_smul]
  have hN : Complex.normSq z ≠ 0 := fun h3 => hz (Complex.normSq_eq_zero.1 h3)
  have hN' : z.re ^ 2 + z.im ^ 2 ≠ 0 := by
    rwa [Complex.normSq_apply, ← pow_two, ← pow_two] at hN
  have h3 : ∀ X Y : Model d, X =
      z⁻¹.re • (z.re • X - z.im • Y) - z⁻¹.im • (z.im • X + z.re • Y) := by
    intro X Y
    rw [Complex.inv_re, Complex.inv_im, Complex.normSq_apply, ← pow_two, ← pow_two]
    match_scalars <;> field_simp <;> ring
  have h4 : ∀ X Y : Model d, Y =
      z⁻¹.im • (z.re • X - z.im • Y) + z⁻¹.re • (z.im • X + z.re • Y) := by
    intro X Y
    rw [Complex.inv_re, Complex.inv_im, Complex.normSq_apply, ← pow_two, ← pow_two]
    match_scalars <;> field_simp <;> ring
  constructor
  · refine (h3 (V x) (V y)).trans ?_
    rw [← h1, ← h2]
  · refine (h4 (V x) (V y)).trans ?_
    rw [← h1, ← h2]

/-- The standard coordinates `(s, u)`. -/
noncomputable def coordE (d : ℕ) : (Model d × Model d) ≃L[ℝ] (Fin d ⊕ Fin d → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => Sum.elim (fun i => v.1 i) fun i => v.2 i
      map_add' := fun v w => by funext j; rcases j with j | j <;> rfl
      map_smul' := fun c v => by funext j; rcases j with j | j <;> rfl
      invFun := fun p => (WithLp.toLp 2 fun i => p (.inl i), WithLp.toLp 2 fun i => p (.inr i))
      left_inv := fun v => rfl
      right_inv := fun p => by funext j; rcases j with j | j <;> rfl }

theorem coordE_apply (v : Model d × Model d) :
    coordE d v = Sum.elim (fun i => v.1 i) fun i => v.2 i := rfl

theorem inner_eq_dotProduct (x y : Model d) :
    inner ℝ x y = (fun i => x i) ⬝ᵥ fun i => y i := by
  rw [PiLp.inner_apply]
  simp [dotProduct, mul_comm]

theorem symp_coordE (v v' : Model d × Model d) : symp (coordE d v) (coordE d v') =
    stdSymp v v' := by
  rw [stdSymp, inner_eq_dotProduct, inner_eq_dotProduct]
  simp only [symp, coordE_apply, Sum.elim_inl, Sum.elim_inr, Finset.sum_sub_distrib, dotProduct]

/-- **Hyperbolicity.** The eigenvalues of the linear part have modulus different from one. -/
theorem norm_ne_one_of_isRoot {S U V : Model d →L[ℝ] Model d} (hS : ∃ n : ℕ, ‖S ^ n‖ < 1)
    (hVU : ∀ x, V (U x) = x) (hV : ∃ n : ℕ, ‖V ^ n‖ < 1) {z : ℂ}
    (hz : (((S : Model d →ₗ[ℝ] Model d).prodMap (U : Model d →ₗ[ℝ] Model d)).charpoly.map
      (algebraMap ℝ ℂ)).IsRoot z) : ‖z‖ ≠ 1 := by
  obtain ⟨n, hn⟩ := hS
  obtain ⟨k, hk⟩ := hV
  rw [LinearMap.charpoly_prodMap, Polynomial.map_mul, Polynomial.root_mul] at hz
  rcases hz with hz | hz
  · obtain ⟨x, y, hxy, h⟩ := exists_eigPair _ hz
    exact (IsEigPair.norm_lt_one hn hxy h).ne
  · obtain ⟨x, y, hxy, h⟩ := exists_eigPair _ hz
    have hz0 : z ≠ 0 := IsEigPair.ne_zero (S := U) (fun x hx => by
      rw [← hVU x, hx, map_zero]) hxy h
    have h1 := IsEigPair.norm_lt_one hk hxy (IsEigPair.inv hVU hz0 h)
    intro h2
    rw [norm_inv, h2, inv_one] at h1
    exact lt_irrefl _ h1

/-- **The linear normal form.** The weights and the matrix `Λ` depend on `S` only. -/
theorem exists_linear_part (S : Model d →L[ℝ] Model d) (hS : ∃ n : ℕ, ‖S ^ n‖ < 1)
    (U : Model d →L[ℝ] Model d) (hSU : ∀ a b, inner ℝ (S a) (U b) = inner ℝ a b) :
    ∃ (w : Fin d → ℝ) (Λ : Matrix (Fin d) (Fin d) ℝ) (A A' : Model d ≃L[ℝ] Model d),
      (∀ i, 0 < w i) ∧ (∀ i j, Λ i j ≠ 0 → w i = w j) ∧ IsUnit Λ.det ∧
      (∀ z : ℂ, ((Matrix.of fun i j => Real.exp (w j) * Λ i j).charpoly.map
        (algebraMap ℝ ℂ)).IsRoot z → ‖z‖ = 1) ∧
      (∀ a b, inner ℝ (A a) (A' b) = inner ℝ a b) ∧
      (∀ v, (fun i => A (S v) i) = Λ.transpose.mulVec fun i => A v i) ∧
      ∀ v, (Λ.mulVec fun i => A' (U v) i) = fun i => A' v i := by
  have hleft : ∀ v, ContinuousLinearMap.adjoint U (S v) = v := fun v => by
    refine ext_inner_right ℝ fun b => ?_
    rw [ContinuousLinearMap.adjoint_inner_left, hSU]
  have hS0 : ∀ x, S x = 0 → x = 0 := fun x hx => by rw [← hleft x, hx, map_zero]
  obtain ⟨n, hn⟩ := hS
  obtain ⟨b, w, hw, hbw, hunit⟩ := exists_weight_basis (S : Model d →ₗ[ℝ] Model d)
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d)) fun z hz => by
      have h1 : ((S : Model d →ₗ[ℝ] Model d).charpoly.map (algebraMap ℝ ℂ)).IsRoot z := by
        obtain ⟨q, hq⟩ := LinearMap.minpoly_dvd_charpoly (S : Model d →ₗ[ℝ] Model d)
        rw [Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap, hq, map_mul, hz, zero_mul]
      obtain ⟨x, y, hxy, h⟩ := exists_eigPair _ h1
      exact ⟨norm_pos_iff.2 (IsEigPair.ne_zero (S := S) hS0 hxy h), IsEigPair.norm_lt_one hn hxy h⟩
  set M := LinearMap.toMatrix b b (S : Model d →ₗ[ℝ] Model d) with hM
  let A : Model d ≃L[ℝ] Model d := (b.equivFun.trans
    (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm).toContinuousLinearEquiv
  have hA : ∀ v, (fun i => A v i) = b.repr v := fun v => rfl
  let A' : Model d ≃L[ℝ] Model d := ContinuousLinearEquiv.equivOfInverse
    (ContinuousLinearMap.adjoint (A.symm : Model d →L[ℝ] Model d))
    (ContinuousLinearMap.adjoint (A : Model d →L[ℝ] Model d))
    (fun v => ext_inner_right ℝ fun c => by
      rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]
      simp)
    (fun v => ext_inner_right ℝ fun c => by
      rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]
      simp)
  have hAA' : ∀ a c, inner ℝ (A a) (A' c) = inner ℝ a c := fun a c => by
    change inner ℝ (A a) (ContinuousLinearMap.adjoint (A.symm : Model d →L[ℝ] Model d) c) = _
    rw [ContinuousLinearMap.adjoint_inner_right]
    simp
  have hAS : ∀ v, (fun i => A (S v) i) = M.transpose.transpose.mulVec fun i => A v i := fun v => by
    rw [hA, hA, Matrix.transpose_transpose]
    exact (LinearMap.toMatrix_mulVec_repr b b (S : Model d →ₗ[ℝ] Model d) v).symm
  refine ⟨w, M.transpose, A, A', hw, fun i j h => (hbw j i h).symm, ?_, fun z hz => ?_, hAA',
    hAS, fun v => ?_⟩
  · rw [Matrix.det_transpose]
    refine Matrix.isUnit_det_of_left_inverse (B := LinearMap.toMatrix b b
      (ContinuousLinearMap.adjoint U : Model d →ₗ[ℝ] Model d)) ?_
    rw [hM, ← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_id b]
    congr 1
    ext1 v
    exact hleft v
  · refine hunit z ?_
    have h1 : (Matrix.of fun i j => Real.exp (w j) * M.transpose i j) =
        (Matrix.of fun i j => Real.exp (w i) * M i j).transpose := by
      ext i j
      rfl
    rwa [h1, Matrix.charpoly_transpose] at hz
  · refine dotProduct_eq _ _ fun c => ?_
    obtain ⟨a, rfl⟩ : ∃ a, c = fun i => A a i :=
      ⟨A.symm (WithLp.toLp 2 c), by rw [A.apply_symm_apply]⟩
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ← hAS,
      ← inner_eq_dotProduct, hAA', hSU, dotProduct_comm, ← inner_eq_dotProduct, hAA']

end ContactRigidity
