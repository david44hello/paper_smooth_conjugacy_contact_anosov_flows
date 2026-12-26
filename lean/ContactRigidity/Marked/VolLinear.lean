-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The volume of the unit ball of covectors

Let `T : E ≃ F` be a linear isomorphism between Euclidean spaces of the same dimension. It pulls the
dual unit ball of `F` back to the set of covectors `η` on `E` with `‖η ∘ T⁻¹‖ ≤ 1`. We show that the
volume of this set is the volume of the dual unit ball of `E` times the square root of the Gram
determinant of the vectors `T bᵢ`, where `b` is a basis of `E`, up to the same factor for `b`
itself. -/

@[expose] public section

open MeasureTheory Module

namespace ContactRigidity

variable {ι E F : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem det_gram_map (b : Basis ι ℝ E) (L : E →ₗ[ℝ] E) :
    (Matrix.gram ℝ fun i => L (b i)).det = LinearMap.det L ^ 2 * (Matrix.gram ℝ b).det := by
  have h1 : Matrix.gram ℝ (fun i => L (b i)) =
      LinearMap.BilinForm.toMatrix b (LinearMap.BilinForm.comp (innerₗ E) L L) := by
    ext i j
    simp [Matrix.gram_apply, LinearMap.BilinForm.toMatrix_apply]
  have h2 : Matrix.gram ℝ b = LinearMap.BilinForm.toMatrix b (innerₗ E) := by
    ext i j
    simp [Matrix.gram_apply, LinearMap.BilinForm.toMatrix_apply]
  rw [h1, h2, LinearMap.BilinForm.toMatrix_comp b b]
  simp only [Matrix.det_mul, Matrix.det_transpose, LinearMap.det_toMatrix]
  ring

/-- The unit covectors for the inner product that `T : E ≃ F` pulls back from `F`. The zero covector
is left out. -/
def dualBall (T : E ≃L[ℝ] F) : Set (E →L[ℝ] ℝ) := {η | η ≠ 0 ∧ ‖η ∘L (T.symm : F →L[ℝ] E)‖ ≤ 1}

/-- Precomposition with a linear map, on the continuous dual. -/
def dualComp (L : E →L[ℝ] E) : (E →L[ℝ] ℝ) →ₗ[ℝ] (E →L[ℝ] ℝ) where
  toFun η := η ∘L L
  map_add' _ _ := ContinuousLinearMap.add_comp _ _ _
  map_smul' _ _ := ContinuousLinearMap.smul_comp _ _ _

variable [FiniteDimensional ℝ E]

theorem det_dualComp (L : E →L[ℝ] E) : LinearMap.det (dualComp L) =
    LinearMap.det (L : E →ₗ[ℝ] E) := by
  have h : dualComp L = (LinearMap.toContinuousLinearMap (E := E) (F' := ℝ) (𝕜 := ℝ)).toLinearMap ∘ₗ
      (L : E →ₗ[ℝ] E).dualMap ∘ₗ
        (LinearMap.toContinuousLinearMap (E := E) (F' := ℝ) (𝕜 := ℝ)).symm.toLinearMap := by
    ext η v
    rfl
  rw [h, LinearMap.det_conj, LinearMap.det_dualMap]

variable [FiniteDimensional ℝ F] [MeasurableSpace (E →L[ℝ] ℝ)] [BorelSpace (E →L[ℝ] ℝ)]

theorem haar_dualBall (ρ : Measure (E →L[ℝ] ℝ)) [ρ.IsAddHaarMeasure] (T : E ≃L[ℝ] F)
    (b : Basis ι ℝ E) :
    ENNReal.ofReal √(Matrix.gram ℝ b).det * ρ (dualBall T) =
      ENNReal.ofReal √(Matrix.gram ℝ fun i => T (b i)).det *
        ρ (dualBall (ContinuousLinearEquiv.refl ℝ E)) := by
  have hd : finrank ℝ F = finrank ℝ E := T.toLinearEquiv.finrank_eq.symm
  let U : F ≃ₗᵢ[ℝ] E := (stdOrthonormalBasis ℝ F).equiv (stdOrthonormalBasis ℝ E) (finCongr hd)
  let L : E ≃L[ℝ] E := T.trans U.toContinuousLinearEquiv
  have hset : dualBall T =
      dualComp (L : E →L[ℝ] E) '' dualBall (ContinuousLinearEquiv.refl ℝ E) := by
    have hnorm : ∀ η : E →L[ℝ] ℝ, ‖(η ∘L (L : E →L[ℝ] E)) ∘L (T.symm : F →L[ℝ] E)‖ = ‖η‖ := by
      intro η
      have h1 : (η ∘L (L : E →L[ℝ] E)) ∘L (T.symm : F →L[ℝ] E) =
          η ∘L (U.toContinuousLinearEquiv : F →L[ℝ] E) := by
        ext v
        simp [L]
      rw [h1]
      exact ContinuousLinearMap.opNorm_comp_linearIsometryEquiv η U
    ext η
    constructor
    · rintro ⟨h0, h1⟩
      have h2 : (η ∘L (L.symm : E →L[ℝ] E)) ∘L (L : E →L[ℝ] E) = η := by
        ext v
        simp
      refine ⟨η ∘L (L.symm : E →L[ℝ] E), ⟨fun h => h0 ?_, ?_⟩, h2⟩
      · rw [← h2, h, ContinuousLinearMap.zero_comp]
      · rw [← h2, hnorm] at h1
        simpa using h1
    · rintro ⟨η, ⟨h0, h1⟩, rfl⟩
      refine ⟨fun h => h0 ?_, ?_⟩
      · ext v
        have h2 := DFunLike.congr_fun h (L.symm v)
        simpa [dualComp] using h2
      · change ‖(η ∘L (L : E →L[ℝ] E)) ∘L (T.symm : F →L[ℝ] E)‖ ≤ 1
        rw [hnorm]
        simpa using h1
  have hgram : (Matrix.gram ℝ fun i => T (b i)).det =
      LinearMap.det ((L : E →L[ℝ] E) : E →ₗ[ℝ] E) ^ 2 * (Matrix.gram ℝ b).det := by
    rw [← det_gram_map]
    congr 1
    ext i j
    simp only [Matrix.gram_apply]
    exact (U.inner_map_map _ _).symm
  rw [hset, Measure.addHaar_image_linearMap, det_dualComp, hgram, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq_eq_abs, ENNReal.ofReal_mul (abs_nonneg _)]
  ring

omit [FiniteDimensional ℝ E] [BorelSpace (E →L[ℝ] ℝ)] in
/-- The unit covectors form a set of positive volume. -/
theorem haar_dualBall_ne_zero (ρ : Measure (E →L[ℝ] ℝ)) [ρ.IsAddHaarMeasure] [Nontrivial E] :
    ρ (dualBall (ContinuousLinearEquiv.refl ℝ E)) ≠ 0 := by
  have ho : IsOpen (Metric.ball (0 : E →L[ℝ] ℝ) 1 \ {0}) :=
    Metric.isOpen_ball.sdiff isClosed_singleton
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  obtain ⟨η, hη⟩ : ∃ η : E →L[ℝ] ℝ, η ≠ 0 :=
    ⟨innerSL ℝ v, fun h => hv (inner_self_eq_zero.1 (DFunLike.congr_fun h v))⟩
  have hη' : 0 < ‖η‖ := norm_pos_iff.2 hη
  have hne : (Metric.ball (0 : E →L[ℝ] ℝ) 1 \ {0}).Nonempty := by
    refine ⟨(2 * ‖η‖)⁻¹ • η, ?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_smul, norm_inv, norm_mul, norm_norm, Real.norm_ofNat]
      field_simp
      norm_num
    · simp [hη]
  refine fun h => ho.measure_ne_zero ρ hne (measure_mono_null ?_ h)
  rintro ζ ⟨h1, h2⟩
  refine ⟨h2, ?_⟩
  have h3 := (mem_ball_zero_iff.1 h1).le
  simpa using h3

omit [BorelSpace (E →L[ℝ] ℝ)] in
/-- The unit covectors form a set of finite volume. -/
theorem haar_dualBall_ne_top (ρ : Measure (E →L[ℝ] ℝ)) [ρ.IsAddHaarMeasure] :
    ρ (dualBall (ContinuousLinearEquiv.refl ℝ E)) ≠ ⊤ := by
  refine ((measure_mono ?_).trans_lt (measure_closedBall_lt_top (μ := ρ) (x := 0) (r := 1))).ne
  rintro ζ ⟨-, h2⟩
  rw [mem_closedBall_zero_iff]
  simpa using h2

end ContactRigidity
