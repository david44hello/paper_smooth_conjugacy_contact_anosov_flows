-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ContactRigidity.Local.GeneratingGerm
public import ContactRigidity.Local.Cohomological

/-!
# One step of the normal form

Two germs `x`, `y` with the same pullback of the symplectic form satisfy the relation of a
generating function `σ · Λ u + h` up to order `m`. The defect is, up to order `m + 1`, the gradient
of a homogeneous polynomial. A symplectic change of coordinates makes this polynomial balanced.
-/

@[expose] public section

open MvPolynomial Filter Topology Asymptotics
open scoped ContDiff

namespace ContactRigidity

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The quadratic polynomial `σ · Λ u`. -/
noncomputable def quad (Λ : Matrix ι ι ℝ) : MvPolynomial (ι ⊕ ι) ℝ :=
  ∑ i, ∑ j, C (Λ i j) * (X (.inl i) * X (.inr j))

theorem pderiv_quad_inl (Λ : Matrix ι ι ℝ) (i : ι) :
    pderiv (.inl i) (quad Λ) = ∑ j, C (Λ i j) * X (.inr j) := by
  simp only [quad, map_sum, pderiv_mul, pderiv_X]
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hk
    simp [hk]
  · simp

theorem pderiv_quad_inr (Λ : Matrix ι ι ℝ) (i : ι) :
    pderiv (.inr i) (quad Λ) = ∑ j, C (Λ j i) * X (.inl j) := by
  simp only [quad, map_sum, pderiv_mul, pderiv_X]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro l _ hl
    simp [hl]
  · simp

theorem polyGrad_quad (Λ : Matrix ι ι ℝ) (p : ι ⊕ ι → ℝ) : polyGrad (quad Λ) p =
    Sum.elim (Λ.mulVec fun i => p (.inr i)) (Λ.transpose.mulVec fun i => p (.inl i)) := by
  funext j
  rcases j with j | j
  · rw [polyGrad, pderiv_quad_inl]
    simp [Matrix.mulVec, dotProduct]
  · rw [polyGrad, pderiv_quad_inr]
    simp [Matrix.mulVec, dotProduct]

/-- The gradient of `σ · Λ u` as a linear map. -/
noncomputable def quadL (Λ : Matrix ι ι ℝ) : (ι ⊕ ι → ℝ) →L[ℝ] (ι ⊕ ι → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := polyGrad (quad Λ)
      map_add' := fun p q => by
        simp only [polyGrad_quad]
        have h1 : (fun i => (p + q) (.inr i)) = (fun i => p (.inr i)) + fun i => q (.inr i) := rfl
        have h2 : (fun i => (p + q) (.inl i)) = (fun i => p (.inl i)) + fun i => q (.inl i) := rfl
        rw [h1, h2, Matrix.mulVec_add, Matrix.mulVec_add]
        funext j
        rcases j with j | j <;> rfl
      map_smul' := fun c p => by
        simp only [polyGrad_quad]
        have h1 : (fun i => (c • p) (.inr i)) = c • fun i => p (.inr i) := rfl
        have h2 : (fun i => (c • p) (.inl i)) = c • fun i => p (.inl i) := rfl
        rw [h1, h2, Matrix.mulVec_smul, Matrix.mulVec_smul]
        funext j
        rcases j with j | j <;> rfl }

theorem quadL_apply (Λ : Matrix ι ι ℝ) (p : ι ⊕ ι → ℝ) : quadL Λ p = polyGrad (quad Λ) p := rfl

omit [Fintype ι] [DecidableEq ι] in
theorem polyGrad_add (J h : MvPolynomial (ι ⊕ ι) ℝ) (p : ι ⊕ ι → ℝ) :
    polyGrad (J + h) p = polyGrad J p + polyGrad h p := by
  funext j
  simp [polyGrad]

omit [DecidableEq ι] in
theorem isBigO_polyGrad {h : MvPolynomial (ι ⊕ ι) ℝ} {m : ℕ} (hh : MinDeg (m + 1) h) :
    polyGrad h =O[𝓝 0] fun p => ‖p‖ ^ m :=
  isBigO_pi.2 fun j => (hh.pderiv j).isBigO (x := fun p : ι ⊕ ι → ℝ => p) isBigO_coord

theorem polyGrad_zero {h : MvPolynomial (ι ⊕ ι) ℝ} (hh : MinDeg 3 h) : polyGrad h 0 = 0 :=
  IsBigO.eq_zero_of_norm_pow (n := 2) (by simpa using isBigO_polyGrad hh) (by omega)

/-- **Germs of generating functions** `σ · Λ u + h`, `h` of degree at least three. -/
theorem exists_quad_germ {Λ : Matrix ι ι ℝ} (hΛ : IsUnit Λ.det) {h : MvPolynomial (ι ⊕ ι) ℝ}
    (hh : MinDeg 3 h) :
    ∃ N : (ι ⊕ ι → ℝ) → ι ⊕ ι → ℝ, N 0 = 0 ∧ ContDiffAt ℝ ∞ N 0 ∧ IsSympGerm symp symp N ∧
      (∀ᶠ z in 𝓝 0, genErr (quad Λ + h) z (N z) = 0) ∧
      ∀ᶠ q : (ι ⊕ ι → ℝ) × (ι ⊕ ι → ℝ) in 𝓝 0, q.2 =
        N (q.1 - toFst 0 (genErr (quad Λ + h) q.1 q.2)) + toSnd 0
            (genErr (quad Λ + h) q.1 q.2) := by
  have h1 : HasFDerivAt (polyGrad (quad Λ + h)) (quadL Λ + 0) 0 := by
    have h2 : HasFDerivAt (polyGrad h) (0 : (ι ⊕ ι → ℝ) →L[ℝ] (ι ⊕ ι → ℝ)) 0 :=
      IsBigO.hasFDerivAt (n := 2) (by simpa using isBigO_polyGrad hh) (by omega)
    exact ((quadL Λ).hasFDerivAt.add h2).congr_of_eventuallyEq
      (Eventually.of_forall fun p => polyGrad_add _ _ p)
  have h2 : polyHess (quad Λ + h) 0 = quadL Λ := by
    rw [(hasFDerivAt_polyGrad (quad Λ + h) 0).unique h1, add_zero]
  refine exists_gen_germ _ ?_ fun v hv hv' => ?_
  · rw [polyGrad_add, polyGrad_zero hh, ← quadL_apply, map_zero, add_zero]
  · have h3 : (Λ.mulVec fun i => v (.inr i)) = 0 := by
      funext i
      have h4 := hv' i
      rw [h2, quadL_apply, polyGrad_quad] at h4
      exact h4
    have h5 : (fun i => v (.inr i)) = 0 := by
      have h6 := congrArg Λ⁻¹.mulVec h3
      rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hΛ, Matrix.one_mulVec,
        Matrix.mulVec_zero] at h6
    funext j
    rcases j with j | j
    · exact hv j
    · exact congrFun h5 j

section Gradient

omit [Fintype ι] [DecidableEq ι] in
theorem eval_pderiv_aeval {σ τ : Type*} [Fintype σ] (f : σ → MvPolynomial τ ℝ)
    (φ : MvPolynomial σ ℝ) (z : τ → ℝ) (j : τ) : eval z (pderiv j (aeval f φ)) =
      ∑ k, eval z (pderiv j (f k)) * eval (fun k => eval z (f k)) (pderiv k φ) := by
  classical
  induction φ using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, pderiv_mul, map_add, hp, pderiv_X, eval_X, mul_add,
      Finset.sum_add_distrib, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      ring
    · rw [Finset.sum_eq_single i]
      · rw [Pi.single_eq_same, map_one, mul_one, eval_aeval_eq]
        ring
      · intro k _ hk
        rw [Pi.single_eq_of_ne hk.symm, map_zero, mul_zero, mul_zero]
      · simp

/-- The point `(a, Λ b)`. -/
noncomputable def linFst (Λ : Matrix ι ι ℝ) (z : ι ⊕ ι → ℝ) : ι ⊕ ι → ℝ := toFst z (quadL Λ z)

/-- The point `(Λᵀ a, b)`. -/
noncomputable def linSnd (Λ : Matrix ι ι ℝ) (z : ι ⊕ ι → ℝ) : ι ⊕ ι → ℝ := toSnd z (quadL Λ z)

theorem linFst_eq (Λ : Matrix ι ι ℝ) (z : ι ⊕ ι → ℝ) : linFst Λ z = fun k => eval z
    (Sum.elim (fun i => X (.inl i)) (fun i => ∑ j, C (Λ i j) * X (.inr j)) k :
      MvPolynomial (ι ⊕ ι) ℝ) := by
  funext k
  rcases k with k | k <;>
    simp [linFst, toFst, quadL_apply, polyGrad_quad, Matrix.mulVec, dotProduct]

theorem linSnd_eq (Λ : Matrix ι ι ℝ) (z : ι ⊕ ι → ℝ) : linSnd Λ z = fun k => eval z
    (Sum.elim (fun i => ∑ j, C (Λ j i) * X (.inl j)) (fun i => X (.inr i)) k :
      MvPolynomial (ι ⊕ ι) ℝ) := by
  funext k
  rcases k with k | k <;>
    simp [linSnd, toSnd, quadL_apply, polyGrad_quad, Matrix.mulVec, dotProduct]

theorem grad_subFst_inl (Λ : Matrix ι ι ℝ) (φ : MvPolynomial (ι ⊕ ι) ℝ) (z : ι ⊕ ι → ℝ) (i : ι) :
    polyGrad (subFst Λ φ) z (.inl i) = ∑ k, Λ i k * polyGrad φ (linSnd Λ z) (.inl k) := by
  rw [polyGrad, subFst, eval_pderiv_aeval, ← linSnd_eq, Fintype.sum_sum_type]
  simp [polyGrad, pderiv_X, Pi.single_apply]

theorem grad_subFst_inr (Λ : Matrix ι ι ℝ) (φ : MvPolynomial (ι ⊕ ι) ℝ) (z : ι ⊕ ι → ℝ) (i : ι) :
    polyGrad (subFst Λ φ) z (.inr i) = polyGrad φ (linSnd Λ z) (.inr i) := by
  rw [polyGrad, subFst, eval_pderiv_aeval, ← linSnd_eq, Fintype.sum_sum_type]
  simp [polyGrad, pderiv_X, Pi.single_apply]

theorem grad_subSnd_inl (Λ : Matrix ι ι ℝ) (φ : MvPolynomial (ι ⊕ ι) ℝ) (z : ι ⊕ ι → ℝ) (i : ι) :
    polyGrad (subSnd Λ φ) z (.inl i) = polyGrad φ (linFst Λ z) (.inl i) := by
  rw [polyGrad, subSnd, eval_pderiv_aeval, ← linFst_eq, Fintype.sum_sum_type]
  simp [polyGrad, pderiv_X, Pi.single_apply]

theorem grad_subSnd_inr (Λ : Matrix ι ι ℝ) (φ : MvPolynomial (ι ⊕ ι) ℝ) (z : ι ⊕ ι → ℝ) (i : ι) :
    polyGrad (subSnd Λ φ) z (.inr i) = ∑ k, Λ k i * polyGrad φ (linFst Λ z) (.inr k) := by
  rw [polyGrad, subSnd, eval_pderiv_aeval, ← linFst_eq, Fintype.sum_sum_type]
  simp [polyGrad, pderiv_X, Pi.single_apply]

end Gradient

section Change

variable {E : Type*} [NormedAddCommGroup E]

omit [DecidableEq ι] in
theorem isBigO_mix {x y : E → ι ⊕ ι → ℝ} {n : ℕ} (hx : x =O[𝓝 0] fun z => ‖z‖ ^ n)
    (hy : y =O[𝓝 0] fun z => ‖z‖ ^ n) :
    (fun z => mix (x z) (y z)) =O[𝓝 0] fun z => ‖z‖ ^ n := by
  refine isBigO_pi.2 fun j => ?_
  rcases j with j | j
  · exact isBigO_pi.1 hx (.inl j)
  · exact isBigO_pi.1 hy (.inr j)

/-- The relation of a germ generated by `σ · u + φ`. -/
theorem genErr_one_eq_zero {φ : MvPolynomial (ι ⊕ ι) ℝ} {x x' : ι ⊕ ι → ℝ}
    (h : genErr (quad 1 + φ) x x' = 0) (i : ι) :
    x' (.inr i) = x (.inr i) - polyGrad φ (mix x x') (.inl i) ∧
    x' (.inl i) = x (.inl i) + polyGrad φ (mix x x') (.inr i) := by
  have h1 := congrFun h (.inl i)
  have h2 := congrFun h (.inr i)
  simp only [genErr, polyGrad_add, Pi.add_apply, polyGrad_quad, Sum.elim_inl, Sum.elim_inr,
    Matrix.transpose_one, Matrix.one_mulVec, Pi.zero_apply, swp, mix] at h1 h2
  constructor
  · simp only [mix]; linarith
  · simp only [mix]; linarith

/-- A germ generated by `σ · u + φ` with `φ` of degree `m + 1` moves points by `O (‖z‖ ^ m)`. -/
theorem isBigO_change {φ : MvPolynomial (ι ⊕ ι) ℝ} {m : ℕ} (hφ : MinDeg (m + 1) φ)
    {θ : (ι ⊕ ι → ℝ) → ι ⊕ ι → ℝ} (hθ0 : θ 0 = 0) (hθ : ContDiffAt ℝ ∞ θ 0)
    (hrel : ∀ᶠ z in 𝓝 0, genErr (quad 1 + φ) z (θ z) = 0) {x : E → ι ⊕ ι → ℝ}
    (hx : x =O[𝓝 0] fun z => ‖z‖ ^ 1) :
    ((fun z => θ (x z)) =O[𝓝 0] fun z => ‖z‖ ^ 1) ∧
    ((fun z => θ (x z) - x z) =O[𝓝 0] fun z => ‖z‖ ^ m) ∧
    ∀ᶠ z in 𝓝 0, genErr (quad 1 + φ) (x z) (θ (x z)) = 0 := by
  have ht : Tendsto x (𝓝 0) (𝓝 0) := by
    refine hx.trans_tendsto ?_
    have h1 := (continuous_norm (E := E)).tendsto 0
    simpa using h1
  have h1 : (fun z => θ (x z)) =O[𝓝 0] fun z => ‖z‖ ^ 1 := by
    refine ((isBigO_one hθ hθ0).comp_tendsto ht).trans ?_
    simpa [Function.comp_def] using hx.norm_left
  have h2 := ht.eventually hrel
  refine ⟨h1, ?_, h2⟩
  have h3 : ∀ j, (fun z => polyGrad φ (mix (x z) (θ (x z))) j) =O[𝓝 0] fun z => ‖z‖ ^ m :=
    fun j => (hφ.pderiv j).isBigO (isBigO_pi.1 (isBigO_mix hx h1))
  refine isBigO_pi.2 fun j => ?_
  rcases j with j | j
  · refine (h3 (.inr j)).congr' ?_ EventuallyEq.rfl
    filter_upwards [h2] with z hz
    rw [Pi.sub_apply, (genErr_one_eq_zero hz j).2]
    ring
  · refine (h3 (.inl j)).neg_left.congr' ?_ EventuallyEq.rfl
    filter_upwards [h2] with z hz
    rw [Pi.sub_apply, (genErr_one_eq_zero hz j).1]
    ring

end Change

/-- **The new defect.** If the defect is the gradient of `H` up to order `m + 1` and
`H + φ (Λᵀ σ, u) - φ (σ, Λ u) = g`, then the change of coordinates generated by `σ · u + φ` lowers
the defect with respect to `h + g` to order `m + 1`. -/
theorem isBigO_genErr_change {Λ : Matrix ι ι ℝ} {m : ℕ} (hm : 2 ≤ m)
    {x y : (ι ⊕ ι → ℝ) → ι ⊕ ι → ℝ}
    (hx : (fun z => x z - linFst Λ z) =O[𝓝 0] fun z => ‖z‖ ^ 2)
    (hy : (fun z => y z - linSnd Λ z) =O[𝓝 0] fun z => ‖z‖ ^ 2)
    {h H φ g : MvPolynomial (ι ⊕ ι) ℝ} (hh : MinDeg 3 h) (hφ : MinDeg (m + 1) φ)
    (hg : MinDeg (m + 1) g)
    (hE : ∀ j, (fun z => genErr (quad Λ + h) (x z) (y z) j - polyGrad H z j) =O[𝓝 0]
      fun z => ‖z‖ ^ (m + 1))
    (hH : H + subFst Λ φ - subSnd Λ φ = g)
    {θ : (ι ⊕ ι → ℝ) → ι ⊕ ι → ℝ} (hθ0 : θ 0 = 0) (hθ : ContDiffAt ℝ ∞ θ 0)
    (hrel : ∀ᶠ z in 𝓝 0, genErr (quad 1 + φ) z (θ z) = 0) :
    (fun z => genErr (quad Λ + (h + g)) (θ (x z)) (θ (y z))) =O[𝓝 0] fun z => ‖z‖ ^ (m + 1) := by
  have hid : (fun z : ι ⊕ ι → ℝ => z) =O[𝓝 0] fun z => ‖z‖ ^ 1 := isBigO_pi.2 isBigO_coord
  have hq : (fun z => quadL Λ z) =O[𝓝 0] fun z : ι ⊕ ι → ℝ => ‖z‖ ^ 1 :=
    ((quadL Λ).isBigO_id _).trans hid
  have hlf : (fun z => linFst Λ z) =O[𝓝 0] fun z => ‖z‖ ^ 1 := by
    refine isBigO_pi.2 fun j => ?_
    rcases j with j | j
    · exact isBigO_pi.1 hid (.inl j)
    · exact isBigO_pi.1 hq (.inl j)
  have hls : (fun z => linSnd Λ z) =O[𝓝 0] fun z => ‖z‖ ^ 1 := by
    refine isBigO_pi.2 fun j => ?_
    rcases j with j | j
    · exact isBigO_pi.1 hq (.inr j)
    · exact isBigO_pi.1 hid (.inr j)
  have hx1 : x =O[𝓝 0] fun z => ‖z‖ ^ 1 :=
    ((hx.trans (isBigO_norm_pow one_le_two)).add hlf).congr_left fun z => by simp
  have hy1 : y =O[𝓝 0] fun z => ‖z‖ ^ 1 :=
    ((hy.trans (isBigO_norm_pow one_le_two)).add hls).congr_left fun z => by simp
  obtain ⟨hx2, hx3, hx4⟩ := isBigO_change hφ hθ0 hθ hrel hx1
  obtain ⟨hy2, hy3, hy4⟩ := isBigO_change hφ hθ0 hθ hrel hy1
  -- the mixed points
  have hP : (fun z => mix (x z) (θ (x z)) - linFst Λ z) =O[𝓝 0] fun z => ‖z‖ ^ 2 := by
    have h1 := (hx3.trans (isBigO_norm_pow hm)).add hx
    refine isBigO_pi.2 fun j => ?_
    rcases j with j | j
    · exact isBigO_pi.1 hx (.inl j)
    · refine (isBigO_pi.1 h1 (.inr j)).congr_left fun z => ?_
      simp [mix]
  have hQ : (fun z => mix (y z) (θ (y z)) - linSnd Λ z) =O[𝓝 0] fun z => ‖z‖ ^ 2 := by
    have h1 := (hy3.trans (isBigO_norm_pow hm)).add hy
    refine isBigO_pi.2 fun j => ?_
    rcases j with j | j
    · exact isBigO_pi.1 hy (.inl j)
    · refine (isBigO_pi.1 h1 (.inr j)).congr_left fun z => ?_
      simp [mix]
  have hR : (fun z => mix (θ (x z)) (θ (y z)) - z) =O[𝓝 0] fun z => ‖z‖ ^ 2 := by
    have h1 := (hx3.trans (isBigO_norm_pow hm)).add hx
    have h2 := (hy3.trans (isBigO_norm_pow hm)).add hy
    refine isBigO_pi.2 fun j => ?_
    rcases j with j | j
    · refine (isBigO_pi.1 h1 (.inl j)).congr_left fun z => ?_
      simp [mix, linFst, toFst]
    · refine (isBigO_pi.1 h2 (.inr j)).congr_left fun z => ?_
      simp [mix, linSnd, toSnd]
  have hS : (fun z => mix (x z) (y z) - mix (θ (x z)) (θ (y z))) =O[𝓝 0]
      fun z => ‖z‖ ^ (m - 1 + 1) := by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ m)]
    refine isBigO_pi.2 fun j => ?_
    rcases j with j | j
    · exact (isBigO_pi.1 hx3 (.inl j)).neg_left.congr_left fun z => by simp [mix]
    · exact (isBigO_pi.1 hy3 (.inr j)).neg_left.congr_left fun z => by simp [mix]
  -- the four comparisons
  have e1 : ∀ j, (fun z => polyGrad φ (mix (x z) (θ (x z))) j - polyGrad φ (linFst Λ z) j) =O[𝓝 0]
      fun z => ‖z‖ ^ (m + 1) := fun j =>
    (hφ.pderiv j).isBigO_sub (isBigO_pi.1 (isBigO_mix hx1 hx2)) (isBigO_pi.1 hlf) (isBigO_pi.1 hP)
  have e2 : ∀ j, (fun z => polyGrad φ (mix (y z) (θ (y z))) j - polyGrad φ (linSnd Λ z) j) =O[𝓝 0]
      fun z => ‖z‖ ^ (m + 1) := fun j =>
    (hφ.pderiv j).isBigO_sub (isBigO_pi.1 (isBigO_mix hy1 hy2)) (isBigO_pi.1 hls) (isBigO_pi.1 hQ)
  have e3 : ∀ j, (fun z => polyGrad g (mix (θ (x z)) (θ (y z))) j - polyGrad g z j) =O[𝓝 0]
      fun z => ‖z‖ ^ (m + 1) := fun j =>
    (hg.pderiv j).isBigO_sub (isBigO_pi.1 (isBigO_mix hx2 hy2)) (isBigO_pi.1 hid) (isBigO_pi.1 hR)
  have e4 : ∀ j, (fun z => polyGrad h (mix (x z) (y z)) j -
      polyGrad h (mix (θ (x z)) (θ (y z))) j) =O[𝓝 0] fun z => ‖z‖ ^ (m + 1) := fun j => by
    have h1 := (hh.pderiv j).isBigO_sub (isBigO_pi.1 (isBigO_mix hx1 hy1))
      (isBigO_pi.1 (isBigO_mix hx2 hy2)) (isBigO_pi.1 hS)
    rwa [show 2 + (m - 1) = m + 1 by omega] at h1
  have hgrad : ∀ z j, polyGrad H z j + polyGrad (subFst Λ φ) z j - polyGrad (subSnd Λ φ) z j =
      polyGrad g z j := fun z j => by
    rw [← hH]
    simp [polyGrad]
  refine isBigO_pi.2 fun j => ?_
  rcases j with i | i
  · have h1 := ((((hE (.inl i)).add (e4 (.inl i))).sub (e1 (.inl i))).sub (e3 (.inl i))).add
      (IsBigO.fun_sum fun k (_ : k ∈ Finset.univ) => (e2 (.inl k)).const_mul_left (Λ i k))
    refine h1.congr' ?_ EventuallyEq.rfl
    filter_upwards [hx4, hy4] with z h2 h3
    have h4 := hgrad z (.inl i)
    rw [grad_subFst_inl, grad_subSnd_inl] at h4
    have h5 : ∀ k, θ (y z) (.inr k) = y z (.inr k) - polyGrad φ (mix (y z) (θ (y z))) (.inl k) :=
      fun k => (genErr_one_eq_zero h3 k).1
    have h6 := (genErr_one_eq_zero h2 i).1
    simp only [genErr, polyGrad_add, Pi.add_apply, polyGrad_quad, Sum.elim_inl, Matrix.mulVec,
      dotProduct, swp, mul_sub, Finset.sum_sub_distrib]
    have h7 : ∑ k, Λ i k * mix (θ (x z)) (θ (y z)) (.inr k) = ∑ k, Λ i k * y z (.inr k) -
        ∑ k, Λ i k * polyGrad φ (mix (y z) (θ (y z))) (.inl k) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      change Λ i k * θ (y z) (.inr k) = _
      rw [h5]
      ring
    have h8 : ∑ k, Λ i k * mix (x z) (y z) (.inr k) = ∑ k, Λ i k * y z (.inr k) := rfl
    rw [h7, h8, h6]
    linarith
  · have h1 := ((((hE (.inr i)).add (e4 (.inr i))).add (e2 (.inr i))).sub (e3 (.inr i))).sub
      (IsBigO.fun_sum fun k (_ : k ∈ Finset.univ) => (e1 (.inr k)).const_mul_left (Λ k i))
    refine h1.congr' ?_ EventuallyEq.rfl
    filter_upwards [hx4, hy4] with z h2 h3
    have h4 := hgrad z (.inr i)
    rw [grad_subFst_inr, grad_subSnd_inr] at h4
    have h5 : ∀ k, θ (x z) (.inl k) = x z (.inl k) + polyGrad φ (mix (x z) (θ (x z))) (.inr k) :=
      fun k => (genErr_one_eq_zero h2 k).2
    have h6 := (genErr_one_eq_zero h3 i).2
    simp only [genErr, polyGrad_add, Pi.add_apply, polyGrad_quad, Sum.elim_inr, Matrix.mulVec,
      dotProduct, swp, mul_sub, Finset.sum_sub_distrib, Matrix.transpose_apply]
    have h7 : ∑ k, Λ k i * mix (θ (x z)) (θ (y z)) (.inl k) = ∑ k, Λ k i * x z (.inl k) +
        ∑ k, Λ k i * polyGrad φ (mix (x z) (θ (x z))) (.inr k) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      change Λ k i * θ (x z) (.inl k) = _
      rw [h5]
      ring
    have h8 : ∑ k, Λ k i * mix (x z) (y z) (.inl k) = ∑ k, Λ k i * x z (.inl k) := rfl
    rw [h7, h8, h6]
    linarith

end ContactRigidity
