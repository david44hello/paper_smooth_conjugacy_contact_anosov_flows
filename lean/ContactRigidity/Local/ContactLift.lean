-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ContactRigidity.Local.LinearSplitting
public import ContactRigidity.Local.Taylor
public import ContactRigidity.Local.ModelLemmas

/-!
# The lift of a symplectic germ to the contact chart

For a map `g` of `ℝᵈ × ℝᵈ` the one-form `⟨g₂, dg₁⟩ - ⟨w₂, dw₁⟩` is closed near `0` if and only if
`g` is symplectic near `0`. A primitive of it is the change of the first coordinate that makes `g` a
strict contact map. The generating function of a balanced model gives the change of the first
coordinate under the return map.
-/

@[expose] public section

open Filter Topology MvPolynomial Metric Set
open scoped ContDiff

namespace ContactRigidity

variable {d : ℕ}

/-- The one-form `⟨g₂, dg₁⟩ - ⟨w₂, dw₁⟩`. -/
noncomputable def liouv (g : Model d × Model d → Model d × Model d) (w : Model d × Model d) :
    Model d × Model d →L[ℝ] ℝ :=
  (innerSL ℝ (g w).2).comp ((ContinuousLinearMap.fst ℝ (Model d) (Model d)).comp (fderiv ℝ g w)) -
    (innerSL ℝ w.2).comp (ContinuousLinearMap.fst ℝ (Model d) (Model d))

theorem liouv_apply (g : Model d × Model d → Model d × Model d) (w δ : Model d × Model d) :
    liouv g w δ = inner ℝ (g w).2 (fderiv ℝ g w δ).1 - inner ℝ w.2 δ.1 := rfl

theorem contDiffAt_liouv {g : Model d × Model d → Model d × Model d} {w : Model d × Model d}
    {n : WithTop ℕ∞} (hg : ContDiffAt ℝ (n + 1) g w) : ContDiffAt ℝ n (liouv g) w := by
  have h1 : ContDiffAt ℝ n (fderiv ℝ g) w := hg.fderiv_right le_rfl
  have h2 : ContDiffAt ℝ n (fun w => innerSL ℝ (g w).2) w :=
    (innerSL ℝ).contDiff.contDiffAt.comp w (contDiff_snd.contDiffAt.comp w (hg.of_le le_self_add))
  have h3 : ContDiffAt ℝ n (fun w : Model d × Model d => innerSL ℝ w.2) w :=
    (innerSL ℝ).contDiff.contDiffAt.comp w contDiffAt_snd
  exact (h2.clm_comp (contDiffAt_const.clm_comp h1)).sub (h3.clm_comp contDiffAt_const)

/-- The exterior derivative of the one-form. -/
theorem fderiv_liouv {g : Model d × Model d → Model d × Model d} {w : Model d × Model d}
    (hg : ContDiffAt ℝ 2 g w) (δ δ' : Model d × Model d) :
    fderiv ℝ (liouv g) w δ δ' - fderiv ℝ (liouv g) w δ' δ =
      stdSymp (fderiv ℝ g w δ') (fderiv ℝ g w δ) - stdSymp δ' δ := by
  have h0 : DifferentiableAt ℝ g w := hg.differentiableAt (by simp)
  have h1 : DifferentiableAt ℝ (fderiv ℝ g) w :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have h2 : DifferentiableAt ℝ (liouv g) w :=
    (contDiffAt_liouv (n := 1) (by simpa [one_add_one_eq_two] using hg)).differentiableAt (by simp)
  have key : ∀ δ δ' : Model d × Model d, fderiv ℝ (liouv g) w δ δ' =
      inner ℝ (g w).2 (fderiv ℝ (fderiv ℝ g) w δ δ').1 +
        inner ℝ (fderiv ℝ g w δ).2 (fderiv ℝ g w δ').1 - inner ℝ δ.2 δ'.1 := by
    intro δ δ'
    have h3 : HasFDerivAt (fun w => liouv g w δ')
        ((ContinuousLinearMap.apply ℝ ℝ δ').comp (fderiv ℝ (liouv g) w)) w :=
      (ContinuousLinearMap.apply ℝ ℝ δ').hasFDerivAt.comp w h2.hasFDerivAt
    have h4 : HasFDerivAt (fun w => (fderiv ℝ g w δ').1) ((ContinuousLinearMap.fst ℝ _ _).comp
        ((ContinuousLinearMap.apply ℝ _ δ').comp (fderiv ℝ (fderiv ℝ g) w))) w :=
      (ContinuousLinearMap.fst ℝ (Model d) (Model d)).hasFDerivAt.comp w
        ((ContinuousLinearMap.apply ℝ (Model d × Model d) δ').hasFDerivAt.comp w h1.hasFDerivAt)
    have h5 : HasFDerivAt (fun w => (g w).2)
        ((ContinuousLinearMap.snd ℝ _ _).comp (fderiv ℝ g w)) w :=
      (ContinuousLinearMap.snd ℝ (Model d) (Model d)).hasFDerivAt.comp w h0.hasFDerivAt
    have h6 : HasFDerivAt (fun w : Model d × Model d => w.2) (ContinuousLinearMap.snd ℝ _ _) w :=
      hasFDerivAt_snd
    have h7 := (h5.inner ℝ h4).sub (h6.inner ℝ (hasFDerivAt_const δ'.1 w))
    have h8 := DFunLike.congr_fun (h3.unique h7) δ
    simpa [fderivInnerCLM_apply] using h8
  have hsymm : fderiv ℝ (fderiv ℝ g) w δ δ' = fderiv ℝ (fderiv ℝ g) w δ' δ :=
    hg.isSymmSndFDerivAt (by simp) δ δ'
  rw [key, key, hsymm]
  simp only [stdSymp]
  rw [real_inner_comm (fderiv ℝ g w δ).2, real_inner_comm (fderiv ℝ g w δ').2,
    real_inner_comm δ.2, real_inner_comm δ'.2]
  ring

/-- If the one-form of `f` has a primitive, then `f` is symplectic. -/
theorem isSymplecticAtZero_of_primitive {f : Model d × Model d → Model d × Model d}
    {K : Model d × Model d → ℝ} (hf : ContDiffAt ℝ ∞ f 0) (hK : ContDiffAt ℝ ∞ K 0)
    (h : ∀ᶠ w in 𝓝 0, ∀ δ, fderiv ℝ K w δ = inner ℝ (f w).2 (fderiv ℝ f w δ).1 - inner ℝ w.2 δ.1) :
    IsSymplecticAtZero f := by
  have hf2 : ∀ᶠ w in 𝓝 0, ContDiffAt ℝ 2 f w :=
    (hf.of_le (by simp)).eventually (by simp)
  have hK2 : ∀ᶠ w in 𝓝 0, ContDiffAt ℝ 2 K w :=
    (hK.of_le (by simp)).eventually (by simp)
  have h' : ∀ᶠ w in 𝓝 0, fderiv ℝ K w = liouv f w := h.mono fun w hw =>
    ContinuousLinearMap.ext fun δ => by rw [hw, liouv_apply]
  filter_upwards [hf2, hK2, h'.eventually_nhds] with w h1 h2 h3 v v'
  have h4 : fderiv ℝ (liouv f) w = fderiv ℝ (fderiv ℝ K) w :=
    Filter.EventuallyEq.fderiv_eq (h3.mono fun _ h => h.symm)
  have h5 := fderiv_liouv h1 v' v
  rw [h4, h2.isSymmSndFDerivAt (by simp) v' v, sub_self] at h5
  linarith

/-- The one-form of a symplectic germ has a primitive. -/
theorem exists_primitive {g : Model d × Model d → Model d × Model d} {k : ℕ}
    (hg : ContDiffAt ℝ (k + 2 : ℕ) g 0) (hs : IsSymplecticAtZero g) :
    ∃ G : Model d × Model d → ℝ, G 0 = 0 ∧ ContDiffAt ℝ (k + 2 : ℕ) G 0 ∧
      ∀ᶠ w in 𝓝 0, HasFDerivAt G (liouv g w) w := by
  have h1 : ∀ᶠ w in 𝓝 0, ContDiffAt ℝ 2 g w :=
    (hg.of_le (by exact_mod_cast Nat.le_add_left 2 k)).eventually (by simp)
  obtain ⟨r, hr, hr1⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and hs)
  have h2 : DifferentiableOn ℝ (liouv g) (ball 0 r) := fun w hw =>
    ((contDiffAt_liouv (n := 1)
      (by simpa [one_add_one_eq_two] using (hr1 w hw).1)).differentiableAt
        (by simp)).differentiableWithinAt
  have hconv : Convex ℝ (ball (0 : Model d × Model d) r) := convex_ball _ _
  obtain ⟨G, hG⟩ := hconv.exists_forall_hasFDerivAt_of_fderiv_symmetric
    isOpen_ball h2 fun w hw x y => by
      have h3 := fderiv_liouv (hr1 w hw).1 x y
      rw [(hr1 w hw).2, sub_self, sub_eq_zero] at h3
      exact h3
  have hG' : ∀ w ∈ ball (0 : Model d × Model d) r,
      HasFDerivAt (fun w => G w - G 0) (liouv g w) w := fun w hw => (hG w hw).sub_const _
  refine ⟨fun w => G w - G 0, sub_self _, ?_, ?_⟩
  · have h4 : ((k + 2 : ℕ) : WithTop ℕ∞) = ((k + 1 : ℕ) : WithTop ℕ∞) + 1 := by push_cast; ring
    rw [h4] at hg ⊢
    exact contDiffAt_succ_iff_hasFDerivAt.2 ⟨liouv g, ⟨ball 0 r, ball_mem_nhds _ hr, hG'⟩,
      contDiffAt_liouv hg⟩
  · filter_upwards [ball_mem_nhds _ hr] with w hw using hG' w hw

/-- The derivative of the generating function along a pair of curves. -/
theorem LocalModel.hasFDerivAt_gen (P : LocalModel (Fin d)) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {σ u : E → Fin d → ℝ} {σ' u' : E →L[ℝ] (Fin d → ℝ)} {x : E}
    (hσ : HasFDerivAt σ σ' x) (hu : HasFDerivAt u u' x) :
    ∃ L : E →L[ℝ] ℝ, HasFDerivAt (fun x => P.gen (σ x) (u x)) L x ∧ ∀ δ, L δ =
      ∑ i, (P.Lam.mulVec (u x) i + eval (Sum.elim (σ x) (u x)) (pderiv (.inl i) P.h)) * σ' δ i +
      ∑ i, (P.Lam.transpose.mulVec (σ x) i +
        eval (Sum.elim (σ x) (u x)) (pderiv (.inr i) P.h)) * u' δ i := by
  have hσi : ∀ i, HasFDerivAt (fun x => σ x i) ((ContinuousLinearMap.proj i).comp σ') x :=
    fun i => (hasFDerivAt_pi'.1 hσ) i
  have hui : ∀ i, HasFDerivAt (fun x => u x i) ((ContinuousLinearMap.proj i).comp u') x :=
    fun i => (hasFDerivAt_pi'.1 hu) i
  have h1 : HasFDerivAt (fun x => ∑ i, ∑ j, σ x i * (P.Lam i j * u x j)) _ x :=
    HasFDerivAt.fun_sum fun i _ => HasFDerivAt.fun_sum fun j _ =>
      (hσi i).mul ((hui j).const_mul (P.Lam i j))
  have h2 : HasFDerivAt (fun x => (Sum.elim (σ x) (u x) : Fin d ⊕ Fin d → ℝ))
      (ContinuousLinearMap.pi (Sum.elim (fun i => (ContinuousLinearMap.proj i).comp σ')
        (fun i => (ContinuousLinearMap.proj i).comp u'))) x := by
    refine hasFDerivAt_pi.2 fun i => ?_
    rcases i with i | i
    · exact hσi i
    · exact hui i
  have h3 := (hasFDerivAt_eval_mvPolynomial P.h (Sum.elim (σ x) (u x))).comp x h2
  refine ⟨_, (h1.add h3).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_), fun δ => ?_⟩
  · simp only [LocalModel.gen, dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.add_apply,
      Function.comp_apply]
  · simp only [_root_.add_apply, _root_.sum_apply,
      _root_.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      ContinuousLinearMap.pi_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, smul_eq_mul,
      Finset.sum_add_distrib, add_mul, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Finset.sum_mul]
    have h4 : ∑ i, ∑ j, σ x i * (P.Lam i j * u' δ j) = ∑ i, ∑ j, P.Lam j i * σ x j * u' δ i := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [h4]
    ring

/-- The coordinates of a vector as a linear equivalence. -/
noncomputable def crdL (d : ℕ) : Model d ≃L[ℝ] (Fin d → ℝ) := EuclideanSpace.equiv (Fin d) ℝ

theorem crdL_apply (v : Model d) : crdL d v = crd v := rfl

theorem inner_eq_sum_crd (v w : Model d) : inner ℝ v w = ∑ i, crd v i * crd w i := by
  simp [PiLp.inner_apply, crd, mul_comm]

/-- The change of the first coordinate under the return map in the lifted coordinates. -/
theorem eventually_step_fst (P : LocalModel (Fin d)) {f g : Model d × Model d → Model d × Model d}
    {K G : Model d × Model d → ℝ} (hf0 : f 0 = 0) (hg0 : g 0 = 0) (hK0 : K 0 = 0) (hG0 : G 0 = 0)
    (hf : ContDiffAt ℝ 1 f 0) (hg : ContDiffAt ℝ 1 g 0)
    (hK : ∀ᶠ w in 𝓝 0, HasFDerivAt K (liouv f w) w) (hG : ∀ᶠ w in 𝓝 0, HasFDerivAt G (liouv g w) w)
    (hstep : ∀ᶠ w in 𝓝 0, P.PlaneStep (g w) (g (f w))) :
    ∀ᶠ w in 𝓝 0, K w + G (f w) = G w + crd (g (f w)).2 ⬝ᵥ crd (g (f w)).1 -
      P.gen (crd (g w).1) (crd (g (f w)).2) := by
  have hft : Tendsto f (𝓝 0) (𝓝 0) := by simpa [hf0] using hf.continuousAt.tendsto
  have hf1 : ∀ᶠ w in 𝓝 0, DifferentiableAt ℝ f w :=
    (hf.eventually (by simp)).mono fun w h => h.differentiableAt (by simp)
  have hg1 : ∀ᶠ w in 𝓝 0, DifferentiableAt ℝ g w :=
    (hg.eventually (by simp)).mono fun w h => h.differentiableAt (by simp)
  let q : Model d × Model d → ℝ := fun w => K w + G (f w) -
    (G w + crd (g (f w)).2 ⬝ᵥ crd (g (f w)).1 - P.gen (crd (g w).1) (crd (g (f w)).2))
  have hq : ∀ᶠ w in 𝓝 0, HasFDerivAt q (0 : Model d × Model d →L[ℝ] ℝ) w := by
    filter_upwards [hf1, hg1, hft.eventually hg1, hK, hG, hft.eventually hG, hstep]
      with w h1 h2 h3 h4 h5 h6 h7
    let D := fderiv ℝ f w
    let B := fderiv ℝ g w
    let B' := fderiv ℝ g (f w)
    let c1 : Model d × Model d →L[ℝ] (Fin d → ℝ) :=
      (crdL d : Model d →L[ℝ] (Fin d → ℝ)).comp (ContinuousLinearMap.fst ℝ _ _)
    let c2 : Model d × Model d →L[ℝ] (Fin d → ℝ) :=
      (crdL d : Model d →L[ℝ] (Fin d → ℝ)).comp (ContinuousLinearMap.snd ℝ _ _)
    have h8 : HasFDerivAt (fun w => g (f w)) (B'.comp D) w := h3.hasFDerivAt.comp w h1.hasFDerivAt
    have hs : HasFDerivAt (fun w => crd (g w).1) (c1.comp B) w :=
      c1.hasFDerivAt.comp w h2.hasFDerivAt
    have hs' : HasFDerivAt (fun w => crd (g (f w)).1) (c1.comp (B'.comp D)) w :=
      c1.hasFDerivAt.comp w h8
    have hu' : HasFDerivAt (fun w => crd (g (f w)).2) (c2.comp (B'.comp D)) w :=
      c2.hasFDerivAt.comp w h8
    obtain ⟨L, hL, hL1⟩ := P.hasFDerivAt_gen hs hu'
    have h9 : HasFDerivAt (fun w => ∑ i, crd (g (f w)).2 i * crd (g (f w)).1 i) _ w :=
      HasFDerivAt.fun_sum fun i _ => ((hasFDerivAt_pi'.1 hu') i).mul ((hasFDerivAt_pi'.1 hs') i)
    have h10 := (h4.add (h6.comp w h1.hasFDerivAt)).sub ((h5.add h9).sub hL)
    refine h10.congr_fderiv (ContinuousLinearMap.ext fun δ => ?_)
    have h11 : ∀ i, (c1 (B δ)) i = crd (B δ).1 i := fun i => rfl
    have h12 : ∀ i, (c1 (B' (D δ))) i = crd (B' (D δ)).1 i := fun i => rfl
    have h13 : ∀ i, (c2 (B' (D δ))) i = crd (B' (D δ)).2 i := fun i => rfl
    have h14 : L δ = ∑ i, crd (g w).2 i * crd (B δ).1 i +
        ∑ i, crd (g (f w)).1 i * crd (B' (D δ)).2 i := by
      rw [hL1]
      congr 1
      · exact Finset.sum_congr rfl fun i _ => by rw [← h7.1 i]; rfl
      · exact Finset.sum_congr rfl fun i _ => by rw [← h7.2 i]; rfl
    have h15 : liouv f w δ = inner ℝ (f w).2 (D δ).1 - inner ℝ w.2 δ.1 := rfl
    have h16 : liouv g (f w) (D δ) = inner ℝ (g (f w)).2 (B' (D δ)).1 - inner ℝ (f w).2 (D δ).1 :=
      rfl
    have h17 : liouv g w δ = inner ℝ (g w).2 (B δ).1 - inner ℝ w.2 δ.1 := rfl
    simp only [_root_.sub_apply, _root_.add_apply,
      _root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, _root_.zero_apply, smul_eq_mul,
      Finset.sum_add_distrib, h12, h13]
    rw [h14, h15, h17]
    change _ + liouv g (f w) (D δ) - _ = _
    rw [h16, inner_eq_sum_crd (g (f w)).2, inner_eq_sum_crd (g w).2]
    ring
  obtain ⟨r, hr, hr1⟩ := Metric.eventually_nhds_iff_ball.1 hq
  have hq0 : q 0 = 0 := by
    have h1 : crd (0 : Model d) = 0 := rfl
    simp [q, hf0, hg0, hK0, hG0, h1, P.gen_left_zero]
  filter_upwards [ball_mem_nhds _ hr] with w hw
  have h1 : q w = q 0 := (convex_ball (0 : Model d × Model d) r).is_const_of_fderivWithin_eq_zero
    (𝕜 := ℝ) (fun x hx => (hr1 x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => by rw [fderivWithin_of_isOpen isOpen_ball hx, (hr1 x hx).fderiv]) hw
    (mem_ball_self hr)
  rw [hq0] at h1
  exact sub_eq_zero.1 h1

/-- Darboux coordinates `(q, p, z)`. -/
abbrev DCoord (d : ℕ) : Type := Model d × Model d × ℝ

/-- The plane part `(q, p)` of the coordinates `(q, p, z)`. -/
noncomputable def plane (d : ℕ) : DCoord d →L[ℝ] Model d × Model d :=
  (ContinuousLinearMap.fst ℝ _ _).prod
    ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))

@[simp] theorem plane_apply (c : DCoord d) : plane d c = (c.1, c.2.1) := rfl

/-- The inclusion of the plane as `z = 0`. -/
noncomputable def planeIncl (d : ℕ) : Model d × Model d →L[ℝ] DCoord d :=
  (ContinuousLinearMap.fst ℝ _ _).prod ((ContinuousLinearMap.snd ℝ _ _).prod 0)

@[simp] theorem planeIncl_apply (w : Model d × Model d) : planeIncl d w = (w.1, w.2, 0) := rfl

end ContactRigidity
