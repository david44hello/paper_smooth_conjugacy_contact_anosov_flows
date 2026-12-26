-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ContactRigidity.Local.Decay
public import ContactRigidity.Local.Taylor

/-!
# Orbits of the local model near the origin

An orbit that stays in a small ball and tends to the origin forwards lies on the axis of the
coordinates `s`, one that tends to the origin backwards lies on the axis of the coordinates `u`. In
a small ball the return map is single-valued.
-/

@[expose] public section

open MvPolynomial Filter Topology
open scoped NNReal

namespace ContactRigidity

variable {ι : Type} [Fintype ι] [DecidableEq ι]

namespace LocalModel

variable (P : LocalModel ι)

theorem exists_inr_ne_zero {m : (ι ⊕ ι) →₀ ℕ} (hm : P.h.coeff m ≠ 0) : ∃ l, m (.inr l) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have h2 := P.h_degree _ hm
  have h3 := P.h_balanced _ hm
  have h4 : ∑ l, (m (.inr l) : ℝ≥0) * P.w l = 0 := Finset.sum_eq_zero fun l _ => by simp [hcon l]
  rw [h4, Finset.sum_eq_zero_iff] at h3
  have h5 : ∀ i, m (.inl i) = 0 := fun i => by
    have h6 := h3 i (Finset.mem_univ _)
    simpa [(P.w_pos i).ne'] using h6
  rw [Fintype.sum_sum_type] at h2
  simp [hcon, h5] at h2

theorem exists_inl_ne_zero {m : (ι ⊕ ι) →₀ ℕ} (hm : P.h.coeff m ≠ 0) : ∃ l, m (.inl l) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have h2 := P.h_degree _ hm
  have h3 := P.h_balanced _ hm
  have h4 : ∑ l, (m (.inl l) : ℝ≥0) * P.w l = 0 := Finset.sum_eq_zero fun l _ => by simp [hcon l]
  rw [h4, eq_comm, Finset.sum_eq_zero_iff] at h3
  have h5 : ∀ i, m (.inr i) = 0 := fun i => by
    have h6 := h3 i (Finset.mem_univ _)
    simpa [(P.w_pos i).ne'] using h6
  rw [Fintype.sum_sum_type] at h2
  simp [hcon, h5] at h2

theorem eval_h_right_zero (s : ι → ℝ) : eval (Sum.elim s 0) P.h = 0 := by
  rw [eval_eq']
  refine Finset.sum_eq_zero fun m hm => ?_
  obtain ⟨l, hl⟩ := P.exists_inr_ne_zero (mem_support_iff.1 hm)
  rw [Finset.prod_eq_zero (Finset.mem_univ (Sum.inr l)) (by simp [hl]), mul_zero]

theorem eval_h_left_zero (u : ι → ℝ) : eval (Sum.elim 0 u) P.h = 0 := by
  rw [eval_eq']
  refine Finset.sum_eq_zero fun m hm => ?_
  obtain ⟨l, hl⟩ := P.exists_inl_ne_zero (mem_support_iff.1 hm)
  rw [Finset.prod_eq_zero (Finset.mem_univ (Sum.inl l)) (by simp [hl]), mul_zero]

theorem gen_right_zero (s : ι → ℝ) : P.gen s 0 = 0 := by
  simp [gen, P.eval_h_right_zero]

theorem gen_left_zero (u : ι → ℝ) : P.gen 0 u = 0 := by
  simp [gen, P.eval_h_left_zero]

theorem step_iff {a b : ℝ × (ι → ℝ) × (ι → ℝ)} : P.Step a b ↔
    P.VStep a.2.1 a.2.2 b.2.1 b.2.2 ∧ b.1 = a.1 + b.2.2 ⬝ᵥ b.2.1 - P.gen a.2.1 b.2.2 := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨funext h1, funext h2⟩, h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨congrFun h1, congrFun h2, h3⟩

/-- The return map commutes with translation in the first coordinate. -/
theorem Step.add_fst {P : LocalModel ι} {a b : ℝ × (ι → ℝ) × (ι → ℝ)} (h : P.Step a b) (z : ℝ) :
    P.Step (z + a.1, a.2) (z + b.1, b.2) := by
  refine ⟨h.1, h.2.1, ?_⟩
  have h3 := h.2.2
  change z + b.1 = z + a.1 + _ - _
  rw [h3]
  ring

theorem exists_axis_radius : ∃ r₀ > 0,
    (∀ c : ℕ → ℝ × (ι → ℝ) × (ι → ℝ), (∀ j, P.Step (c j) (c (j + 1))) → (∀ j, ‖(c j).2‖ ≤ r₀) →
      Tendsto c atTop (𝓝 0) → (c 0).1 = 0 ∧ (c 0).2.2 = 0) ∧
    ∀ c : ℕ → ℝ × (ι → ℝ) × (ι → ℝ), (∀ j, P.Step (c (j + 1)) (c j)) → (∀ j, ‖(c j).2‖ ≤ r₀) →
      Tendsto c atTop (𝓝 0) → (c 0).1 = 0 ∧ (c 0).2.1 = 0 := by
  obtain ⟨θ, C, r₁, hθ0, hθ1, hC, hr0, hr1, -, h1⟩ := P.exists_orbit_decay
  have hlim : Tendsto (fun k : ℕ => C * θ ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0.le hθ1).const_mul C
  refine ⟨r₁, hr0, fun c hc hr ht => ?_, fun c hc hr ht => ?_⟩
  · have hu : ∀ j, (c j).2.2 = 0 := by
      intro j
      have h2 : ∀ k, ‖(c j).2.2‖ ≤ C * θ ^ k := fun k => by
        have h3 := (h1 k (fun i => (c (j + i)).2.1) (fun i => (c (j + i)).2.2)
          (fun i _ => ⟨(norm_fst_le _).trans (hr _), (norm_snd_le _).trans (hr _)⟩)
          (fun i _ => (P.step_iff.1 (hc (j + i))).1) 0 (Nat.zero_le _)).1
        simpa using h3
      exact norm_le_zero_iff.1 (ge_of_tendsto' hlim h2)
    have hz : ∀ j, (c j).1 = (c 0).1 := by
      intro j
      induction j with
      | zero => rfl
      | succ j ih =>
        have h2 := (hc j).2.2
        rw [hu (j + 1), zero_dotProduct, P.gen_right_zero, add_zero, sub_zero] at h2
        rw [h2, ih]
    have h2 : Tendsto (fun j => (c j).1) atTop (𝓝 0) := (continuous_fst.tendsto _).comp ht
    simp only [hz] at h2
    exact ⟨tendsto_nhds_unique tendsto_const_nhds h2, hu 0⟩
  · have hs : ∀ j, (c j).2.1 = 0 := by
      intro j
      have h2 : ∀ k, ‖(c j).2.1‖ ≤ C * θ ^ k := fun k => by
        have h3 := (h1 k (fun i => (c (j + (k - i))).2.1) (fun i => (c (j + (k - i))).2.2)
          (fun i _ => ⟨(norm_fst_le _).trans (hr _), (norm_snd_le _).trans (hr _)⟩)
          (fun i hi => by
            have h4 := (P.step_iff.1 (hc (j + (k - (i + 1))))).1
            have h5 : j + (k - (i + 1)) + 1 = j + (k - i) := by omega
            rwa [h5] at h4) k le_rfl).2
        simpa using h3
      exact norm_le_zero_iff.1 (ge_of_tendsto' hlim h2)
    have hz : ∀ j, (c j).1 = (c 0).1 := by
      intro j
      induction j with
      | zero => rfl
      | succ j ih =>
        have h2 := (hc j).2.2
        rw [hs j, hs (j + 1), dotProduct_zero, P.gen_left_zero, add_zero, sub_zero] at h2
        rw [← h2, ih]
    have h2 : Tendsto (fun j => (c j).1) atTop (𝓝 0) := (continuous_fst.tendsto _).comp ht
    simp only [hz] at h2
    exact ⟨tendsto_nhds_unique tendsto_const_nhds h2, hs 0⟩

/-- The change of the first coordinate is small in a small ball. -/
theorem exists_drift {ε : ℝ} (hε : 0 < ε) : ∃ r₀ > 0, ∀ a b, P.Step a b → ‖a.2‖ ≤ r₀ → ‖b.2‖ ≤ r₀ →
    |b.1 - a.1| ≤ ε := by
  let g : ((ι → ℝ) × (ι → ℝ)) × ((ι → ℝ) × (ι → ℝ)) → ℝ := fun p =>
    p.2.2 ⬝ᵥ p.2.1 - (p.1.1 ⬝ᵥ P.Lam.mulVec p.2.2 + eval (Sum.elim p.1.1 p.2.2) P.h)
  have hg : Continuous g := by
    refine Continuous.sub (by fun_prop) (Continuous.add ?_ ?_)
    · exact continuous_fst.fst.dotProduct (Continuous.matrix_mulVec continuous_const (by fun_prop))
    · have h1 : Continuous fun y : ι ⊕ ι → ℝ => eval y P.h := MvPolynomial.continuous_eval _
      refine h1.comp (continuous_pi fun i => ?_)
      rcases i with i | i
      · exact (continuous_apply i).comp continuous_fst.fst
      · exact (continuous_apply i).comp continuous_snd.snd
  have h0 : g 0 = 0 := by
    have h1 := P.eval_h_right_zero 0
    have h2 : g 0 = (0 : ι → ℝ) ⬝ᵥ (0 : ι → ℝ) - ((0 : ι → ℝ) ⬝ᵥ P.Lam.mulVec 0 +
      eval (Sum.elim (0 : ι → ℝ) 0) P.h) := rfl
    rw [h2, h1]
    simp
  have h1 : ∀ᶠ p in 𝓝 (0 : ((ι → ℝ) × (ι → ℝ)) × ((ι → ℝ) × (ι → ℝ))), |g p| < ε := by
    have h2 := hg.continuousAt (x := 0) |>.abs.tendsto
    rw [h0, abs_zero] at h2
    exact h2.eventually_lt_const hε
  obtain ⟨r, hr, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
  refine ⟨r / 2, by positivity, fun a b hab ha hb => ?_⟩
  have h3 : b.1 - a.1 = g (a.2, b.2) := by
    rw [hab.2.2]
    simp only [g, gen]
    ring
  rw [h3]
  refine (h2 _ (mem_ball_zero_iff.2 ?_)).le
  rw [Prod.norm_def]
  exact max_lt (by linarith) (by linarith)

/-- In a small ball a point has at most one image. -/
theorem exists_step_unique : ∃ r₀ > 0, ∀ a b b', P.Step a b → P.Step a b' → ‖a.2‖ < r₀ →
    ‖b.2‖ < r₀ → ‖b'.2‖ < r₀ → b = b' := by
  let f : (ι → ℝ) × (ι → ℝ) → (ι → ℝ) × (ι → ℝ) := fun p =>
    (p.1, P.Lam.mulVec p.2 + P.dσ p.1 p.2)
  let Λ : (ι → ℝ) →L[ℝ] (ι → ℝ) := LinearMap.toContinuousLinearMap (Matrix.mulVecLin P.Lam)
  let L : (ι → ℝ) × (ι → ℝ) →L[ℝ] (ι → ℝ) × (ι → ℝ) :=
    (ContinuousLinearMap.fst ℝ _ _).prod (Λ.comp (ContinuousLinearMap.snd ℝ _ _))
  have hΛ : Function.Injective P.Lam.mulVec :=
    Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).2 P.isUnit_det_Lam)
  have hLinj : Function.Injective L := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    have h1 : a = a' := congrArg Prod.fst h
    have h2 : P.Lam.mulVec b = P.Lam.mulVec b' := congrArg Prod.snd h
    exact Prod.ext h1 (hΛ h2)
  let e : ((ι → ℝ) × (ι → ℝ)) ≃L[ℝ] (ι → ℝ) × (ι → ℝ) := ContinuousLinearEquiv.ofBijective L
    (LinearMap.ker_eq_bot.2 hLinj)
    (LinearMap.range_eq_top.2 (LinearMap.injective_iff_surjective.1 hLinj))
  have hd : ContDiff ℝ 1 fun p : (ι → ℝ) × (ι → ℝ) => P.dσ p.1 p.2 := by
    refine contDiff_pi.2 fun i => ?_
    have h1 : ContDiff ℝ 1 fun y : ι ⊕ ι → ℝ => eval y (pderiv (.inl i) P.h) :=
      contDiff_eval_mvPolynomial _
    refine h1.comp (contDiff_pi.2 fun j => ?_)
    rcases j with j | j
    · exact (contDiff_pi.1 contDiff_fst j)
    · exact (contDiff_pi.1 contDiff_snd j)
  have hd0 : HasFDerivAt (fun p : (ι → ℝ) × (ι → ℝ) => P.dσ p.1 p.2)
      (0 : (ι → ℝ) × (ι → ℝ) →L[ℝ] (ι → ℝ)) 0 := by
    obtain ⟨C, hC, h1⟩ := P.exists_small
    refine Asymptotics.IsBigO.hasFDerivAt (n := 2) (Asymptotics.IsBigO.of_bound C ?_) one_lt_two
    filter_upwards [Metric.closedBall_mem_nhds (0 : (ι → ℝ) × (ι → ℝ)) one_pos] with p hp
    have h2 := (h1 ‖p‖ p.1 p.2 (mem_closedBall_zero_iff.1 hp) (norm_fst_le p) (norm_snd_le p)).1
    rw [sub_zero, Real.norm_of_nonneg (by positivity)]
    calc _ ≤ C * ‖p‖ * ‖p.2‖ := h2
      _ ≤ C * ‖p‖ * ‖p‖ := mul_le_mul_of_nonneg_left (norm_snd_le p) (by positivity)
      _ = _ := by ring
  have hf : ContDiff ℝ 1 f := contDiff_fst.prodMk ((Λ.contDiff.comp contDiff_snd).add hd)
  have hf0 : HasFDerivAt f (e : (ι → ℝ) × (ι → ℝ) →L[ℝ] (ι → ℝ) × (ι → ℝ)) 0 := by
    have h1 := (hasFDerivAt_fst (𝕜 := ℝ) (p := (0 : (ι → ℝ) × (ι → ℝ)))).prodMk
      ((Λ.hasFDerivAt.comp (0 : (ι → ℝ) × (ι → ℝ)) hasFDerivAt_snd).add hd0)
    rw [add_zero] at h1
    exact h1
  have hst := hf.contDiffAt.hasStrictFDerivAt' hf0 one_ne_zero
  have hmem := hst.mem_toOpenPartialHomeomorph_source
  obtain ⟨r, hr, h1⟩ := Metric.isOpen_iff.1 (hst.toOpenPartialHomeomorph f).open_source 0 hmem
  refine ⟨r, hr, fun a b b' hb hb' ha h2 h3 => ?_⟩
  obtain ⟨⟨h4, h5⟩, h6⟩ := P.step_iff.1 hb
  obtain ⟨⟨h7, h8⟩, h9⟩ := P.step_iff.1 hb'
  have h10 : ((a.2.1, b.2.2) : (ι → ℝ) × (ι → ℝ)) = (a.2.1, b'.2.2) := by
    refine (hst.toOpenPartialHomeomorph f).injOn
      (h1 (mem_ball_zero_iff.2 (show ‖((a.2.1, b.2.2) : (ι → ℝ) × (ι → ℝ))‖ < r from
        max_lt ((norm_fst_le a.2).trans_lt ha) ((norm_snd_le b.2).trans_lt h2))))
      (h1 (mem_ball_zero_iff.2 (show ‖((a.2.1, b'.2.2) : (ι → ℝ) × (ι → ℝ))‖ < r from
        max_lt ((norm_fst_le a.2).trans_lt ha) ((norm_snd_le b'.2).trans_lt h3))))
      ?_
    exact Prod.ext rfl (h4.symm.trans h7)
  have hu : b.2.2 = b'.2.2 := (Prod.ext_iff.1 h10).2
  have hs : b.2.1 = b'.2.1 := by rw [h5, h8, hu]
  exact Prod.ext (by rw [h6, h9, hu, hs]) (Prod.ext hs hu)

end LocalModel

end ContactRigidity
