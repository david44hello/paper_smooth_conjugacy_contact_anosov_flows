-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ContactRigidity.Defs.Anosov
public import TauCeti.Geometry.Manifold.Riemannian.FormMetric

/-!
# Contact Anosov flows as one object, reversal of time, plaques

A contact form with its Reeb flow and a hyperbolic splitting are put into one structure. Reversal of
time exchanges the stable and the unstable bundle and changes the sign of the contact form. The
contact form vanishes on both bundles, its exterior derivative vanishes on pairs from the same
bundle, and both bundles have half the dimension of the contact distribution.
-/

@[expose] public section

open scoped Manifold ContDiff Topology
open TauCeti Bundle Metric Set Filter

namespace ContactRigidity

universe u

section Reverse

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]

theorem IsSmoothFlow.reverse {X : (x : M) → TangentSpace (𝓡 n) x} {φ : Flow ℝ M}
    (h : IsSmoothFlow X φ) : IsSmoothFlow (fun x => -X x) φ.reverse where
  smooth := h.smooth.comp
    ((contDiff_neg.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  integral x := by
    have h1 := (h.integral x).comp_mul (-1)
    convert h1 using 1
    · ext t; simp
    · ext x; simp

theorem IsSmoothFlow.contMDiff_apply {X : (x : M) → TangentSpace (𝓡 n) x} {φ : Flow ℝ M}
    (h : IsSmoothFlow X φ) (t : ℝ) : ContMDiff (𝓡 n) (𝓡 n) ∞ (φ t) :=
  h.smooth.comp (contMDiff_const.prodMk contMDiff_id)

/-- The splitting for the reversed flow: the bundles change places. -/
noncomputable def HyperbolicSplitting.reverse [IsManifold (𝓡 n) 1 M]
    {X : (x : M) → TangentSpace (𝓡 n) x}
    {φ : Flow ℝ M} (S : HyperbolicSplitting X φ) :
    HyperbolicSplitting (fun x => -X x) φ.reverse where
  metric := S.metric
  Ps := S.Pu
  Pu := S.Ps
  C := S.C
  rate := S.rate
  C_pos := S.C_pos
  rate_pos := S.rate_pos
  continuous_Ps := S.continuous_Pu
  continuous_Pu := S.continuous_Ps
  Ps_idem := S.Pu_idem
  Pu_idem := S.Ps_idem
  Ps_Pu := S.Pu_Ps
  Pu_Ps := S.Ps_Pu
  Ps_gen x := by rw [map_neg, S.Pu_gen, neg_zero]
  Pu_gen x := by rw [map_neg, S.Ps_gen, neg_zero]
  gen_ne_zero x := neg_ne_zero.2 (S.gen_ne_zero x)
  span x v := by
    obtain ⟨c, hc⟩ := S.span x v
    refine ⟨-c, ?_⟩
    rw [neg_smul_neg]
    nth_rewrite 1 [hc]
    abel
  Ps_inv t := S.Pu_inv (-t)
  Pu_inv t := S.Ps_inv (-t)
  contract_s := S.contract_u
  contract_u t ht x v := by
    have h1 : ∀ ψ : M → M, ψ = φ t → √(S.metric.inner (ψ x) (mfderiv (𝓡 n) (𝓡 n) ψ x (S.Ps x v))
        (mfderiv (𝓡 n) (𝓡 n) ψ x (S.Ps x v))) ≤
      S.C * Real.exp (-(S.rate * t)) * √(S.metric.inner x (S.Ps x v) (S.Ps x v)) := by
      rintro _ rfl
      exact S.contract_s t ht x v
    exact h1 _ (by ext y; simp)

end Reverse

/-- A closed contact manifold of dimension `2 d + 1` with its Reeb flow and a hyperbolic splitting
of it. -/
structure ContactFlow (d : ℕ) (M : Type u) [TopologicalSpace M]
    [ChartedSpace (Model (2 * d + 1)) M] [IsManifold (𝓡 (2 * d + 1)) ∞ M] where
  /-- The contact form. -/
  form : SmoothForm (𝓡 (2 * d + 1)) M ℝ 1
  isContact : form.IsContactForm
  /-- The Reeb flow. -/
  flow : Flow ℝ M
  smooth : IsSmoothFlow form.reebVectorField flow
  /-- The hyperbolic splitting. -/
  split : HyperbolicSplitting form.reebVectorField flow

namespace ContactFlow

variable {d : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Model (2 * d + 1)) M]
  [IsManifold (𝓡 (2 * d + 1)) ∞ M] (A : ContactFlow d M)

theorem reebVectorField_neg_eq {α : SmoothForm (𝓡 (2 * d + 1)) M ℝ 1} (hα : α.IsContactForm) :
    (-α).reebVectorField = fun x => -α.reebVectorField x :=
  funext fun x => hα.reebVectorField_neg x

/-- Reversal of time. -/
noncomputable def reverse : ContactFlow d M where
  form := -A.form
  isContact := SmoothForm.isContactForm_neg_iff.2 A.isContact
  flow := A.flow.reverse
  smooth := by
    rw [reebVectorField_neg_eq A.isContact]
    exact A.smooth.reverse
  split := by
    rw [reebVectorField_neg_eq A.isContact]
    exact A.split.reverse

/-- The projection onto the stable bundle. -/
noncomputable def Ps (x : M) :
    TangentSpace (𝓡 (2 * d + 1)) x →L[ℝ] TangentSpace (𝓡 (2 * d + 1)) x := A.split.Ps x

/-- The projection onto the unstable bundle. -/
noncomputable def Pu (x : M) :
    TangentSpace (𝓡 (2 * d + 1)) x →L[ℝ] TangentSpace (𝓡 (2 * d + 1)) x := A.split.Pu x

@[simp] theorem reverse_flow : A.reverse.flow = A.flow.reverse := rfl

theorem reverse_Ps : A.reverse.Ps = A.Pu := by
  have key : ∀ (Y : (x : M) → TangentSpace (𝓡 (2 * d + 1)) x)
      (hY : Y = fun x => -A.form.reebVectorField x)
      (S : HyperbolicSplitting Y A.flow.reverse), S ≍ A.split.reverse → S.Ps = A.split.Pu := by
    rintro _ rfl S hS
    rw [eq_of_heq hS]
    rfl
  exact key _ (reebVectorField_neg_eq A.isContact) _ (by simp [reverse])

theorem reverse_Pu : A.reverse.Pu = A.Ps := by
  have key : ∀ (Y : (x : M) → TangentSpace (𝓡 (2 * d + 1)) x)
      (hY : Y = fun x => -A.form.reebVectorField x)
      (S : HyperbolicSplitting Y A.flow.reverse), S ≍ A.split.reverse → S.Pu = A.split.Ps := by
    rintro _ rfl S hS
    rw [eq_of_heq hS]
    rfl
  exact key _ (reebVectorField_neg_eq A.isContact) _ (by simp [reverse])

/-- The length of a tangent vector. -/
noncomputable def nrm {x : M} (v : TangentSpace (𝓡 (2 * d + 1)) x) : ℝ :=
  √(A.split.metric.inner x v v)

theorem nrm_nonneg {x : M} (v : TangentSpace (𝓡 (2 * d + 1)) x) : 0 ≤ A.nrm v := Real.sqrt_nonneg _

theorem nrm_contract_s {t : ℝ} (ht : 0 ≤ t) (x : M) (v : TangentSpace (𝓡 (2 * d + 1)) x) :
    A.nrm (mfderiv (𝓡 (2 * d + 1)) (𝓡 (2 * d + 1)) (A.flow t) x (A.Ps x v)) ≤
      A.split.C * Real.exp (-(A.split.rate * t)) * A.nrm (A.Ps x v) := A.split.contract_s t ht x v

section Compact

variable [CompactSpace M] [T2Space M]

omit [T2Space M] in
/-- A smooth one-form is bounded in terms of the length. -/
theorem exists_form_le (β : SmoothForm (𝓡 (2 * d + 1)) M ℝ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : M) (v : TangentSpace (𝓡 (2 * d + 1)) x), abs (α := ℝ) (β.val x ![v]) ≤
        C * A.nrm v := by
  let : RiemannianBundle (fun x : M => TangentSpace (𝓡 (2 * d + 1)) x) :=
    ⟨A.split.metric.toRiemannianMetric⟩
  have hn : ∀ (x : M) (v : TangentSpace (𝓡 (2 * d + 1)) x), ‖v‖ = A.nrm v := fun x v => by
    rw [norm_eq_sqrt_real_inner]
    rfl
  obtain ⟨C, hC⟩ := (β.isSmoothForm.of_le (m := 0) (by simp)).exists_bound_norm_of_isCompact
    (isCompact_univ (X := M))
  refine ⟨C, C.2, fun x v => ?_⟩
  have h1 := ((β.val x).le_opNorm ![v]).trans
    (mul_le_mul_of_nonneg_right (hC x (mem_univ x)) (Finset.prod_nonneg fun _ _ => norm_nonneg _))
  rw [Fin.prod_univ_one, Matrix.cons_val_zero, hn] at h1
  exact h1

omit [T2Space M] in
theorem exists_dform_le (β : SmoothForm (𝓡 (2 * d + 1)) M ℝ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : M) (v w : TangentSpace (𝓡 (2 * d + 1)) x),
      abs (α := ℝ) (mextDeriv β.val x ![v, w]) ≤ C * (A.nrm v * A.nrm w) := by
  let : RiemannianBundle (fun x : M => TangentSpace (𝓡 (2 * d + 1)) x) :=
    ⟨A.split.metric.toRiemannianMetric⟩
  have hn : ∀ (x : M) (v : TangentSpace (𝓡 (2 * d + 1)) x), ‖v‖ = A.nrm v := fun x v => by
    rw [norm_eq_sqrt_real_inner]
    rfl
  obtain ⟨C, hC⟩ := ((mextDerivₗ (𝓡 (2 * d + 1)) 1 β).isSmoothForm.of_le (m := 0)
    (by simp)).exists_bound_norm_of_isCompact (isCompact_univ (X := M))
  refine ⟨C, C.2, fun x v w => ?_⟩
  have h1 := (((mextDerivₗ (𝓡 (2 * d + 1)) 1 β).val x).le_opNorm ![v, w]).trans
    (mul_le_mul_of_nonneg_right (hC x (mem_univ x)) (Finset.prod_nonneg fun _ _ => norm_nonneg _))
  rw [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero, hn, hn,
    mextDerivₗ_apply] at h1
  exact h1

theorem flow_eq_reebFlow (t : ℝ) (x : M) :
    A.isContact.reebFlow A.isContact.isCompleteVectorField_reebVectorField t x = A.flow t x := by
  have h1 := A.isContact.reebFlow_eq_of_isMIntegralCurve
    A.isContact.isCompleteVectorField_reebVectorField (A.smooth.integral x) t
  simpa using h1

theorem form_mfderiv_flow (t : ℝ) (x : M) (v : TangentSpace (𝓡 (2 * d + 1)) x) :
    A.form.val (A.flow t x) ![mfderiv (𝓡 (2 * d + 1)) (𝓡 (2 * d + 1)) (A.flow t) x v] =
      A.form.val x ![v] := by
  have h1 : (A.isContact.reebFlow A.isContact.isCompleteVectorField_reebVectorField).toFun t =
    A.flow.toFun t := funext (A.flow_eq_reebFlow t)
  have h2 := A.isContact.mpullback_reebFlow_apply
    A.isContact.isCompleteVectorField_reebVectorField t x
  rw [h1] at h2
  rw [← h2, mpullback_apply_one]

theorem dform_mfderiv_flow (t : ℝ) (x : M) (v w : TangentSpace (𝓡 (2 * d + 1)) x) :
    mextDeriv A.form.val (A.flow t x) ![mfderiv (𝓡 (2 * d + 1)) (𝓡 (2 * d + 1)) (A.flow t) x v,
      mfderiv (𝓡 (2 * d + 1)) (𝓡 (2 * d + 1)) (A.flow t) x w] = mextDeriv A.form.val x ![v, w] := by
  have h1 : (A.isContact.reebFlow A.isContact.isCompleteVectorField_reebVectorField).toFun t =
    A.flow.toFun t := funext (A.flow_eq_reebFlow t)
  have h2 := A.isContact.mextDeriv_mfderiv_reebFlow
    A.isContact.isCompleteVectorField_reebVectorField t x v w
  rwa [h1] at h2

omit [CompactSpace M] [T2Space M] in
theorem tendsto_nrm_s (x : M) (v : TangentSpace (𝓡 (2 * d + 1)) x) :
    Tendsto (fun t => A.nrm (mfderiv (𝓡 (2 * d + 1)) (𝓡 (2 * d + 1)) (A.flow t) x (A.Ps x v))) atTop
      (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ => A.split.C * Real.exp (-(A.split.rate * t)) * A.nrm (A.Ps x v))
      atTop (𝓝 0) := by
    have h2 : Tendsto (fun t : ℝ => -(A.split.rate * t)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop A.split.rate_pos)
    simpa using ((Real.tendsto_exp_atBot.comp h2).const_mul A.split.C).mul_const (A.nrm (A.Ps x v))
  refine squeeze_zero' (Eventually.of_forall fun _ => A.nrm_nonneg _) ?_ h1
  filter_upwards [eventually_ge_atTop 0] with t ht
  exact A.nrm_contract_s ht x v

/-- The contact form vanishes on the stable bundle. -/
theorem form_Ps (x : M) (v : TangentSpace (𝓡 (2 * d + 1)) x) : A.form.val x ![A.Ps x v] = 0 := by
  obtain ⟨C, hC, h1⟩ := A.exists_form_le A.form
  have h2 : Tendsto (fun _ : ℝ => abs (α := ℝ) (A.form.val x ![A.Ps x v])) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => abs_nonneg _) (fun t => ?_)
      (by simpa using (A.tendsto_nrm_s x v).const_mul C)
    rw [← A.form_mfderiv_flow t x (A.Ps x v)]
    exact h1 _ _
  exact abs_eq_zero.1 (tendsto_nhds_unique tendsto_const_nhds h2)

/-- The derivative of the contact form vanishes on pairs of stable vectors. -/
theorem dform_Ps (x : M) (v w : TangentSpace (𝓡 (2 * d + 1)) x) :
    mextDeriv A.form.val x ![A.Ps x v, A.Ps x w] = 0 := by
  obtain ⟨C, hC, h1⟩ := A.exists_dform_le A.form
  have h2 : Tendsto (fun _ : ℝ => abs (α := ℝ) (mextDeriv A.form.val x ![A.Ps x v, A.Ps x w])) atTop
      (𝓝 0) := by
    refine squeeze_zero (fun _ => abs_nonneg _) (fun t => ?_)
      (by simpa using ((A.tendsto_nrm_s x v).mul (A.tendsto_nrm_s x w)).const_mul C)
    rw [← A.dform_mfderiv_flow t x (A.Ps x v)]
    exact h1 _ _ _
  exact abs_eq_zero.1 (tendsto_nhds_unique tendsto_const_nhds h2)

theorem form_Pu (x : M) (v : TangentSpace (𝓡 (2 * d + 1)) x) : A.form.val x ![A.Pu x v] = 0 := by
  have h1 := A.reverse.form_Ps x v
  rw [A.reverse_Ps] at h1
  simpa [reverse] using h1

theorem dform_Pu (x : M) (v w : TangentSpace (𝓡 (2 * d + 1)) x) :
    mextDeriv A.form.val x ![A.Pu x v, A.Pu x w] = 0 := by
  have h1 := A.reverse.dform_Ps x v w
  rw [A.reverse_Ps] at h1
  have h2 : mextDeriv (-A.form).val x = -mextDeriv A.form.val x := by
    have h3 : (-A.form).val = -A.form.val := rfl
    rw [h3, mextDeriv_neg]
    rfl
  have h4 : mextDeriv A.reverse.form.val x = -mextDeriv A.form.val x := h2
  rw [h4] at h1
  simpa using h1

end Compact

end ContactFlow

end ContactRigidity
