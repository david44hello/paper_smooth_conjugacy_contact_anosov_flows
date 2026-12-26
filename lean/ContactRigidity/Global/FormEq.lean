-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ContactRigidity.Global.Compare
public import ContactRigidity.Local.AsymClose

/-!
# A smooth conjugacy with the same time preserves the contact form

The pullback of the second contact form vanishes on the stable and on the unstable bundle, since it
is invariant under the flow and bounded in terms of the length. The derivative of the conjugacy
carries the first Reeb field to the second one.
-/

@[expose] public section

open scoped Manifold ContDiff Topology
open TauCeti Bundle Metric Set Filter

namespace ContactRigidity

universe u

variable {d : ℕ} {M M' : Type u} [MetricSpace M] [CompactSpace M]
  [ChartedSpace (Model (2 * d + 1)) M] [IsManifold (𝓡 (2 * d + 1)) ∞ M]
  [MetricSpace M'] [CompactSpace M'] [ChartedSpace (Model (2 * d + 1)) M']
  [IsManifold (𝓡 (2 * d + 1)) ∞ M']

omit [CompactSpace M] [CompactSpace M'] in
theorem mfderiv_reeb_of_conj (A : ContactFlow d M) (B : ContactFlow d M') {h : M → M'}
    (hh : ContMDiff (𝓡 (2 * d + 1)) (𝓡 (2 * d + 1)) ∞ h)
    (hconj : ∀ t x, h (A.flow t x) = B.flow t (h x)) (x : M) :
    mfderiv (𝓡 (2 * d + 1)) (𝓡 (2 * d + 1)) h x (A.form.reebVectorField x) =
      B.form.reebVectorField (h x) := by
  have h1 := A.smooth.integral x 0
  have h2 := B.smooth.integral (h x) 0
  have h3 : HasMFDerivAt (𝓡 (2 * d + 1)) (𝓡 (2 * d + 1)) h (A.flow 0 x)
      (mfderiv (𝓡 (2 * d + 1)) (𝓡 (2 * d + 1)) h (A.flow 0 x)) :=
    ((hh.mdifferentiable (by simp)) _).hasMFDerivAt
  have h4 := h3.comp (0 : ℝ) h1
  have h5 : h ∘ (fun t => A.flow t x) = fun t => B.flow t (h x) := funext fun t => hconj t x
  rw [h5] at h4
  have h6 := DFunLike.congr_fun (hasMFDerivAt_unique h4 h2) (1 : ℝ)
  have h7 : mfderiv (𝓡 (2 * d + 1)) (𝓡 (2 * d + 1)) h (A.flow 0 x)
      ((1 : ℝ) • A.form.reebVectorField (A.flow 0 x)) =
      (1 : ℝ) • B.form.reebVectorField (B.flow 0 (h x)) := h6
  rw [one_smul, one_smul] at h7
  have h8 : ∀ (y : M) (z : M'), y = x → z = h x →
      (mfderiv (𝓡 (2 * d + 1)) (𝓡 (2 * d + 1)) h y (A.form.reebVectorField y) :
        Model (2 * d + 1)) = B.form.reebVectorField z →
      (mfderiv (𝓡 (2 * d + 1)) (𝓡 (2 * d + 1)) h x (A.form.reebVectorField x) :
        Model (2 * d + 1)) = B.form.reebVectorField (h x) := by
    rintro _ _ rfl rfl h9
    exact h9
  exact h8 _ _ (A.flow.map_zero_apply x) (B.flow.map_zero_apply (h x)) h7

theorem form_mfderiv_Ps_of_conj (A : ContactFlow d M) (B : ContactFlow d M') {h : M → M'}
    (hh : ContMDiff (𝓡 (2 * d + 1)) (𝓡 (2 * d + 1)) ∞ h)
    (hconj : ∀ t x, h (A.flow t x) = B.flow t (h x)) (x : M)
    (v : TangentSpace (𝓡 (2 * d + 1)) x) :
    B.form.val (h x) ![mfderiv (𝓡 (2 * d + 1)) (𝓡 (2 * d + 1)) h x (A.Ps x v)] = 0 := by
  have hβ : ∀ y (w : TangentSpace (𝓡 (2 * d + 1)) y),
      (SmoothForm.mpullback h hh B.form).val y ![w] =
      B.form.val (h y) ![mfderiv (𝓡 (2 * d + 1)) (𝓡 (2 * d + 1)) h y w] := fun y w => by
    rw [SmoothForm.coe_mpullback, mpullback_apply_one]
  have hinv : ∀ t, B.form.val (h (A.flow t x)) ![mfderiv (𝓡 (2 * d + 1)) (𝓡 (2 * d + 1)) h
      (A.flow t x) (mfderiv (𝓡 (2 * d + 1)) (𝓡 (2 * d + 1)) (A.flow t) x (A.Ps x v))] =
      B.form.val (h x) ![mfderiv (𝓡 (2 * d + 1)) (𝓡 (2 * d + 1)) h x (A.Ps x v)] := by
    intro t
    rw [← B.form_mfderiv_flow t (h x)]
    have hd := hh.mdifferentiable (by simp)
    have hA := (A.smooth.contMDiff_apply t).mdifferentiable (by simp)
    have hB := (B.smooth.contMDiff_apply t).mdifferentiable (by simp)
    have e1 := mfderiv_comp x (hd (A.flow t x)) (hA x)
    have e2 := mfderiv_comp x (hB (h x)) (hd x)
    have e3 : h ∘ A.flow t = B.flow t ∘ h := funext fun y => hconj t y
    have e4 : ∀ (f g : M → M') (w : TangentSpace (𝓡 (2 * d + 1)) x), f = g →
        B.form.val (f x) ![mfderiv (𝓡 (2 * d + 1)) (𝓡 (2 * d + 1)) f x w] =
          B.form.val (g x) ![mfderiv (𝓡 (2 * d + 1)) (𝓡 (2 * d + 1)) g x w] := by
      rintro f _ w rfl
      rfl
    have e5 := e4 _ _ (A.Ps x v) e3
    rw [e1, e2] at e5
    exact e5
  obtain ⟨C, hC, h1⟩ := A.exists_form_le (SmoothForm.mpullback h hh B.form)
  have h2 : Tendsto (fun _ : ℝ => abs (α := ℝ)
      (B.form.val (h x) ![mfderiv (𝓡 (2 * d + 1)) (𝓡 (2 * d + 1)) h x (A.Ps x v)])) atTop
          (𝓝 0) := by
    refine squeeze_zero (fun _ => abs_nonneg _) (fun t => ?_)
      (by simpa using (A.tendsto_nrm_s x v).const_mul C)
    rw [← hinv t, ← hβ]
    exact h1 _ _
  exact abs_eq_zero.1 (tendsto_nhds_unique tendsto_const_nhds h2)

theorem form_mfderiv_Pu_of_conj (A : ContactFlow d M) (B : ContactFlow d M') {h : M → M'}
    (hh : ContMDiff (𝓡 (2 * d + 1)) (𝓡 (2 * d + 1)) ∞ h)
    (hconj : ∀ t x, h (A.flow t x) = B.flow t (h x)) (x : M)
    (v : TangentSpace (𝓡 (2 * d + 1)) x) :
    B.form.val (h x) ![mfderiv (𝓡 (2 * d + 1)) (𝓡 (2 * d + 1)) h x (A.Pu x v)] = 0 := by
  have h1 := form_mfderiv_Ps_of_conj A.reverse B.reverse hh (reverse_conj hconj) x v
  rw [A.reverse_Ps] at h1
  simpa [ContactFlow.reverse] using h1

theorem form_eq_of_contMDiff (A : ContactFlow d M) (B : ContactFlow d M') {h : M → M'}
    (hh : ContMDiff (𝓡 (2 * d + 1)) (𝓡 (2 * d + 1)) ∞ h)
    (hconj : ∀ t x, h (A.flow t x) = B.flow t (h x)) (x : M)
    (v : TangentSpace (𝓡 (2 * d + 1)) x) :
    B.form.val (h x) ![mfderiv (𝓡 (2 * d + 1)) (𝓡 (2 * d + 1)) h x v] = A.form.val x ![v] := by
  obtain ⟨c, hc⟩ := A.span_eq x v
  have hadd : ∀ {N : Type u} [TopologicalSpace N] [ChartedSpace (Model (2 * d + 1)) N]
      [IsManifold (𝓡 (2 * d + 1)) ∞ N] (α : SmoothForm (𝓡 (2 * d + 1)) N ℝ 1) (y : N)
      (a b : TangentSpace (𝓡 (2 * d + 1)) y),
      α.val y ![a + b] = α.val y ![a] + α.val y ![b] := fun α y a b =>
    (α.val y).map_vecCons_add ![] a b
  have hsmul : ∀ {N : Type u} [TopologicalSpace N] [ChartedSpace (Model (2 * d + 1)) N]
      [IsManifold (𝓡 (2 * d + 1)) ∞ N] (α : SmoothForm (𝓡 (2 * d + 1)) N ℝ 1) (y : N) (r : ℝ)
      (a : TangentSpace (𝓡 (2 * d + 1)) y),
      α.val y ![r • a] = r • α.val y ![a] := fun α y r a =>
    (α.val y).map_vecCons_smul ![] r a
  rw [hc, map_add, map_add, map_smul, mfderiv_reeb_of_conj A B hh hconj, hadd, hadd, hadd, hadd,
    hsmul, hsmul, form_mfderiv_Ps_of_conj A B hh hconj, form_mfderiv_Pu_of_conj A B hh hconj,
    A.form_Ps, A.form_Pu, A.isContact.apply_reebVectorField, B.isContact.apply_reebVectorField]

end ContactRigidity
