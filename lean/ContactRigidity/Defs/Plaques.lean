-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ContactRigidity.Defs.System

/-!
# Plaques of the strong stable foliation

The stable bundle of a contact Anosov flow has dimension `d`, and near each point the local strong
stable manifolds are given by one family of graphs. The unstable statements are those of the
reversed flow.
-/

@[expose] public section

open scoped Manifold ContDiff Topology
open TauCeti Bundle Metric Set Filter Module

namespace ContactRigidity

universe u

namespace ContactFlow

variable {d : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Model (2 * d + 1)) M]
  [IsManifold (𝓡 (2 * d + 1)) ∞ M] (A : ContactFlow d M)

theorem Ps_idem (x : M) (v : TangentSpace (𝓡 (2 * d + 1)) x) : A.Ps x (A.Ps x v) = A.Ps x v :=
  A.split.Ps_idem x v

theorem Pu_idem (x : M) (v : TangentSpace (𝓡 (2 * d + 1)) x) : A.Pu x (A.Pu x v) = A.Pu x v :=
  A.split.Pu_idem x v

theorem Ps_Pu (x : M) (v : TangentSpace (𝓡 (2 * d + 1)) x) : A.Ps x (A.Pu x v) = 0 :=
  A.split.Ps_Pu x v

theorem Pu_Ps (x : M) (v : TangentSpace (𝓡 (2 * d + 1)) x) : A.Pu x (A.Ps x v) = 0 :=
  A.split.Pu_Ps x v

theorem Ps_reeb (x : M) : A.Ps x (A.form.reebVectorField x) = 0 := A.split.Ps_gen x

theorem Pu_reeb (x : M) : A.Pu x (A.form.reebVectorField x) = 0 := A.split.Pu_gen x

theorem span_eq (x : M) (v : TangentSpace (𝓡 (2 * d + 1)) x) :
    ∃ c : ℝ, v = A.Ps x v + c • A.form.reebVectorField x + A.Pu x v := A.split.span x v

instance (x : M) : FiniteDimensional ℝ (TangentSpace (𝓡 (2 * d + 1)) x) :=
  inferInstanceAs (FiniteDimensional ℝ (Model (2 * d + 1)))

/-- The splitting of the tangent space as a linear equivalence. -/
noncomputable def splitEquiv (x : M) :
    (LinearMap.range (A.Ps x).toLinearMap × ℝ × LinearMap.range (A.Pu x).toLinearMap) ≃ₗ[ℝ]
      TangentSpace (𝓡 (2 * d + 1)) x := by
  refine LinearEquiv.ofBijective
    ((LinearMap.range (A.Ps x).toLinearMap).subtype.coprod
      ((LinearMap.toSpanSingleton ℝ _ (A.form.reebVectorField x)).coprod
        (LinearMap.range (A.Pu x).toLinearMap).subtype)) ⟨?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨⟨_, a, rfl⟩, c, ⟨_, b, rfl⟩⟩ h
    have h1 : A.Ps x a + (c • A.form.reebVectorField x + A.Pu x b) = 0 := h
    have h2 : A.Ps x a = 0 := by
      have h3 := congrArg (A.Ps x) h1
      simpa [map_add, A.Ps_idem, A.Ps_Pu, A.Ps_reeb] using h3
    have h3 : A.Pu x b = 0 := by
      have h4 := congrArg (A.Pu x) h1
      simpa [map_add, A.Pu_idem, A.Pu_Ps, A.Pu_reeb] using h4
    have h4 : c = 0 := by
      rw [h2, h3, zero_add, add_zero] at h1
      exact (smul_eq_zero.1 h1).resolve_right (A.split.gen_ne_zero x)
    ext
    · exact h2
    · exact h4
    · exact h3
  · intro v
    obtain ⟨c, hc⟩ := A.span_eq x v
    refine ⟨⟨⟨A.Ps x v, v, rfl⟩, c, ⟨A.Pu x v, v, rfl⟩⟩, ?_⟩
    change A.Ps x v + (c • A.form.reebVectorField x + A.Pu x v) = v
    rw [← add_assoc]
    exact hc.symm

theorem finrank_add (x : M) : finrank ℝ (LinearMap.range (A.Ps x).toLinearMap) +
    finrank ℝ (LinearMap.range (A.Pu x).toLinearMap) = 2 * d := by
  have h1 := (A.splitEquiv x).finrank_eq
  have h2 : finrank ℝ (TangentSpace (𝓡 (2 * d + 1)) x) = 2 * d + 1 :=
    finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2 * d + 1)
  rw [finrank_prod, finrank_prod, finrank_self, h2] at h1
  omega

variable [CompactSpace M] [T2Space M]

theorem finrank_Ps_le (x : M) : finrank ℝ (LinearMap.range (A.Ps x).toLinearMap) ≤
    finrank ℝ (LinearMap.range (A.Pu x).toLinearMap) := by
  let B := (mextDerivₗ (𝓡 (2 * d + 1)) 1 A.form).bilinFormAt x
  have hB : ∀ v w, B v w = mextDeriv A.form.val x ![v, w] := fun v w =>
    (SmoothForm.mextDeriv_eq_bilinFormAt A.form x v w).symm
  let L : LinearMap.range (A.Ps x).toLinearMap →ₗ[ℝ]
      Module.Dual ℝ (LinearMap.range (A.Pu x).toLinearMap) :=
    (Submodule.dualRestrict _).comp
        (LinearMap.comp B (LinearMap.range (A.Ps x).toLinearMap).subtype)
  have hL : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨_, a, rfl⟩ h
    have h1 : ∀ b, mextDeriv A.form.val x ![A.Ps x a, A.Pu x b] = 0 := fun b => by
      rw [← hB]
      exact LinearMap.congr_fun h ⟨A.Pu x b, b, rfl⟩
    have h2 : A.Ps x a = 0 := by
      refine (SmoothForm.isContactForm_iff.1 A.isContact x).2 _ (A.form_Ps x a) fun w _ => ?_
      obtain ⟨c, hc⟩ := A.span_eq x w
      rw [← hB, hc, map_add, map_add, hB, hB, hB, A.dform_Ps, h1, zero_add, add_zero, ← hB,
        map_smul, hB, A.isContact.mextDeriv_reebVectorField_right, smul_zero]
    exact Subtype.ext h2
  have h1 := LinearMap.finrank_le_finrank_of_injective hL
  rwa [Subspace.dual_finrank_eq] at h1

theorem finrank_range_Ps (x : M) : finrank ℝ (LinearMap.range (A.Ps x).toLinearMap) = d := by
  have h1 := A.finrank_Ps_le x
  have h2 := A.reverse.finrank_Ps_le x
  rw [A.reverse_Ps, A.reverse_Pu] at h2
  have h3 := A.finrank_add x
  omega

theorem finrank_range_Pu (x : M) : finrank ℝ (LinearMap.range (A.Pu x).toLinearMap) = d := by
  have h1 := A.finrank_range_Ps x
  have h3 := A.finrank_add x
  omega

end ContactFlow

section Plaques

variable {n : ℕ} {M : Type u} [MetricSpace M] [ChartedSpace (Model n) M]

/-- The local strong stable manifolds of a flow near a point, for a bundle that is given by the
ranges of projections `P x`. -/
structure PlaqueData (φ : Flow ℝ M)
    (P : (x : M) → TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x) (x₀ : M) (k : ℕ) where
  /-- The set of centres. -/
  U : Set M
  U_mem : U ∈ 𝓝 x₀
  /-- The plaques. -/
  e : M → Model k → M
  /-- The projection that reads off the parameter. -/
  Q : Model n →L[ℝ] Model k
  family : IsPlaqueFamily (n := n) x₀ U k e Q
  tangent : ∀ x ∈ U, ∀ s ∈ ball (0 : Model k) 1,
    range (mfderiv (𝓡 k) (𝓡 n) (e x) s) = range (P (e x s))
  asymptotic : ∀ x ∈ U, ∀ s ∈ ball (0 : Model k) 1,
    Tendsto (fun t => dist (φ t x) (φ t (e x s))) atTop (𝓝 0)
  close : ∀ ε > 0, ∃ r > 0, ∀ x ∈ U, ∀ s : Model k, ‖s‖ < r → ∀ t, 0 ≤ t →
    dist (φ t x) (φ t (e x s)) ≤ ε
  exists_of_close : ∀ r > 0, ∃ δ > 0, ∀ x ∈ U, ∀ y, (∀ t, 0 ≤ t → dist (φ t x) (φ t y) ≤ δ) →
    Tendsto (fun t => dist (φ t x) (φ t y)) atTop (𝓝 0) → ∃ s : Model k, ‖s‖ < r ∧ e x s = y

namespace PlaqueData

variable {φ : Flow ℝ M} {P : (x : M) → TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x} {x₀ : M}
  {k : ℕ} (D : PlaqueData φ P x₀ k)

/-- The plaque in the chart at `x₀`. -/
noncomputable def c (x : M) (s : Model k) : Model n := extChartAt (𝓡 n) x₀ (D.e x s)

theorem mem_source {x : M} (hx : x ∈ D.U) {s : Model k} (hs : s ∈ ball (0 : Model k) 1) :
    D.e x s ∈ (extChartAt (𝓡 n) x₀).source := by
  rw [extChartAt_source]
  exact D.family.mem_source x hx s hs

theorem e_eq {x : M} (hx : x ∈ D.U) {s : Model k} (hs : s ∈ ball (0 : Model k) 1) :
    D.e x s = (extChartAt (𝓡 n) x₀).symm (D.c x s) :=
  ((extChartAt (𝓡 n) x₀).left_inv (D.mem_source hx hs)).symm

theorem contDiffOn_c {x : M} (hx : x ∈ D.U) : ContDiffOn ℝ ∞ (D.c x) (ball 0 1) :=
  D.family.smooth x hx

theorem contMDiffOn_e [IsManifold (𝓡 n) ∞ M] {x : M} (hx : x ∈ D.U) :
    ContMDiffOn (𝓡 k) (𝓡 n) ∞ (D.e x) (ball 0 1) := by
  have h1 : ContMDiffOn (𝓡 k) (𝓡 n) ∞ ((extChartAt (𝓡 n) x₀).symm ∘ D.c x) (ball 0 1) :=
    (contMDiffOn_extChartAt_symm x₀).comp (D.contDiffOn_c hx).contMDiffOn
      fun s hs => (extChartAt (𝓡 n) x₀).map_source (D.mem_source hx hs)
  exact h1.congr fun s hs => D.e_eq hx hs

theorem Q_comp_fderiv {x : M} (hx : x ∈ D.U) {s : Model k} (hs : s ∈ ball (0 : Model k) 1) :
    D.Q.comp (fderiv ℝ (D.c x) s) = ContinuousLinearMap.id ℝ _ := by
  have h1 : DifferentiableAt ℝ (D.c x) s :=
    ((D.contDiffOn_c hx).contDiffAt (isOpen_ball.mem_nhds hs)).differentiableAt (by simp)
  have h2 : HasFDerivAt (fun s => D.Q (D.c x s)) (D.Q.comp (fderiv ℝ (D.c x) s)) s :=
    D.Q.hasFDerivAt.comp s h1.hasFDerivAt
  have h3 : HasFDerivAt (fun s => D.Q (D.c x s)) (ContinuousLinearMap.id ℝ _) s := by
    refine ((hasFDerivAt_id s).const_add (D.Q (extChartAt (𝓡 n) x₀ x))).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds hs] with s' hs'
    exact D.family.graph x hx s' hs'
  exact h2.unique h3

theorem injective_mfderiv [IsManifold (𝓡 n) ∞ M] {x : M} (hx : x ∈ D.U) {s : Model k}
    (hs : s ∈ ball (0 : Model k) 1) :
    Function.Injective (mfderiv (𝓡 k) (𝓡 n) (D.e x) s) := by
  have h1 : MDifferentiableAt (𝓡 k) (𝓡 n) (D.e x) s :=
    ((D.contMDiffOn_e hx).contMDiffAt (isOpen_ball.mem_nhds hs)).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt (𝓡 n) 𝓘(ℝ, Model n) (extChartAt (𝓡 n) x₀) (D.e x s) :=
    mdifferentiableAt_extChartAt (D.family.mem_source x hx s hs)
  have h3 : mfderiv (𝓡 k) 𝓘(ℝ, Model n) (D.c x) s =
      (mfderiv (𝓡 n) 𝓘(ℝ, Model n) (extChartAt (𝓡 n) x₀) (D.e x s)).comp
        (mfderiv (𝓡 k) (𝓡 n) (D.e x) s) := mfderiv_comp s h2 h1
  intro v w hvw
  have h4 : mfderiv (𝓡 k) 𝓘(ℝ, Model n) (D.c x) s v = mfderiv (𝓡 k) 𝓘(ℝ, Model n) (D.c x) s w := by
    rw [h3]
    exact congrArg (mfderiv (𝓡 n) 𝓘(ℝ, Model n) (extChartAt (𝓡 n) x₀) (D.e x s)) hvw
  have h5 : fderiv ℝ (D.c x) s v = fderiv ℝ (D.c x) s w := by
    rw [mfderiv_eq_fderiv] at h4
    exact h4
  have h6 := DFunLike.congr_fun (D.Q_comp_fderiv hx hs)
  have h7 : D.Q (fderiv ℝ (D.c x) s v) = v := h6 v
  have h8 : D.Q (fderiv ℝ (D.c x) s w) = w := h6 w
  rw [← h7, h5]
  exact h8

end PlaqueData

theorem exists_plaqueData (hSM : StableManifoldTheorem.{u}) {d : ℕ} {M : Type u} [MetricSpace M]
    [CompactSpace M] [ChartedSpace (Model (2 * d + 1)) M] [IsManifold (𝓡 (2 * d + 1)) ∞ M]
    (A : ContactFlow d M) (x₀ : M) : Nonempty (PlaqueData A.flow A.Ps x₀ d) := by
  obtain ⟨U, hU, k, e, Q, h1, h2, h3, h4, h5⟩ :=
    hSM (2 * d + 1) M A.form.reebVectorField A.flow A.smooth A.split x₀
  let D : PlaqueData A.flow A.Ps x₀ k := ⟨U, hU, e, Q, h1, h2, h3, h4, h5⟩
  have hx : x₀ ∈ U := mem_of_mem_nhds hU
  have hk : k = d := by
    have h6 := D.injective_mfderiv hx (mem_ball_self one_pos)
    have h8 := LinearMap.finrank_range_of_inj (f :=
      (mfderiv (𝓡 k) (𝓡 (2 * d + 1)) (e x₀) 0).toLinearMap) h6
    have h9 : finrank ℝ (LinearMap.range
        (mfderiv (𝓡 k) (𝓡 (2 * d + 1)) (e x₀) 0).toLinearMap) = d := by
      have h10 : (e x₀) 0 = x₀ := h1.centre x₀ hx
      have h11 : ∀ (y : M)
          (L : TangentSpace (𝓡 k) (0 : Model k) →L[ℝ] TangentSpace (𝓡 (2 * d + 1)) y),
          y = x₀ → range L = range (A.split.Ps y) →
            finrank ℝ (LinearMap.range L.toLinearMap) = d := by
        intro y L hy hL
        subst hy
        have h12 : LinearMap.range L.toLinearMap = LinearMap.range (A.Ps y).toLinearMap :=
          SetLike.coe_injective hL
        rw [h12, A.finrank_range_Ps]
      exact h11 _ _ h10 (h2 x₀ hx 0 (mem_ball_self one_pos))
    rw [h9] at h8
    exact (h8.trans (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := k))).symm
  subst hk
  exact ⟨D⟩

end Plaques

end ContactRigidity
