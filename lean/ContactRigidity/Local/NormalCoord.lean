-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ContactRigidity.Local.Taylor
public import ContactRigidity.Defs.Plaques

/-!
# Normal coordinates at a periodic point and the plaques in them

In normal coordinates `(z, s, u)` the contact form is `dz - u · ds`, the flow is translation in `z`,
and the return map is a balanced local model. Every stable plaque with centre near the periodic
point is the graph of the gradient of a potential over `s`, every unstable plaque is one over `u`.
-/

@[expose] public section

open scoped Manifold ContDiff Topology
open TauCeti Bundle Metric Set Filter

namespace ContactRigidity

universe u

/-- The space of the coordinates `(z, s, u)`. -/
abbrev Coord (d : ℕ) : Type := ℝ × (Fin d → ℝ) × (Fin d → ℝ)

/-- Normal coordinates of class `C^ℓ` at a point `x₀` with `φ^T₀ x₀ = x₀`. -/
structure NormalCoord {d : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Model (2 * d + 1)) M]
    [IsManifold (𝓡 (2 * d + 1)) ∞ M] (A : ContactFlow d M) (x₀ : M) (T₀ : ℝ) (ℓ : ℕ)
    (P : LocalModel (Fin d)) where
  /-- The coordinates. -/
  Ψ : M → Coord d
  /-- The inverse of the coordinates. -/
  Φ : Coord d → M
  Ψ_zero : Ψ x₀ = 0
  left_inv : ∀ᶠ y in 𝓝 x₀, Φ (Ψ y) = y
  right_inv : ∀ᶠ c in 𝓝 0, Ψ (Φ c) = c
  contMDiffAt_Ψ : ContMDiffAt (𝓡 (2 * d + 1)) 𝓘(ℝ, Coord d) ℓ Ψ x₀
  contMDiffAt_Φ : ContMDiffAt 𝓘(ℝ, Coord d) (𝓡 (2 * d + 1)) ℓ Φ 0
  form_eq : ∀ᶠ y in 𝓝 x₀, ∀ v : TangentSpace (𝓡 (2 * d + 1)) y, A.form.val y ![v] =
    (mvfderiv (𝓡 (2 * d + 1)) Ψ y v).1 -
      ∑ i, (Ψ y).2.2 i * (mvfderiv (𝓡 (2 * d + 1)) Ψ y v).2.1 i
  flow_eq : ∀ᶠ p : ℝ × M in 𝓝 (0, x₀), Ψ (A.flow p.1 p.2) = (p.1 + (Ψ p.2).1, (Ψ p.2).2)
  step : ∀ᶠ y in 𝓝 x₀, P.Step (Ψ y) (Ψ (A.flow T₀ y))
  Ps_axis : ∀ v, (mvfderiv (𝓡 (2 * d + 1)) Ψ x₀ (A.Ps x₀ v)).2.2 = 0
  Pu_axis : ∀ v, (mvfderiv (𝓡 (2 * d + 1)) Ψ x₀ (A.Pu x₀ v)).2.1 = 0

section Curve

variable {n k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem hasFDerivAt_comp_curve {f : M → F} {e : Model k → M} {t : Model k}
    (hf : MDifferentiableAt (𝓡 n) 𝓘(ℝ, F) f (e t)) (he : MDifferentiableAt (𝓡 k) (𝓡 n) e t) :
    HasFDerivAt (fun t => f (e t)) (show Model k →L[ℝ] F from
      ((mvfderiv (𝓡 n) f (e t)).comp (mfderiv (𝓡 k) (𝓡 n) e t))) t :=
  (hf.hasMFDerivAt.comp t he.hasMFDerivAt).hasFDerivAt

end Curve

namespace NormalCoord

variable {d : ℕ} {M : Type u} [MetricSpace M] [ChartedSpace (Model (2 * d + 1)) M]
  [IsManifold (𝓡 (2 * d + 1)) ∞ M] {A : ContactFlow d M} {x₀ : M} {T₀ : ℝ} {ℓ : ℕ}
  {P : LocalModel (Fin d)} (N : NormalCoord A x₀ T₀ ℓ P)

include N in
theorem Φ_zero : N.Φ 0 = x₀ := by
  have h1 := N.left_inv.self_of_nhds
  rwa [N.Ψ_zero] at h1

theorem continuousAt_Ψ : ContinuousAt N.Ψ x₀ := N.contMDiffAt_Ψ.continuousAt

theorem continuousAt_Φ : ContinuousAt N.Φ 0 := N.contMDiffAt_Φ.continuousAt

theorem tendsto_Ψ : Tendsto N.Ψ (𝓝 x₀) (𝓝 0) := by
  have h1 := N.continuousAt_Ψ.tendsto
  rwa [N.Ψ_zero] at h1

theorem tendsto_Φ : Tendsto N.Φ (𝓝 0) (𝓝 x₀) := by
  have h1 := N.continuousAt_Φ.tendsto
  rwa [N.Φ_zero] at h1

theorem natCast_ne_infty (ℓ : ℕ) : (ℓ : WithTop ℕ∞) ≠ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
  WithTop.coe_injective.ne (ENat.natCast_ne_top _)

theorem eventually_contMDiffAt :
    ∀ᶠ y in 𝓝 x₀, ContMDiffAt (𝓡 (2 * d + 1)) 𝓘(ℝ, Coord d) ℓ N.Ψ y := by
  have : IsManifold (𝓡 (2 * d + 1)) (ℓ : WithTop ℕ∞) M := IsManifold.of_le (n := ∞)
    (by exact_mod_cast (le_top : (ℓ : ℕ∞) ≤ ⊤))
  exact (contMDiffAt_iff_contMDiffAt_nhds (natCast_ne_infty ℓ)).1 N.contMDiffAt_Ψ

/-- The derivative of the coordinates at `x₀` is injective. -/
theorem injective_mvfderiv (hℓ : 1 ≤ ℓ) :
    Function.Injective (mvfderiv (𝓡 (2 * d + 1)) N.Ψ x₀) := by
  have hℓ0 : (ℓ : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (by omega : ℓ ≠ 0)
  have h1 : MDifferentiableAt (𝓡 (2 * d + 1)) 𝓘(ℝ, Coord d) N.Ψ x₀ :=
    N.contMDiffAt_Ψ.mdifferentiableAt hℓ0
  have h2 : MDifferentiableAt 𝓘(ℝ, Coord d) (𝓡 (2 * d + 1)) N.Φ (N.Ψ x₀) := by
    rw [N.Ψ_zero]
    exact N.contMDiffAt_Φ.mdifferentiableAt hℓ0
  have h3 := (h2.hasMFDerivAt.comp x₀ h1.hasMFDerivAt).congr_of_eventuallyEq
    (N.left_inv.mono fun _ h => h.symm : id =ᶠ[𝓝 x₀] _)
  have h4 := hasMFDerivAt_unique h3 (hasMFDerivAt_id x₀)
  intro v w hvw
  have h5 : mfderiv (𝓡 (2 * d + 1)) 𝓘(ℝ, Coord d) N.Ψ x₀ v =
    mfderiv (𝓡 (2 * d + 1)) 𝓘(ℝ, Coord d) N.Ψ x₀ w := hvw
  have h6 := DFunLike.congr_fun h4 v
  have h7 := DFunLike.congr_fun h4 w
  have h8 : (mfderiv 𝓘(ℝ, Coord d) (𝓡 (2 * d + 1)) N.Φ (N.Ψ x₀))
      (mfderiv (𝓡 (2 * d + 1)) 𝓘(ℝ, Coord d) N.Ψ x₀ v) = v := h6
  have h9 : (mfderiv 𝓘(ℝ, Coord d) (𝓡 (2 * d + 1)) N.Φ (N.Ψ x₀))
      (mfderiv (𝓡 (2 * d + 1)) 𝓘(ℝ, Coord d) N.Ψ x₀ w) = w := h7
  rw [← h8, h5, h9]

section Plaque

variable {φ : Flow ℝ M}
  {R : (x : M) → TangentSpace (𝓡 (2 * d + 1)) x →L[ℝ] TangentSpace (𝓡 (2 * d + 1)) x}
  (D : PlaqueData φ R x₀ d)

/-- A plaque in the coordinates. -/
def curve (y : M) (t : Model d) : Coord d := N.Ψ (D.e y t)

omit N in
theorem eventually_e_mem {p : M → Prop} (hp : ∀ᶠ y in 𝓝 x₀, p y) :
    ∀ᶠ y in 𝓝 x₀, ∀ᶠ t in 𝓝 (0 : Model d), p (D.e y t) := by
  filter_upwards [D.U_mem, hp.eventually_nhds] with y hy hpy
  have h1 : ContinuousAt (D.e y) 0 :=
    ((D.contMDiffOn_e hy).contMDiffAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).continuousAt
  have h2 : Tendsto (D.e y) (𝓝 0) (𝓝 y) := by
    have h3 := h1.tendsto
    rwa [D.family.centre y hy] at h3
  exact h2.eventually hpy

theorem curve_zero {y : M} (hy : y ∈ D.U) : N.curve D y 0 = N.Ψ y := by
  rw [curve, D.family.centre y hy]

theorem eventually_contDiffAt_curve :
    ∀ᶠ y in 𝓝 x₀, ContDiffAt ℝ ℓ (N.curve D y) 0 := by
  filter_upwards [D.U_mem, N.eventually_contMDiffAt] with y hy h1
  have h2 : ContMDiffAt (𝓡 d) (𝓡 (2 * d + 1)) ℓ (D.e y) 0 :=
    ((D.contMDiffOn_e hy).contMDiffAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).of_le
      (by exact_mod_cast (le_top : (ℓ : ℕ∞) ≤ ⊤))
  have h3 : ContMDiffAt (𝓡 (2 * d + 1)) 𝓘(ℝ, Coord d) ℓ N.Ψ (D.e y 0) := by
    rwa [D.family.centre y hy]
  exact (h3.comp 0 h2).contDiffAt

/-- The derivative of a plaque in the coordinates. -/
theorem eventually_hasFDerivAt_curve (hℓ : 1 ≤ ℓ) : ∀ᶠ y in 𝓝 x₀, ∀ᶠ t in 𝓝 (0 : Model d),
    HasFDerivAt (N.curve D y) (show Model d →L[ℝ] Coord d from
      ((mvfderiv (𝓡 (2 * d + 1)) N.Ψ (D.e y t)).comp
        (mfderiv (𝓡 d) (𝓡 (2 * d + 1)) (D.e y) t))) t := by
  have hℓ0 : (ℓ : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (by omega : ℓ ≠ 0)
  filter_upwards [D.U_mem, eventually_e_mem D N.eventually_contMDiffAt] with y hy h1
  filter_upwards [h1, ball_mem_nhds (0 : Model d) one_pos] with t h2 ht
  exact hasFDerivAt_comp_curve (h2.mdifferentiableAt hℓ0)
    (((D.contMDiffOn_e hy).contMDiffAt (isOpen_ball.mem_nhds ht)).mdifferentiableAt (by simp))

/-- Plaques on whose tangent spaces the contact form vanishes are Legendrian. -/
theorem eventually_legendre (hℓ : 1 ≤ ℓ) (hR : ∀ x v, A.form.val x ![R x v] = 0) :
    ∀ᶠ y in 𝓝 x₀, ∀ᶠ t in 𝓝 (0 : Model d), ∀ v, (fderiv ℝ (N.curve D y) t v).1 =
      ∑ i, (N.curve D y t).2.2 i * (fderiv ℝ (N.curve D y) t v).2.1 i := by
  filter_upwards [D.U_mem, N.eventually_hasFDerivAt_curve D hℓ, eventually_e_mem D N.form_eq]
    with y hy h1 h2
  filter_upwards [h1, h2, ball_mem_nhds (0 : Model d) one_pos] with t h3 h4 ht v
  have h6 : fderiv ℝ (N.curve D y) t v = mvfderiv (𝓡 (2 * d + 1)) N.Ψ (D.e y t)
      (mfderiv (𝓡 d) (𝓡 (2 * d + 1)) (D.e y) t v) :=
    DFunLike.congr_fun h3.fderiv v
  rw [h6]
  obtain ⟨w, hw⟩ : mfderiv (𝓡 d) (𝓡 (2 * d + 1)) (D.e y) t v ∈ range (R (D.e y t)) := by
    rw [← D.tangent y hy t ht]
    exact mem_range_self v
  have h5 := h4 (mfderiv (𝓡 d) (𝓡 (2 * d + 1)) (D.e y) t v)
  rw [← hw, hR, hw] at h5
  exact (sub_eq_zero.1 h5.symm)

/-- The derivative of a projection of the plaque through `y` at its centre depends continuously on
`y`, so it is bijective near `x₀` if it is injective on the plaque of `x₀`. -/
theorem eventually_bijective (hℓ : 1 ≤ ℓ) (q : Coord d →L[ℝ] (Fin d → ℝ))
    (hq : ∀ v, q (mvfderiv (𝓡 (2 * d + 1)) N.Ψ x₀ (R x₀ v)) = 0 →
      mvfderiv (𝓡 (2 * d + 1)) N.Ψ x₀ (R x₀ v) = 0) :
    ∀ᶠ y in 𝓝 x₀, Function.Bijective (fderiv ℝ (fun t => q (N.curve D y t)) 0) := by
  have hℓ0 : (ℓ : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (by omega : ℓ ≠ 0)
  have hx₀ : x₀ ∈ D.U := mem_of_mem_nhds D.U_mem
  have h0 : (0 : Model d) ∈ ball (0 : Model d) 1 := mem_ball_self one_pos
  -- the coordinates in the chart
  let g : Model (2 * d + 1) → Fin d → ℝ :=
    fun a => q (N.Ψ ((extChartAt (𝓡 (2 * d + 1)) x₀).symm a))
  let a₀ := extChartAt (𝓡 (2 * d + 1)) x₀ x₀
  have hg : ContDiffAt ℝ ℓ g a₀ := by
    have h1 : ContMDiffAt 𝓘(ℝ, Model (2 * d + 1)) (𝓡 (2 * d + 1)) ℓ
        (extChartAt (𝓡 (2 * d + 1)) x₀).symm a₀ :=
      ((contMDiffOn_extChartAt_symm (n := ∞) x₀).contMDiffAt (extChartAt_target_mem_nhds x₀)).of_le
        (by exact_mod_cast (le_top : (ℓ : ℕ∞) ≤ ⊤))
    have h2 : ContMDiffAt (𝓡 (2 * d + 1)) 𝓘(ℝ, Coord d) ℓ N.Ψ
        ((extChartAt (𝓡 (2 * d + 1)) x₀).symm a₀) := by
      rw [extChartAt_to_inv x₀]
      exact N.contMDiffAt_Ψ
    exact q.contDiff.contDiffAt.comp a₀ (h2.comp a₀ h1).contDiffAt
  have hg1 : ContinuousAt (fderiv ℝ g) a₀ :=
    (hg.fderiv_right (m := 0) (by exact_mod_cast (by omega : 0 + 1 ≤ ℓ))).continuousAt
  -- the derivative as a composition
  have hc : ContinuousAt (fun y => D.c y 0) x₀ := by
    have h1 : (fun y => D.c y 0) =ᶠ[𝓝 x₀] extChartAt (𝓡 (2 * d + 1)) x₀ := by
      filter_upwards [D.U_mem] with y hy
      rw [PlaqueData.c, D.family.centre y hy]
    exact (continuousAt_extChartAt x₀).congr h1.symm
  have hc0 : D.c x₀ 0 = a₀ := by rw [PlaqueData.c, D.family.centre x₀ hx₀]
  have hdc : ContinuousAt (fun y => fderiv ℝ (D.c y) 0) x₀ := by
    have h1 : ContinuousAt (fun y => iteratedFDeriv ℝ 1 (D.c y) 0) x₀ := by
      have h2 := (D.family.continuous_deriv 1).continuousAt (x := (x₀, (0 : Model d)))
        (prod_mem_nhds D.U_mem (isOpen_ball.mem_nhds h0))
      exact ContinuousAt.comp (f := fun y : M => (y, (0 : Model d))) (x := x₀) h2
        (continuousAt_id.prodMk continuousAt_const)
    have h2 := (continuousMultilinearCurryFin1 ℝ (Model d)
        (Model (2 * d + 1))).continuous.continuousAt
      (x := iteratedFDeriv ℝ 1 (D.c x₀) 0)
    refine (ContinuousAt.comp (f := fun y => iteratedFDeriv ℝ 1 (D.c y) 0) (x := x₀) h2 h1).congr ?_
    refine Eventually.of_forall fun y => ?_
    ext v
    simp
  have hcomp : ∀ᶠ y in 𝓝 x₀, fderiv ℝ (fun t => q (N.curve D y t)) 0 =
      (fderiv ℝ g (D.c y 0)).comp (fderiv ℝ (D.c y) 0) := by
    have h1 : ∀ᶠ a in 𝓝 a₀, DifferentiableAt ℝ g a :=
      (hg.eventually (natCast_ne_infty ℓ)).mono fun _ h => h.differentiableAt hℓ0
    rw [← hc0] at h1
    filter_upwards [D.U_mem, hc.eventually h1] with y hy h2
    have h3 : DifferentiableAt ℝ (D.c y) 0 :=
      ((D.contDiffOn_c hy).contDiffAt (isOpen_ball.mem_nhds h0)).differentiableAt (by simp)
    have h4 := h2.hasFDerivAt.comp (0 : Model d) h3.hasFDerivAt
    refine (h4.congr_of_eventuallyEq ?_).fderiv
    filter_upwards [isOpen_ball.mem_nhds h0] with t ht
    simp only [Function.comp_apply, g, curve]
    rw [D.e_eq hy ht]
  have hcont : ContinuousAt (fun y => (fderiv ℝ g (D.c y 0)).comp (fderiv ℝ (D.c y) 0)) x₀ := by
    refine ContinuousAt.clm_comp ?_ hdc
    refine ContinuousAt.comp (f := fun y => D.c y 0) (x := x₀) ?_ hc
    rwa [hc0]
  -- the derivative at `x₀`
  have hinj : Function.Injective (fderiv ℝ (fun t => q (N.curve D x₀ t)) 0) := by
    have h1 := (N.eventually_hasFDerivAt_curve D hℓ).self_of_nhds.self_of_nhds
    have h2 : HasFDerivAt (fun t => q (N.curve D x₀ t)) _ 0 := q.hasFDerivAt.comp (0 : Model d) h1
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have h3 : q (mvfderiv (𝓡 (2 * d + 1)) N.Ψ (D.e x₀ 0)
      (mfderiv (𝓡 d) (𝓡 (2 * d + 1)) (D.e x₀) 0 v)) = 0 :=
      (DFunLike.congr_fun h2.fderiv v).symm.trans hv
    obtain ⟨w, hw⟩ : mfderiv (𝓡 d) (𝓡 (2 * d + 1)) (D.e x₀) 0 v ∈ range (R (D.e x₀ 0)) := by
      rw [← D.tangent x₀ hx₀ 0 h0]
      exact mem_range_self v
    have h4 : ∀ y (w : TangentSpace (𝓡 (2 * d + 1)) y), y = x₀ →
        q (mvfderiv (𝓡 (2 * d + 1)) N.Ψ y (R y w)) = 0 → R y w = 0 := by
      rintro y w rfl h5
      exact N.injective_mvfderiv hℓ ((hq _ h5).trans (map_zero _).symm)
    rw [← hw] at h3
    have h5 := h4 _ w (D.family.centre x₀ hx₀) h3
    rw [hw] at h5
    exact D.injective_mfderiv hx₀ h0 (h5.trans (map_zero _).symm)
  have hbij : Function.Bijective (fderiv ℝ (fun t => q (N.curve D x₀ t)) 0) :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1 hinj⟩
  let L₀ : Model d ≃L[ℝ] (Fin d → ℝ) := ContinuousLinearEquiv.ofBijective _
    (LinearMap.ker_eq_bot.2 hbij.1) (LinearMap.range_eq_top.2 hbij.2)
  have hL₀ : (L₀ : Model d →L[ℝ] (Fin d → ℝ)) =
      (fderiv ℝ g (D.c x₀ 0)).comp (fderiv ℝ (D.c x₀) 0) := by
    rw [← hcomp.self_of_nhds]
    rfl
  have h1 := hcont.tendsto.eventually (hL₀ ▸ ContinuousLinearEquiv.nhds L₀ : range
    ((↑) : (Model d ≃L[ℝ] (Fin d → ℝ)) → Model d →L[ℝ] (Fin d → ℝ)) ∈
      𝓝 ((fderiv ℝ g (D.c x₀ 0)).comp (fderiv ℝ (D.c x₀) 0)))
  filter_upwards [h1, hcomp] with y hy hy2
  obtain ⟨L, hL⟩ := hy
  rw [hy2, ← hL]
  exact L.bijective

end Plaque

end NormalCoord

end ContactRigidity
