-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ContactRigidity.Global.WeakPlaques
public import ContactRigidity.Global.JointSmooth

/-!
# The two foliations in a chart

In the chart at a point the strong plaques and the weak plaques, in linear parameters on the unit
ball, are foliation families in the sense of Journé's theorem. The weak stable and the strong
unstable plaques are transverse.
-/

@[expose] public section

open scoped Manifold ContDiff Topology
open TauCeti Bundle Metric Set Filter

namespace ContactRigidity

universe u

section Strong

variable {n k : ℕ} {M : Type u} [MetricSpace M] [ChartedSpace (Model n) M]

/-- The image of `W` in the chart at `p`. -/
noncomputable def centres (p : M) (W : Set M) : Set (Model n) :=
  (extChartAt (𝓡 n) p).target ∩ (extChartAt (𝓡 n) p).symm ⁻¹' W

theorem isOpen_centres (p : M) {W : Set M} (hW : IsOpen W) :
    IsOpen (centres (n := n) p W) :=
  (continuousOn_extChartAt_symm p).isOpen_inter_preimage (isOpen_extChartAt_target p) hW

theorem isFoliationFamily_of_jointSmoothAt {U : Set (Model n)} {e : Model n → Model k → Model n}
    (centre : ∀ x ∈ U, e x 0 = x)
    (smooth : ∀ x ∈ U, ∀ s ∈ ball (0 : Model k) 1, JointSmoothAt e (x, s))
    (immersion : ∀ x ∈ U, ∀ s ∈ ball (0 : Model k) 1, Function.Injective (fderiv ℝ (e x) s))
    (compat : ∀ x ∈ U, ∀ s ∈ ball (0 : Model k) 1, e x s ∈ U →
      ∀ᶠ s' in 𝓝 (0 : Model k), e (e x s) s' ∈ e x '' ball 0 1) : IsFoliationFamily U k e where
  centre := centre
  smooth x hx s hs := (smooth x hx s hs).contDiffAt.contDiffWithinAt
  immersion := immersion
  continuous_deriv i := fun q hq => ((smooth q.1 hq.1 q.2 hq.2).cont i).continuousWithinAt
  compat := compat

variable {φ : Flow ℝ M} {R : (x : M) → TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x} {p : M}
  (D : PlaqueData φ R p k)

theorem PlaqueData.jointSmoothAt_c {W : Set M} (hW : IsOpen W) (hWU : W ⊆ D.U) {y : Model n}
    (hy : y ∈ centres p W) {s : Model k} (hs : s ∈ ball (0 : Model k) 1) :
    JointSmoothAt (fun y => D.c ((extChartAt (𝓡 n) p).symm y)) (y, s) :=
  (JointSmoothAt.of_continuousOn isOpen_ball D.family.smooth D.family.continuous_deriv
    (mem_of_superset (hW.mem_nhds hy.2) hWU) hs).reparam (continuousAt_extChartAt_symm'' hy.1)

/-- The strong plaques in the chart form a foliation family. -/
theorem PlaqueData.exists_isFoliationFamily [IsManifold (𝓡 n) ∞ M] [CompactSpace M] :
    ∃ ρ > 0, ∀ W : Set M, IsOpen W → W ⊆ D.U →
      ∀ L : Model k ≃L[ℝ] Model k, (∀ τ ∈ ball (0 : Model k) 1, ‖L τ‖ < ρ) →
        IsFoliationFamily (centres p W) k
          (fun y τ => D.c ((extChartAt (𝓡 n) p).symm y) (L τ)) := by
  obtain ⟨ρ, hρ, hρ1, h1⟩ := D.exists_translate_flow
  refine ⟨ρ, hρ, fun W hW hWU L hL => ?_⟩
  have hL1 : ∀ τ ∈ ball (0 : Model k) 1, L τ ∈ ball (0 : Model k) 1 := fun τ hτ =>
    mem_ball_zero_iff.2 ((hL τ hτ).trans_le hρ1)
  refine isFoliationFamily_of_jointSmoothAt ?_ ?_ ?_ ?_
  · intro y hy
    rw [map_zero, D.c_zero (hWU hy.2), (extChartAt (𝓡 n) p).right_inv hy.1]
  · intro y hy τ hτ
    exact JointSmoothAt.comp (f := fun _ => L)
      (g := fun y => D.c ((extChartAt (𝓡 n) p).symm y))
      (D.jointSmoothAt_c hW hWU hy (hL1 τ hτ)) (.const fun _ => L.contDiff.contDiffAt)
  · intro y hy τ hτ
    have h2 : fderiv ℝ (fun τ => D.c ((extChartAt (𝓡 n) p).symm y) (L τ)) τ =
        (fderiv ℝ (D.c ((extChartAt (𝓡 n) p).symm y)) (L τ)).comp (L : Model k →L[ℝ] Model k) :=
      L.comp_right_fderiv (f := D.c ((extChartAt (𝓡 n) p).symm y)) (x := τ)
    rw [h2]
    exact (D.injective_fderiv_c (hWU hy.2) (hL1 τ hτ)).comp L.injective
  · intro y hy τ hτ hy'
    set x := (extChartAt (𝓡 n) p).symm y
    have hx : x ∈ D.U := hWU hy.2
    have h2 : (extChartAt (𝓡 n) p).symm (D.c x (L τ)) = D.e x (L τ) :=
      (D.e_eq hx (hL1 τ hτ)).symm
    have hx' : D.e x (L τ) ∈ D.U := by
      rw [← h2]
      exact hWU hy'.2
    obtain ⟨σ, hσ, h3⟩ := h1 x hx 0 (by simp) (L τ) (hL τ hτ) (by rwa [φ.map_zero_apply])
    simp only [φ.map_zero_apply] at h3
    have h4 : Tendsto (fun τ' => σ (L τ')) (𝓝 0) (𝓝 (L τ)) :=
      hσ.comp (by simpa using L.continuous.tendsto 0)
    have h5 : Tendsto (fun τ' => L.symm (σ (L τ'))) (𝓝 0) (𝓝 τ) := by
      have h7 := (L.symm.continuous.tendsto (L τ)).comp h4
      rwa [L.symm_apply_apply] at h7
    have h6 : Tendsto L (𝓝 0) (𝓝 0) := by simpa using L.continuous.tendsto 0
    filter_upwards [h5.eventually (isOpen_ball.mem_nhds hτ), h6.eventually h3] with τ' h7 h8
    refine ⟨L.symm (σ (L τ')), h7, ?_⟩
    simp only [ContinuousLinearEquiv.apply_symm_apply]
    rw [h2, PlaqueData.c, PlaqueData.c, h8]

end Strong

namespace ContactFlow

variable {d : ℕ} {M : Type u} [MetricSpace M] [ChartedSpace (Model (2 * d + 1)) M]
  [IsManifold (𝓡 (2 * d + 1)) ∞ M] {A : ContactFlow d M} {p : M}

theorem jointSmoothAt_weak (D : PlaqueData A.flow A.Ps p d) {W : Set M} (hW : IsOpen W)
    (hWU : W ⊆ D.U) {y : Model (2 * d + 1)} (hy : y ∈ centres p W) {q : ℝ × Model d}
    (hq : q.2 ∈ ball (0 : Model d) 1)
    (hz : A.flow q.1 (D.e ((extChartAt (𝓡 (2 * d + 1)) p).symm y) q.2) ∈
      (extChartAt (𝓡 (2 * d + 1)) p).source) :
    JointSmoothAt (fun y => weak D ((extChartAt (𝓡 (2 * d + 1)) p).symm y)) (y, q) := by
  have h1 : JointSmoothAt (fun (y : Model (2 * d + 1)) (q : ℝ × Model d) =>
      D.c ((extChartAt (𝓡 (2 * d + 1)) p).symm y) q.2) (y, q) :=
    JointSmoothAt.comp (f := fun _ => Prod.snd)
      (g := fun y => D.c ((extChartAt (𝓡 (2 * d + 1)) p).symm y))
      (D.jointSmoothAt_c hW hWU hy hq) (.const fun _ => contDiffAt_snd)
  have h2 : JointSmoothAt (fun (y : Model (2 * d + 1)) (q : ℝ × Model d) =>
      (q.1, D.c ((extChartAt (𝓡 (2 * d + 1)) p).symm y) q.2)) (y, q) :=
    JointSmoothAt.prodMk (f := fun _ => Prod.fst) (.const fun _ => contDiffAt_fst) h1
  exact JointSmoothAt.comp (g := fun _ => A.flowChart p p)
    (f := fun y (q : ℝ × Model d) => (q.1, D.c ((extChartAt (𝓡 (2 * d + 1)) p).symm y) q.2))
    (.const fun k => A.contDiffAt_flowChart (D.mem_source (hWU hy.2) hq) hz k) h2

/-- The weak plaques in the chart form a foliation family. -/
theorem exists_isFoliationFamily_weak [CompactSpace M] (D : PlaqueData A.flow A.Ps p d) :
    ∃ ρ > 0, ∀ W : Set M, IsOpen W → W ⊆ D.U →
      ∀ L : Model (d + 1) ≃L[ℝ] ℝ × Model d, (∀ τ ∈ ball (0 : Model (d + 1)) 1, ‖L τ‖ < ρ) →
        (∀ x ∈ W, ∀ τ ∈ ball (0 : Model (d + 1)) 1, A.flow (L τ).1 (D.e x (L τ).2) ∈
          (extChartAt (𝓡 (2 * d + 1)) p).source) →
        IsFoliationFamily (centres p W) (d + 1)
          (fun y τ => weak D ((extChartAt (𝓡 (2 * d + 1)) p).symm y) (L τ)) := by
  obtain ⟨ρ, hρ, hρ1, h1⟩ := D.exists_translate_flow
  refine ⟨ρ, hρ, fun W hW hWU L hL hsrc => ?_⟩
  have hL2 : ∀ τ ∈ ball (0 : Model (d + 1)) 1, ‖(L τ).2‖ < ρ := fun τ hτ =>
    (norm_snd_le _).trans_lt (hL τ hτ)
  have hL1 : ∀ τ ∈ ball (0 : Model (d + 1)) 1, (L τ).2 ∈ ball (0 : Model d) 1 := fun τ hτ =>
    mem_ball_zero_iff.2 ((hL2 τ hτ).trans_le hρ1)
  refine isFoliationFamily_of_jointSmoothAt ?_ ?_ ?_ ?_
  · intro y hy
    rw [map_zero, weak_eq D (hWU hy.2) (mem_ball_self one_pos)]
    simp only [Prod.fst_zero, Prod.snd_zero, A.flow.map_zero_apply]
    rw [D.family.centre _ (hWU hy.2), (extChartAt (𝓡 (2 * d + 1)) p).right_inv hy.1]
  · intro y hy τ hτ
    exact JointSmoothAt.comp (f := fun _ => L)
      (g := fun y => weak D ((extChartAt (𝓡 (2 * d + 1)) p).symm y))
      (jointSmoothAt_weak D hW hWU hy (hL1 τ hτ) (hsrc _ hy.2 τ hτ))
      (.const fun _ => L.contDiff.contDiffAt)
  · intro y hy τ hτ
    have h2 : fderiv ℝ (fun τ => weak D ((extChartAt (𝓡 (2 * d + 1)) p).symm y) (L τ)) τ =
        (fderiv ℝ (weak D ((extChartAt (𝓡 (2 * d + 1)) p).symm y)) (L τ)).comp
          (L : Model (d + 1) →L[ℝ] ℝ × Model d) :=
      L.comp_right_fderiv (f := weak D ((extChartAt (𝓡 (2 * d + 1)) p).symm y)) (x := τ)
    rw [h2]
    exact (injective_fderiv_weak D (hWU hy.2) (t := (L τ).1) (hL1 τ hτ)
      (hsrc _ hy.2 τ hτ)).comp L.injective
  · intro y hy τ hτ hy'
    set x := (extChartAt (𝓡 (2 * d + 1)) p).symm y
    have hx : x ∈ D.U := hWU hy.2
    have h2 : (extChartAt (𝓡 (2 * d + 1)) p).symm (weak D x (L τ)) =
        A.flow (L τ).1 (D.e x (L τ).2) := by
      rw [weak_eq D hx (hL1 τ hτ), (extChartAt (𝓡 (2 * d + 1)) p).left_inv (hsrc x hy.2 τ hτ)]
    have hx' : A.flow (L τ).1 (D.e x (L τ).2) ∈ D.U := by
      rw [← h2]
      exact hWU hy'.2
    obtain ⟨σ, hσ, h3⟩ := h1 x hx (L τ).1
      (((norm_fst_le (L τ)).trans_lt (hL τ hτ)).le.trans hρ1) (L τ).2 (hL2 τ hτ) hx'
    have h6 : Tendsto L (𝓝 0) (𝓝 0) := by simpa using L.continuous.tendsto 0
    have h7 : Tendsto (fun τ' => (L τ').2) (𝓝 0) (𝓝 0) := (continuous_snd.tendsto _).comp h6
    have h8 : Tendsto (fun τ' => (L τ').1 + (L τ).1) (𝓝 0) (𝓝 (L τ).1) := by
      simpa using ((continuous_fst.tendsto _).comp h6).add_const (L τ).1
    have h5 : Tendsto (fun τ' => L.symm ((L τ').1 + (L τ).1, σ (L τ').2)) (𝓝 0) (𝓝 τ) := by
      have h9 := (L.symm.continuous.tendsto (L τ)).comp (h8.prodMk_nhds (hσ.comp h7))
      rwa [L.symm_apply_apply] at h9
    filter_upwards [h5.eventually (isOpen_ball.mem_nhds hτ), h7.eventually h3,
      h7.eventually (isOpen_ball.mem_nhds (mem_ball_self (x := (0 : Model d)) one_pos))]
      with τ' g1 g2 g3
    have g4 := hL1 _ g1
    rw [ContinuousLinearEquiv.apply_symm_apply] at g4
    refine ⟨L.symm ((L τ').1 + (L τ).1, σ (L τ').2), g1, ?_⟩
    simp only [ContinuousLinearEquiv.apply_symm_apply]
    rw [h2, weak_eq D hx g4, weak_eq D hx' g3, ← g2, A.flow.map_add]

/-- The weak stable and the strong unstable plaques are transverse. -/
theorem isCompl_weak_strong [CompactSpace M] (Ds : PlaqueData A.flow A.Ps p d)
    (Du : PlaqueData A.flow.reverse A.Pu p d) {x : M} (hs : x ∈ Ds.U) (hu : x ∈ Du.U)
    (L₁ : Model (d + 1) ≃L[ℝ] ℝ × Model d) (L₂ : Model d ≃L[ℝ] Model d) :
    IsCompl (LinearMap.range (fderiv ℝ (fun τ => weak Ds x (L₁ τ)) 0 :
        Model (d + 1) →ₗ[ℝ] Model (2 * d + 1)))
      (LinearMap.range (fderiv ℝ (fun τ => Du.c x (L₂ τ)) 0 :
        Model d →ₗ[ℝ] Model (2 * d + 1))) := by
  have h0 : (0 : Model d) ∈ ball (0 : Model d) 1 := mem_ball_self one_pos
  have hsrc : A.flow 0 (Ds.e x 0) ∈ (extChartAt (𝓡 (2 * d + 1)) p).source := by
    rw [A.flow.map_zero_apply]
    exact Ds.mem_source hs h0
  have e1 : fderiv ℝ (fun τ => weak Ds x (L₁ τ)) 0 =
      (fderiv ℝ (weak Ds x) (0, 0)).comp (L₁ : Model (d + 1) →L[ℝ] ℝ × Model d) := by
    have h1 := L₁.comp_right_fderiv (f := weak Ds x) (x := 0)
    rwa [map_zero] at h1
  have e2 : fderiv ℝ (fun τ => Du.c x (L₂ τ)) 0 =
      (fderiv ℝ (Du.c x) 0).comp (L₂ : Model d →L[ℝ] Model d) := by
    have h1 := L₂.comp_right_fderiv (f := Du.c x) (x := 0)
    rwa [map_zero] at h1
  have i1 : Function.Injective (fderiv ℝ (fun τ => weak Ds x (L₁ τ)) 0) := by
    rw [e1]
    exact (injective_fderiv_weak Ds hs h0 hsrc).comp L₁.injective
  have i2 : Function.Injective (fderiv ℝ (fun τ => Du.c x (L₂ τ)) 0) := by
    rw [e2]
    exact (Du.injective_fderiv_c hu h0).comp L₂.injective
  have key : ∀ (z z' : M), z = x → z' = x → ∀ (v : TangentSpace (𝓡 (2 * d + 1)) z)
      (v' : TangentSpace (𝓡 (2 * d + 1)) z'), A.Pu z v = 0 → A.Pu z' v' = v' →
      x ∈ (extChartAt (𝓡 (2 * d + 1)) p).source → dch p v = dch p v' → dch p v = 0 := by
    rintro _ _ rfl rfl v v' h1 h2 h3 h4
    have h5 := dch_injective h3 h4
    rw [← h5, h1] at h2
    rw [← h2]
    exact map_zero (mvfderiv (𝓡 (2 * d + 1)) (extChartAt (𝓡 (2 * d + 1)) p) _)
  have hdisj : Disjoint (LinearMap.range (fderiv ℝ (fun τ => weak Ds x (L₁ τ)) 0 :
        Model (d + 1) →ₗ[ℝ] Model (2 * d + 1)))
      (LinearMap.range (fderiv ℝ (fun τ => Du.c x (L₂ τ)) 0 :
        Model d →ₗ[ℝ] Model (2 * d + 1))) := by
    rw [Submodule.disjoint_def]
    rintro _ ⟨τ, rfl⟩ ⟨τ', h2⟩
    have h3 : fderiv ℝ (fun τ => Du.c x (L₂ τ)) 0 τ' =
      fderiv ℝ (fun τ => weak Ds x (L₁ τ)) 0 τ := h2
    change fderiv ℝ (fun τ => weak Ds x (L₁ τ)) 0 τ = 0
    rw [e1, e2] at h3
    rw [e1]
    obtain ⟨v, hv, h4⟩ := exists_fderiv_weak_eq Ds hs h0 hsrc (L₁ τ)
    have h5 := Du.fderiv_c hu h0 (L₂ τ')
    have h6 : A.Pu (Du.e x 0) (mfderiv (𝓡 d) (𝓡 (2 * d + 1)) (Du.e x) 0 (L₂ τ')) =
        mfderiv (𝓡 d) (𝓡 (2 * d + 1)) (Du.e x) 0 (L₂ τ') := by
      obtain ⟨w', hw'⟩ : mfderiv (𝓡 d) (𝓡 (2 * d + 1)) (Du.e x) 0 (L₂ τ') ∈
          range (A.Pu (Du.e x 0)) := by
        rw [← Du.tangent x hu 0 h0]
        exact mem_range_self _
      rw [← hw', A.Pu_idem]
    refine h4.trans (key _ _ ?_ (Du.family.centre x hu) v _ hv h6 (Ds.mem_chart hs)
      ((h4.symm.trans h3.symm).trans h5))
    rw [A.flow.map_zero_apply, Ds.family.centre x hs]
  refine (Submodule.isCompl_iff_disjoint _ _ ?_).2 hdisj
  have f1 := LinearMap.finrank_range_of_inj (f := (fderiv ℝ (fun τ => weak Ds x (L₁ τ)) 0 :
    Model (d + 1) →ₗ[ℝ] Model (2 * d + 1))) i1
  have f2 := LinearMap.finrank_range_of_inj (f := (fderiv ℝ (fun τ => Du.c x (L₂ τ)) 0 :
    Model d →ₗ[ℝ] Model (2 * d + 1))) i2
  rw [f1, f2, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
  omega

end ContactFlow

end ContactRigidity
