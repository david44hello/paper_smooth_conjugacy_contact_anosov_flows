-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ContactRigidity.Global.BoundedLeaves

/-!
# Smoothness from uniform smoothness along the leaves

Journé's theorem, applied in charts to the weak stable and the strong unstable foliation, gives the
smoothness of a conjugacy with the same time that is uniformly smooth along the stable and along the
unstable plaques.
-/

@[expose] public section

open scoped Manifold ContDiff Topology
open TauCeti Bundle Metric Set Filter

namespace ContactRigidity

universe u

theorem contDiffOn_of_forall_bddDeriv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {s : Set E}
    (h : ∀ m : ℕ, ∃ C, BddDeriv m C f s) : ContDiffOn ℝ ∞ f s := fun x hx =>
  (contDiffAt_infty.2 fun m => ((h m).choose_spec x hx).1).contDiffWithinAt

variable {d : ℕ} {M M' : Type u} [MetricSpace M] [CompactSpace M]
  [ChartedSpace (Model (2 * d + 1)) M] [IsManifold (𝓡 (2 * d + 1)) ∞ M]
  [MetricSpace M'] [CompactSpace M'] [ChartedSpace (Model (2 * d + 1)) M']
  [IsManifold (𝓡 (2 * d + 1)) ∞ M']

omit [CompactSpace M'] in
theorem contMDiffAt_of_leafSmoothAt (hJ : JourneTheorem) (A : ContactFlow d M)
    (B : ContactFlow d M')
    {h : M → M'} (hh : Continuous h) (hconj : ∀ t x, h (A.flow t x) = B.flow t (h x)) {p : M}
    (Ds : PlaqueData A.flow A.Ps p d) (Du : PlaqueData A.flow.reverse A.Pu p d)
    (hs : LeafSmoothAt Ds h) (hu : LeafSmoothAt Du h) :
    ContMDiffAt (𝓡 (2 * d + 1)) (𝓡 (2 * d + 1)) ∞ h p := by
  obtain ⟨Vs, hVs, hVsU, rs, hrs, hrs1, hsrcs, hbds⟩ := hs
  obtain ⟨Vu, hVu, hVuU, ru, hru, hru1, -, hbdu⟩ := hu
  obtain ⟨ρ₁, hρ₁, hfam1⟩ := ContactFlow.exists_isFoliationFamily_weak Ds
  obtain ⟨ρ₂, hρ₂, hfam2⟩ := Du.exists_isFoliationFamily
  obtain ⟨δ', hδ', hδ1⟩ := Metric.eventually_nhds_iff_ball.1
    (B.eventually_contDiffAt_flowChart (h p))
  -- the discs stay in the charts
  have hpU : p ∈ Ds.U := mem_of_mem_nhds Ds.U_mem
  have hec : ContinuousAt (fun q : M × (ℝ × Model d) => Ds.e q.1 q.2.2) (p, 0) :=
    ContinuousAt.comp (g := fun q : M × Model d => Ds.e q.1 q.2)
      (f := fun q : M × (ℝ × Model d) => (q.1, q.2.2)) (x := (p, 0))
      (Ds.continuousAt_e Ds.U_mem (s := 0) (by simp))
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousAt
  have he0 : Ds.e p 0 = p := Ds.family.centre p hpU
  have hq1 : ∀ᶠ q : M × (ℝ × Model d) in 𝓝 (p, 0),
      A.flow q.2.1 (Ds.e q.1 q.2.2) ∈ (extChartAt (𝓡 (2 * d + 1)) p).source := by
    have h1 : ContinuousAt (fun q : M × (ℝ × Model d) => A.flow q.2.1 (Ds.e q.1 q.2.2)) (p, 0) :=
      ContinuousAt.comp (g := fun q : ℝ × M => A.flow q.1 q.2)
        (f := fun q : M × (ℝ × Model d) => (q.2.1, Ds.e q.1 q.2.2)) (x := (p, 0))
        (A.flow.continuous continuous_fst continuous_snd).continuousAt
        ((continuous_fst.comp continuous_snd).continuousAt.prodMk hec)
    have h2 := h1.tendsto
    simp only [Prod.fst_zero, Prod.snd_zero, he0, A.flow.map_zero_apply] at h2
    exact h2.eventually (extChartAt_source_mem_nhds (I := 𝓡 (2 * d + 1)) p)
  have hq2 : ∀ᶠ q : M × (ℝ × Model d) in 𝓝 (p, 0),
      (q.2.1, extChartAt (𝓡 (2 * d + 1)) (h p) (h (Ds.e q.1 q.2.2))) ∈
        ball ((0 : ℝ), extChartAt (𝓡 (2 * d + 1)) (h p) (h p)) (δ' / 2) := by
    have h1 : ContinuousAt (fun q : M × (ℝ × Model d) => h (Ds.e q.1 q.2.2)) (p, 0) :=
      ContinuousAt.comp hh.continuousAt hec
    have h2 : ContinuousAt (extChartAt (𝓡 (2 * d + 1)) (h p))
        (h (Ds.e (p, (0 : ℝ × Model d)).1 (p, (0 : ℝ × Model d)).2.2)) := by
      simp only [Prod.snd_zero, he0]
      exact continuousAt_extChartAt (h p)
    have h3 : ContinuousAt (fun q : M × (ℝ × Model d) =>
        (q.2.1, extChartAt (𝓡 (2 * d + 1)) (h p) (h (Ds.e q.1 q.2.2)))) (p, 0) :=
      (continuous_fst.comp continuous_snd).continuousAt.prodMk
        (ContinuousAt.comp (f := fun q : M × (ℝ × Model d) => h (Ds.e q.1 q.2.2)) (x := (p, 0))
          h2 h1)
    have h4 := h3.tendsto
    simp only [Prod.fst_zero, Prod.snd_zero, he0] at h4
    exact h4.eventually (ball_mem_nhds _ (half_pos hδ'))
  obtain ⟨W₀, hW₀, hpW₀, ρ₃, hρ₃, hQ⟩ := exists_open_radius (hq1.and hq2)
  -- the open set of centres
  have hNmem : W₀ ∩ (Vs ∩ (Vu ∩ h ⁻¹' (extChartAt (𝓡 (2 * d + 1)) (h p)).source)) ∈ 𝓝 p :=
    inter_mem (hW₀.mem_nhds hpW₀) (inter_mem hVs (inter_mem hVu
      (hh.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (I := 𝓡 (2 * d + 1)) (h p)))))
  obtain ⟨W, hWN, hW, hpW⟩ := _root_.mem_nhds_iff.1 hNmem
  have hWs : W ⊆ Ds.U := fun x hx => hVsU (hWN hx).2.1
  have hWu : W ⊆ Du.U := fun x hx => hVuU (hWN hx).2.2.1
  -- the parameters
  obtain ⟨L₁, hL₁⟩ := exists_small_equiv (E := Model (d + 1)) (F := ℝ × Model d)
    (by simp [add_comm]) (ρ := min ρ₁ (min rs ρ₃)) (by positivity)
  obtain ⟨L₂, hL₂⟩ := exists_small_equiv (E := Model d) (F := Model d) rfl
    (ρ := min ρ₂ ru) (by positivity)
  have hL1 : ∀ τ ∈ ball (0 : Model (d + 1)) 1, ‖L₁ τ‖ < ρ₁ := fun τ hτ =>
    (hL₁ τ hτ).trans_le (min_le_left _ _)
  have hLr : ∀ τ ∈ ball (0 : Model (d + 1)) 1, ‖L₁ τ‖ < rs := fun τ hτ =>
    (hL₁ τ hτ).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hL3 : ∀ τ ∈ ball (0 : Model (d + 1)) 1, ‖L₁ τ‖ < ρ₃ := fun τ hτ =>
    (hL₁ τ hτ).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hsrc : ∀ x ∈ W, ∀ τ ∈ ball (0 : Model (d + 1)) 1,
      A.flow (L₁ τ).1 (Ds.e x (L₁ τ).2) ∈ (extChartAt (𝓡 (2 * d + 1)) p).source :=
    fun x hx τ hτ => (hQ x (hWN hx).1 (L₁ τ) (hL3 τ hτ)).1
  have F1 := hfam1 W hW hWs L₁ hL1 hsrc
  have F2 := hfam2 W hW hWu L₂ fun τ hτ => (hL₂ τ hτ).trans_le (min_le_left _ _)
  -- the bounds
  have B1 := ContactFlow.exists_bddDeriv_weak (B := B) hconj Ds hWs hrs1
    (fun x hx s hs => by
      rw [extChartAt_source]
      exact hsrcs x (hWN hx).2.1 s hs)
    (fun m => (hbds m).imp fun C hC x hx => hC x (hWN hx).2.1)
    (δ := δ' / 2) (fun q hq => hδ1 q (closedBall_subset_ball (half_lt_self hδ') hq)) L₁ hLr hsrc
    (fun x hx τ hτ => (hQ x (hWN hx).1 (L₁ τ) (hL3 τ hτ)).2)
  have B2 := ContactFlow.exists_bddDeriv_strong (h := h) Du hWu hru1
    (fun m => (hbdu m).imp fun C hC x hx => hC x (hWN hx).2.2.1) L₂
    (fun τ hτ => (hL₂ τ hτ).trans_le (min_le_right _ _))
  -- coordinates
  have hcoord : ∀ (i : Fin (2 * d + 1)) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {m : ℕ} {C : ℝ} {g : E → Model (2 * d + 1)} {s : Set E}, BddDeriv m C g s →
      BddDeriv m (‖(EuclideanSpace.proj i : Model (2 * d + 1) →L[ℝ] ℝ)‖ * C)
        (fun x => g x i) s := fun i _ _ _ _ _ _ _ hg =>
    hg.clm_comp (EuclideanSpace.proj i : Model (2 * d + 1) →L[ℝ] ℝ)
  have hcont : ContinuousOn (ContactFlow.mapChart (d := d) h p) (centres p W) := by
    refine (continuousOn_extChartAt (h p)).comp (hh.comp_continuousOn
      ((continuousOn_extChartAt_symm p).mono inter_subset_left)) fun y hy => ?_
    exact (hWN hy.2).2.2.2
  have hopen : IsOpen (centres (n := 2 * d + 1) p W) := isOpen_centres p hW
  have hsm : ∀ i : Fin (2 * d + 1), ContDiffOn ℝ ∞ (fun y => ContactFlow.mapChart (d := d) h p y i)
      (centres p W) := by
    intro i
    refine hJ (2 * d + 1) (d + 1) d _ hopen _ _ F1 F2
      (fun y hy => ContactFlow.isCompl_weak_strong Ds Du (hWs hy.2) (hWu hy.2) L₁ L₂) _
      ((EuclideanSpace.proj i : Model (2 * d + 1) →L[ℝ] ℝ).continuous.comp_continuousOn hcont)
      (fun y hy => contDiffOn_of_forall_bddDeriv fun m => ?_)
      (fun y hy => contDiffOn_of_forall_bddDeriv fun m => ?_) (fun m => ?_) (fun m => ?_)
    · obtain ⟨C, hC⟩ := B1 m
      exact ⟨_, hcoord i (hC y hy)⟩
    · obtain ⟨C, hC⟩ := B2 m
      exact ⟨_, hcoord i (hC y hy)⟩
    · obtain ⟨C, hC⟩ := B1 m
      exact ⟨_, fun y hy τ hτ => (hcoord i (hC y hy) τ hτ).2 m le_rfl⟩
    · obtain ⟨C, hC⟩ := B2 m
      exact ⟨_, fun y hy τ hτ => (hcoord i (hC y hy) τ hτ).2 m le_rfl⟩
  have hy₀ : extChartAt (𝓡 (2 * d + 1)) p p ∈ centres p W := by
    refine ⟨mem_extChartAt_target p, ?_⟩
    rw [mem_preimage, extChartAt_to_inv]
    exact hpW
  rw [contMDiffAt_iff]
  refine ⟨hh.continuousAt, ContDiffAt.contDiffWithinAt ?_⟩
  change ContDiffAt ℝ ∞ (ContactFlow.mapChart (d := d) h p) _
  exact contDiffAt_euclidean.2 fun i => (hsm i).contDiffAt (hopen.mem_nhds hy₀)

end ContactRigidity
