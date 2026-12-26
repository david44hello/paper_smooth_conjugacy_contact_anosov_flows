-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ContactRigidity.Global.PeriodicBound
public import ContactRigidity.Global.LeafSmooth
public import ContactRigidity.Global.WeakPlaques
public import ContactRigidity.Global.Density
public import ContactRigidity.Analysis.BddLimit

/-!
# Uniform smoothness along all plaques

Periodic points are dense, so the bounds on the plaques of periodic points pass to all plaques.
Plaques with near centres in the same leaf differ by a translation of the parameter, so all orders
of derivatives are bounded on discs of one radius.
-/

@[expose] public section

open scoped Manifold ContDiff Topology
open TauCeti Bundle Metric Set Filter

namespace ContactRigidity

universe u

section Translate

variable {n k : ℕ} {M : Type u} [MetricSpace M] [ChartedSpace (Model n) M] {φ : Flow ℝ M}
  {R : (x : M) → TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x} {a : M}
  (D : PlaqueData φ R a k)

theorem AsymClose.symm {φ : Flow ℝ M} {ε : ℝ} {x y : M} (h : AsymClose φ ε x y) :
    AsymClose φ ε y x := by
  simpa only [AsymClose, dist_comm] using h

/-- Two plaques in one leaf differ by a translation of the parameter. -/
theorem PlaqueData.exists_translate : ∃ r > 0, r ≤ 1 ∧ ∀ x ∈ D.U, ∀ s₀ ∈ ball (0 : Model k) r,
    D.e x s₀ ∈ D.U → ∀ s ∈ ball (0 : Model k) r, D.e x s = D.e (D.e x s₀) (s - s₀) := by
  obtain ⟨δ, hδ, h1⟩ := D.exists_of_asymClose one_pos
  obtain ⟨r, hr, hr1, h2⟩ := D.exists_asymClose (half_pos hδ)
  refine ⟨r, hr, hr1, fun x hx s₀ hs₀ hU s hs => ?_⟩
  rw [mem_ball_zero_iff] at hs₀ hs
  have h3 := (h2 x hx s₀ hs₀).symm.trans (h2 x hx s hs)
  rw [add_halves] at h3
  obtain ⟨t, ht, h4⟩ := h1 _ hU _ h3
  have g1 := D.family.graph x hx s (mem_ball_zero_iff.2 (hs.trans_le hr1))
  have g2 := D.family.graph x hx s₀ (mem_ball_zero_iff.2 (hs₀.trans_le hr1))
  have g3 := D.family.graph _ hU t (mem_ball_zero_iff.2 ht)
  rw [h4, g1, g2, add_assoc] at g3
  have g4 : t = s - s₀ := by
    rw [add_left_cancel g3]
    abel
  rw [← g4, h4]

end Translate

namespace ContactFlow

variable {d : ℕ} {M M' : Type u} [MetricSpace M] [CompactSpace M]
  [ChartedSpace (Model (2 * d + 1)) M] [IsManifold (𝓡 (2 * d + 1)) ∞ M]
  [MetricSpace M'] [CompactSpace M'] [ChartedSpace (Model (2 * d + 1)) M']
  [IsManifold (𝓡 (2 * d + 1)) ∞ M'] {A : ContactFlow d M} (B : ContactFlow d M') {h : M → M'}

/-- **Uniform smoothness along the stable leaves**, from smoothness at periodic points. -/
theorem leafSmoothAt_of_periodic (hCL : ClosingLemma.{u}) (hh : Continuous h)
    (hconj : ∀ t x, h (A.flow t x) = B.flow t (h x)) (D : ∀ p : M, PlaqueData A.flow A.Ps p d)
    (hper : ∀ p, ∀ x ∈ (D p).U, ∀ T, 0 < T → A.flow T x = x → ∀ m : ℕ,
      ContMDiffAt (𝓡 d) (𝓡 (2 * d + 1)) m (fun s => h ((D p).e x s)) 0) (p : M) :
    LeafSmoothAt (D p) h := by
  obtain ⟨V, hV, hVU, hVs, hb⟩ := exists_periodic_bound B hh hconj D hper p
  obtain ⟨K, hK, hKV, hKc⟩ := local_compact_nhds (interior_mem_nhds.2 hV)
  obtain ⟨ρ₀, hρ₀, hρ₀1, hsmall⟩ := exists_leafMap_small hh (D p) hKc isOpen_interior hKV
    (interior_subset.trans hVU) (fun x hx => hVs x (interior_subset hx)) one_pos
  -- the bounds for all centres
  have hall : ∀ m : ℕ, ∃ ρ > 0, ∃ C, ∀ x ∈ K, BddDeriv m C (leafMap h (D p) x) (ball 0 ρ) := by
    intro m
    obtain ⟨ρ, hρ, C, h1⟩ := hb (m + 2)
    refine ⟨min ρ ρ₀, by positivity, C, fun x hx => ?_⟩
    have hxV : V ∈ 𝓝 x := mem_interior_iff_mem_nhds.1 (hKV hx)
    obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.1 hxV
    choose y T hT hy hd using fun n : ℕ => A.exists_periodic hCL x
      (show 0 < min ε (1 / ((n : ℝ) + 1)) by positivity)
    have hyV : ∀ n, y n ∈ V := fun n => hεV (by
      rw [mem_ball, dist_comm]; exact (hd n).trans_le (min_le_left _ _))
    have hyx : Tendsto y atTop (𝓝 x) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun _ => dist_nonneg)
          (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
      rw [dist_comm]
      exact ((hd n).trans_le (min_le_right _ _)).le
    refine bddDeriv_of_tendsto isOpen_ball (f := fun n => leafMap h (D p) (y n))
      (fun n => (h1 (y n) (hyV n) ⟨T n, hT n, hy n⟩).mono le_rfl
        (ball_subset_ball (min_le_left _ _))) fun s hs => ?_
    have hs0 : s ∈ ball (0 : Model d) ρ₀ := ball_subset_ball (min_le_right _ _) hs
    have hUx : (D p).U ∈ 𝓝 x := mem_of_superset hxV hVU
    have h2 : Tendsto (fun n => h ((D p).e (y n) s)) atTop (𝓝 (h ((D p).e x s))) := by
      have h3 := ((D p).continuousAt_e hUx
        ((mem_ball_zero_iff.1 hs0).trans_le hρ₀1)).tendsto
      exact (hh.tendsto _).comp (h3.comp (hyx.prodMk_nhds tendsto_const_nhds))
    have h3 := (continuousAt_extChartAt' (I := 𝓡 (2 * d + 1)) (hsmall x hx s hs0).2).tendsto.comp h2
    have h4 := (continuousAt_extChartAt' (I := 𝓡 (2 * d + 1))
      (hVs x (mem_of_mem_nhds hxV))).tendsto.comp ((hh.tendsto x).comp hyx)
    exact h3.sub h4
  -- one radius for all orders
  obtain ⟨r₁, hr₁, hr₁1, htr⟩ := (D p).exists_translate
  have hnear : ∀ᶠ q : M × Model d in 𝓝 (p, 0), (D p).e q.1 q.2 ∈ K := by
    have h1 := ((D p).continuousAt_e (D p).U_mem (s := 0) (by simp)).tendsto
    rw [(D p).family.centre p (mem_of_mem_nhds (D p).U_mem)] at h1
    exact h1.eventually hK
  rw [nhds_prod_eq] at hnear
  obtain ⟨p₁, hp₁, p₂, hp₂, h5⟩ := Filter.eventually_prod_iff.1 hnear
  obtain ⟨r₂, hr₂, h6⟩ := Metric.eventually_nhds_iff_ball.1 hp₂
  have hKU : K ⊆ (D p).U := hKV.trans (interior_subset.trans hVU)
  refine ⟨K ∩ {x | p₁ x}, Filter.inter_mem hK hp₁, fun x hx => hKU hx.1,
    min (min r₁ r₂) ρ₀, by positivity, (min_le_right _ _).trans hρ₀1, ?_, fun m => ?_⟩
  · intro x hx s hs
    have h7 := (hsmall x hx.1 s (ball_subset_ball (min_le_right _ _) hs)).2
    simpa using h7
  · obtain ⟨ρ, hρ, C, h7⟩ := hall m
    obtain ⟨C', hC'⟩ := hKc.exists_bound_of_continuousOn
      (f := fun x => extChartAt (𝓡 (2 * d + 1)) (h p) (h x)) fun x hx =>
        ((continuousAt_extChartAt' (I := 𝓡 (2 * d + 1))
          (hVs x (interior_subset (hKV hx)))).comp hh.continuousAt).continuousWithinAt
    refine ⟨C + C', fun x hx s₀ hs₀ => ?_⟩
    have hs₁ : s₀ ∈ ball (0 : Model d) r₁ :=
      ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hs₀
    have hs₂ : s₀ ∈ ball (0 : Model d) r₂ :=
      ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hs₀
    set x' := (D p).e x s₀ with hx'
    have hx'K : x' ∈ K := h5 hx.2 (h6 s₀ hs₂)
    obtain ⟨ρ', hρ', hρ'b⟩ :=
        Metric.isOpen_iff.1 (isOpen_ball (x := (0 : Model d)) (ε := r₁)) s₀ hs₁
    have h8 : BddDeriv m C (fun s => leafMap h (D p) x' (-s₀ + s)) (ball s₀ (min ρ ρ')) := by
      refine (h7 x' hx'K).comp_add_left fun s hs => ?_
      rw [mem_ball_zero_iff, neg_add_eq_sub, ← dist_eq_norm]
      exact (mem_ball.1 hs).trans_le (min_le_left _ _)
    have h9 := h8.sub_const (c := -extChartAt (𝓡 (2 * d + 1)) (h p) (h x')) (C' := C')
      (by rw [norm_neg]; exact hC' x' hx'K)
    refine (h9.congr isOpen_ball fun s hs => ?_) s₀ (mem_ball_self (by positivity))
    have h10 : s ∈ ball (0 : Model d) r₁ := hρ'b (ball_subset_ball (min_le_right _ _) hs)
    rw [htr x (hKU hx.1) s₀ hs₁ (hKU hx'K) s h10, leafMap, neg_add_eq_sub]
    abel

end ContactFlow

end ContactRigidity
