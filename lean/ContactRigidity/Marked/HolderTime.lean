-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ContactRigidity.Defs.Anosov

/-!
# Hölder continuity of the time along a flow

If `φ^{s(w)} (y w) = z w` for a smooth flow `φ` without fixed points, a continuous function `s` and
Hölder continuous maps `y`, `z`, then `s` is Hölder continuous with the same exponent. The proof
uses the strict derivative of the flow in charts: its derivative in the direction of time is not
zero.
-/

@[expose] public section

open scoped Manifold ContDiff Topology
open Set Filter

namespace ContactRigidity

/-- A function `h` of a time and a point whose derivative in time is one controls the difference of
the times by the difference of the values and the difference of the points. -/
theorem exists_time_le_of_hasStrictFDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : ℝ × E → ℝ} {h' : ℝ × E →L[ℝ] ℝ} {p₀ : ℝ × E} (hh : HasStrictFDerivAt h h' p₀)
    (h1 : h' (1, 0) = 1) :
    ∃ C, 0 ≤ C ∧ ∃ U ∈ 𝓝 p₀, ∀ p ∈ U, ∀ q ∈ U,
      |p.1 - q.1| ≤ C * (|h p - h q| + ‖p.2 - q.2‖) := by
  have h2 := hh.isLittleO.def (show (0 : ℝ) < 1 / 2 by norm_num)
  rw [nhds_prod_eq] at h2
  obtain ⟨U, hU, h3⟩ := mem_prod_self_iff.1 h2
  refine ⟨2 * (‖h'‖ + 2), by positivity, U, hU, fun p hp q hq => ?_⟩
  have h4 : ‖h p - h q - h' (p - q)‖ ≤ 1 / 2 * ‖p - q‖ := h3 (mk_mem_prod hp hq)
  have h5 : h' (p - q) = (p.1 - q.1) + h' (0, p.2 - q.2) := by
    have h6 : p - q = (p.1 - q.1) • ((1 : ℝ), (0 : E)) + (0, p.2 - q.2) := by
      ext <;> simp
    rw [h6, map_add, map_smul, h1, smul_eq_mul, mul_one]
  have h7 : ‖h' (0, p.2 - q.2)‖ ≤ ‖h'‖ * ‖p.2 - q.2‖ := by
    refine (h'.le_opNorm _).trans_eq ?_
    rw [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)]
  have h8 : ‖p - q‖ ≤ |p.1 - q.1| + ‖p.2 - q.2‖ := by
    rw [Prod.norm_def]
    exact max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _)
  rw [h5, Real.norm_eq_abs] at h4
  rw [Real.norm_eq_abs] at h7
  have h9 : |p.1 - q.1| ≤ |h p - h q| + |h' (0, p.2 - q.2)| +
      |h p - h q - ((p.1 - q.1) + h' (0, p.2 - q.2))| := by
    have e1 : p.1 - q.1 = (h p - h q) - h' (0, p.2 - q.2) -
      (h p - h q - ((p.1 - q.1) + h' (0, p.2 - q.2))) := by ring
    nth_rewrite 1 [e1]
    exact (abs_sub _ _).trans (by gcongr; exact abs_sub _ _)
  nlinarith [abs_nonneg (h p - h q), norm_nonneg (p.2 - q.2), norm_nonneg h',
    mul_nonneg (norm_nonneg h') (abs_nonneg (h p - h q))]

section Chart

variable {n m : ℕ} {M W : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [TopologicalSpace W] [ChartedSpace (Model m) W]

/-- A map of class `C¹` is locally Lipschitz continuous in the charts. -/
theorem exists_chart_lipschitz {g : W → M} {x : W} (hg : ContMDiffAt (𝓡 m) (𝓡 n) 1 g x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ z ∈ U,
      ‖extChartAt (𝓡 n) (g x) (g y) - extChartAt (𝓡 n) (g x) (g z)‖ ≤
        C * ‖extChartAt (𝓡 m) x y - extChartAt (𝓡 m) x z‖ := by
  have h1 := (contMDiffAt_iff.1 hg).2
  rw [ModelWithCorners.range_eq_univ, contDiffWithinAt_univ] at h1
  obtain ⟨K, t, ht, h2⟩ := h1.exists_lipschitzOnWith
  refine ⟨K, K.2, (extChartAt (𝓡 m) x).source ∩ extChartAt (𝓡 m) x ⁻¹' t,
    inter_mem (extChartAt_source_mem_nhds x) (continuousAt_extChartAt x ht), fun y hy z hz => ?_⟩
  have h3 := h2.dist_le_mul _ hy.2 _ hz.2
  rw [dist_eq_norm, dist_eq_norm] at h3
  simpa only [Function.comp_apply, (extChartAt (𝓡 m) x).left_inv hy.1,
    (extChartAt (𝓡 m) x).left_inv hz.1] using h3

variable {F : Type*} [NormedAddCommGroup F] {r : ℝ}

theorem IsHolderWith.congr {f f' : M → F} {x : M} (hf : IsHolderWith (n := n) r f x)
    (h : f' =ᶠ[𝓝 x] f) : IsHolderWith (n := n) r f' x := by
  obtain ⟨C, U, hU, h1⟩ := hf
  refine ⟨C, _, inter_mem hU h, fun y hy z hz => ?_⟩
  have hy' : f' y = f y := hy.2
  have hz' : f' z = f z := hz.2
  rw [hy', hz']
  exact h1 y hy.1 z hz.1

/-- The Hölder property is preserved by composition with a map of class `C¹`. -/
theorem IsHolderWith.comp_contMDiffAt {f : M → F} {g : W → M} {x : W}
    (hf : IsHolderWith (n := n) r f (g x)) (hr : 0 < r) (hg : ContMDiffAt (𝓡 m) (𝓡 n) 1 g x) :
    IsHolderWith (n := m) r (fun w => f (g w)) x := by
  obtain ⟨C, U, hU, h1⟩ := hf
  obtain ⟨K, hK, U', hU', h2⟩ := exists_chart_lipschitz hg
  refine ⟨|C| * K ^ r, _, inter_mem hU' (hg.continuousAt hU), fun y hy z hz => ?_⟩
  refine (h1 _ hy.2 _ hz.2).trans ?_
  rw [mul_assoc, ← Real.mul_rpow hK (norm_nonneg _)]
  have h3 := Real.rpow_le_rpow (norm_nonneg _) (h2 y hy.1 z hz.1) hr.le
  exact mul_le_mul (le_abs_self C) h3 (Real.rpow_nonneg (norm_nonneg _) _) (abs_nonneg C)

variable [IsManifold (𝓡 n) ∞ M]

/-- The flow of a smooth flow in charts, as a function of time and point, with its derivative in
time. -/
theorem IsSmoothFlow.exists_hasStrictFDerivAt_chart {X : (x : M) → TangentSpace (𝓡 n) x}
    {φ : Flow ℝ M} (h : IsSmoothFlow X φ) (t : ℝ) (a : M) (hX : X (φ t a) ≠ 0) :
    ∃ G' : ℝ × Model n →L[ℝ] Model n, HasStrictFDerivAt (fun p : ℝ × Model n =>
      extChartAt (𝓡 n) (φ t a) (φ p.1 ((extChartAt (𝓡 n) a).symm p.2))) G'
        (t, extChartAt (𝓡 n) a a) ∧ G' (1, 0) ≠ 0 := by
  have h1 : ContMDiffAt 𝓘(ℝ, Model n) (𝓡 n) ∞ (extChartAt (𝓡 n) a).symm (extChartAt (𝓡 n) a a) :=
    (contMDiffOn_extChartAt_symm a).contMDiffAt
      ((isOpen_extChartAt_target a).mem_nhds (mem_extChartAt_target a))
  have h2 : ContMDiffAt 𝓘(ℝ, ℝ × Model n) (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞
      (fun p : ℝ × Model n => (p.1, (extChartAt (𝓡 n) a).symm p.2)) (t, extChartAt (𝓡 n) a a) := by
    refine ContMDiffAt.prodMk contDiff_fst.contMDiff.contMDiffAt ?_
    exact ContMDiffAt.comp (t, extChartAt (𝓡 n) a a) h1 contDiff_snd.contMDiff.contMDiffAt
  have h3 : ContMDiffAt 𝓘(ℝ, ℝ × Model n) (𝓡 n) ∞
      (fun p : ℝ × Model n => φ p.1 ((extChartAt (𝓡 n) a).symm p.2)) (t, extChartAt (𝓡 n) a a) :=
    ContMDiffAt.comp (t, extChartAt (𝓡 n) a a) h.smooth.contMDiffAt h2
  have h4 : ContMDiffAt (𝓡 n) 𝓘(ℝ, Model n) ∞ (extChartAt (𝓡 n) (φ t a))
      (φ t ((extChartAt (𝓡 n) a).symm (extChartAt (𝓡 n) a a))) := by
    rw [extChartAt_to_inv]
    exact contMDiffAt_extChartAt
  have h5 : ContDiffAt ℝ ∞ (fun p : ℝ × Model n =>
      extChartAt (𝓡 n) (φ t a) (φ p.1 ((extChartAt (𝓡 n) a).symm p.2)))
        (t, extChartAt (𝓡 n) a a) :=
    (ContMDiffAt.comp (t, extChartAt (𝓡 n) a a) h4 h3).contDiffAt
  have h6 := h5.hasStrictFDerivAt_fderiv (by simp)
  refine ⟨_, h6, fun h0 => hX ?_⟩
  -- the derivative in time is the image of the generator
  have h7 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Model n) (extChartAt (𝓡 n) (φ t a) ∘ fun s => φ s a) t _ :=
    (mdifferentiableAt_extChartAt (I := 𝓡 n) (mem_chart_source (Model n) (φ t a))).hasMFDerivAt.comp
      t (h.integral a t)
  have h8 : HasFDerivAt (fun s : ℝ => (s, extChartAt (𝓡 n) a a))
      ((ContinuousLinearMap.id ℝ ℝ).prod 0) t := (hasFDerivAt_id t).prodMk (hasFDerivAt_const _ t)
  have h9 := h6.hasFDerivAt.comp t h8
  have h10 : (fun p : ℝ × Model n =>
      extChartAt (𝓡 n) (φ t a) (φ p.1 ((extChartAt (𝓡 n) a).symm p.2))) ∘
        (fun s : ℝ => (s, extChartAt (𝓡 n) a a)) = extChartAt (𝓡 n) (φ t a) ∘ fun s => φ s a := by
    funext s
    simp only [Function.comp_apply, extChartAt_to_inv]
  rw [h10] at h9
  have h11 := DFunLike.congr_fun (h9.unique h7.hasFDerivAt) (1 : ℝ)
  obtain ⟨e, he⟩ := isInvertible_mfderiv_extChartAt (I := 𝓡 n) (mem_extChartAt_source (φ t a))
  have h12 : mfderiv (𝓡 n) 𝓘(ℝ, Model n) (extChartAt (𝓡 n) (φ t a)) (φ t a) (X (φ t a)) = 0 := by
    refine Eq.trans ?_ (h11.symm.trans h0)
    exact (congrArg (mfderiv (𝓡 n) 𝓘(ℝ, Model n) (extChartAt (𝓡 n) (φ t a)) (φ t a))
      (one_smul ℝ (X (φ t a)))).symm
  rw [← he] at h12
  exact e.injective (h12.trans (map_zero e).symm)

/-- **The time along a flow is Hölder continuous.** -/
theorem isHolderWith_time {X : (x : M) → TangentSpace (𝓡 n) x} {φ : Flow ℝ M}
    (h : IsSmoothFlow X φ) {y z : W → M} {s : W → ℝ} {w₀ : W} (hX : X (z w₀) ≠ 0)
    (hs : ContinuousAt s w₀) (hy : ContinuousAt y w₀) (hyz : ∀ w, φ (s w) (y w) = z w)
    (hyr : IsHolderWith (n := m) r (fun w => extChartAt (𝓡 n) (y w₀) (y w)) w₀)
    (hzr : IsHolderWith (n := m) r (fun w => extChartAt (𝓡 n) (z w₀) (z w)) w₀) :
    IsHolderWith (n := m) r s w₀ := by
  obtain ⟨G', hG, hG'⟩ := h.exists_hasStrictFDerivAt_chart (s w₀) (y w₀) (by rwa [hyz])
  rw [hyz] at hG
  obtain ⟨θ, hθ⟩ := SeparatingDual.exists_eq_one (R := ℝ) hG'
  obtain ⟨C, hC, U, hU, h1⟩ := exists_time_le_of_hasStrictFDerivAt
    (θ.hasStrictFDerivAt.comp _ hG) (h' := θ.comp G') hθ
  obtain ⟨Cy, Uy, hUy, h2⟩ := hyr
  obtain ⟨Cz, Uz, hUz, h3⟩ := hzr
  have h4 : ContinuousAt (fun w => (s w, extChartAt (𝓡 n) (y w₀) (y w))) w₀ :=
    hs.prodMk ((continuousAt_extChartAt (y w₀)).comp hy)
  have h5 : ∀ᶠ w in 𝓝 w₀, y w ∈ (extChartAt (𝓡 n) (y w₀)).source :=
    hy (extChartAt_source_mem_nhds (y w₀))
  refine ⟨C * (‖θ‖ * Cz + Cy), _, inter_mem (inter_mem hUy hUz) (inter_mem (h4 hU) h5),
    fun w hw w' hw' => ?_⟩
  have h6 := h1 _ hw.2.1 _ hw'.2.1
  simp only [(extChartAt (𝓡 n) (y w₀)).left_inv hw.2.2,
    (extChartAt (𝓡 n) (y w₀)).left_inv hw'.2.2, hyz] at h6
  rw [Real.norm_eq_abs]
  refine h6.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC
  rw [← map_sub, ← Real.norm_eq_abs, add_mul, mul_assoc]
  exact add_le_add ((θ.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (h3 w hw.1.2 w' hw'.1.2) (norm_nonneg θ))) (h2 w hw.1.1 w' hw'.1.1)

end Chart

end ContactRigidity
