-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ContactRigidity.Local.NormalCoord

/-!
# Points with asymptotic orbits, and the plaques as graphs of potentials

Two points are close and asymptotic if their forward orbits stay close and their distance tends to
zero. The plaques consist of such points, and a conjugacy with the same time preserves the relation.
In normal coordinates the unstable set of a point near the periodic point is the graph of a
potential over `u`, the stable set is one over `s`. -/

@[expose] public section

open scoped Manifold ContDiff Topology
open TauCeti Bundle Metric Set Filter

namespace ContactRigidity

universe u

section Asym

variable {M : Type*} [MetricSpace M] {M' : Type*} [MetricSpace M']

/-- The forward orbits of `x` and `y` stay `ε`-close and are asymptotic. -/
def AsymClose (φ : Flow ℝ M) (ε : ℝ) (x y : M) : Prop :=
  (∀ t, 0 ≤ t → dist (φ t x) (φ t y) ≤ ε) ∧ Tendsto (fun t => dist (φ t x) (φ t y)) atTop (𝓝 0)

theorem AsymClose.dist_le {φ : Flow ℝ M} {ε : ℝ} {x y : M} (h : AsymClose φ ε x y) :
    dist x y ≤ ε := by
  simpa using h.1 0 le_rfl

theorem AsymClose.mono {φ : Flow ℝ M} {ε ε' : ℝ} {x y : M} (h : AsymClose φ ε x y) (hε : ε ≤ ε') :
    AsymClose φ ε' x y := ⟨fun t ht => (h.1 t ht).trans hε, h.2⟩

/-- A conjugacy with the same time preserves the relation. -/
theorem exists_asymClose_map [CompactSpace M] {φ : Flow ℝ M} {φ' : Flow ℝ M'} {h : M → M'}
    (hh : Continuous h) (hconj : ∀ t x, h (φ t x) = φ' t (h x)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x y, AsymClose φ δ x y → AsymClose φ' ε (h x) (h y) := by
  have hu := CompactSpace.uniformContinuous_of_continuous hh
  obtain ⟨δ, hδ, h1⟩ := Metric.uniformContinuous_iff.1 hu ε hε
  refine ⟨δ / 2, by positivity, fun x y hxy => ⟨fun t ht => ?_, ?_⟩⟩
  · rw [← hconj, ← hconj]
    exact (h1 ((hxy.1 t ht).trans_lt (by linarith))).le
  · rw [Metric.tendsto_nhds]
    intro η hη
    obtain ⟨δ', hδ', h2⟩ := Metric.uniformContinuous_iff.1 hu η hη
    filter_upwards [Metric.tendsto_nhds.1 hxy.2 δ' hδ'] with t ht
    rw [Real.dist_0_eq_abs, abs_of_nonneg dist_nonneg] at ht ⊢
    rw [← hconj, ← hconj]
    exact h2 ht

theorem reverse_conj {φ : Flow ℝ M} {φ' : Flow ℝ M'} {h : M → M'}
    (hconj : ∀ t x, h (φ t x) = φ' t (h x)) (t : ℝ) (x : M) :
    h (φ.reverse t x) = φ'.reverse t (h x) := hconj (-t) x

end Asym

section PlaqueAsym

variable {n k : ℕ} {M : Type u} [MetricSpace M] [ChartedSpace (Model n) M] {φ : Flow ℝ M}
  {R : (x : M) → TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x} {x₀ : M}
  (D : PlaqueData φ R x₀ k)

theorem PlaqueData.exists_asymClose {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, r ≤ 1 ∧ ∀ x ∈ D.U, ∀ s, ‖s‖ < r → AsymClose φ ε x (D.e x s) := by
  obtain ⟨r, hr, h1⟩ := D.close ε hε
  exact ⟨min r 1, by positivity, min_le_right _ _, fun x hx s hs =>
    ⟨h1 x hx s (hs.trans_le (min_le_left _ _)),
      D.asymptotic x hx s (mem_ball_zero_iff.2 (hs.trans_le (min_le_right _ _)))⟩⟩

theorem PlaqueData.exists_of_asymClose {r : ℝ} (hr : 0 < r) :
    ∃ δ > 0, ∀ x ∈ D.U, ∀ y, AsymClose φ δ x y → ∃ s, ‖s‖ < r ∧ D.e x s = y := by
  obtain ⟨δ, hδ, h1⟩ := D.exists_of_close r hr
  exact ⟨δ, hδ, fun x hx y hy => h1 x hx y hy.1 hy.2⟩

end PlaqueAsym

namespace NormalCoord

variable {d : ℕ} {M : Type u} [MetricSpace M] [ChartedSpace (Model (2 * d + 1)) M]
  [IsManifold (𝓡 (2 * d + 1)) ∞ M] {A : ContactFlow d M} {x₀ : M} {T₀ : ℝ} {ℓ : ℕ}
  {P : LocalModel (Fin d)} (N : NormalCoord A x₀ T₀ ℓ P)

/-- The unstable set of `y` is the graph of the potential `F` over `u`. -/
structure UnstableGraph {m : ℕ} (y : M) (F : PotentialGerm (Fin d) m) : Prop where
  grad_zero : F.grad 0 = (N.Ψ y).2.1
  graph : ∃ ε > 0, ∀ y', AsymClose A.flow.reverse ε y y' →
    (N.Ψ y').2.1 = F.grad (N.Ψ y').2.2 ∧
      (N.Ψ y').1 = (N.Ψ y').2.2 ⬝ᵥ (N.Ψ y').2.1 - F.val (N.Ψ y').2.2
  mem : ∀ ε > 0, ∀ᶠ u in 𝓝 (0 : Fin d → ℝ),
    AsymClose A.flow.reverse ε y (N.Φ (u ⬝ᵥ F.grad u - F.val u, F.grad u, u))

/-- The stable set of `y` is the graph of the potential `G` over `s`. -/
structure StableGraph {m : ℕ} (y : M) (G : PotentialGerm (Fin d) m) : Prop where
  grad_zero : G.grad 0 = (N.Ψ y).2.2
  graph : ∃ ε > 0, ∀ y', AsymClose A.flow ε y y' →
    (N.Ψ y').2.2 = G.grad (N.Ψ y').2.1 ∧ (N.Ψ y').1 = G.val (N.Ψ y').2.1
  mem : ∀ ε > 0, ∀ᶠ s in 𝓝 (0 : Fin d → ℝ),
    AsymClose A.flow ε y (N.Φ (G.val s, s, G.grad s))

/-- The two axis conditions make each vector that is tangent to a plaque at `x₀` and has vanishing
own coordinate zero. -/
theorem eq_zero_of_form {v : TangentSpace (𝓡 (2 * d + 1)) x₀} (hv : A.form.val x₀ ![v] = 0)
    (h1 : (mvfderiv (𝓡 (2 * d + 1)) N.Ψ x₀ v).2.1 = 0)
    (h2 : (mvfderiv (𝓡 (2 * d + 1)) N.Ψ x₀ v).2.2 = 0) :
    mvfderiv (𝓡 (2 * d + 1)) N.Ψ x₀ v = 0 := by
  have h3 := N.form_eq.self_of_nhds v
  rw [hv, N.Ψ_zero] at h3
  have h4 : (mvfderiv (𝓡 (2 * d + 1)) N.Ψ x₀ v).1 = 0 := by simpa using h3.symm
  exact Prod.ext h4 (Prod.ext h1 h2)

variable [CompactSpace M]

theorem eventually_stableGraph (Ds : PlaqueData A.flow A.Ps x₀ d) {m : ℕ} (hm : m + 2 ≤ ℓ) :
    ∀ᶠ y in 𝓝 x₀, (N.Ψ y).1 = 0 → (N.Ψ y).2.1 = 0 →
      ∃ G : PotentialGerm (Fin d) m, N.StableGraph y G := by
  have hℓ : 1 ≤ ℓ := by omega
  let q : Coord d →L[ℝ] (Fin d → ℝ) :=
    (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  have hbij := N.eventually_bijective Ds hℓ q fun v hv =>
    N.eq_zero_of_form (A.form_Ps x₀ v) hv (N.Ps_axis v)
  filter_upwards [Ds.U_mem, N.eventually_contDiffAt_curve Ds,
    N.eventually_legendre Ds hℓ A.form_Ps, hbij, eventually_e_mem Ds N.left_inv,
    N.eventually_hasFDerivAt_curve Ds hℓ] with y hy h1 h2 h3 h4 h5 hz hs
  have h1' : ContDiffAt ℝ (m + 2 : ℕ) (N.curve Ds y) 0 := h1.of_le (by exact_mod_cast hm)
  have hzc : ContDiffAt ℝ (m + 2 : ℕ) (fun t => (N.curve Ds y t).1) 0 :=
    contDiffAt_fst.comp (0 : Model d) h1'
  have hsc : ContDiffAt ℝ (m + 2 : ℕ) (fun t => (N.curve Ds y t).2.1) 0 :=
    contDiffAt_fst.comp (0 : Model d) (contDiffAt_snd.comp (0 : Model d) h1')
  have huc : ContDiffAt ℝ (m + 2 : ℕ) (fun t => (N.curve Ds y t).2.2) 0 :=
    contDiffAt_snd.comp (0 : Model d) (contDiffAt_snd.comp (0 : Model d) h1')
  have hform : ∀ᶠ t in 𝓝 (0 : Model d), ∀ v, fderiv ℝ (fun t => (N.curve Ds y t).1) t v =
      ∑ i, (N.curve Ds y t).2.2 i * fderiv ℝ (fun t => (N.curve Ds y t).2.1) t v i := by
    filter_upwards [h2, h5] with t h6 h7 v
    have h8 := h7.differentiableAt.hasFDerivAt
    have h9 : fderiv ℝ (fun t => (N.curve Ds y t).1) t =
        (ContinuousLinearMap.fst ℝ _ _).comp (fderiv ℝ (N.curve Ds y) t) :=
      ((ContinuousLinearMap.fst ℝ ℝ ((Fin d → ℝ) × (Fin d → ℝ))).hasFDerivAt.comp t h8).fderiv
    have h10 : fderiv ℝ (fun t => (N.curve Ds y t).2.1) t = q.comp (fderiv ℝ (N.curve Ds y) t) :=
      (q.hasFDerivAt.comp t h8).fderiv
    rw [h9, h10]
    exact h6 v
  obtain ⟨G, hG0, hG1, hG2⟩ := exists_potentialGerm m hzc hsc huc hform
    (by simp only [N.curve_zero Ds hy, hz]) (by simp only [N.curve_zero Ds hy, hs]) h3
  refine ⟨G, by rw [hG0, N.curve_zero Ds hy], ?_, fun ε hε => ?_⟩
  · obtain ⟨r, hr, h6⟩ := Metric.eventually_nhds_iff_ball.1 hG1
    obtain ⟨δ, hδ, h7⟩ := Ds.exists_of_asymClose hr
    refine ⟨δ, hδ, fun y' hy' => ?_⟩
    obtain ⟨t, ht, rfl⟩ := h7 y hy y' hy'
    exact h6 t (mem_ball_zero_iff.2 ht)
  · obtain ⟨r, hr, -, h6⟩ := Ds.exists_asymClose hε
    obtain ⟨r', hr', h7⟩ := Metric.eventually_nhds_iff_ball.1 h4
    filter_upwards [hG2 (min r r') (by positivity)] with s hs2
    obtain ⟨t, ht, h8, h9, h10⟩ := hs2
    have h11 : N.curve Ds y t = (G.val s, s, G.grad s) := Prod.ext h10 (Prod.ext h8 h9)
    rw [← h11, curve, h7 t (mem_ball_zero_iff.2 (ht.trans_le (min_le_right _ _)))]
    exact h6 y hy t (ht.trans_le (min_le_left _ _))

theorem eventually_unstableGraph (Du : PlaqueData A.flow.reverse A.Pu x₀ d) {m : ℕ}
    (hm : m + 2 ≤ ℓ) : ∀ᶠ y in 𝓝 x₀, (N.Ψ y).1 = 0 → (N.Ψ y).2.2 = 0 →
      ∃ F : PotentialGerm (Fin d) m, N.UnstableGraph y F := by
  have hℓ : 1 ≤ ℓ := by omega
  let q : Coord d →L[ℝ] (Fin d → ℝ) :=
    (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  let q' : Coord d →L[ℝ] (Fin d → ℝ) :=
    (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  have hbij := N.eventually_bijective Du hℓ q fun v hv =>
    N.eq_zero_of_form (A.form_Pu x₀ v) (N.Pu_axis v) hv
  filter_upwards [Du.U_mem, N.eventually_contDiffAt_curve Du,
    N.eventually_legendre Du hℓ A.form_Pu, hbij, eventually_e_mem Du N.left_inv,
    N.eventually_hasFDerivAt_curve Du hℓ] with y hy h1 h2 h3 h4 h5 hz hu
  have h1' : ContDiffAt ℝ (m + 2 : ℕ) (N.curve Du y) 0 := h1.of_le (by exact_mod_cast hm)
  have hsc : ContDiffAt ℝ (m + 2 : ℕ) (fun t => (N.curve Du y t).2.1) 0 :=
    contDiffAt_fst.comp (0 : Model d) (contDiffAt_snd.comp (0 : Model d) h1')
  have huc : ContDiffAt ℝ (m + 2 : ℕ) (fun t => (N.curve Du y t).2.2) 0 :=
    contDiffAt_snd.comp (0 : Model d) (contDiffAt_snd.comp (0 : Model d) h1')
  have hsum : ContDiffAt ℝ (m + 2 : ℕ)
      (fun t => ∑ i, (N.curve Du y t).2.2 i * (N.curve Du y t).2.1 i) 0 :=
    ContDiffAt.sum fun i _ => (contDiffAt_pi.1 huc i).mul (contDiffAt_pi.1 hsc i)
  have hzc : ContDiffAt ℝ (m + 2 : ℕ) (fun t => ∑ i, (N.curve Du y t).2.2 i *
      (N.curve Du y t).2.1 i - (N.curve Du y t).1) 0 :=
    hsum.sub (contDiffAt_fst.comp (0 : Model d) h1')
  have hform : ∀ᶠ t in 𝓝 (0 : Model d), ∀ v, fderiv ℝ (fun t => ∑ i, (N.curve Du y t).2.2 i *
      (N.curve Du y t).2.1 i - (N.curve Du y t).1) t v =
      ∑ i, (N.curve Du y t).2.1 i * fderiv ℝ (fun t => (N.curve Du y t).2.2) t v i := by
    filter_upwards [h2, h5] with t h6 h7 v
    have h8 := h7.differentiableAt.hasFDerivAt
    have h9 := (ContinuousLinearMap.fst ℝ ℝ ((Fin d → ℝ) × (Fin d → ℝ))).hasFDerivAt.comp t h8
    have h10 : ∀ i, HasFDerivAt (fun t => (N.curve Du y t).2.1 i)
        ((ContinuousLinearMap.proj i).comp (q'.comp (fderiv ℝ (N.curve Du y) t))) t := fun i =>
      hasFDerivAt_pi'.1 (q'.hasFDerivAt.comp t h8) i
    have h11 : ∀ i, HasFDerivAt (fun t => (N.curve Du y t).2.2 i)
        ((ContinuousLinearMap.proj i).comp (q.comp (fderiv ℝ (N.curve Du y) t))) t := fun i =>
      hasFDerivAt_pi'.1 (q.hasFDerivAt.comp t h8) i
    have h12 : fderiv ℝ (fun t => (N.curve Du y t).2.2) t = q.comp (fderiv ℝ (N.curve Du y) t) :=
      (q.hasFDerivAt.comp t h8).fderiv
    have h13 := ((HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => (h11 i).mul (h10 i)).sub
        h9).fderiv
    have h14 := DFunLike.congr_fun h13 v
    have h15 := h6 v
    rw [h12]
    refine h14.trans ?_
    simp only [_root_.sub_apply, _root_.sum_apply, _root_.add_apply, _root_.smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      Finset.sum_add_distrib]
    change _ + _ - (fderiv ℝ (N.curve Du y) t v).1 = _
    rw [h15]
    simp only [q, q', ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd']
    ring
  obtain ⟨F, hF0, hF1, hF2⟩ := exists_potentialGerm m hzc huc hsc hform
    (by simp [N.curve_zero Du hy, hz, hu]) (by simp only [N.curve_zero Du hy, hu]) h3
  refine ⟨F, by rw [hF0, N.curve_zero Du hy], ?_, fun ε hε => ?_⟩
  · obtain ⟨r, hr, h6⟩ := Metric.eventually_nhds_iff_ball.1 hF1
    obtain ⟨δ, hδ, h7⟩ := Du.exists_of_asymClose hr
    refine ⟨δ, hδ, fun y' hy' => ?_⟩
    obtain ⟨t, ht, rfl⟩ := h7 y hy y' hy'
    obtain ⟨h8, h9⟩ := h6 t (mem_ball_zero_iff.2 ht)
    refine ⟨h8, ?_⟩
    change (N.curve Du y t).1 = (N.curve Du y t).2.2 ⬝ᵥ (N.curve Du y t).2.1 -
      F.val (N.curve Du y t).2.2
    change _ = F.val (N.curve Du y t).2.2 at h9
    rw [← h9, dotProduct]
    ring
  · obtain ⟨r, hr, -, h6⟩ := Du.exists_asymClose hε
    obtain ⟨r', hr', h7⟩ := Metric.eventually_nhds_iff_ball.1 h4
    filter_upwards [hF2 (min r r') (by positivity)] with u hu2
    obtain ⟨t, ht, h8, h9, h10⟩ := hu2
    have h11 : N.curve Du y t = (u ⬝ᵥ F.grad u - F.val u, F.grad u, u) := by
      refine Prod.ext ?_ (Prod.ext h9 h8)
      rw [← h10, ← h9, ← h8, dotProduct]
      ring
    rw [← h11, curve, h7 t (mem_ball_zero_iff.2 (ht.trans_le (min_le_right _ _)))]
    exact h6 y hy t (ht.trans_le (min_le_left _ _))

end NormalCoord

end ContactRigidity
