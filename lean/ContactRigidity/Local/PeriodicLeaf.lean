-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ContactRigidity.Local.Transfer
public import ContactRigidity.Local.SameStat
public import ContactRigidity.Local.Link
public import ContactRigidity.Local.NormalCoordProof
public import ContactRigidity.Algebra.AxisInduction

/-!
# A conjugacy is smooth along the stable leaf of a periodic point

At a periodic point all pairs of an unstable and a stable plaque have, for all large times, links
with the same time on both sides. So the stationary values agree, the map between the axes is a
polynomial in normal coordinates, and the conjugacy is smooth along the stable plaque at the
periodic point.
-/

@[expose] public section

open scoped Manifold ContDiff Topology NNReal
open TauCeti Bundle Metric Set Filter MvPolynomial

namespace ContactRigidity

universe u

section Main

variable {d : ℕ} {M : Type u} [MetricSpace M] [CompactSpace M] [ChartedSpace (Model (2 * d + 1)) M]
  [IsManifold (𝓡 (2 * d + 1)) ∞ M]

namespace NormalCoord

variable {A : ContactFlow d M} {x₀ : M} {T₀ : ℝ} {ℓ : ℕ}
  {P : LocalModel (Fin d)} (N : NormalCoord A x₀ T₀ ℓ P)

/-- The conditions on a point near `x₀` that hold in a neighbourhood. -/
theorem eventually_good (hℓ : 1 ≤ ℓ) : ∀ᶠ y in 𝓝 x₀, N.Φ (N.Ψ y) = y ∧ ContinuousAt N.Φ (N.Ψ y) ∧
    ContinuousAt N.Ψ y := by
  have h1 : ∀ᶠ c in 𝓝 (0 : Coord d), ContinuousAt N.Φ c := by
    have : IsManifold (𝓡 (2 * d + 1)) (ℓ : WithTop ℕ∞) M := IsManifold.of_le (n := ∞)
      (by exact_mod_cast (le_top : (ℓ : ℕ∞) ≤ ⊤))
    exact ((contMDiffAt_iff_contMDiffAt_nhds (natCast_ne_infty ℓ)).1 N.contMDiffAt_Φ).mono
      fun _ h => h.continuousAt
  filter_upwards [N.left_inv, N.tendsto_Ψ.eventually h1, N.eventually_contMDiffAt] with y h2 h3 h4
  exact ⟨h2, h3, h4.continuousAt⟩

/-- The `s`-coordinates of the points of the stable plaque of `x₀` fill a neighbourhood of `0`. -/
theorem nhds_le_map_stable (Ds : PlaqueData A.flow A.Ps x₀ d) (hℓ : 1 ≤ ℓ) :
    𝓝 (0 : Fin d → ℝ) ≤ map (fun s => (N.curve Ds x₀ s).2.1) (𝓝 (0 : Model d)) := by
  let q : Coord d →L[ℝ] (Fin d → ℝ) :=
    (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  have hbij := (N.eventually_bijective Ds hℓ q fun v hv =>
    N.eq_zero_of_form (A.form_Ps x₀ v) hv (N.Ps_axis v)).self_of_nhds
  have hℓ0 : (ℓ : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (by omega : ℓ ≠ 0)
  have h1 : ContDiffAt ℝ ℓ (fun s => q (N.curve Ds x₀ s)) 0 :=
    q.contDiff.contDiffAt.comp (0 : Model d) (N.eventually_contDiffAt_curve Ds).self_of_nhds
  have h2 := h1.hasStrictFDerivAt' (h1.differentiableAt hℓ0).hasFDerivAt hℓ0
  have h3 := h2.map_nhds_eq_of_surj (LinearMap.range_eq_top.2 hbij.2)
  have h4 : q (N.curve Ds x₀ 0) = 0 := by
    rw [N.curve_zero Ds (mem_of_mem_nhds Ds.U_mem), N.Ψ_zero, map_zero]
  rw [h4] at h3
  exact h3.ge

/-- The `u`-coordinates of the points of the unstable plaque of `x₀` fill a neighbourhood of
`0`. -/
theorem nhds_le_map_unstable (Du : PlaqueData A.flow.reverse A.Pu x₀ d) (hℓ : 1 ≤ ℓ) :
    𝓝 (0 : Fin d → ℝ) ≤ map (fun s => (N.curve Du x₀ s).2.2) (𝓝 (0 : Model d)) := by
  let q : Coord d →L[ℝ] (Fin d → ℝ) :=
    (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  have hbij := (N.eventually_bijective Du hℓ q fun v hv =>
    N.eq_zero_of_form (A.form_Pu x₀ v) (N.Pu_axis v) hv).self_of_nhds
  have hℓ0 : (ℓ : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (by omega : ℓ ≠ 0)
  have h1 : ContDiffAt ℝ ℓ (fun s => q (N.curve Du x₀ s)) 0 :=
    q.contDiff.contDiffAt.comp (0 : Model d) (N.eventually_contDiffAt_curve Du).self_of_nhds
  have h2 := h1.hasStrictFDerivAt' (h1.differentiableAt hℓ0).hasFDerivAt hℓ0
  have h3 := h2.map_nhds_eq_of_surj (LinearMap.range_eq_top.2 hbij.2)
  have h4 : q (N.curve Du x₀ 0) = 0 := by
    rw [N.curve_zero Du (mem_of_mem_nhds Du.U_mem), N.Ψ_zero, map_zero]
  rw [h4] at h3
  exact h3.ge

end NormalCoord

variable {M' : Type u} [MetricSpace M'] [CompactSpace M'] [ChartedSpace (Model (2 * d + 1)) M']
  [IsManifold (𝓡 (2 * d + 1)) ∞ M']

theorem isRich_of_nhds {ι : Type} [Fintype ι] {X : Type*} {p : X → ι → ℝ}
    (h : range p ∈ 𝓝 (0 : ι → ℝ)) : IsRich p := by
  obtain ⟨ε, hε, h1⟩ := Metric.mem_nhds_iff.1 h
  refine ⟨ε, hε, fun v hv => ?_⟩
  obtain ⟨x, hx⟩ := h1 (mem_ball_zero_iff.2 ((pi_norm_lt_iff hε).2 fun i => hv i))
  exact ⟨x, hx⟩

/-- **The periodic leaf theorem**, for a plaque family that is centred at the periodic point. -/
theorem contMDiffAt_plaque_of_periodic (hSM : StableManifoldTheorem.{u})
    (hBLW : SymplecticFiniteJetTheorem) (A : ContactFlow d M) (B : ContactFlow d M') (h : M ≃ₜ M')
    (hconj : ∀ t x, h (A.flow t x) = B.flow t (h x)) {x₀ : M} {T₀ : ℝ} (hT : 0 < T₀)
    (hper : A.flow T₀ x₀ = x₀) (Ds : PlaqueData A.flow A.Ps x₀ d) (m : ℕ) :
    ContMDiffAt (𝓡 d) (𝓡 (2 * d + 1)) m (fun s => h (Ds.e x₀ s)) 0 := by
  have hper' : B.flow T₀ (h x₀) = h x₀ := by rw [← hconj, hper]
  have hconj' : ∀ t x, h.symm (B.flow t x) = A.flow t (h.symm x) := fun t x => by
    rw [Homeomorph.symm_apply_eq, hconj, Homeomorph.apply_symm_apply]
  obtain ⟨w, Lam, hN⟩ := exists_normalCoord hBLW A hT hper
  obtain ⟨w', Lam', hN'⟩ := exists_normalCoord hBLW B hT hper'
  -- the orders
  set c : ℝ≥0 := ∑ i, w i + ∑ i, w' i with hc
  obtain ⟨N₀, hN₀⟩ := sameStat_of_linked w Lam w' Lam' c
  set j := max N₀ 1 with hj
  have hj1 : 1 ≤ j := le_max_right _ _
  set ℓ := max (j + 2) m with hℓ
  have hℓ1 : 1 ≤ ℓ := by omega
  have hjℓ : j + 2 ≤ ℓ := le_max_left _ _
  obtain ⟨P, hPw, hPL, ⟨N⟩⟩ := hN ℓ hℓ1
  obtain ⟨P', hPw', hPL', ⟨N'⟩⟩ := hN' ℓ hℓ1
  obtain ⟨r₀, hr₀, hstat⟩ := hN₀ P P' hPw hPL hPw' hPL'
  have hwc : ∀ i, P.w i ≤ c := fun i => by
    rw [hPw, hc]
    exact (Finset.single_le_sum (f := w) (fun _ _ => bot_le) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_right bot_le)
  have hwc' : ∀ i, P'.w i ≤ c := fun i => by
    rw [hPw', hc]
    exact (Finset.single_le_sum (f := w') (fun _ _ => bot_le) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left bot_le)
  -- the plaque families
  obtain ⟨Du⟩ : Nonempty (PlaqueData A.flow.reverse A.Pu x₀ d) := by
    have h1 := exists_plaqueData hSM A.reverse x₀
    rwa [A.reverse_Ps] at h1
  obtain ⟨Ds'⟩ := exists_plaqueData hSM B (h x₀)
  obtain ⟨Du'⟩ : Nonempty (PlaqueData B.flow.reverse B.Pu (h x₀) d) := by
    have h1 := exists_plaqueData hSM B.reverse (h x₀)
    rwa [B.reverse_Ps] at h1
  have hx₀ : x₀ ∈ Ds.U := mem_of_mem_nhds Ds.U_mem
  have hx₀u : x₀ ∈ Du.U := mem_of_mem_nhds Du.U_mem
  have hx₀' : h x₀ ∈ Ds'.U := mem_of_mem_nhds Ds'.U_mem
  have hx₀u' : h x₀ ∈ Du'.U := mem_of_mem_nhds Du'.U_mem
  -- links
  obtain ⟨r₁, hr₁, htrans⟩ := exists_transfer N h.continuous hconj hper N' hr₀
  obtain ⟨r₂, hr₂, hlinks⟩ := exists_linked P
  obtain ⟨η, hη, hlinks⟩ := hlinks (min (min r₁ r₂) r₀) (by positivity)
    ((min_le_left _ _).trans (min_le_right _ _))
  -- the points of the two plaques of `x₀`
  obtain ⟨ε₁, hε₁, ax⟩ := N.exists_stable_axis hT hper
  obtain ⟨ε₂, hε₂, ax'⟩ := N'.exists_stable_axis hT hper'
  obtain ⟨ε₃, hε₃, au⟩ := N.exists_unstable_axis hT hper
  obtain ⟨ε₄, hε₄, au'⟩ := N'.exists_unstable_axis hT hper'
  have curves : ∀ {φ : Flow ℝ M} {φ' : Flow ℝ M'}
      {R : (x : M) → TangentSpace (𝓡 (2 * d + 1)) x →L[ℝ] TangentSpace (𝓡 (2 * d + 1)) x}
      (D : PlaqueData φ R x₀ d) (_ : ∀ t x, h (φ t x) = φ' t (h x)) {ε ε' : ℝ}, 0 < ε → 0 < ε' →
      ∀ᶠ s in 𝓝 (0 : Model d), AsymClose φ ε x₀ (D.e x₀ s) ∧
        AsymClose φ' ε' (h x₀) (h (D.e x₀ s)) := by
    intro φ φ' R D hφ ε ε' hε hε'
    obtain ⟨δ, hδ, h1⟩ := exists_asymClose_map h.continuous hφ hε'
    obtain ⟨r, hr, -, h2⟩ := D.exists_asymClose hε
    obtain ⟨r', hr', -, h3⟩ := D.exists_asymClose hδ
    filter_upwards [ball_mem_nhds 0 (show 0 < min r r' by positivity)] with s hs
    rw [mem_ball_zero_iff] at hs
    have hx : x₀ ∈ D.U := mem_of_mem_nhds D.U_mem
    exact ⟨h2 x₀ hx s (hs.trans_le (min_le_left _ _)),
      h1 _ _ (h3 x₀ hx s (hs.trans_le (min_le_right _ _)))⟩
  have near : ∀ {φ : Flow ℝ M}
      {R : (x : M) → TangentSpace (𝓡 (2 * d + 1)) x →L[ℝ] TangentSpace (𝓡 (2 * d + 1)) x}
      (D : PlaqueData φ R x₀ d), Tendsto (D.e x₀) (𝓝 0) (𝓝 x₀) := by
    intro φ R D
    have hx : x₀ ∈ D.U := mem_of_mem_nhds D.U_mem
    have h1 : ContinuousAt (D.e x₀) 0 :=
      ((D.contMDiffOn_e hx).contMDiffAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).continuousAt
    have h3 := h1.tendsto
    rwa [D.family.centre x₀ hx] at h3
  have htop : Tendsto h (𝓝 x₀) (𝓝 (h x₀)) := h.continuous.tendsto x₀
  -- labels of the unstable plaques: points of the stable plaque
  have labF : ∀ᶠ s in 𝓝 (0 : Model d),
      ∃ (F : PotentialGerm (Fin d) j) (F' : PotentialGerm (Fin d) j),
      N.UnstableGraph (Ds.e x₀ s) F ∧ N'.UnstableGraph (h (Ds.e x₀ s)) F' ∧ ‖F.grad 0‖ ≤ η ∧
      N.Ψ (Ds.e x₀ s) = (0, (N.Ψ (Ds.e x₀ s)).2.1, 0) ∧ N.Φ (N.Ψ (Ds.e x₀ s)) = Ds.e x₀ s ∧
      ContinuousAt N.Φ (N.Ψ (Ds.e x₀ s)) ∧ ContinuousAt N'.Ψ (h (Ds.e x₀ s)) ∧
      (N'.Ψ (h (Ds.e x₀ s))).2.2 = 0 ∧ (N'.Ψ (h (Ds.e x₀ s))).1 = 0 ∧
      N'.Φ (N'.Ψ (h (Ds.e x₀ s))) = h (Ds.e x₀ s) := by
    have hsmall : ∀ᶠ y in 𝓝 x₀, ‖(N.Ψ y).2.1‖ < η := by
      have h4 := (continuous_snd.fst.norm.tendsto (0 : Coord d)).comp N.tendsto_Ψ
      rw [show ‖(0 : Coord d).2.1‖ = 0 by simp] at h4
      exact h4.eventually_lt_const hη
    filter_upwards
        [curves Ds hconj hε₁ hε₂, (near Ds).eventually (N.eventually_unstableGraph Du hjℓ),
      (htop.comp (near Ds)).eventually (N'.eventually_unstableGraph Du' hjℓ),
      (near Ds).eventually (N.eventually_good hℓ1),
      (htop.comp (near Ds)).eventually (N'.eventually_good hℓ1), (near Ds).eventually hsmall]
      with s h1 h2 h3 h4 h5 h6
    obtain ⟨a1, a2⟩ := ax _ h1.1
    obtain ⟨b1, b2⟩ := ax' _ h1.2
    obtain ⟨F, hF⟩ := h2 a1 a2
    obtain ⟨F', hF'⟩ := h3 b1 b2
    exact ⟨F, F', hF, hF', by rw [hF.grad_zero]; exact h6.le, Prod.ext a1 (Prod.ext rfl a2), h4.1,
      h4.2.1, h5.2.2, b2, b1, h5.1⟩
  have labG : ∀ᶠ s in 𝓝 (0 : Model d),
      ∃ (G : PotentialGerm (Fin d) j) (G' : PotentialGerm (Fin d) j),
      N.StableGraph (Du.e x₀ s) G ∧ N'.StableGraph (h (Du.e x₀ s)) G' ∧ ‖G.grad 0‖ ≤ η ∧
      N.Ψ (Du.e x₀ s) = (0, 0, (N.Ψ (Du.e x₀ s)).2.2) ∧ N.Φ (N.Ψ (Du.e x₀ s)) = Du.e x₀ s ∧
      ContinuousAt N.Φ (N.Ψ (Du.e x₀ s)) ∧ ContinuousAt N'.Ψ (h (Du.e x₀ s)) ∧
      (N'.Ψ (h (Du.e x₀ s))).2.1 = 0 := by
    have hsmall : ∀ᶠ y in 𝓝 x₀, ‖(N.Ψ y).2.2‖ < η := by
      have h4 := (continuous_snd.snd.norm.tendsto (0 : Coord d)).comp N.tendsto_Ψ
      rw [show ‖(0 : Coord d).2.2‖ = 0 by simp] at h4
      exact h4.eventually_lt_const hη
    filter_upwards [curves Du (reverse_conj hconj) hε₃ hε₄,
      (near Du).eventually (N.eventually_stableGraph Ds hjℓ),
      (htop.comp (near Du)).eventually (N'.eventually_stableGraph Ds' hjℓ),
      (near Du).eventually (N.eventually_good hℓ1),
      (htop.comp (near Du)).eventually (N'.eventually_good hℓ1), (near Du).eventually hsmall]
      with s h1 h2 h3 h4 h5 h6
    obtain ⟨a1, a2⟩ := au _ h1.1
    obtain ⟨b1, b2⟩ := au' _ h1.2
    obtain ⟨G, hG⟩ := h2 a1 a2
    obtain ⟨G', hG'⟩ := h3 b1 b2
    exact ⟨G, G', hG, hG', by rw [hG.grad_zero]; exact h6.le, Prod.ext a1 (Prod.ext a2 rfl), h4.1,
      h4.2.1, h5.2.2, b2⟩
  obtain ⟨ρ₁, hρ₁, labF⟩ := Metric.eventually_nhds_iff_ball.1 labF
  obtain ⟨ρ₂, hρ₂, labG⟩ := Metric.eventually_nhds_iff_ball.1 labG
  have : Nonempty (PotentialGerm (Fin d) j) := ⟨(labF 0 (mem_ball_self hρ₁)).choose⟩
  choose! F F' hF hF' hFη f1 f2 f3 f4 f5 f6 f7 using labF
  choose! G G' hG hG' hGη g1 g2 g3 g4 g5 using labG
  -- equal stationary values
  have hsame : ∀ (s : ball (0 : Model d) ρ₁) (t : ball (0 : Model d) ρ₂),
      SameStat c P.w (F s).jet (G t).jet P'.w (F' s).jet (G' t).jet := by
    intro s t
    refine hstat j (le_max_left _ _) _ _ _ _ fun ρ hρ => ?_
    obtain ⟨ρ', hρ', h1⟩ := htrans _ _ j j _ _ _ _ (hF s s.2) (hG t t.2) (hF' s s.2) (hG' t t.2)
      (f1 s s.2) (f2 s s.2) (f3 s s.2) (f4 s s.2) (f5 s s.2)
      (g1 t t.2) (g2 t t.2) (g3 t t.2) (g4 t t.2) (g5 t t.2) ρ hρ
    filter_upwards [hlinks j (F s) (G t) (hFη s s.2) (hGη t t.2) (min ρ ρ') (by positivity)]
      with k hk
    obtain ⟨τ, c₀, k1, k2, k3, k4, k5, k6, k7, k8⟩ := hk
    refine ⟨τ, ⟨c₀, k1, fun i hi => (k2 i hi).trans (min_le_right _ _), k3.trans (min_le_left _ _),
      k4, k5, k6.trans (min_le_left _ _), k7, k8⟩, h1 k τ ?_⟩
    exact ⟨c₀, k1, fun i hi => (k2 i hi).trans ((min_le_left _ _).trans (min_le_left _ _)),
      k3.trans (min_le_right _ _), k4, k5, k6.trans (min_le_right _ _), k7, k8⟩
  -- richness
  have rich : ∀ {X : Type u} [MetricSpace X] {D : Model d → X} {p : Model d → Fin d → ℝ} {ρ : ℝ},
      0 < ρ → 𝓝 (0 : Fin d → ℝ) ≤ map p (𝓝 (0 : Model d)) →
        IsRich fun s : ball (0 : Model d) ρ => p s := by
    intro X _ D p ρ hρ hp
    refine isRich_of_nhds ?_
    have h1 := hp (image_mem_map (ball_mem_nhds (0 : Model d) hρ))
    refine mem_of_superset h1 ?_
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨⟨s, hs⟩, rfl⟩
  have rich' : ∀ {φ : Flow ℝ M} {φ' : Flow ℝ M'}
      {R : (x : M) → TangentSpace (𝓡 (2 * d + 1)) x →L[ℝ] TangentSpace (𝓡 (2 * d + 1)) x}
      {R' : (x : M') → TangentSpace (𝓡 (2 * d + 1)) x →L[ℝ] TangentSpace (𝓡 (2 * d + 1)) x}
      (D : PlaqueData φ R x₀ d) (D' : PlaqueData φ' R' (h x₀) d)
      (_ : ∀ t x, h.symm (φ' t x) = φ t (h.symm x)) (p : Coord d → Fin d → ℝ) {ρ : ℝ}, 0 < ρ →
      𝓝 (0 : Fin d → ℝ) ≤ map (fun s => p (N'.curve D' (h x₀) s)) (𝓝 (0 : Model d)) →
        IsRich fun s : ball (0 : Model d) ρ => p (N'.Ψ (h (D.e x₀ s))) := by
    intro φ φ' R R' D D' hφ p ρ hρ hp
    refine isRich_of_nhds ?_
    obtain ⟨δ, hδ, h1⟩ := D.exists_of_asymClose hρ
    obtain ⟨δ', hδ', h2⟩ := exists_asymClose_map h.symm.continuous hφ hδ
    obtain ⟨r, hr, -, h3⟩ := D'.exists_asymClose hδ'
    refine mem_of_superset (hp (image_mem_map (ball_mem_nhds (0 : Model d) hr))) ?_
    rintro _ ⟨s, hs, rfl⟩
    have h4 := h2 _ _ (h3 (h x₀) (mem_of_mem_nhds D'.U_mem) s (mem_ball_zero_iff.1 hs))
    rw [Homeomorph.symm_apply_apply] at h4
    obtain ⟨t, ht, h5⟩ := h1 x₀ (mem_of_mem_nhds D.U_mem) _ h4
    refine ⟨⟨t, mem_ball_zero_iff.2 ht⟩, ?_⟩
    simp only [h5, Homeomorph.apply_symm_apply]
    rfl
  obtain ⟨Q, hQ⟩ := exists_polynomial_axis_map c P.w P'.w P.w_pos P'.w_pos hwc hwc'
    (fun s : ball (0 : Model d) ρ₁ => (F s).jet) (fun t : ball (0 : Model d) ρ₂ => (G t).jet)
    (fun s => (F' s).jet) (fun t => (G' t).jet) (fun s => (F s).jet_zero) (fun t => (G t).jet_zero)
    (fun s => (F' s).jet_zero) (fun t => (G' t).jet_zero) hsame
    (by
      simp only [PotentialGerm.linPart_jet hj1]
      have h1 : (fun s : ball (0 : Model d) ρ₁ => (F s).grad 0) =
          fun s : ball (0 : Model d) ρ₁ => (N.curve Ds x₀ s).2.1 :=
        funext fun s => (hF s s.2).grad_zero
      rw [h1]
      exact rich (D := Ds.e x₀) hρ₁ (N.nhds_le_map_stable Ds hℓ1))
    (by
      simp only [PotentialGerm.linPart_jet hj1]
      have h1 : (fun s : ball (0 : Model d) ρ₂ => (G s).grad 0) =
          fun s : ball (0 : Model d) ρ₂ => (N.curve Du x₀ s).2.2 :=
        funext fun s => (hG s s.2).grad_zero
      rw [h1]
      exact rich (D := Du.e x₀) hρ₂ (N.nhds_le_map_unstable Du hℓ1))
    (by
      simp only [PotentialGerm.linPart_jet hj1]
      have h1 : (fun s : ball (0 : Model d) ρ₁ => (F' s).grad 0) =
          fun s : ball (0 : Model d) ρ₁ => (N'.Ψ (h (Ds.e x₀ s))).2.1 :=
        funext fun s => (hF' s s.2).grad_zero
      rw [h1]
      exact rich' Ds Ds' hconj' (fun c => c.2.1) hρ₁ (N'.nhds_le_map_stable Ds' hℓ1))
    (by
      simp only [PotentialGerm.linPart_jet hj1]
      have h1 : (fun s : ball (0 : Model d) ρ₂ => (G' s).grad 0) =
          fun s : ball (0 : Model d) ρ₂ => (N'.Ψ (h (Du.e x₀ s))).2.2 :=
        funext fun s => (hG' s s.2).grad_zero
      rw [h1]
      exact rich' Du Du' (reverse_conj hconj') (fun c => c.2.2) hρ₂
        (N'.nhds_le_map_unstable Du' hℓ1))
  -- the formula for the conjugacy on the plaque
  have hform : ∀ s ∈ ball (0 : Model d) ρ₁, h (Ds.e x₀ s) =
      N'.Φ (0, (fun i => eval (N.curve Ds x₀ s).2.1 (Q i)), 0) := by
    intro s hs
    rw [← f7 s hs]
    congr 1
    refine Prod.ext (f6 s hs) (Prod.ext ?_ (f5 s hs))
    ext i
    have h1 := hQ ⟨s, hs⟩ i
    simp only [PotentialGerm.linPart_jet hj1, (hF s hs).grad_zero, (hF' s hs).grad_zero] at h1
    exact h1
  have hmℓ : (m : WithTop ℕ∞) ≤ (ℓ : WithTop ℕ∞) := by exact_mod_cast le_max_right _ _
  have hin : ContDiffAt ℝ ℓ (fun s : Model d =>
      ((0, (fun i => eval (N.curve Ds x₀ s).2.1 (Q i)), 0) : Coord d)) 0 := by
    refine contDiffAt_const.prodMk (ContDiffAt.prodMk ?_ contDiffAt_const)
    refine contDiffAt_pi.2 fun i => ?_
    have h1 : ContDiffAt ℝ ℓ (fun s => (N.curve Ds x₀ s).2.1) 0 :=
      contDiffAt_fst.comp (0 : Model d) (contDiffAt_snd.comp (0 : Model d)
        (N.eventually_contDiffAt_curve Ds).self_of_nhds)
    exact ((contDiff_eval_mvPolynomial (Q i)).contDiffAt).comp (0 : Model d) h1
  have hval : ((0, (fun i => eval (N.curve Ds x₀ 0).2.1 (Q i)), 0) : Coord d) = 0 := by
    have h1 := hform 0 (mem_ball_self hρ₁)
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    ext i
    have h2 := hQ ⟨0, mem_ball_self hρ₁⟩ i
    simp only [PotentialGerm.linPart_jet hj1, (hF 0 (mem_ball_self hρ₁)).grad_zero,
      (hF' 0 (mem_ball_self hρ₁)).grad_zero] at h2
    change eval (N.Ψ (Ds.e x₀ 0)).2.1 (Q i) = 0
    rw [← h2, Ds.family.centre x₀ hx₀, N'.Ψ_zero]
    rfl
  have hout : ContMDiffAt 𝓘(ℝ, Coord d) (𝓡 (2 * d + 1)) ℓ N'.Φ
      ((0, (fun i => eval (N.curve Ds x₀ 0).2.1 (Q i)), 0) : Coord d) := by
    rw [hval]
    exact N'.contMDiffAt_Φ
  have hcomp := (hout.comp (0 : Model d) hin.contMDiffAt).of_le hmℓ
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [ball_mem_nhds (0 : Model d) hρ₁] with s hs
  exact hform s hs

end Main

end ContactRigidity
