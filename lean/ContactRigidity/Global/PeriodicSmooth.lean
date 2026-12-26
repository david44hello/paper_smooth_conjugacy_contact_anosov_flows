-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ContactRigidity.Global.PlaqueMaps
public import ContactRigidity.Local.PeriodicLeaf

/-!
# The conjugacy on the plaque of a periodic point

The conjugacy is smooth on a disc of uniform radius in the stable plaque of every periodic point,
because large iterates of the return map carry the disc into a small neighbourhood of the point. A
scaling lemma and the choice of a time that is commensurable with the period.
-/

@[expose] public section

open scoped Manifold ContDiff Topology
open TauCeti Bundle Metric Set Filter

namespace ContactRigidity

universe u

/-- For each period there is a time in `[T, 2T]` with a multiple of which the point is periodic. -/
theorem exists_commensurable {T T' : ℝ} (hT : 0 < T) (hT' : 0 < T') :
    ∃ (S : ℝ) (n m : ℕ), T ≤ S ∧ S ≤ 2 * T ∧ 1 ≤ n ∧ n * S = m * T' := by
  rcases le_or_gt T' T with h | h
  · refine ⟨⌈T / T'⌉₊ * T', 1, ⌈T / T'⌉₊, ?_, ?_, le_rfl, by simp⟩
    · have := Nat.le_ceil (T / T')
      rwa [div_le_iff₀ hT'] at this
    · have h1 := Nat.ceil_lt_add_one (div_nonneg hT.le hT'.le)
      have h2 : (⌈T / T'⌉₊ : ℝ) * T' ≤ (T / T' + 1) * T' := mul_le_mul_of_nonneg_right h1.le hT'.le
      rw [add_mul, div_mul_cancel₀ _ hT'.ne'] at h2
      linarith
  · set n := ⌊T' / T⌋₊ with hn
    have h1 : 1 ≤ T' / T := (one_le_div hT).2 h.le
    have hn1 : 1 ≤ n := Nat.le_floor (by simpa using h1)
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    refine ⟨T' / n, n, 1, ?_, ?_, hn1, by field_simp; simp⟩
    · rw [le_div_iff₀ hn0]
      have := Nat.floor_le (zero_le_one.trans h1)
      rw [le_div_iff₀ hT] at this
      linarith
    · rw [div_le_iff₀ hn0]
      have h2 := Nat.lt_floor_add_one (T' / T)
      rw [div_lt_iff₀ hT] at h2
      have h3 : (n : ℝ) + 1 ≤ 2 * n := by
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
        linarith
      nlinarith

theorem flow_natMul_periodic {M : Type*} [TopologicalSpace M] {φ : Flow ℝ M} {x : M} {T : ℝ}
    (h : φ T x = x) (m : ℕ) : φ (m * T) x = x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show ((m + 1 : ℕ) : ℝ) * T = T + m * T by push_cast; ring, φ.map_add, ih, h]

/-- Derivatives of a rescaled map. -/
theorem norm_iteratedFDeriv_scale_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {c₁ c₂ : ℝ} (hc₂ : 0 ≤ c₂) {i : ℕ} {s : E}
    (hf : ContDiffAt ℝ i f (c₂ • s)) :
    ‖iteratedFDeriv ℝ i (fun s => c₁ • f (c₂ • s)) s‖ ≤
      |c₁| * c₂ ^ i * ‖iteratedFDeriv ℝ i f (c₂ • s)‖ := by
  let L : E →L[ℝ] E := c₂ • ContinuousLinearMap.id ℝ E
  have hL : ‖L‖ ≤ c₂ := by
    refine ContinuousLinearMap.opNorm_le_bound _ hc₂ fun v => ?_
    simp [L, norm_smul, abs_of_nonneg hc₂]
  obtain ⟨u, hu, huf⟩ := hf.contDiffOn le_rfl (by simp)
  obtain ⟨u', hu'u, hu', hsu'⟩ := _root_.mem_nhds_iff.1 (by simpa using hu : u ∈ 𝓝 (c₂ • s))
  have hfu : ContDiffOn ℝ i f u' := huf.mono hu'u
  have hLs : L s = c₂ • s := by simp [L]
  have hopen : IsOpen (L ⁻¹' u') := hu'.preimage L.continuous
  have hs : s ∈ L ⁻¹' u' := by rw [mem_preimage, hLs]; exact hsu'
  have h1 : ContDiffAt ℝ i (fun s => f (c₂ • s)) s :=
    hf.comp s (contDiff_const.smul contDiff_id).contDiffAt
  have h2 : iteratedFDeriv ℝ i (fun s => c₁ • f (c₂ • s)) s =
      c₁ • iteratedFDeriv ℝ i (fun s => f (c₂ • s)) s := iteratedFDeriv_const_smul_apply h1
  have h3 : iteratedFDeriv ℝ i (fun s => f (c₂ • s)) s =
      (iteratedFDeriv ℝ i f (c₂ • s)).compContinuousLinearMap fun _ => L := by
    have h4 := L.iteratedFDerivWithin_comp_right hfu hu'.uniqueDiffOn hopen.uniqueDiffOn
      (by rw [hLs]; exact hsu') le_rfl
    rw [iteratedFDerivWithin_of_isOpen i hopen hs, hLs, iteratedFDerivWithin_of_isOpen i hu' hsu']
        at h4
    exact h4
  rw [h2, norm_smul, h3, Real.norm_eq_abs, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hL i) (norm_nonneg _)

namespace ContactFlow

variable {d : ℕ} {M : Type u} [MetricSpace M] [ChartedSpace (Model (2 * d + 1)) M]
  [IsManifold (𝓡 (2 * d + 1)) ∞ M] {A : ContactFlow d M} {a b : M}
  (Da : PlaqueData A.flow A.Ps a d) (Db : PlaqueData A.flow A.Ps b d)

theorem contDiffAt_plaqueMap {x : M} {T : ℝ} (hx : x ∈ Da.U) {s : Model d}
    (hs : s ∈ ball (0 : Model d) 1)
    (hy : A.flow T (Da.e x s) ∈ (extChartAt (𝓡 (2 * d + 1)) b).source) (m : ℕ) :
    ContDiffAt ℝ m (plaqueMap Da Db T x) s := by
  have h1 : ContMDiffAt (𝓡 d) (𝓡 (2 * d + 1)) ∞ (Da.e x) s :=
    (Da.contMDiffOn_e hx).contMDiffAt (isOpen_ball.mem_nhds hs)
  have h2 : ContMDiffAt (𝓡 (2 * d + 1)) 𝓘(ℝ, Model (2 * d + 1)) ∞ (extChartAt (𝓡 (2 * d + 1)) b)
      (A.flow T (Da.e x s)) := contMDiffAt_extChartAt' (by simpa using hy)
  have h3 := h2.comp s (((A.smooth.contMDiff_apply T).contMDiffAt).comp s h1)
  have h4 : ContDiffAt ℝ ∞ (fun s => extChartAt (𝓡 (2 * d + 1)) b (A.flow T (Da.e x s))) s :=
    h3.contDiffAt
  exact ((Db.Q.contDiff.contDiffAt.comp s h4).sub contDiffAt_const).of_le
    (by exact_mod_cast (le_top : (m : ℕ∞) ≤ ⊤))

theorem plaqueMap_zero {x : M} {T : ℝ} (hx : x ∈ Da.U) : plaqueMap Da Db T x 0 = 0 := by
  rw [plaqueMap, Da.family.centre x hx, sub_self]

variable {M' : Type u} [MetricSpace M'] [ChartedSpace (Model (2 * d + 1)) M']
  [IsManifold (𝓡 (2 * d + 1)) ∞ M'] {B : ContactFlow d M'} {h : M → M'}

/-- Change of the plaque family at the centre of a plaque. -/
theorem contMDiffAt_change_plaque {x : M} (hxa : x ∈ Da.U) (hxb : x ∈ Db.U) (m : ℕ)
    (hm : ContMDiffAt (𝓡 d) (𝓡 (2 * d + 1)) m (fun s => h (Db.e x s)) 0) :
    ContMDiffAt (𝓡 d) (𝓡 (2 * d + 1)) m (fun s => h (Da.e x s)) 0 := by
  obtain ⟨ρ, hρ, hρ1, h1⟩ := exists_plaqueMap_eq Da Db one_pos
  have hy : A.flow 0 x ∈ Db.U := by simpa using hxb
  have h2 : ContDiffAt ℝ m (plaqueMap Da Db 0 x) 0 := by
    refine contDiffAt_plaqueMap Da Db hxa (mem_ball_self one_pos) ?_ m
    rw [Da.family.centre x hxa]
    simpa using Db.mem_chart hxb
  have h3 : ContMDiffAt (𝓡 d) (𝓡 (2 * d + 1)) m (fun s => h (Db.e x s))
      (plaqueMap Da Db 0 x 0) := by rwa [plaqueMap_zero Da Db hxa]
  refine (h3.comp (0 : Model d) h2.contMDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [ball_mem_nhds (0 : Model d) hρ] with s hs
  have h4 := (h1 x hxa 0 le_rfl hy s hs).2
  rw [A.flow.map_zero_apply, A.flow.map_zero_apply] at h4
  rw [Function.comp_apply, ← h4]

/-- **Spreading.** Smoothness at the centre of the plaque of a periodic point implies smoothness on
a disc of a radius that does not depend on the point. -/
theorem exists_spread (hconj : ∀ t x, h (A.flow t x) = B.flow t (h x)) :
    ∃ ρ > 0, ρ ≤ 1 ∧ ∀ x ∈ Da.U, ∀ T, 0 < T → A.flow T x = x → ∀ m : ℕ,
      ContMDiffAt (𝓡 d) (𝓡 (2 * d + 1)) m (fun s => h (Da.e x s)) 0 →
      ∀ s ∈ ball (0 : Model d) ρ,
          ContMDiffAt (𝓡 d) (𝓡 (2 * d + 1)) m (fun s => h (Da.e x s)) s := by
  obtain ⟨ρ, hρ, hρ1, h1⟩ := exists_plaqueMap_eq Da Da one_pos
  refine ⟨ρ, hρ, hρ1, fun x hx T hT hper m hm s₀ hs₀ => ?_⟩
  have hs₀1 : s₀ ∈ ball (0 : Model d) 1 := ball_subset_ball hρ1 hs₀
  have : IsManifold (𝓡 (2 * d + 1)) (m : WithTop ℕ∞) M' := IsManifold.of_le (n := ∞)
    (by exact_mod_cast (le_top : (m : ℕ∞) ≤ ⊤))
  have hm' : ∀ᶠ s in 𝓝 (0 : Model d),
      ContMDiffAt (𝓡 d) (𝓡 (2 * d + 1)) m (fun s => h (Da.e x s)) s :=
    (contMDiffAt_iff_contMDiffAt_nhds (WithTop.coe_injective.ne (ENat.natCast_ne_top m))).1 hm
  have hperN : ∀ N : ℕ, A.flow (N * T) x = x := flow_natMul_periodic hper
  -- the iterates tend to the centre
  have hlim : Tendsto (fun N : ℕ => plaqueMap Da Da (N * T) x s₀) atTop (𝓝 0) := by
    have h2 : Tendsto (fun N : ℕ => (N : ℝ) * T) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const hT
    have h3 := (Da.asymptotic x hx s₀ hs₀1).comp h2
    have h4 : Tendsto (fun N : ℕ => A.flow (N * T) (Da.e x s₀)) atTop (𝓝 x) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine h3.congr fun N => ?_
      rw [Function.comp_apply, hperN, dist_comm]
    have h5 : ContinuousAt (fun z => Da.Q (extChartAt (𝓡 (2 * d + 1)) a z)) x :=
      Da.Q.continuous.continuousAt.comp (continuousAt_extChartAt' (Da.mem_chart hx))
    have h6 := (h5.tendsto.comp h4).sub_const (Da.Q (extChartAt (𝓡 (2 * d + 1)) a x))
    rw [sub_self] at h6
    refine h6.congr fun N => ?_
    rw [plaqueMap, hperN]
    rfl
  obtain ⟨N, hN⟩ := (hlim.eventually hm').exists
  have hyN : A.flow (N * T) x ∈ Da.U := by rwa [hperN]
  have hT0 : 0 ≤ (N : ℝ) * T := by positivity
  have hsrc : A.flow (N * T) (Da.e x s₀) ∈ (extChartAt (𝓡 (2 * d + 1)) a).source := by
    obtain ⟨h2, h3⟩ := h1 x hx _ hT0 hyN s₀ hs₀
    rw [h3]
    exact Da.mem_source hyN (mem_ball_zero_iff.2 h2)
  have h2 := contDiffAt_plaqueMap Da Da hx hs₀1 hsrc m
  have h3 : ContMDiffAt (𝓡 (2 * d + 1)) (𝓡 (2 * d + 1)) m (B.flow (-(N * T)))
      (h (Da.e x (plaqueMap Da Da (N * T) x s₀))) :=
    ((B.smooth.contMDiff_apply _).contMDiffAt).of_le (by exact_mod_cast (le_top : (m : ℕ∞) ≤ ⊤))
  refine (h3.comp s₀ (hN.comp s₀ h2.contMDiffAt)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ball.mem_nhds hs₀] with s hs
  have h4 := (h1 x hx _ hT0 hyN s hs).2
  rw [hperN] at h4
  simp only [Function.comp_apply]
  rw [← h4, hconj, ← B.flow.map_add]
  simp

end ContactFlow

end ContactRigidity
