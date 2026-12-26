-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# Maps with bounded derivatives

Maps all of whose derivatives through order `k` are bounded by one constant on a set, their
compositions, their partial maps, and a compactness principle for constants.
-/

@[expose] public section

open Metric Set Filter Topology
open scoped Nat

namespace ContactRigidity

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- At every point of `s` the map is of class `C^k` and its derivatives through order `k` are
bounded by `C`. -/
def BddDeriv (k : ℕ) (C : ℝ) (f : E → F) (s : Set E) : Prop :=
  ∀ x ∈ s, ContDiffAt ℝ k f x ∧ ∀ i ≤ k, ‖iteratedFDeriv ℝ i f x‖ ≤ C

theorem BddDeriv.mono {k : ℕ} {C C' : ℝ} {f : E → F} {s s' : Set E} (h : BddDeriv k C f s)
    (hC : C ≤ C') (hs : s' ⊆ s) : BddDeriv k C' f s' := fun x hx =>
  ⟨(h x (hs hx)).1, fun i hi => ((h x (hs hx)).2 i hi).trans hC⟩

theorem BddDeriv.of_le {k k' : ℕ} {C : ℝ} {f : E → F} {s : Set E} (h : BddDeriv k C f s)
    (hk : k' ≤ k) : BddDeriv k' C f s := fun x hx =>
  ⟨(h x hx).1.of_le (by exact_mod_cast hk), fun i hi => (h x hx).2 i (hi.trans hk)⟩

theorem BddDeriv.contDiffOn {k : ℕ} {C : ℝ} {f : E → F} {s : Set E} (h : BddDeriv k C f s) :
    ContDiffOn ℝ k f s := fun x hx => (h x hx).1.contDiffWithinAt

theorem BddDeriv.congr {k : ℕ} {C : ℝ} {f g : E → F} {s : Set E} (hs : IsOpen s)
    (h : BddDeriv k C f s) (hfg : ∀ x ∈ s, g x = f x) : BddDeriv k C g s := by
  intro x hx
  have h1 : g =ᶠ[𝓝 x] f := by
    filter_upwards [hs.mem_nhds hx] with y hy using hfg y hy
  refine ⟨(h x hx).1.congr_of_eventuallyEq h1, fun i hi => ?_⟩
  rw [(h1.iteratedFDeriv ℝ i).eq_of_nhds]
  exact (h x hx).2 i hi

theorem BddDeriv.comp {k : ℕ} {C D : ℝ} {g : F → G} {f : E → F} {s : Set E} {t : Set F}
    (hs : IsOpen s) (ht : IsOpen t) (hg : BddDeriv k C g t) (hf : BddDeriv k D f s) (hD : 1 ≤ D)
    (hC : 0 ≤ C) (hst : MapsTo f s t) : BddDeriv k (k ! * C * D ^ k) (g ∘ f) s := by
  intro x hx
  refine ⟨(hg _ (hst hx)).1.comp x (hf x hx).1, fun i hi => ?_⟩
  rw [← iteratedFDerivWithin_of_isOpen i hs hx]
  have h1 := norm_iteratedFDerivWithin_comp_le (𝕜 := ℝ) (n := i) (N := k) hg.contDiffOn
    hf.contDiffOn (by exact_mod_cast hi) ht.uniqueDiffOn hs.uniqueDiffOn hst hx (C := C) (D := D)
    (fun j hj => by
      rw [iteratedFDerivWithin_of_isOpen j ht (hst hx)]
      exact (hg _ (hst hx)).2 j (hj.trans hi))
    (fun j hj1 hj => by
      rw [iteratedFDerivWithin_of_isOpen j hs hx]
      exact ((hf x hx).2 j (hj.trans hi)).trans (le_self_pow₀ hD (by omega)))
  refine h1.trans ?_
  have h2 : (i ! : ℝ) ≤ k ! := by exact_mod_cast Nat.factorial_le hi
  have h3 : D ^ i ≤ D ^ k := pow_le_pow_right₀ hD hi
  have h4 : 0 ≤ D ^ i := by positivity
  gcongr

/-- A map of class `C^k` at a point has bounded derivatives near the point. -/
theorem exists_bddDeriv {k : ℕ} {f : E → F} {x : E} (hf : ContDiffAt ℝ k f x) :
    ∃ δ > 0, ∃ C, 1 ≤ C ∧ BddDeriv k C f (ball x δ) := by
  have h1 : ∀ i ≤ k, ∀ᶠ y in 𝓝 x, ‖iteratedFDeriv ℝ i f y‖ ≤ ‖iteratedFDeriv ℝ i f x‖ + 1 := by
    intro i hi
    have h2 : ContinuousAt (iteratedFDeriv ℝ i f) x :=
      (hf.iteratedFDeriv_right (m := 0) (i := i)
          (by exact_mod_cast (by omega : 0 + i ≤ k))).continuousAt
    filter_upwards [h2.norm.eventually_lt_const (lt_add_one _)] with y hy using hy.le
  have h2 : ∀ᶠ y in 𝓝 x, ∀ i ∈ Finset.range (k + 1),
      ‖iteratedFDeriv ℝ i f y‖ ≤ ‖iteratedFDeriv ℝ i f x‖ + 1 := by
    rw [Filter.eventually_all_finset]
    exact fun i hi => h1 i (by simpa [Nat.lt_succ_iff] using hi)
  obtain ⟨δ, hδ, h3⟩ := Metric.eventually_nhds_iff_ball.1
    ((hf.eventually (WithTop.coe_injective.ne (ENat.natCast_ne_top k))).and h2)
  have h4 : ∀ i ∈ Finset.range (k + 1), 0 ≤ ‖iteratedFDeriv ℝ i f x‖ + 1 := fun _ _ => by positivity
  refine ⟨δ, hδ, ∑ i ∈ Finset.range (k + 1), (‖iteratedFDeriv ℝ i f x‖ + 1), ?_, fun y hy =>
    ⟨(h3 y hy).1, fun i hi => ?_⟩⟩
  · refine le_trans ?_ (Finset.single_le_sum h4 (Finset.mem_range.2 (Nat.succ_pos k)))
    linarith [norm_nonneg (iteratedFDeriv ℝ 0 f x)]
  · have h5 : i ∈ Finset.range (k + 1) := Finset.mem_range.2 (by omega)
    exact ((h3 y hy).2 i h5).trans (Finset.single_le_sum h4 h5)

theorem bddDeriv_prodMk (k : ℕ) (t : F) (r : ℝ) :
    BddDeriv k (‖t‖ + r + 1) (fun m : E => (t, m)) (ball 0 r) := by
  intro x hx
  have hr : 0 < r := pos_of_mem_ball hx
  refine ⟨(contDiff_const.prodMk contDiff_id).contDiffAt, fun i _ => ?_⟩
  rcases i with _ | i
  · rw [norm_iteratedFDeriv_zero, Prod.norm_def]
    rw [mem_ball_zero_iff] at hx
    exact max_le (by linarith) (by linarith [norm_nonneg t])
  · have h1 : fderiv ℝ (fun m : E => (t, m)) = fun _ => ContinuousLinearMap.inr ℝ F E := by
      funext m
      exact ((hasFDerivAt_const t m).prodMk (hasFDerivAt_id m)).fderiv
    rw [← norm_iteratedFDeriv_fderiv, h1]
    rcases i with _ | i
    · rw [norm_iteratedFDeriv_zero]
      have := ContinuousLinearMap.norm_inr_le_one ℝ F E
      linarith [norm_nonneg t]
    · rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero i)]
      simp only [Pi.zero_apply, norm_zero]
      positivity

/-- The partial maps of a map of class `C^k` have uniformly bounded derivatives. -/
theorem exists_bddDeriv_partial {k : ℕ} {f : F × E → G} {t₀ : F} {m₀ : E}
    (hf : ContDiffAt ℝ k f (t₀, m₀)) : ∃ δ > 0, ∃ C, 1 ≤ C ∧ ∀ t ∈ ball t₀ δ,
      BddDeriv k C (fun m => f (t, m)) (ball m₀ δ) := by
  obtain ⟨δ, hδ, C, hC, h1⟩ := exists_bddDeriv hf
  set D := ‖t₀‖ + δ + (‖m₀‖ + δ) + 1 with hD
  have hD1 : 1 ≤ D := by rw [hD]; linarith [norm_nonneg t₀, norm_nonneg m₀]
  refine ⟨δ, hδ, max 1 (k ! * C * D ^ k), le_max_left _ _, fun t ht => ?_⟩
  have h2 : BddDeriv k D (fun m : E => (t, m)) (ball m₀ δ) := by
    refine (bddDeriv_prodMk k t (‖m₀‖ + δ)).mono ?_ (fun m hm => ?_)
    · have := norm_le_norm_add_norm_sub' t t₀
      rw [mem_ball, dist_eq_norm] at ht
      rw [hD]; linarith
    · have := norm_le_norm_add_norm_sub' m m₀
      rw [mem_ball, dist_eq_norm] at hm
      rw [mem_ball_zero_iff]; linarith
  refine (BddDeriv.comp isOpen_ball isOpen_ball h1 h2 hD1 (by linarith) fun m hm => ?_).mono
    (le_max_right _ _) subset_rfl
  rw [← ball_prod_same]
  exact ⟨ht, hm⟩

/-- **Uniform constants on a compact set.** -/
theorem exists_uniform_const {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
    {P : X → ℝ → ℝ → Prop}
    (mono : ∀ x ρ ρ' C C', ρ' ≤ ρ → C ≤ C' → P x ρ C → P x ρ' C')
    (loc : ∀ x ∈ K, ∃ ρ > 0, ∃ C, ∀ᶠ x' in 𝓝[K] x, P x' ρ C) :
    ∃ ρ > 0, ∃ C, 1 ≤ C ∧ ∀ x ∈ K, P x ρ C := by
  refine hK.induction_on (p := fun S => ∃ ρ > 0, ∃ C, 1 ≤ C ∧ ∀ x ∈ S, P x ρ C) ?_ ?_ ?_ ?_
  · exact ⟨1, one_pos, 1, le_rfl, by simp⟩
  · rintro s t hst ⟨ρ, hρ, C, hC, h⟩
    exact ⟨ρ, hρ, C, hC, fun x hx => h x (hst hx)⟩
  · rintro s t ⟨ρ, hρ, C, hC, h⟩ ⟨ρ', hρ', C', hC', h'⟩
    refine ⟨min ρ ρ', by positivity, max C C', hC.trans (le_max_left _ _), ?_⟩
    rintro x (hx | hx)
    · exact mono x _ _ _ _ (min_le_left _ _) (le_max_left _ _) (h x hx)
    · exact mono x _ _ _ _ (min_le_right _ _) (le_max_right _ _) (h' x hx)
  · intro x hx
    obtain ⟨ρ, hρ, C, h⟩ := loc x hx
    refine ⟨_, h, ρ, hρ, max 1 C, le_max_left _ _, fun y hy => ?_⟩
    exact mono y _ _ _ _ le_rfl (le_max_right _ _) hy

/-- The same for finitely many statements. -/
theorem exists_uniform_const_finite {ι : Type*} [Finite ι] {P : ι → ℝ → ℝ → Prop}
    (mono : ∀ i ρ ρ' C C', ρ' ≤ ρ → C ≤ C' → P i ρ C → P i ρ' C')
    (h : ∀ i, ∃ ρ > 0, ∃ C, P i ρ C) : ∃ ρ > 0, ∃ C, 1 ≤ C ∧ ∀ i, P i ρ C := by
  let : TopologicalSpace ι := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  have := Fintype.ofFinite ι
  obtain ⟨ρ, hρ, C, hC, h1⟩ := exists_uniform_const (X := ι) (K := univ) finite_univ.isCompact mono
    (fun i _ => by
      obtain ⟨ρ, hρ, C, h2⟩ := h i
      exact ⟨ρ, hρ, C, by simpa [nhds_discrete] using h2⟩)
  exact ⟨ρ, hρ, C, hC, fun i => h1 i (mem_univ i)⟩

end ContactRigidity
