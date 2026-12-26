-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ContactRigidity.Local.Chain
public import ContactRigidity.Local.Link

/-!
# The end point of a long orbit

An orbit of length `k` that starts on the graph of the gradient of a potential `F` ends on the graph
of the gradient of the `k`-th potential, up to an error of size `(C₀ θ ^ M) ^ k`, where `C₀` depends
only on the model and `M` is as large as we like.
-/

@[expose] public section

open MvPolynomial Filter Topology
open scoped NNReal

namespace ContactRigidity

variable {ι : Type} [Fintype ι] [DecidableEq ι]

namespace LocalModel

/-- The constants of the exponential decay along orbits in the ball of radius `r`. -/
structure OrbitDecay (P : LocalModel ι) (θ C r : ℝ) : Prop where
  θ_pos : 0 < θ
  θ_lt : θ < 1
  one_le : 1 ≤ C
  r_pos : 0 < r
  r_le : r ≤ 1
  lip : ∀ s s' u : ι → ℝ, ‖s‖ ≤ 2 * r → ‖s'‖ ≤ 2 * r → ‖u‖ ≤ r →
      ‖P.du s u - P.du s' u‖ ≤ 1 * ‖s - s'‖
  pow : ∀ (k : ℕ) (x : ι → ℝ), ‖(P.Lam ^ k).mulVec x‖ ≤ C * θ ^ k * ‖x‖ ∧
      ‖(P.Lam.transpose ^ k).mulVec x‖ ≤ C * θ ^ k * ‖x‖
  orbit : ∀ (k : ℕ) (s u : ℕ → ι → ℝ), (∀ j ≤ k, ‖s j‖ ≤ r ∧ ‖u j‖ ≤ r) →
      (∀ j < k, P.VStep (s j) (u j) (s (j + 1)) (u (j + 1))) →
      ∀ j ≤ k, ‖u j‖ ≤ C * θ ^ (k - j) ∧ ‖s j‖ ≤ C * θ ^ j

/-- The rate and the constant depend only on the weights and on the linear part. -/
theorem exists_orbitDecay (w : ι → ℝ≥0) (Lam : Matrix ι ι ℝ) :
    ∃ θ C : ℝ, 0 < θ ∧ θ < 1 ∧ 1 ≤ C ∧ ∀ P : LocalModel ι, P.w = w → P.Lam = Lam →
      ∃ r, P.OrbitDecay θ C r := by
  obtain ⟨θ, C, h1, h2, h3, hP⟩ := exists_orbit_decay_uniform w Lam
  refine ⟨θ, C, h1, h2, h3, fun P hw hLam => ?_⟩
  obtain ⟨r₁, h4, h5, h6, h7⟩ := hP P hw hLam
  obtain ⟨L, hL, hlip⟩ := P.exists_lipschitz_both
  set r := min r₁ (1 / (2 * (L + 1))) with hr
  have hr0 : 0 < r := lt_min h4 (by positivity)
  have hr1 : r ≤ r₁ := min_le_left _ _
  have hrL : 2 * r * (L + 1) ≤ 1 := by
    have h8 : r ≤ 1 / (2 * (L + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h8
    linarith
  have h2r : 2 * r ≤ 1 := by nlinarith
  refine ⟨r, h1, h2, h3, hr0, hr1.trans h5, fun s s' u hs hs' hu => ?_, h6, fun k s u hsu hst =>
    h7 k s u (fun j hj => ⟨(hsu j hj).1.trans hr1, (hsu j hj).2.trans hr1⟩) hst⟩
  have hu2 : ‖u‖ ≤ 2 * r := hu.trans (by linarith)
  have h9 := (hlip (2 * r) s s' u u h2r hs hs' hu2 hu2).2
  rw [sub_self, norm_zero, mul_zero, add_zero] at h9
  refine h9.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  nlinarith

theorem Step.vStep {P : LocalModel ι} {a b : ℝ × (ι → ℝ) × (ι → ℝ)} (h : P.Step a b) :
    P.VStep a.2.1 a.2.2 b.2.1 b.2.2 :=
  ⟨funext h.1, funext h.2.1⟩

/-- The estimate for a fixed length `k`. -/
theorem orbit_estimate_fixed {P : LocalModel ι} {θ C r : ℝ} (hP : P.OrbitDecay θ C r)
    {g : MvPolynomial ι RSeq} {σ : ι → MvPolynomial ι RSeq} {κ : ℕ → ℝ} {M : ℕ}
    (hJ : JetSeq P g σ κ M) {R L K η p : ℝ} (hR : 1 ≤ R) (hL : 0 ≤ L)
    (hK : 1 ≤ K) (hη : 0 ≤ η)
    (hL' : ∀ s s' u : ι → ℝ, ‖s‖ ≤ R → ‖s'‖ ≤ R → ‖u‖ ≤ 1 →
      ‖P.dσ s u - P.dσ s' u‖ ≤ L * ‖u‖ * ‖s - s'‖ ∧
      |eval (Sum.elim s u) P.h - eval (Sum.elim s' u) P.h| ≤ L * ‖s - s'‖)
    {k : ℕ} (hκ : ∀ j ≤ k, κ j ≤ K) (hκR : ∀ j ≤ k, C * θ ^ j * κ j ≤ R)
    (ht : C * C * θ ^ k ≤ 1 / 2) (htη : K * (C * C * θ ^ k) ^ M ≤ η)
    (hp : C * C * θ ^ k ≤ p * θ)
    (hp1 : C * K * (p * L) ≤ 1 / 2) (hp2 : p * L * (R + 1) ≤ 1 / 2)
    {W : ℝ} (hW : 2 * C * W ≤ r)
    {c : ℕ → ℝ × (ι → ℝ) × (ι → ℝ)} (hstep : ∀ j < k, P.Step (c j) (c (j + 1)))
    (hc : ∀ j ≤ k, ‖(c j).2‖ ≤ r)
    (hW0 : ((C + 1) * (2 * C) + C + 1) ^ k * (‖(c 0).2.1 - gd g 0 (c 0).2.2‖ + η) ≤ W) :
    ‖(c k).2.1 - (P.Lam.transpose ^ k).mulVec (gd g k ((P.Lam ^ k).mulVec (c k).2.2))‖ ≤ W ∧
    |(c k).1 - (c k).2.2 ⬝ᵥ (c k).2.1 + gv g k ((P.Lam ^ k).mulVec (c k).2.2)| ≤
      |(c 0).1 - (c 0).2.2 ⬝ᵥ (c 0).2.1 + gv g 0 (c 0).2.2| +
      k * (K * ((2 * Fintype.card ι + Fintype.card ι * C + L + 1) * (2 * C) + 1) * W) := by
  set C₀ := (C + 1) * (2 * C) + C + 1 with hC₀
  set K₁ := K * ((2 * Fintype.card ι + Fintype.card ι * C + L + 1) * (2 * C) + 1) with hK₁
  have hC1 := hP.one_le
  have hC0 : 0 ≤ C := zero_le_one.trans hC1
  have hθ0 := hP.θ_pos.le
  have hC₀1 : 1 ≤ C₀ := by
    have : 0 ≤ (C + 1) * (2 * C) := by positivity
    linarith
  have hK₁0 : 0 ≤ K₁ := by positivity
  have hs : ∀ j ≤ k, ‖(c j).2.1‖ ≤ r := fun j hj => (norm_fst_le _).trans (hc j hj)
  have hu : ∀ j ≤ k, ‖(c j).2.2‖ ≤ r := fun j hj => (norm_snd_le _).trans (hc j hj)
  have hdec := hP.orbit k (fun j => (c j).2.1) (fun j => (c j).2.2)
    (fun j hj => ⟨hs j hj, hu j hj⟩) (fun j hj => (hstep j hj).vStep)
  have hθ1 : ∀ j : ℕ, θ ^ j ≤ 1 := fun j => pow_le_one₀ hθ0 hP.θ_lt.le
  have hΛ : ∀ (k : ℕ) (x : ι → ℝ), ‖(P.Lam ^ k).mulVec x‖ ≤ C * ‖x‖ ∧
      ‖(P.Lam.transpose ^ k).mulVec x‖ ≤ C * ‖x‖ := by
    intro k x
    have h1 : C * θ ^ k * ‖x‖ ≤ C * ‖x‖ :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC0 (hθ1 k)) (norm_nonneg _)
    exact ⟨(hP.pow k x).1.trans h1, (hP.pow k x).2.trans h1⟩
  have hY : ∀ j ≤ k, ‖(P.Lam ^ j).mulVec (c j).2.2‖ ≤ C * C * θ ^ k := by
    intro j hj
    calc _ ≤ C * θ ^ j * ‖(c j).2.2‖ := (hP.pow j _).1
      _ ≤ C * θ ^ j * (C * θ ^ (k - j)) :=
          mul_le_mul_of_nonneg_left (hdec j hj).1 (by positivity)
      _ = C * C * (θ ^ j * θ ^ (k - j)) := by ring
      _ = _ := by rw [← pow_add, Nat.add_sub_cancel' hj]
  let Er : ℕ → ℝ := fun j =>
    ‖(c j).2.1 - (P.Lam.transpose ^ j).mulVec (gd g j ((P.Lam ^ j).mulVec (c j).2.2))‖ + η
  let ζ : ℕ → ℝ := fun j =>
    (c j).1 - (c j).2.2 ⬝ᵥ (c j).2.1 + gv g j ((P.Lam ^ j).mulVec (c j).2.2)
  have hEr0 : Er 0 = ‖(c 0).2.1 - gd g 0 (c 0).2.2‖ + η := by simp [Er]
  have hζ0 : ζ 0 = (c 0).1 - (c 0).2.2 ⬝ᵥ (c 0).2.1 + gv g 0 (c 0).2.2 := by simp [ζ]
  have hEr0' : 0 ≤ Er 0 := by positivity
  have hWj : ∀ j ≤ k, C₀ ^ j * Er 0 ≤ W := fun j hj =>
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC₀1 hj) hEr0').trans (by rw [hEr0]; exact hW0)
  have hW1 : 0 ≤ W := (mul_nonneg (by positivity) hEr0').trans (hWj 0 (Nat.zero_le _))
  have key : ∀ j ≤ k, Er j ≤ C₀ ^ j * Er 0 ∧ |ζ j| ≤ |ζ 0| + j * (K₁ * W) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      obtain ⟨i1, i2⟩ := ih (by omega)
      have hErW : Er j ≤ W := i1.trans (hWj j (by omega))
      have hXt := hY (j + 1) hj
      have hap : C * θ ^ j * ‖(c (j + 1)).2.2‖ ≤ p := by
        have h1 : C * θ ^ j * ‖(c (j + 1)).2.2‖ ≤ C * θ ^ j * (C * θ ^ (k - (j + 1))) :=
          mul_le_mul_of_nonneg_left (hdec (j + 1) hj).1 (by positivity)
        have h2 : C * θ ^ j * (C * θ ^ (k - (j + 1))) * θ = C * C * θ ^ k := by
          have h3 : θ ^ k = θ ^ j * θ ^ (k - (j + 1)) * θ := by
            rw [← pow_add, ← pow_succ]; congr 1; omega
          rw [h3]; ring
        exact h1.trans (le_of_mul_le_mul_right (by rw [h2]; exact hp) hP.θ_pos)
      have hr1 := hP.r_le
      obtain ⟨o1, o2⟩ := P.one_step hJ hC1 zero_le_one hR hL hK hη hr1 hΛ hP.lip hL'
        (hκ j (by omega)) (hstep j hj).vStep (hs j (by omega)) ((hu j (by omega)).trans hr1)
        (hu (j + 1) hj) (fun x => (hP.pow j x).1) (by positivity) hap
        (hXt.trans (ht.trans (by norm_num))) ((hY j (by omega)).trans ht)
        ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hXt M)
          (zero_le_one.trans hK)).trans htη)
        (by
          refine ((hP.pow j _).2).trans (le_trans ?_ (hκR j (by omega)))
          exact mul_le_mul_of_nonneg_left
            ((hJ.bound j _ (hXt.trans (ht.trans (by norm_num)))).1) (by positivity))
        hp1 hp2 ((mul_le_mul_of_nonneg_left hErW (by positivity)).trans hW)
      constructor
      · calc Er (j + 1) ≤ C₀ * Er j := o1
          _ ≤ C₀ * (C₀ ^ j * Er 0) := mul_le_mul_of_nonneg_left i1 (by positivity)
          _ = _ := by ring
      · have h1 : ζ (j + 1) = ζ j + (((c (j + 1)).2.2 ⬝ᵥ (c (j + 1)).2.1
            - P.gen (c j).2.1 (c (j + 1)).2.2) - (c (j + 1)).2.2 ⬝ᵥ (c (j + 1)).2.1
            + gv g (j + 1) ((P.Lam ^ (j + 1)).mulVec (c (j + 1)).2.2)
            + (c j).2.2 ⬝ᵥ (c j).2.1 - gv g j ((P.Lam ^ j).mulVec (c j).2.2)) := by
          simp only [ζ, (hstep j hj).2.2]; ring
        rw [h1]
        refine (abs_add_le _ _).trans ?_
        have h2 := o2.trans (mul_le_mul_of_nonneg_left hErW hK₁0)
        push_cast
        linarith
  obtain ⟨k1, k2⟩ := key k le_rfl
  constructor
  · have := k1.trans (hWj k le_rfl)
    simp only [Er] at this
    linarith
  · rw [hζ0] at k2
    exact k2

/-- **The end point of a long orbit.** The loss `C₀` depends only on the constant of the decay. -/
theorem orbit_estimate {C : ℝ} (hC1 : 1 ≤ C) :
    ∃ C₀, 1 ≤ C₀ ∧ ∀ {P : LocalModel ι} {θ r : ℝ}, P.OrbitDecay θ C r →
      ∀ (M : ℕ), C₀ * θ ^ M < 1 → ∀ (g : MvPolynomial ι RSeq)
      (σ : ι → MvPolynomial ι RSeq) (D : ℝ) (n : ℕ), 1 ≤ D →
      JetSeq P g σ (fun k => D * (1 + (k : ℝ)) ^ n) M → ∀ A, 0 ≤ A →
      ∃ (D' : ℝ) (n' : ℕ), 0 ≤ D' ∧ ∀ᶠ k : ℕ in atTop, ∀ c : ℕ → ℝ × (ι → ℝ) × (ι → ℝ),
        (∀ j < k, P.Step (c j) (c (j + 1))) → (∀ j ≤ k, ‖(c j).2‖ ≤ r) →
        ‖(c 0).2.1 - gd g 0 (c 0).2.2‖ ≤ A * (C * C * θ ^ k) ^ M →
        |(c 0).1 - (c 0).2.2 ⬝ᵥ (c 0).2.1 + gv g 0 (c 0).2.2| ≤ A * (C * C * θ ^ k) ^ M →
        ‖(c k).2.1 - (P.Lam.transpose ^ k).mulVec (gd g k ((P.Lam ^ k).mulVec (c k).2.2))‖ ≤
          D' * (1 + (k : ℝ)) ^ n' * (C₀ * θ ^ M) ^ k ∧
        |(c k).1 - (c k).2.2 ⬝ᵥ (c k).2.1 + gv g k ((P.Lam ^ k).mulVec (c k).2.2)| ≤
          D' * (1 + (k : ℝ)) ^ n' * (C₀ * θ ^ M) ^ k := by
  have hC0 : 0 ≤ C := zero_le_one.trans hC1
  set C₀ := (C + 1) * (2 * C) + C + 1 with hC₀
  have hC₀1 : 1 ≤ C₀ := by
    have : 0 ≤ (C + 1) * (2 * C) := by positivity
    linarith
  refine ⟨C₀, hC₀1, fun {P θ r} hP M hM g σ D n hD hJ A hA => ?_⟩
  have hθ0 := hP.θ_pos.le
  have hθ1 := hP.θ_lt
  have hD0 : 0 ≤ D := zero_le_one.trans hD
  obtain ⟨B₀, hB₀, hB⟩ := exists_growth_mul_pow_le D n hθ0 hθ1
  set R := 1 + C * B₀ with hR
  have hR1 : 1 ≤ R := le_add_of_nonneg_right (by positivity)
  obtain ⟨L, hL, hlip⟩ := P.exists_lipschitz R hR1
  have hM0 : 0 ≤ C₀ * θ ^ M := by positivity
  set A' := (A + 1) * D * (C * C) ^ M with hA'
  have hA'0 : 0 ≤ A' := by positivity
  set N₁ : ℝ := (2 * Fintype.card ι + Fintype.card ι * C + L + 1) * (2 * C) + 1 with hN₁
  have hN₁0 : 0 ≤ N₁ := by positivity
  -- the conditions that hold for large `k`
  have t1 : Tendsto (fun k : ℕ => C * C * θ ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_growth_mul_pow (C * C) 0 hθ0 hθ1)
  have t2 : Tendsto (fun k : ℕ => (C * D * (C * C * θ⁻¹) * L) * (1 + (k : ℝ)) ^ n * θ ^ k) atTop
      (𝓝 0) := tendsto_growth_mul_pow _ n hθ0 hθ1
  have t3 : Tendsto (fun k : ℕ => (C * C * θ⁻¹ * L * (R + 1)) * (1 + (k : ℝ)) ^ 0 * θ ^ k) atTop
      (𝓝 0) := tendsto_growth_mul_pow _ 0 hθ0 hθ1
  have t4 : Tendsto (fun k : ℕ => (2 * C * A') * (1 + (k : ℝ)) ^ n * (C₀ * θ ^ M) ^ k) atTop
      (𝓝 0) := tendsto_growth_mul_pow _ n hM0 hM
  refine ⟨A' + A' * (D * N₁), n + (n + 1), by positivity, ?_⟩
  filter_upwards [t1.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2),
    t2.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2),
    t3.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2),
    t4.eventually_le_const hP.r_pos] with k h1 h2 h3 h4 c hstep hc hs0 hz0
  set x : ℝ := 1 + (k : ℝ) with hx
  have hx1 : 1 ≤ x := le_add_of_nonneg_right (Nat.cast_nonneg k)
  have hx0 : 0 ≤ x := zero_le_one.trans hx1
  set K := D * x ^ n with hK
  have hK1 : 1 ≤ K := one_le_growth hD n k
  set t := C * C * θ ^ k with ht
  have ht0 : 0 ≤ t := by positivity
  set W := A' * x ^ n * (C₀ * θ ^ M) ^ k with hW
  have htM : t ^ M = (C * C) ^ M * (θ ^ M) ^ k := by
    rw [ht, mul_pow, ← pow_mul, ← pow_mul, mul_comm k M]
  have hW2 : W = C₀ ^ k * ((A + 1) * K * t ^ M) := by
    rw [hW, htM, hA', hK, mul_pow C₀]; ring
  have hW0 : 0 ≤ W := by positivity
  have hAt : A * t ^ M ≤ W := by
    rw [hW2]
    have e1 : A * t ^ M ≤ (A + 1) * K * t ^ M := by
      have : A ≤ (A + 1) * K := by nlinarith
      exact mul_le_mul_of_nonneg_right this (by positivity)
    exact e1.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hC₀1))
  obtain ⟨e1, e2⟩ := orbit_estimate_fixed hP hJ (R := R) (L := L) (K := K)
    (η := K * t ^ M) (p := C * C * θ⁻¹ * θ ^ k) hR1 hL hK1 (by positivity)
    (fun s s' u hs hs' hu => ⟨(hlip s s' u hs hs' hu).1, (hlip s s' u hs hs' hu).2.2⟩)
    (k := k) (fun j hj => growth_mono_index n hD0 hj)
    (fun j _ => by
      have := mul_le_mul_of_nonneg_left (hB j) hC0
      calc C * θ ^ j * (D * (1 + (j : ℝ)) ^ n) = C * (D * (1 + (j : ℝ)) ^ n * θ ^ j) := by ring
        _ ≤ C * B₀ := this
        _ ≤ R := by rw [hR]; linarith)
    h1 le_rfl (le_of_eq (by have := hP.θ_pos.ne'; field_simp))
    (by calc _ = (C * D * (C * C * θ⁻¹) * L) * x ^ n * θ ^ k := by rw [hK]; ring
          _ ≤ _ := h2)
    (by calc _ = (C * C * θ⁻¹ * L * (R + 1)) * x ^ 0 * θ ^ k := by ring
          _ ≤ _ := h3)
    (W := W) (by calc _ = (2 * C * A') * x ^ n * (C₀ * θ ^ M) ^ k := by rw [hW]; ring
                   _ ≤ _ := h4)
    hstep hc (by
      rw [hW2]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have : A * t ^ M ≤ A * K * t ^ M :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hA hK1) (by positivity)
      calc _ ≤ A * t ^ M + K * t ^ M := add_le_add hs0 le_rfl
        _ ≤ A * K * t ^ M + K * t ^ M := by linarith
        _ = _ := by ring)
  have hxn : x ^ n ≤ x ^ (n + (n + 1)) := pow_le_pow_right₀ hx1 (by omega)
  have hP0 : 0 ≤ (C₀ * θ ^ M) ^ k := by positivity
  have f1 : W ≤ A' * x ^ (n + (n + 1)) * (C₀ * θ ^ M) ^ k := by
    rw [hW]; gcongr
  have f2 : (k : ℝ) * (K * N₁ * W) ≤ A' * (D * N₁) * x ^ (n + (n + 1)) * (C₀ * θ ^ M) ^ k := by
    have g1 : (k : ℝ) ≤ x := by rw [hx]; linarith
    calc (k : ℝ) * (K * N₁ * W) ≤ x * (K * N₁ * W) :=
          mul_le_mul_of_nonneg_right g1 (by positivity)
      _ = _ := by rw [hK, hW]; ring
  have f3 : 0 ≤ A' * (D * N₁) * x ^ (n + (n + 1)) * (C₀ * θ ^ M) ^ k := by positivity
  have f4 : (A' + A' * (D * N₁)) * x ^ (n + (n + 1)) * (C₀ * θ ^ M) ^ k =
      A' * x ^ (n + (n + 1)) * (C₀ * θ ^ M) ^ k +
      A' * (D * N₁) * x ^ (n + (n + 1)) * (C₀ * θ ^ M) ^ k := by ring
  rw [f4]
  constructor
  · linarith
  · refine e2.trans ?_
    have g2 := hz0.trans hAt
    linarith

end LocalModel

end ContactRigidity
