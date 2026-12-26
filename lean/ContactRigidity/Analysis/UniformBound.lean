-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# Derivative bounds along a finite cycle of plaques

If `H x = B x ∘ H (σ x) ∘ A x` on the unit ball, `A x` contracts strongly and `B x` expands by a
factor that is beaten by the `k`-th power of the contraction, then the `k`-th derivatives of all
`H x` are bounded by one, whatever finite bound they had before.
-/

@[expose] public section

open Metric Set Filter Topology
open scoped Nat

namespace ContactRigidity

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Taylor's formula with a crude remainder for a sequence of functions, each the derivative of the
one before. -/
theorem taylor_family_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {r M : ℝ}
    (hr : 0 ≤ r) (hM : 0 ≤ M) (p : ℕ) (g : ℕ → ℝ → F)
    (hg : ∀ j < p, ∀ t ∈ Icc 0 r, HasDerivWithinAt (g j) (g (j + 1) t) (Icc 0 r) t)
    (hb : ∀ t ∈ Icc 0 r, ‖g p t‖ ≤ M) :
    ∀ t ∈ Icc 0 r, ‖g 0 t - ∑ l ∈ Finset.range p, (t ^ l / (l ! : ℝ)) • g l 0‖ ≤ M * r ^ p := by
  induction p generalizing g with
  | zero => intro t ht; simpa using hb t ht
  | succ p ih =>
    intro t ht
    have h1 := ih (fun j => g (j + 1)) (fun j hj => hg (j + 1) (by omega)) hb
    have h2 : ∀ t ∈ Icc 0 r, HasDerivWithinAt
        (fun t => g 0 t - ∑ l ∈ Finset.range (p + 1), (t ^ l / (l ! : ℝ)) • g l 0)
        (g 1 t - ∑ l ∈ Finset.range p, (t ^ l / (l ! : ℝ)) • g (l + 1) 0) (Icc 0 r) t := by
      intro t ht
      refine (hg 0 (by omega) t ht).sub ?_
      simp only [Finset.sum_range_succ', pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
        one_smul]
      refine HasDerivWithinAt.add_const _ (HasDerivWithinAt.fun_sum fun l _ => ?_)
      refine HasDerivWithinAt.smul_const ?_ _
      have h3 := ((hasDerivAt_pow (l + 1) t).div_const ((l + 1)! : ℝ)).hasDerivWithinAt
        (s := Icc 0 r)
      convert h3 using 1
      have h4 : ((l : ℝ) + 1) ≠ 0 := by positivity
      have h5 : (l ! : ℝ) ≠ 0 := by positivity
      rw [Nat.factorial_succ]
      push_cast
      field_simp
    have h3 := norm_image_sub_le_of_norm_deriv_le_segment' h2
      (fun t ht => h1 t (Ico_subset_Icc_self ht)) t ht
    have h4 : ∑ l ∈ Finset.range (p + 1), ((0 : ℝ) ^ l / (l ! : ℝ)) • g l 0 = g 0 0 := by
      rw [Finset.sum_range_succ']
      simp
    rw [h4, sub_self, sub_zero, sub_zero] at h3
    refine h3.trans ?_
    rw [pow_succ, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left ht.2 (by positivity)

/-- The first derivative at the end point of an interval of length `r` is controlled by the size of
the function and by the size of the derivative of order `p`. -/
theorem exists_first_derivative_const (p : ℕ) (hp : 1 ≤ p) : ∃ W : ℝ, 1 ≤ W ∧
    ∀ (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] (r a M : ℝ), 0 < r → 0 ≤ a → 0 ≤ M →
      ∀ g : ℕ → ℝ → F,
      (∀ j < p, ∀ t ∈ Icc 0 r, HasDerivWithinAt (g j) (g (j + 1) t) (Icc 0 r) t) →
      (∀ t ∈ Icc 0 r, ‖g 0 t‖ ≤ a) → (∀ t ∈ Icc 0 r, ‖g p t‖ ≤ M) →
      ‖g 1 0‖ ≤ W * (a / r + M * r ^ (p - 1)) := by
  rcases Nat.lt_or_ge 1 p with hp1 | hp1
  swap
  · obtain rfl : p = 1 := by omega
    refine ⟨1, le_rfl, fun F _ _ r a M hr ha hM g _ _ h2 => ?_⟩
    have h3 := h2 0 ⟨le_rfl, hr.le⟩
    have h4 : 0 ≤ a / r := by positivity
    simp only [Nat.sub_self, pow_zero, mul_one, one_mul]
    linarith
  let x : Fin p → ℝ := fun j => (j : ℝ) / p
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hx : Function.Injective x := by
    intro i j hij
    have h1 : (i : ℝ) = j := by
      have h2 : (i : ℝ) / p = (j : ℝ) / p := hij
      field_simp at h2
      exact h2
    exact Fin.ext (by exact_mod_cast h1)
  let V : Matrix (Fin p) (Fin p) ℝ := Matrix.vandermonde x
  have hV : IsUnit V.det := isUnit_iff_ne_zero.2 (Matrix.det_vandermonde_ne_zero_iff.2 hx)
  let one : Fin p := ⟨1, hp1⟩
  let W : ℝ := 1 + ∑ j, |V⁻¹ one j|
  have hW : 1 ≤ W := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  refine ⟨W, hW, fun F _ _ r a M hr ha hM g h1 h2 h3 => ?_⟩
  have h4 := taylor_family_le hr.le hM p g h1 h3
  let c : Fin p → F := fun l => (r ^ (l : ℕ) / ((l : ℕ)! : ℝ)) • g l 0
  have h5 : ∀ j, ‖∑ l, V j l • c l‖ ≤ a + M * r ^ p := by
    intro j
    have hj : x j * r ∈ Icc 0 r := by
      have h6 : 0 ≤ x j := by positivity
      have h7 : x j ≤ 1 := by
        rw [div_le_one hp0]
        exact_mod_cast j.2.le
      exact ⟨by positivity, by nlinarith⟩
    have h6 : ∑ l, V j l • c l =
        ∑ l ∈ Finset.range p, ((x j * r) ^ l / (l ! : ℝ)) • g l 0 := by
      rw [← Fin.sum_univ_eq_sum_range (fun l => ((x j * r) ^ l / (l ! : ℝ)) • g l 0)]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [V, c, Matrix.vandermonde_apply, smul_smul, mul_pow]
      congr 1
      ring
    rw [h6]
    have h7 := h4 _ hj
    have h8 := h2 _ hj
    calc _ = ‖g 0 (x j * r) - (g 0 (x j * r) -
          ∑ l ∈ Finset.range p, ((x j * r) ^ l / (l ! : ℝ)) • g l 0)‖ := by rw [sub_sub_cancel]
      _ ≤ _ := (norm_sub_le _ _).trans (add_le_add h8 h7)
  have h6 : c one = ∑ j, V⁻¹ one j • ∑ l, V j l • c l := by
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul]
    have h7 : ∀ l, ∑ j, V⁻¹ one j * V j l = (1 : Matrix (Fin p) (Fin p) ℝ) one l := fun l => by
      rw [← Matrix.nonsing_inv_mul V hV, Matrix.mul_apply]
    simp only [h7, Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  have h7 : ‖c one‖ ≤ W * (a + M * r ^ p) := by
    rw [h6]
    have h8 : 0 ≤ a + M * r ^ p := by positivity
    calc ‖∑ j, V⁻¹ one j • ∑ l, V j l • c l‖ ≤ ∑ j, |V⁻¹ one j| * (a + M * r ^ p) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (h5 j) (abs_nonneg _)
      _ = (∑ j, |V⁻¹ one j|) * (a + M * r ^ p) := by rw [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) h8
  have h8 : ‖c one‖ = r * ‖g 1 0‖ := by
    simp [c, one, norm_smul, abs_of_pos hr]
  rw [h8] at h7
  have h9 : W * (a / r + M * r ^ (p - 1)) = W * (a + M * r ^ p) / r := by
    have h10 : r ^ p = r ^ (p - 1) * r := by rw [← pow_succ]; congr 1; omega
    rw [h10]
    field_simp
  rw [h9, le_div_iff₀ hr]
  linarith

/-- One more derivative, on a slightly smaller ball. -/
theorem exists_interpolation_step (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ) (hk : 1 ≤ k) (i : ℕ) (hik : i ≤ k) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (f : E → F) (s : E) (R : ℝ), 1 ≤ R → ContDiffOn ℝ k f (ball s (1 / 2)) →
      (∀ y ∈ ball s (1 / 2), ‖f y‖ ≤ 1) →
      (∀ y ∈ ball s (1 / 2), ‖iteratedFDeriv ℝ k f y‖ ≤ R ^ k) →
      ∀ y ∈ ball s (1 / 2 - i / (4 * k)), ‖iteratedFDeriv ℝ i f y‖ ≤ C * R ^ i := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  induction i with
  | zero =>
    refine ⟨1, le_rfl, fun f s R _ _ h1 _ y hy => ?_⟩
    simpa using h1 y (by simpa using hy)
  | succ i ih =>
    obtain ⟨C, hC, ih⟩ := ih (by omega)
    obtain ⟨W, hW, hW'⟩ := exists_first_derivative_const (k - i) (by omega)
    refine ⟨W * (4 * k * C + 1), ?_, fun f s R hR hf h1 h2 y hy => ?_⟩
    · have h3 : (1 : ℝ) ≤ 4 * k * C + 1 := by
        have : 0 ≤ 4 * (k : ℝ) * C := by positivity
        linarith
      nlinarith
    have hR0 : 0 < R := by linarith
    set r : ℝ := 1 / (4 * k * R) with hr
    have hr0 : 0 < r := by positivity
    have hrk : r ≤ 1 / (4 * k) := by
      rw [hr]
      exact one_div_le_one_div_of_le (by positivity) (le_mul_of_one_le_right (by positivity) hR)
    have hrR : r ≤ 1 / R := by
      rw [hr]
      refine one_div_le_one_div_of_le hR0 (le_mul_of_one_le_left hR0.le ?_)
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    have hsub : ∀ v : E, ‖v‖ = 1 → ∀ t ∈ Icc 0 r, y + t • v ∈ ball s (1 / 2 - i / (4 * k)) := by
      intro v hv t ht
      rw [mem_ball, dist_eq_norm] at hy ⊢
      push_cast at hy
      have h3 : ‖t • v‖ ≤ 1 / (4 * k) := by
        rw [norm_smul, hv, mul_one, Real.norm_of_nonneg ht.1]
        exact ht.2.trans hrk
      calc ‖y + t • v - s‖ = ‖(y - s) + t • v‖ := by congr 1; abel
        _ ≤ ‖y - s‖ + ‖t • v‖ := norm_add_le _ _
        _ < _ := by
          have h4 : ((i : ℝ) + 1) / (4 * k) = i / (4 * k) + 1 / (4 * k) := by ring
          rw [h4] at hy
          linarith
    have hball : ball s (1 / 2 - (i : ℝ) / (4 * k)) ⊆ ball s (1 / 2) :=
      ball_subset_ball (sub_le_self _ (by positivity))
    rw [← norm_fderiv_iteratedFDeriv]
    refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun v hv => ?_
    refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m => ?_
    -- the derivatives along the line, with `m` in the first slots and `v` in the later ones
    let ms : (j : ℕ) → Fin (i + j) → E := fun j =>
      Nat.rec (motive := fun j => Fin (i + j) → E) m (fun j w => Fin.cons v w) j
    have hms : ∀ j, ∏ l, ‖ms j l‖ = ∏ l, ‖m l‖ := by
      intro j
      induction j with
      | zero => rfl
      | succ j ihj =>
        rw [← ihj]
        exact (Fin.prod_univ_succ _).trans (by simp [ms, hv])
    let g : ℕ → ℝ → F := fun j t => iteratedFDeriv ℝ (i + j) f (y + t • v) (ms j)
    have hg : ∀ j < k - i, ∀ t ∈ Icc 0 r,
        HasDerivWithinAt (g j) (g (j + 1) t) (Icc 0 r) t := by
      intro j hj t ht
      have h3 : ContDiffAt ℝ k f (y + t • v) :=
        hf.contDiffAt (isOpen_ball.mem_nhds (hball (hsub v hv t ht)))
      have h4 : HasFDerivAt (iteratedFDeriv ℝ (i + j) f)
          (fderiv ℝ (iteratedFDeriv ℝ (i + j) f) (y + t • v)) (y + t • v) :=
        (h3.differentiableAt_iteratedFDeriv (by exact_mod_cast (by omega : i + j < k))).hasFDerivAt
      have h5 : HasDerivAt (fun t : ℝ => y + t • v) v t := by
        simpa using ((hasDerivAt_id t).smul_const v).const_add y
      have h6 := h4.comp_hasDerivAt t h5
      have h7 := ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin (i + j) => E) F
        (ms j)).hasFDerivAt).comp_hasDerivAt t h6
      exact h7.hasDerivWithinAt
    have h3 := hW' F r (C * R ^ i * ∏ l, ‖m l‖) (R ^ k * ∏ l, ‖m l‖) hr0 (by positivity)
      (by positivity) g hg
      (fun t ht => by
        refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
        rw [hms 0]
        exact mul_le_mul_of_nonneg_right (ih f s R hR hf h1 h2 _ (hsub v hv t ht))
          (by positivity))
      (fun t ht => by
        refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
        rw [hms (k - i)]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [show i + (k - i) = k by omega]
        exact h2 _ (hball (hsub v hv t ht)))
    have h4 : g 1 0 = (fderiv ℝ (iteratedFDeriv ℝ i f) y) v m := by
      simp only [g, zero_smul, add_zero]
      rfl
    rw [h4] at h3
    refine h3.trans ?_
    have h5 : R ^ k * r ^ (k - i - 1) ≤ R ^ (i + 1) := by
      calc R ^ k * r ^ (k - i - 1) ≤ R ^ k * (1 / R) ^ (k - i - 1) := by gcongr
        _ = R ^ (i + 1) := by
          have h6 : R ^ k = R ^ (i + 1) * R ^ (k - i - 1) := by rw [← pow_add]; congr 1; omega
          rw [h6, mul_assoc, ← mul_pow, mul_one_div_cancel hR0.ne', one_pow, mul_one]
    have h6 : C * R ^ i / r = 4 * k * C * R ^ (i + 1) := by
      rw [hr, pow_succ]
      field_simp
    calc W * (C * R ^ i * (∏ l, ‖m l‖) / r + R ^ k * (∏ l, ‖m l‖) * r ^ (k - i - 1))
        = W * (C * R ^ i / r + R ^ k * r ^ (k - i - 1)) * ∏ l, ‖m l‖ := by ring
      _ ≤ W * (4 * k * C * R ^ (i + 1) + R ^ (i + 1)) * ∏ l, ‖m l‖ := by
          rw [h6]
          gcongr
      _ = _ := by ring

/-- Interior interpolation: a function bounded by one on a ball of radius `1 / 2`, whose `k`-th
derivative is at most `M` there, has intermediate derivatives of the expected size at the centre. -/
theorem exists_interpolation (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (f : E → F) (s : E) (M : ℝ), 0 ≤ M → ContDiffOn ℝ k f (ball s (1 / 2)) →
      (∀ y ∈ ball s (1 / 2), ‖f y‖ ≤ 1) →
      (∀ y ∈ ball s (1 / 2), ‖iteratedFDeriv ℝ k f y‖ ≤ M) →
      ∀ i, 1 ≤ i → i ≤ k → ‖iteratedFDeriv ℝ i f s‖ ≤ (C * (1 + M) ^ (1 / (k : ℝ))) ^ i := by
  choose! C hC hC' using fun i (hi : i ≤ k) => exists_interpolation_step E F k hk i hi
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hC0 : ∀ i ∈ Finset.range (k + 1), 0 ≤ C i := fun i hi =>
    zero_le_one.trans (hC i (by simpa [Nat.lt_succ_iff] using hi))
  refine ⟨∑ i ∈ Finset.range (k + 1), C i, ?_, fun f s M hM hf h1 h2 i hi hik => ?_⟩
  · exact (hC 0 (by omega)).trans (Finset.single_le_sum hC0 (by simp))
  · set R : ℝ := (1 + M) ^ (1 / (k : ℝ)) with hR
    have hR1 : 1 ≤ R := Real.one_le_rpow (by linarith) (by positivity)
    have hRk : R ^ k = 1 + M := by
      rw [hR, one_div]
      exact Real.rpow_inv_natCast_pow (by linarith) (by omega)
    have h3 := hC' i hik f s R hR1 hf h1 (fun y hy => (h2 y hy).trans (by rw [hRk]; linarith)) s
      (mem_ball_self (by
        have h4 : (i : ℝ) / (4 * k) ≤ 1 / 4 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          have : (i : ℝ) ≤ k := by exact_mod_cast hik
          linarith
        linarith))
    refine h3.trans ?_
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h4 : C i ≤ ∑ i ∈ Finset.range (k + 1), C i :=
      Finset.single_le_sum hC0 (by simpa [Nat.lt_succ_iff] using hik)
    have h5 : 1 ≤ ∑ i ∈ Finset.range (k + 1), C i := (hC i hik).trans h4
    exact h4.trans (le_self_pow₀ h5 (by omega))

/-- The derivative of order `k` along one turn: contraction by `a`, a map whose derivatives grow
like `Q ^ i`, and a map with derivatives at most `b`. -/
theorem norm_iteratedFDeriv_turn_le {k : ℕ} (_hk : 1 ≤ k) {Q a b : ℝ} (hQ : 1 ≤ Q) (ha : 0 ≤ a)
    (_hb : 0 ≤ b) {f : E → F} {A : E → E} {B : F → F}
    (hf : ContDiffOn ℝ k f (ball 0 1)) (hf0 : ∀ s ∈ ball (0 : E) 1, ‖f s‖ ≤ 1)
    (hA : ContDiffOn ℝ k A (ball 0 1)) (hA0 : ∀ s ∈ ball (0 : E) 1, ‖A s‖ < 1 / 2)
    (hA1 : ∀ i, 1 ≤ i → i ≤ k → ∀ s ∈ ball (0 : E) 1, ‖iteratedFDeriv ℝ i A s‖ ≤ a ^ i)
    (hB : ContDiffOn ℝ k B (ball 0 2))
    (hB1 : ∀ i ≤ k, ∀ y ∈ closedBall (0 : F) 1, ‖iteratedFDeriv ℝ i B y‖ ≤ b)
    {s : E} (hs : s ∈ ball (0 : E) 1)
    (hQi : ∀ i, 1 ≤ i → i ≤ k → ‖iteratedFDeriv ℝ i f (A s)‖ ≤ Q ^ i) :
    ‖iteratedFDeriv ℝ k (B ∘ f ∘ A) s‖ ≤ k ! * b * (k ! * (Q * a)) ^ k := by
  have hQ0 : 0 < Q := by linarith
  let L : E →L[ℝ] E := Q⁻¹ • ContinuousLinearMap.id ℝ E
  have hL : ‖L‖ ≤ Q⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    simp [L, norm_smul, abs_of_pos hQ0]
  have hAball : ∀ s ∈ ball (0 : E) 1, A s ∈ ball (0 : E) 1 := fun s hs => by
    rw [mem_ball_zero_iff]; linarith [hA0 s hs]
  have hopen : IsOpen (L ⁻¹' ball (0 : E) 1) := isOpen_ball.preimage L.continuous
  have hLA : ∀ t, L (Q • A t) = A t := fun t => by
    simp [L, smul_smul, mul_inv_cancel₀ hQ0.ne']
  have heq : (f ∘ L) ∘ (fun t => Q • A t) = f ∘ A := by
    ext t
    simp only [Function.comp_apply, hLA]
  have hmaps : MapsTo (fun t => Q • A t) (ball (0 : E) 1) (L ⁻¹' ball (0 : E) 1) := fun t ht => by
    rw [mem_preimage, hLA]; exact hAball t ht
  have hin : ∀ n ≤ k, ‖iteratedFDerivWithin ℝ n (f ∘ A) (ball 0 1) s‖ ≤ n ! * 1 * (Q * a) ^ n := by
    intro n hn
    rw [← heq]
    refine norm_iteratedFDerivWithin_comp_le (N := k) (hf.comp L.contDiff.contDiffOn fun t ht => ht)
      (hA.const_smul Q) (by exact_mod_cast hn) hopen.uniqueDiffOn isOpen_ball.uniqueDiffOn hmaps hs
      (fun i hi => ?_) fun i hi hin => ?_
    · rw [L.iteratedFDerivWithin_comp_right hf isOpen_ball.uniqueDiffOn hopen.uniqueDiffOn
        (hmaps hs) (by exact_mod_cast hi.trans hn), hLA,
        iteratedFDerivWithin_of_isOpen i isOpen_ball (hAball s hs)]
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · simpa using hf0 _ (hAball s hs)
      · calc _ ≤ Q ^ i * Q⁻¹ ^ i := by
              gcongr
              exact hQi i hi0 (hi.trans hn)
          _ = 1 := by rw [← mul_pow, mul_inv_cancel₀ hQ0.ne', one_pow]
    · rw [iteratedFDerivWithin_of_isOpen i isOpen_ball hs]
      have h1 : iteratedFDeriv ℝ i (fun t => Q • A t) s = Q • iteratedFDeriv ℝ i A s :=
        iteratedFDeriv_const_smul_apply
          ((hA.contDiffAt (isOpen_ball.mem_nhds hs)).of_le (by exact_mod_cast hin.trans hn))
      rw [h1, norm_smul, Real.norm_of_nonneg hQ0.le, mul_pow]
      exact mul_le_mul (le_self_pow₀ hQ (by omega)) (hA1 i hi (hin.trans hn) s hs)
        (norm_nonneg _) (by positivity)
  have hGmaps : MapsTo (f ∘ A) (ball (0 : E) 1) (ball (0 : F) 2) := fun t ht => by
    rw [mem_ball_zero_iff]
    exact (hf0 _ (hAball t ht)).trans_lt (by norm_num)
  rw [← iteratedFDerivWithin_of_isOpen k isOpen_ball hs]
  refine norm_iteratedFDerivWithin_comp_le (N := k) hB (hf.comp hA hAball) le_rfl
    isOpen_ball.uniqueDiffOn isOpen_ball.uniqueDiffOn hGmaps hs (fun i hi => ?_) fun i hi hik => ?_
  · rw [iteratedFDerivWithin_of_isOpen i isOpen_ball (hGmaps hs)]
    exact hB1 i hi _ (mem_closedBall_zero_iff.2 (hf0 _ (hAball s hs)))
  · refine (hin i hik).trans ?_
    rw [mul_one, mul_pow (k ! : ℝ)]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (mul_nonneg hQ0.le ha) i)
    have h1 : (i ! : ℝ) ≤ k ! := by exact_mod_cast Nat.factorial_le hik
    have h2 : (1 : ℝ) ≤ k ! := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero k)
    exact h1.trans (le_self_pow₀ h2 (by omega))

/-- The bound that does not depend on the cycle. -/
theorem exists_time_uniform_bound (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ) (hk : 1 ≤ k) (lam Lam C₀ : ℝ) (hlam : 0 < lam)
    (hC₀ : 1 ≤ C₀) (hgap : Lam < k * lam) :
    ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T, T₀ ≤ T → ∀ (X : Type) [Finite X] (σ : X → X) (H : X → E → F)
      (A : X → E → E) (B : X → F → F),
      (∀ x, ContDiffOn ℝ k (H x) (ball 0 1)) → (∀ x, ∀ s ∈ ball (0 : E) 1, ‖H x s‖ ≤ 1) →
      (∀ x, ∃ M, ∀ s ∈ ball (0 : E) 1, ‖iteratedFDeriv ℝ k (H x) s‖ ≤ M) →
      (∀ x, ContDiffOn ℝ k (A x) (ball 0 1)) → (∀ x, ∀ s ∈ ball (0 : E) 1, ‖A x s‖ < 1 / 2) →
      (∀ x, ∀ s ∈ ball (0 : E) 1, ‖iteratedFDeriv ℝ 1 (A x) s‖ ≤ C₀ * Real.exp (-(lam * T))) →
      (∀ x i, 2 ≤ i → i ≤ k → ∀ s ∈ ball (0 : E) 1,
        ‖iteratedFDeriv ℝ i (A x) s‖ ≤ (C₀ * Real.exp (-(lam * T))) ^ k) →
      (∀ x, ContDiffOn ℝ k (B x) (ball 0 2)) →
      (∀ x i, i ≤ k → ∀ y ∈ closedBall (0 : F) 1,
        ‖iteratedFDeriv ℝ i (B x) y‖ ≤ C₀ * Real.exp (Lam * T)) →
      (∀ x, ∀ s ∈ ball (0 : E) 1, H x s = B x (H (σ x) (A x s))) →
      ∀ x, ∀ s ∈ ball (0 : E) 1, ‖iteratedFDeriv ℝ k (H x) s‖ ≤ 1 := by
  obtain ⟨C, hC, hint⟩ := exists_interpolation E F k hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  -- the two conditions on the time
  have hlin : Tendsto (fun T : ℝ => -(lam * T)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hlam)
  have h1 : Tendsto (fun T : ℝ => C₀ * Real.exp (-(lam * T))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp hlin).const_mul C₀
  have hlin2 : Tendsto (fun T : ℝ => -((k * lam - Lam) * T)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop (sub_pos.2 hgap))
  have h2 : Tendsto (fun T : ℝ => (k ! * C₀ * (k ! * (C * C₀)) ^ k) *
      Real.exp (-((k * lam - Lam) * T))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp hlin2).const_mul (k ! * C₀ * (k ! * (C * C₀)) ^ k)
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1
    ((h1.eventually_lt_const zero_lt_one).and (h2.eventually_lt_const (half_pos zero_lt_one)))
  refine ⟨max T₁ 1, by positivity, fun T hT X _ σ H A B hH hH0 hHM hA hA0 hA1 hA2 hB hB1 heq => ?_⟩
  obtain ⟨ha1, hsmall⟩ := hT₁ T ((le_max_left _ _).trans hT)
  set a : ℝ := C₀ * Real.exp (-(lam * T)) with ha
  set b : ℝ := C₀ * Real.exp (Lam * T) with hb
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := by positivity
  have hsmall' : k ! * b * (k ! * (C * a)) ^ k ≤ 1 / 2 := by
    refine le_trans (le_of_eq ?_) hsmall.le
    have h3 : Real.exp (-((k * lam - Lam) * T)) =
        Real.exp (Lam * T) * Real.exp (-(lam * T)) ^ k := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add]
      congr 1
      ring
    rw [h3, ha, hb]
    ring
  have hAi : ∀ x i, 1 ≤ i → i ≤ k → ∀ s ∈ ball (0 : E) 1,
      ‖iteratedFDeriv ℝ i (A x) s‖ ≤ a ^ i := by
    intro x i hi hik s hs
    rcases Nat.lt_or_ge 1 i with hi1 | hi1
    · exact (hA2 x i hi1 hik s hs).trans (pow_le_pow_of_le_one ha0 ha1.le hik)
    · obtain rfl : i = 1 := by omega
      simpa using hA1 x s hs
  -- one turn halves the distance of the bound from one
  have hstep : ∀ M : ℝ, 0 ≤ M →
      (∀ x, ∀ s ∈ ball (0 : E) 1, ‖iteratedFDeriv ℝ k (H x) s‖ ≤ M) →
      ∀ x, ∀ s ∈ ball (0 : E) 1, ‖iteratedFDeriv ℝ k (H x) s‖ ≤ (1 + M) / 2 := by
    intro M hM hbd x s hs
    set R : ℝ := (1 + M) ^ (1 / (k : ℝ)) with hR
    have hR1 : 1 ≤ R := Real.one_le_rpow (by linarith) (by positivity)
    have hRk : R ^ k = 1 + M := by
      rw [hR, one_div]
      exact Real.rpow_inv_natCast_pow (by linarith) (by omega)
    have hsub : ball (A x s) (1 / 2) ⊆ ball (0 : E) 1 := by
      refine ball_subset_ball' ?_
      rw [dist_zero_right]
      linarith [hA0 x s hs]
    have h3 := hint (H (σ x)) (A x s) M hM ((hH (σ x)).mono hsub)
      (fun y hy => hH0 (σ x) y (hsub hy)) (fun y hy => hbd (σ x) y (hsub hy))
    have h4 := norm_iteratedFDeriv_turn_le hk (Q := C * R) (one_le_mul_of_one_le_of_one_le hC hR1)
      ha0 hb0 (hH (σ x)) (hH0 (σ x)) (hA x) (hA0 x) (hAi x) (hB x)
      (fun i hi y hy => hB1 x i hi y hy) hs h3
    have h5 : iteratedFDeriv ℝ k (H x) s = iteratedFDeriv ℝ k (B x ∘ H (σ x) ∘ A x) s := by
      refine Filter.EventuallyEq.eq_of_nhds (Filter.EventuallyEq.iteratedFDeriv ℝ ?_ k)
      filter_upwards [isOpen_ball.mem_nhds hs] with t ht
      exact heq x t ht
    rw [h5]
    refine h4.trans ?_
    calc k ! * b * (k ! * (C * R * a)) ^ k = k ! * b * (k ! * (C * a)) ^ k * R ^ k := by ring
      _ ≤ 1 / 2 * (1 + M) := by
          rw [hRk]
          exact mul_le_mul_of_nonneg_right hsmall' (by linarith)
      _ = _ := by ring
  -- iterate
  choose M hM using hHM
  obtain ⟨M₀, hM₀⟩ := (Set.finite_range M).bddAbove
  have hbd : ∀ n : ℕ, ∀ x, ∀ s ∈ ball (0 : E) 1,
      ‖iteratedFDeriv ℝ k (H x) s‖ ≤ 1 + |M₀| * (1 / 2) ^ n := by
    intro n
    induction n with
    | zero =>
      intro x s hs
      have h3 := (hM x s hs).trans (hM₀ ⟨x, rfl⟩)
      have h4 := le_abs_self M₀
      rw [pow_zero, mul_one]
      linarith
    | succ n ih =>
      intro x s hs
      refine (hstep _ (by positivity) ih x s hs).trans (le_of_eq ?_)
      ring
  intro x s hs
  have h3 : Tendsto (fun n : ℕ => 1 + |M₀| * (1 / 2 : ℝ) ^ n) atTop (𝓝 1) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul |M₀|).const_add 1
  exact ge_of_tendsto' h3 fun n => hbd n x s hs

/-- If `f n` has second derivatives bounded near `s` and converges pointwise there, then the
derivatives at `s` converge and the limit is the derivative of the limit. -/
theorem hasFDerivAt_of_tendsto_of_lipschitz [FiniteDimensional ℝ E] {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] {f : ℕ → E → G} {f' : ℕ → E → E →L[ℝ] G} {g : E → G} {s : E} {r L : ℝ}
    (hr : 0 < r) (hL : 0 ≤ L) (hf : ∀ n, ∀ y ∈ ball s r, HasFDerivAt (f n) (f' n y) y)
    (hf' : ∀ n, ∀ y ∈ ball s r, ‖f' n y - f' n s‖ ≤ L * ‖y - s‖)
    (hlim : ∀ y ∈ ball s r, Tendsto (fun n => f n y) atTop (𝓝 (g y))) :
    ∃ g' : E →L[ℝ] G, HasFDerivAt g g' s ∧ Tendsto (fun n => f' n s) atTop (𝓝 g') := by
  have hs : s ∈ ball s r := mem_ball_self hr
  -- the uniform Taylor estimate
  have h1 : ∀ n, ∀ y ∈ ball s r, ‖f n y - f n s - f' n s (y - s)‖ ≤ L * ‖y - s‖ * ‖y - s‖ := by
    intro n y hy
    have h2 : closedBall s ‖y - s‖ ⊆ ball s r :=
      closedBall_subset_ball (by rwa [mem_ball, dist_eq_norm] at hy)
    refine (convex_closedBall s ‖y - s‖).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (fun z hz => (hf n z (h2 hz)).hasFDerivWithinAt) (fun z hz => ?_)
      (mem_closedBall_self (norm_nonneg _)) (by rw [mem_closedBall, dist_eq_norm])
    refine (hf' n z (h2 hz)).trans (mul_le_mul_of_nonneg_left ?_ hL)
    rwa [mem_closedBall, dist_eq_norm] at hz
  classical
  -- the derivatives at `s` form a Cauchy sequence
  have h2 : CauchySeq fun n => f' n s := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨t, ht0, htr, htL⟩ : ∃ t : ℝ, 0 < t ∧ t < r ∧ 2 * L * t < ε / 4 := by
      refine ⟨min (r / 2) (ε / (16 * (L + 1))), by positivity,
        (min_le_left _ _).trans_lt (by linarith), ?_⟩
      have h3 : 2 * L * min (r / 2) (ε / (16 * (L + 1))) ≤ 2 * L * (ε / (16 * (L + 1))) := by
        gcongr
        exact min_le_right _ _
      refine h3.trans_lt ?_
      have h4 : 2 * L * (ε / (16 * (L + 1))) = ε / 8 * (L / (L + 1)) := by field_simp; ring
      have h5 : L / (L + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
      rw [h4]
      nlinarith
    -- a finite net of directions
    obtain ⟨S, hS, hSnet⟩ : ∃ S : Finset E, (∀ v ∈ S, ‖v‖ ≤ 1) ∧
        ∀ (T : E →L[ℝ] G) (c : ℝ), 0 ≤ c → (∀ v ∈ S, ‖T v‖ ≤ c) → ‖T‖ ≤ 2 * c := by
      obtain ⟨S, hS1, hS2, hS3⟩ := (isCompact_closedBall (0 : E) 1).finite_cover_balls
        (by norm_num : (0 : ℝ) < 1 / 2)
      refine ⟨hS2.toFinset, fun v hv => by simpa using hS1 (hS2.mem_toFinset.1 hv),
        fun T c hc hT => ?_⟩
      have h3 : ‖T‖ ≤ c + ‖T‖ * (1 / 2) := by
        refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun v hv => ?_
        obtain ⟨w, hw, hvw⟩ := Set.mem_iUnion₂.1 (hS3 (by simp [hv] : v ∈ closedBall (0 : E) 1))
        have h4 : T v = T w + T (v - w) := by rw [← map_add]; congr 1; abel
        rw [h4]
        refine (norm_add_le _ _).trans (add_le_add (hT w (hS2.mem_toFinset.2 hw)) ?_)
        refine (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
        rw [mem_ball, dist_eq_norm] at hvw
        exact hvw.le
      linarith
    have h3 : ∀ᶠ n in atTop, ∀ v ∈ insert 0 S,
        dist (f n (s + t • v)) (g (s + t • v)) < t * ε / 32 := by
      rw [Filter.eventually_all_finset]
      intro v hv
      have hv1 : ‖v‖ ≤ 1 := by
        rcases Finset.mem_insert.1 hv with rfl | hv
        · simp
        · exact hS v hv
      refine Metric.tendsto_nhds.1 (hlim _ ?_) _ (by positivity)
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0.le]
      nlinarith
    obtain ⟨N, hN⟩ := eventually_atTop.1 h3
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm]
    have h4 : ‖f' n s - f' N s‖ ≤ 2 * (3 * ε / 8) := by
      refine hSnet _ _ (by positivity) fun v hv => ?_
      have hv1 := hS v hv
      have hy : s + t • v ∈ ball s r := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0.le]
        nlinarith
      have h5 : ∀ m, ‖f m (s + t • v) - f m s - t • f' m s v‖ ≤ L * t * t := fun m => by
        have h6 := h1 m _ hy
        rw [add_sub_cancel_left, map_smul, norm_smul, Real.norm_of_nonneg ht0.le] at h6
        refine h6.trans ?_
        have h7 : t * ‖v‖ ≤ t := mul_le_of_le_one_right ht0.le hv1
        have h8 : 0 ≤ t * ‖v‖ := by positivity
        rw [mul_assoc L (t * ‖v‖), mul_assoc L t t]
        exact mul_le_mul_of_nonneg_left (mul_le_mul h7 h7 h8 ht0.le) hL
      have h6 : ∀ v ∈ insert 0 S, ‖f n (s + t • v) - f N (s + t • v)‖ ≤ t * ε / 16 := fun v hv => by
        rw [← dist_eq_norm]
        have h7 := hN n hn v hv
        have h8 := hN N le_rfl v hv
        have h9 := dist_triangle_right (f n (s + t • v)) (f N (s + t • v)) (g (s + t • v))
        linarith
      have h7 := h6 v (Finset.mem_insert_of_mem hv)
      have h8 := h6 0 (Finset.mem_insert_self _ _)
      rw [smul_zero, add_zero] at h8
      have h9 : t • (f' n s - f' N s) v = (f n (s + t • v) - f N (s + t • v)) - (f n s - f N s) -
          (f n (s + t • v) - f n s - t • f' n s v) +
          (f N (s + t • v) - f N s - t • f' N s v) := by
        rw [sub_apply, smul_sub]
        abel
      have h10 : t * ‖(f' n s - f' N s) v‖ ≤ t * (3 * ε / 8) := by
        rw [← Real.norm_of_nonneg ht0.le, ← norm_smul, h9, Real.norm_of_nonneg ht0.le]
        calc _ ≤ t * ε / 16 + t * ε / 16 + L * t * t + L * t * t :=
              (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
                (add_le_add ((norm_sub_le _ _).trans (add_le_add h7 h8)) (h5 n))) (h5 N))
          _ = t * (ε / 8 + 2 * L * t) := by ring
          _ ≤ t * (3 * ε / 8) := mul_le_mul_of_nonneg_left (by linarith) ht0.le
      exact le_of_mul_le_mul_left h10 ht0
    linarith
  obtain ⟨g', hg'⟩ := cauchySeq_tendsto_of_complete h2
  refine ⟨g', ?_, hg'⟩
  have h3 : ∀ y ∈ ball s r, ‖g y - g s - g' (y - s)‖ ≤ L * ‖y - s‖ * ‖y - s‖ := by
    intro y hy
    have h4 : Tendsto (fun n => ‖f n y - f n s - f' n s (y - s)‖) atTop
        (𝓝 ‖g y - g s - g' (y - s)‖) :=
      (((hlim y hy).sub (hlim s hs)).sub
        (((ContinuousLinearMap.apply ℝ G (y - s)).continuous.tendsto g').comp hg')).norm
    exact le_of_tendsto' h4 fun n => h1 n y hy
  rw [hasFDerivAt_iff_isLittleO]
  refine Asymptotics.isLittleO_iff.2 fun c hc => ?_
  have h4 : ∀ᶠ y in 𝓝 s, ‖y - s‖ < c / (L + 1) := by
    filter_upwards [ball_mem_nhds s (by positivity : 0 < c / (L + 1))] with y hy
    rwa [mem_ball, dist_eq_norm] at hy
  filter_upwards [ball_mem_nhds s hr, h4] with y hy hy2
  refine (h3 y hy).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [lt_div_iff₀ (by positivity)] at hy2
  nlinarith [norm_nonneg (y - s)]

/-- A pointwise limit of maps with uniformly bounded derivatives is smooth with the same bounds. -/
theorem contDiffOn_of_tendsto_of_bounds [FiniteDimensional ℝ E] [CompleteSpace F] {U : Set E}
    (hU : IsOpen U) (f : ℕ → E → F) (g : E → F)
    (hf : ∀ n, ContDiffOn ℝ (⊤ : ℕ∞) (f n) U) (C : ℕ → ℝ)
    (hb : ∀ n i, ∀ s ∈ U, ‖iteratedFDeriv ℝ i (f n) s‖ ≤ C i)
    (hlim : ∀ s ∈ U, Filter.Tendsto (fun n => f n s) Filter.atTop (nhds (g s))) :
    ContDiffOn ℝ (⊤ : ℕ∞) g U ∧ ∀ i, ∀ s ∈ U, ‖iteratedFDeriv ℝ i g s‖ ≤ C i := by
  have hdiff : ∀ n i, ∀ s ∈ U, HasFDerivAt (iteratedFDeriv ℝ i (f n))
      (fderiv ℝ (iteratedFDeriv ℝ i (f n)) s) s := fun n i s hs =>
    (((hf n).contDiffAt (hU.mem_nhds hs)).differentiableAt_iteratedFDeriv
      (by exact_mod_cast WithTop.coe_lt_top i)).hasFDerivAt
  -- the derivatives of order `i` converge, and the limit is differentiable
  have key : ∀ i, (∀ s ∈ U, Tendsto (fun n => iteratedFDeriv ℝ i (f n) s) atTop
      (𝓝 (iteratedFDeriv ℝ i g s))) ∧ ∀ s ∈ U, DifferentiableAt ℝ (iteratedFDeriv ℝ i g) s := by
    have hone : ∀ i, (∀ s ∈ U, Tendsto (fun n => iteratedFDeriv ℝ i (f n) s) atTop
        (𝓝 (iteratedFDeriv ℝ i g s))) → ∀ s ∈ U, ∃ g', HasFDerivAt (iteratedFDeriv ℝ i g) g' s ∧
          Tendsto (fun n => fderiv ℝ (iteratedFDeriv ℝ i (f n)) s) atTop (𝓝 g') := by
      intro i hi s hs
      obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU s hs
      have hC2 : 0 ≤ C (i + 2) := (norm_nonneg _).trans (hb 0 (i + 2) s hs)
      refine hasFDerivAt_of_tendsto_of_lipschitz (r := r) (L := C (i + 2)) hr hC2
        (f' := fun n y => fderiv ℝ (iteratedFDeriv ℝ i (f n)) y)
        (fun n y hy => hdiff n i y (hrU hy)) (fun n y hy => ?_) (fun y hy => hi y (hrU hy))
      have h1 : ‖iteratedFDeriv ℝ (i + 1) (f n) y - iteratedFDeriv ℝ (i + 1) (f n) s‖ ≤
          C (i + 2) * ‖y - s‖ :=
        (convex_ball s r).norm_image_sub_le_of_norm_hasFDerivWithin_le
          (fun z hz => (hdiff n (i + 1) z (hrU hz)).hasFDerivWithinAt)
          (fun z hz => by rw [norm_fderiv_iteratedFDeriv]; exact hb n (i + 2) z (hrU hz))
          (mem_ball_self hr) hy
      rw [fderiv_iteratedFDeriv, Function.comp_apply, Function.comp_apply]
      have h2 := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i + 1) => E) F).dist_map
        (iteratedFDeriv ℝ (i + 1) (f n) y) (iteratedFDeriv ℝ (i + 1) (f n) s)
      rw [dist_eq_norm, dist_eq_norm] at h2
      exact h2.le.trans h1
    intro i
    induction i with
    | zero =>
      have h0 : ∀ s ∈ U, Tendsto (fun n => iteratedFDeriv ℝ 0 (f n) s) atTop
          (𝓝 (iteratedFDeriv ℝ 0 g s)) := fun s hs => by
        simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
        exact ((continuousMultilinearCurryFin0 ℝ E F).symm.continuous.tendsto _).comp (hlim s hs)
      exact ⟨h0, fun s hs => let ⟨_, h1, _⟩ := hone 0 h0 s hs; h1.differentiableAt⟩
    | succ i ih =>
      have h0 : ∀ s ∈ U, Tendsto (fun n => iteratedFDeriv ℝ (i + 1) (f n) s) atTop
          (𝓝 (iteratedFDeriv ℝ (i + 1) g s)) := fun s hs => by
        obtain ⟨g', h1, h2⟩ := hone i ih.1 s hs
        simp only [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
        rw [h1.fderiv]
        exact ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i + 1) => E)
          F).symm.continuous.tendsto _).comp h2
      exact ⟨h0, fun s hs => let ⟨_, h1, _⟩ := hone (i + 1) h0 s hs; h1.differentiableAt⟩
  refine ⟨contDiffOn_of_differentiableOn fun m _ => ?_, fun i s hs =>
    le_of_tendsto' ((key i).1 s hs).norm fun n => hb n i s hs⟩
  exact DifferentiableOn.congr (fun s hs => ((key m).2 s hs).differentiableWithinAt)
    fun s hs => iteratedFDerivWithin_of_isOpen m hU hs

end ContactRigidity
