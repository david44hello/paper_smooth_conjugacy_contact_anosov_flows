-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ContactRigidity.Local.Interaction
public import ContactRigidity.Local.Bounds

/-!
# Exponential decay along an orbit that stays near the fixed point

The powers of the linear part decay exponentially. An orbit segment of length `k` that stays in a
small ball has unstable coordinates of size `θ ^ (k - j)` and stable coordinates of size `θ ^ j`.
-/

@[expose] public section

open MvPolynomial Filter Topology
open scoped NNReal

namespace ContactRigidity

theorem exists_common_const {α : Type*} [Finite α] {p : α → ℝ → Prop}
    (hmono : ∀ a x y, x ≤ y → p a x → p a y) (h : ∀ a, ∃ C, 0 ≤ C ∧ p a C) :
    ∃ C, 0 ≤ C ∧ ∀ a, p a C := by
  classical
  have := Fintype.ofFinite α
  choose C hC hp using h
  exact ⟨∑ a, C a, Finset.sum_nonneg fun a _ => hC a, fun a => hmono a _ _
    (Finset.single_le_sum (fun a _ => hC a) (Finset.mem_univ a)) (hp a)⟩

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem norm_mulVec_le_sum (M : Matrix ι ι ℝ) (x : ι → ℝ) :
    ‖M.mulVec x‖ ≤ (∑ i, ∑ j, |M i j|) * ‖x‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  calc ‖M.mulVec x i‖ ≤ ∑ j, ‖M i j * x j‖ := norm_sum_le _ _
    _ ≤ ∑ j, |M i j| * ‖x‖ := Finset.sum_le_sum fun j _ => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x j) (norm_nonneg _)
    _ = (∑ j, |M i j|) * ‖x‖ := by rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun i => ∑ j, |M i j|)
        (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ i)) (norm_nonneg _)

/-- The powers of a matrix with unit spectrum grow polynomially. -/
theorem UnitSpec.exists_growth {M : Matrix ι ι ℝ} (h : UnitSpec M) :
    ∃ (C : ℝ) (m : ℕ), 1 ≤ C ∧ ∀ (k : ℕ) (x : ι → ℝ),
      ‖(M ^ k).mulVec x‖ ≤ C * (1 + (k : ℝ)) ^ m * ‖x‖ := by
  obtain ⟨C, m, hC, hb⟩ := exists_common_growth (α := ι × ι)
    (p := fun a k z => |(M ^ k) a.1 a.2| ≤ z) (fun _ _ _ _ h1 h2 => h2.trans h1)
    (fun a => exists_bound_rSeq (powS h a.1 a.2))
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  refine ⟨((Fintype.card ι : ℝ) * Fintype.card ι + 1) * C, m, ?_, fun k x => ?_⟩
  · have : (0 : ℝ) ≤ (Fintype.card ι : ℝ) * Fintype.card ι := by positivity
    nlinarith
  · refine (norm_mulVec_le_sum _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    calc ∑ i, ∑ j, |(M ^ k) i j| ≤ ∑ _i : ι, ∑ _j : ι, C * (1 + (k : ℝ)) ^ m :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hb (i, j) k
      _ = ((Fintype.card ι : ℝ) * Fintype.card ι) * (C * (1 + (k : ℝ)) ^ m) := by
          simp [mul_assoc]
      _ ≤ _ := by
          have : 0 ≤ C * (1 + (k : ℝ)) ^ m := by positivity
          nlinarith

theorem norm_scal_mulVec_le {w : ι → ℝ≥0} {m : ℝ≥0} (hm : ∀ i, m ≤ w i) (k : ℕ) (x : ι → ℝ) :
    ‖(scal w (-k)).mulVec x‖ ≤ Real.exp (-m) ^ k * ‖x‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [scal_mulVec, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_natCast_mul]
  refine mul_le_mul (Real.exp_le_exp.2 ?_) (norm_le_pi_norm x i) (norm_nonneg _) (Real.exp_pos _).le
  have : (m : ℝ) ≤ w i := by exact_mod_cast hm i
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith

/-- A matrix whose powers decay is a contraction in an adapted norm. -/
theorem exists_adapted_norm {M : Matrix ι ι ℝ} {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C)
    (h : ∀ (k : ℕ) (x : ι → ℝ), ‖(M ^ k).mulVec x‖ ≤ C * a ^ k * ‖x‖) {b : ℝ} (hab : a < b) :
    ∃ (K : ℝ) (Nm : (ι → ℝ) → ℝ), 0 ≤ K ∧ (∀ x, ‖x‖ ≤ Nm x) ∧ (∀ x, Nm x ≤ K * ‖x‖) ∧
      (∀ x y, Nm (x + y) ≤ Nm x + Nm y) ∧ ∀ x, Nm (M.mulVec x) ≤ b * Nm x := by
  have hb0 : 0 < b := ha.trans hab
  have hlim : Tendsto (fun n : ℕ => C * (a / b) ^ n) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg ha.le hb0.le)
      ((div_lt_one hb0).2 hab)).const_mul C
    simpa using this
  obtain ⟨n₀, hn1, hn₀⟩ := ((eventually_ge_atTop 1).and
    (hlim.eventually_le_const zero_lt_one)).exists
  let f : (ι → ℝ) → ℕ → ℝ := fun x n => (b⁻¹) ^ n * ‖(M ^ n).mulVec x‖
  let Nm : (ι → ℝ) → ℝ := fun x => ∑ n ∈ Finset.range n₀, f x n
  have hf0 : ∀ x n, 0 ≤ f x n := fun x n => by positivity
  have hle : ∀ x, ‖x‖ ≤ Nm x := by
    intro x
    have h1 : f x 0 ≤ Nm x :=
      Finset.single_le_sum (fun n _ => hf0 x n) (Finset.mem_range.2 (by omega : 0 < n₀))
    have h5 : f x 0 = ‖x‖ := by simp [f]
    rwa [h5] at h1
  have hadd : ∀ x y, Nm (x + y) ≤ Nm x + Nm y := by
    intro x y
    simp only [Nm, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun n _ => ?_
    simp only [f, Matrix.mulVec_add, ← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
  set K := ∑ n ∈ Finset.range n₀, (b⁻¹) ^ n * (C * a ^ n) with hK
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun n _ => by positivity
  have hup : ∀ x, Nm x ≤ K * ‖x‖ := by
    intro x
    rw [hK, Finset.sum_mul]
    refine Finset.sum_le_sum fun n _ => ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h n x) (by positivity)
  have hcon : ∀ x, Nm (M.mulVec x) ≤ b * Nm x := by
    intro x
    have h1 : ∀ n, f (M.mulVec x) n = b * f x (n + 1) := by
      intro n
      simp only [f, Matrix.mulVec_mulVec, ← pow_succ]
      rw [pow_succ (b⁻¹) n]
      field_simp
    have h2 : f x n₀ ≤ f x 0 := by
      have h3 : f x n₀ ≤ (b⁻¹) ^ n₀ * (C * a ^ n₀ * ‖x‖) :=
        mul_le_mul_of_nonneg_left (h n₀ x) (by positivity)
      have h4 : (b⁻¹) ^ n₀ * (C * a ^ n₀ * ‖x‖) = C * (a / b) ^ n₀ * ‖x‖ := by
        rw [div_eq_mul_inv, mul_pow]; ring
      have h5 : f x 0 = ‖x‖ := by simp [f]
      rw [h5]
      rw [h4] at h3
      exact h3.trans (mul_le_of_le_one_left (norm_nonneg _) hn₀)
    simp only [Nm, h1, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hb0.le
    have h6 := Finset.sum_range_succ (f x) n₀
    have h7 := Finset.sum_range_succ' (f x) n₀
    linarith
  exact ⟨K, Nm, hK0, hle, hup, hadd, hcon⟩

/-- Decay along sequences that follow a matrix up to a small relative error. -/
theorem exists_decay {M : Matrix ι ι ℝ} {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C)
    (h : ∀ (k : ℕ) (x : ι → ℝ), ‖(M ^ k).mulVec x‖ ≤ C * a ^ k * ‖x‖) {θ : ℝ} (haθ : a < θ) :
    ∃ K δ : ℝ, 0 ≤ K ∧ 0 < δ ∧ ∀ (k : ℕ) (u : ℕ → ι → ℝ),
      (∀ j < k, ‖u j - M.mulVec (u (j + 1))‖ ≤ δ * ‖u (j + 1)‖) →
      ∀ j ≤ k, ‖u j‖ ≤ K * θ ^ (k - j) * ‖u k‖ := by
  set b := (a + θ) / 2 with hb
  have hab : a < b := by rw [hb]; linarith
  have hbθ : b < θ := by rw [hb]; linarith
  have hb0 : 0 < b := ha.trans hab
  obtain ⟨K, Nm, hK0, hle, hup, hadd, hcon⟩ := exists_adapted_norm ha hC h hab
  set δ := (θ - b) / (K + 1) with hδ
  have hδ0 : 0 < δ := div_pos (by linarith) (by linarith)
  have hKδ : K * δ ≤ θ - b := by
    rw [hδ, mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith
  refine ⟨K, δ, hK0, hδ0, fun k u hu => ?_⟩
  have key : ∀ i ≤ k, Nm (u (k - i)) ≤ θ ^ i * Nm (u k) := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      have h2 := hu (k - (i + 1)) (by omega)
      have h3 : k - (i + 1) + 1 = k - i := by omega
      rw [h3] at h2
      have h4 : u (k - (i + 1)) = M.mulVec (u (k - i)) +
          (u (k - (i + 1)) - M.mulVec (u (k - i))) := by abel
      have h0 : 0 ≤ Nm (u (k - i)) := (norm_nonneg _).trans (hle _)
      calc Nm (u (k - (i + 1))) ≤ Nm (M.mulVec (u (k - i))) +
            Nm (u (k - (i + 1)) - M.mulVec (u (k - i))) := by
              conv_lhs => rw [h4]
              exact hadd _ _
        _ ≤ b * Nm (u (k - i)) + K * (δ * Nm (u (k - i))) := by
              refine add_le_add (hcon _) ((hup _).trans (mul_le_mul_of_nonneg_left ?_ hK0))
              exact h2.trans (mul_le_mul_of_nonneg_left (hle _) hδ0.le)
        _ ≤ θ * Nm (u (k - i)) := by nlinarith
        _ ≤ θ * (θ ^ i * Nm (u k)) := mul_le_mul_of_nonneg_left h1 (hb0.trans hbθ).le
        _ = _ := by ring
  intro j hj
  have h1 := key (k - j) (Nat.sub_le _ _)
  rw [Nat.sub_sub_self hj] at h1
  calc ‖u j‖ ≤ _ := hle _
    _ ≤ _ := h1
    _ ≤ θ ^ (k - j) * (K * ‖u k‖) :=
        mul_le_mul_of_nonneg_left (hup _) (pow_nonneg (hb0.trans hbθ).le _)
    _ = _ := by ring

namespace LocalModel

variable (P : LocalModel ι)

/-- The vector `∂_σ h (s, u)`. -/
noncomputable def dσ (s u : ι → ℝ) : ι → ℝ := fun i => eval (Sum.elim s u) (pderiv (.inl i) P.h)

/-- The vector `∂_u h (s, u)`. -/
noncomputable def du (s u : ι → ℝ) : ι → ℝ := fun i => eval (Sum.elim s u) (pderiv (.inr i) P.h)

theorem mon_inl {i : ι} {ν : (ι ⊕ ι) →₀ ℕ} (hν : (pderiv (.inl i) P.h).coeff ν ≠ 0) :
    2 ≤ ∑ a, ν a ∧ ∃ l, ν (.inr l) ≠ 0 := by
  rw [coeff_pderiv] at hν
  have h1 := left_ne_zero_of_mul hν
  have h2 := P.h_degree _ h1
  have h3 := P.h_balanced _ h1
  constructor
  · simp only [FunLike.coe_add, Pi.add_apply, Finset.sum_add_distrib, Finsupp.single_apply,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h2
    omega
  · by_contra hcon
    push Not at hcon
    have h4 : ∑ l, (((ν + Finsupp.single (.inl i) 1 : (ι ⊕ ι) →₀ ℕ) (.inr l) : ℕ) : ℝ≥0) * P.w l
        = 0 := Finset.sum_eq_zero fun l _ => by simp [hcon l]
    rw [h4] at h3
    have h5 := (Finset.sum_eq_zero_iff.1 h3) i (Finset.mem_univ i)
    simp [(P.w_pos i).ne'] at h5

theorem mon_inr {i : ι} {ν : (ι ⊕ ι) →₀ ℕ} (hν : (pderiv (.inr i) P.h).coeff ν ≠ 0) :
    2 ≤ ∑ a, ν a ∧ ∃ l, ν (.inl l) ≠ 0 := by
  rw [coeff_pderiv] at hν
  have h1 := left_ne_zero_of_mul hν
  have h2 := P.h_degree _ h1
  have h3 := P.h_balanced _ h1
  constructor
  · simp only [FunLike.coe_add, Pi.add_apply, Finset.sum_add_distrib, Finsupp.single_apply,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h2
    omega
  · by_contra hcon
    push Not at hcon
    have h4 : ∑ l, (((ν + Finsupp.single (.inr i) 1 : (ι ⊕ ι) →₀ ℕ) (.inl l) : ℕ) : ℝ≥0) * P.w l
        = 0 := Finset.sum_eq_zero fun l _ => by simp [hcon l]
    rw [h4] at h3
    have h5 := (Finset.sum_eq_zero_iff.1 h3.symm) i (Finset.mem_univ i)
    simp [(P.w_pos i).ne'] at h5

/-- The nonlinear terms are small near zero, relative to the coordinate that contracts. -/
theorem exists_small : ∃ C, 0 ≤ C ∧ ∀ (r : ℝ) (s u : ι → ℝ), r ≤ 1 → ‖s‖ ≤ r → ‖u‖ ≤ r →
    ‖P.dσ s u‖ ≤ C * r * ‖u‖ ∧ ‖P.du s u‖ ≤ C * r * ‖s‖ := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_common_const (α := ι) (p := fun i C =>
      ∀ (x : ι ⊕ ι → ℝ) (β : ℝ), ‖x‖ ≤ 1 → (∀ a, (∃ l : ι, a = Sum.inr l) → |x a| ≤ β) →
      |eval x (pderiv (.inl i) P.h)| ≤ C * ‖x‖ * β)
    (fun i C C' hCC h x β hx hβ => (h x β hx hβ).trans (by
      rcases isEmpty_or_nonempty ι with hι | ⟨⟨l⟩⟩
      · exact (hι.false i).elim
      · have : 0 ≤ β := (abs_nonneg _).trans (hβ (.inr l) ⟨l, rfl⟩)
        gcongr))
    (fun i => exists_small_poly _ _ fun ν hν => by
      obtain ⟨h1, l, hl⟩ := P.mon_inl hν
      exact ⟨h1, .inr l, ⟨l, rfl⟩, hl⟩)
  obtain ⟨C₂, hC₂, h2⟩ := exists_common_const (α := ι) (p := fun i C =>
      ∀ (x : ι ⊕ ι → ℝ) (β : ℝ), ‖x‖ ≤ 1 → (∀ a, (∃ l : ι, a = Sum.inl l) → |x a| ≤ β) →
      |eval x (pderiv (.inr i) P.h)| ≤ C * ‖x‖ * β)
    (fun i C C' hCC h x β hx hβ => (h x β hx hβ).trans (by
      rcases isEmpty_or_nonempty ι with hι | ⟨⟨l⟩⟩
      · exact (hι.false i).elim
      · have : 0 ≤ β := (abs_nonneg _).trans (hβ (.inl l) ⟨l, rfl⟩)
        gcongr))
    (fun i => exists_small_poly _ _ fun ν hν => by
      obtain ⟨h1, l, hl⟩ := P.mon_inr hν
      exact ⟨h1, .inl l, ⟨l, rfl⟩, hl⟩)
  refine ⟨C₁ + C₂, by positivity, fun r s u hr hs hu => ?_⟩
  have hr0 : 0 ≤ r := (norm_nonneg _).trans hs
  have hx := norm_sum_elim_le hr0 hs hu
  constructor
  · rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    refine (h1 i _ ‖u‖ (hx.trans hr) ?_).trans ?_
    · rintro a ⟨l, rfl⟩; exact norm_le_pi_norm u l
    · gcongr; linarith
  · rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    refine (h2 i _ ‖s‖ (hx.trans hr) ?_).trans ?_
    · rintro a ⟨l, rfl⟩; exact norm_le_pi_norm s l
    · gcongr; linarith

theorem Lam_transpose_pow (k : ℕ) : P.Lam.transpose ^ k = scal P.w (-k) * P.U.transpose ^ k := by
  rw [← Matrix.transpose_pow, P.Lam_pow, Matrix.transpose_mul, scal_transpose,
    Matrix.transpose_pow]

theorem exists_Lam_decay : ∃ a C : ℝ, 0 < a ∧ a < 1 ∧ 0 ≤ C ∧ ∀ (k : ℕ) (x : ι → ℝ),
    ‖(P.Lam ^ k).mulVec x‖ ≤ C * a ^ k * ‖x‖ ∧
    ‖(P.Lam.transpose ^ k).mulVec x‖ ≤ C * a ^ k * ‖x‖ := by
  obtain ⟨m, hm0, hm⟩ := exists_pos_le_weights P.w P.w_pos
  obtain ⟨C₁, m₁, hC₁, h1⟩ := P.unitSpec_U.exists_growth
  obtain ⟨C₂, m₂, hC₂, h2⟩ := P.unitSpec_U.transpose.exists_growth
  have hm0' : (0 : ℝ) < m := by exact_mod_cast hm0
  set a := Real.exp (-(m / 2 : ℝ)) with ha
  have ha0 : 0 < a := Real.exp_pos _
  have ha1 : a < 1 := by rw [ha, Real.exp_lt_one_iff]; linarith
  have haa : Real.exp (-m) = a * a := by rw [ha, ← Real.exp_add]; congr 1; ring
  obtain ⟨K₁, hK₁, k1⟩ := exists_growth_mul_pow_le C₁ m₁ ha0.le ha1
  obtain ⟨K₂, hK₂, k2⟩ := exists_growth_mul_pow_le C₂ m₂ ha0.le ha1
  have main : ∀ (V : Matrix ι ι ℝ) (C : ℝ) (n : ℕ) (K : ℝ),
      (∀ (k : ℕ) (x : ι → ℝ), ‖(V ^ k).mulVec x‖ ≤ C * (1 + (k : ℝ)) ^ n * ‖x‖) →
      (∀ k : ℕ, C * (1 + (k : ℝ)) ^ n * a ^ k ≤ K) → ∀ (k : ℕ) (x : ι → ℝ),
      ‖(scal P.w (-k) * V ^ k).mulVec x‖ ≤ K * a ^ k * ‖x‖ := by
    intro V C n K hV hK k x
    rw [← Matrix.mulVec_mulVec]
    refine (norm_scal_mulVec_le hm k _).trans ?_
    rw [haa, mul_pow]
    calc a ^ k * a ^ k * ‖(V ^ k).mulVec x‖
        ≤ a ^ k * a ^ k * (C * (1 + (k : ℝ)) ^ n * ‖x‖) :=
          mul_le_mul_of_nonneg_left (hV k x) (by positivity)
      _ = (C * (1 + (k : ℝ)) ^ n * a ^ k) * (a ^ k * ‖x‖) := by ring
      _ ≤ K * (a ^ k * ‖x‖) := mul_le_mul_of_nonneg_right (hK k) (by positivity)
      _ = _ := by ring
  refine ⟨a, K₁ + K₂, ha0, ha1, by positivity, fun k x => ⟨?_, ?_⟩⟩
  · rw [P.Lam_pow']
    refine (main _ _ _ _ h1 k1 k x).trans ?_
    gcongr; linarith
  · rw [P.Lam_transpose_pow]
    refine (main _ _ _ _ h2 k2 k x).trans ?_
    gcongr; linarith

/-- The two vector equations of the return map. -/
def VStep (s u s' u' : ι → ℝ) : Prop :=
  u = P.Lam.mulVec u' + P.dσ s u' ∧ s' = P.Lam.transpose.mulVec s + P.du s u'

/-- Decay along orbits in a small ball. The constants of the decay depend only on the weights and on
the linear part, the radius of the ball depends on the whole model. -/
theorem exists_orbit_decay_uniform (w : ι → ℝ≥0) (Lam : Matrix ι ι ℝ) :
    ∃ θ C : ℝ, 0 < θ ∧ θ < 1 ∧ 1 ≤ C ∧ ∀ P : LocalModel ι, P.w = w → P.Lam = Lam →
    ∃ r₁ : ℝ, 0 < r₁ ∧ r₁ ≤ 1 ∧
    (∀ (k : ℕ) (x : ι → ℝ), ‖(P.Lam ^ k).mulVec x‖ ≤ C * θ ^ k * ‖x‖ ∧
      ‖(P.Lam.transpose ^ k).mulVec x‖ ≤ C * θ ^ k * ‖x‖) ∧
    ∀ (k : ℕ) (s u : ℕ → ι → ℝ), (∀ j ≤ k, ‖s j‖ ≤ r₁ ∧ ‖u j‖ ≤ r₁) →
      (∀ j < k, P.VStep (s j) (u j) (s (j + 1)) (u (j + 1))) →
      ∀ j ≤ k, ‖u j‖ ≤ C * θ ^ (k - j) ∧ ‖s j‖ ≤ C * θ ^ j := by
  by_cases hne : ∃ P₀ : LocalModel ι, P₀.w = w ∧ P₀.Lam = Lam
  swap
  · exact ⟨1 / 2, 1, by norm_num, by norm_num, le_rfl, fun P h1 h2 => absurd ⟨P, h1, h2⟩ hne⟩
  obtain ⟨P₀, rfl, rfl⟩ := hne
  obtain ⟨a, C₀, ha0, ha1, hC₀, hdec⟩ := P₀.exists_Lam_decay
  set θ := (a + 1) / 2 with hθ
  have haθ : a < θ := by rw [hθ]; linarith
  have hθ1 : θ < 1 := by rw [hθ]; linarith
  have hθ0 : 0 < θ := ha0.trans haθ
  obtain ⟨K₁, δ₁, hK₁, hδ₁, h1⟩ := exists_decay ha0 hC₀ (fun k x => (hdec k x).1) haθ
  obtain ⟨K₂, δ₂, hK₂, hδ₂, h2⟩ := exists_decay ha0 hC₀ (fun k x => (hdec k x).2) haθ
  refine ⟨θ, C₀ + K₁ + K₂ + 1, hθ0, hθ1, by linarith, fun P _ hLam => ?_⟩
  rw [← hLam] at h1 h2 hdec
  obtain ⟨L, hL, hsmall⟩ := P.exists_small
  set r₁ := min 1 (min δ₁ δ₂ / (L + 1)) with hr₁
  have hr0 : 0 < r₁ := lt_min one_pos (div_pos (lt_min hδ₁ hδ₂) (by linarith))
  have hr1 : r₁ ≤ 1 := min_le_left _ _
  have hLr : L * r₁ ≤ min δ₁ δ₂ := by
    have h3 : r₁ ≤ min δ₁ δ₂ / (L + 1) := min_le_right _ _
    rw [le_div_iff₀ (by linarith)] at h3
    nlinarith
  refine ⟨r₁, hr0, hr1, fun k x => ?_, fun k s u hsu hstep => ?_⟩
  · have hak : a ^ k ≤ θ ^ k := pow_le_pow_left₀ ha0.le haθ.le k
    have hle : C₀ * a ^ k * ‖x‖ ≤ (C₀ + K₁ + K₂ + 1) * θ ^ k * ‖x‖ := by
      gcongr; linarith
    exact ⟨((hdec k x).1).trans hle, ((hdec k x).2).trans hle⟩
  · have hu := h1 k u fun j hj => by
      rw [(hstep j hj).1, add_sub_cancel_left]
      refine ((hsmall r₁ _ _ hr1 (hsu j hj.le).1 (hsu (j + 1) hj).2).1).trans ?_
      exact mul_le_mul_of_nonneg_right (hLr.trans (min_le_left _ _)) (norm_nonneg _)
    have hs := h2 k (fun i => s (k - i)) fun j hj => by
      have h3 := (hstep (k - (j + 1)) (by omega)).2
      have h4 : k - (j + 1) + 1 = k - j := by omega
      rw [h4] at h3
      rw [h3, add_sub_cancel_left]
      refine ((hsmall r₁ _ _ hr1 (hsu (k - (j + 1)) (by omega)).1
        (hsu (k - j) (by omega)).2).2).trans ?_
      exact mul_le_mul_of_nonneg_right (hLr.trans (min_le_right _ _)) (norm_nonneg _)
    intro j hj
    constructor
    · refine (hu j hj).trans ?_
      calc K₁ * θ ^ (k - j) * ‖u k‖ ≤ K₁ * θ ^ (k - j) * 1 := by
            gcongr; exact (hsu k le_rfl).2.trans hr1
        _ ≤ _ := by rw [mul_one]; gcongr; linarith
    · have h5 := hs (k - j) (Nat.sub_le _ _)
      simp only [Nat.sub_sub_self hj, Nat.sub_self] at h5
      refine h5.trans ?_
      calc K₂ * θ ^ j * ‖s 0‖ ≤ K₂ * θ ^ j * 1 := by
            gcongr; exact (hsu 0 (Nat.zero_le _)).1.trans hr1
        _ ≤ _ := by rw [mul_one]; gcongr; linarith

/-- Decay along orbits in a small ball, for one model. -/
theorem exists_orbit_decay : ∃ θ C r₁ : ℝ, 0 < θ ∧ θ < 1 ∧ 1 ≤ C ∧ 0 < r₁ ∧ r₁ ≤ 1 ∧
    (∀ (k : ℕ) (x : ι → ℝ), ‖(P.Lam ^ k).mulVec x‖ ≤ C * θ ^ k * ‖x‖ ∧
      ‖(P.Lam.transpose ^ k).mulVec x‖ ≤ C * θ ^ k * ‖x‖) ∧
    ∀ (k : ℕ) (s u : ℕ → ι → ℝ), (∀ j ≤ k, ‖s j‖ ≤ r₁ ∧ ‖u j‖ ≤ r₁) →
      (∀ j < k, P.VStep (s j) (u j) (s (j + 1)) (u (j + 1))) →
      ∀ j ≤ k, ‖u j‖ ≤ C * θ ^ (k - j) ∧ ‖s j‖ ≤ C * θ ^ j := by
  obtain ⟨θ, C, h1, h2, h3, h⟩ := exists_orbit_decay_uniform P.w P.Lam
  obtain ⟨r₁, h4⟩ := h P rfl rfl
  exact ⟨θ, C, r₁, h1, h2, h3, h4⟩

end LocalModel

end ContactRigidity
