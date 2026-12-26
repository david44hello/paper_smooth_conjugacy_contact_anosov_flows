-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# A boundary value problem on a long interval

Sequences `(s_j, u_j)`, `0 ≤ j ≤ k`, with `s_{j+1} = B (s_j, u_{j+1})`, `u_j = A (s_j, u_{j+1})`,
`s_0 = f (u_0)`, `u_k = g (s_k)`, where `A` contracts in the second and `B` in the first argument.
The solution is the limit of an iteration. The iteration is a contraction for a distance whose
weights grow or decay exponentially along the interval, and so no smallness of the Lipschitz
constants of `f` and `g` is needed.
-/

@[expose] public section

open Filter Topology

namespace ContactRigidity

variable {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]

/-- The iteration. -/
noncomputable def bvStep (A B : E → E → E) (f g : E → E) (k : ℕ) (x : ℕ → E × E) : ℕ → E × E :=
  fun j => (if j = 0 then f (x 0).2 else B (x (j - 1)).1 (x j).2,
    if j < k then A (x j).1 (x (j + 1)).2 else g (x j).1)

/-- The data and the constants of the boundary value problem. -/
structure BVData (A B : E → E → E) (f g : E → E) (N₁ N₂ : E → ℝ) (k : ℕ)
    (θ κ lam K' R L KN K₀ : ℝ) : Prop where
  θ_pos : 0 < θ
  κ_pos : 0 < κ
  κ_lt : κ < 1
  κ_sq : κ * κ = θ
  lam_nonneg : 0 ≤ lam
  lam_lt : lam < 1
  K'_pos : 0 < K'
  R_nonneg : 0 ≤ R
  L_nonneg : 0 ≤ L
  KN_nonneg : 0 ≤ KN
  K₀_nonneg : 0 ≤ K₀
  le₁ : ∀ x, ‖x‖ ≤ N₁ x
  le₂ : ∀ x, ‖x‖ ≤ N₂ x
  up₁ : ∀ x, N₁ x ≤ KN * ‖x‖
  up₂ : ∀ x, N₂ x ≤ KN * ‖x‖
  contA : Continuous fun p : E × E => A p.1 p.2
  contB : Continuous fun p : E × E => B p.1 p.2
  A_le : ∀ s u, N₂ s ≤ R → N₁ u ≤ R → N₁ (A s u) ≤ θ * N₁ u
  B_le : ∀ s u, N₂ s ≤ R → N₁ u ≤ R → N₂ (B s u) ≤ θ * N₂ s
  A_sub : ∀ s u s' u', N₂ s ≤ R → N₁ u ≤ R → N₂ s' ≤ R → N₁ u' ≤ R →
    N₁ (A s u - A s' u') ≤ θ * N₁ (u - u') + L * N₁ u * N₂ (s - s')
  B_sub : ∀ s u s' u', N₂ s ≤ R → N₁ u ≤ R → N₂ s' ≤ R → N₁ u' ≤ R →
    N₂ (B s u - B s' u') ≤ θ * N₂ (s - s') + L * N₂ s * N₁ (u - u')
  f_le : ∀ u, ‖u‖ ≤ R * θ ^ k → N₂ (f u) ≤ R
  g_le : ∀ s, ‖s‖ ≤ R * θ ^ k → N₁ (g s) ≤ R
  f_sub : ∀ u u', ‖u‖ ≤ R * θ ^ k → ‖u'‖ ≤ R * θ ^ k → ‖f u - f u'‖ ≤ K₀ * ‖u - u'‖
  g_sub : ∀ s s', ‖s‖ ≤ R * θ ^ k → ‖s'‖ ≤ R * θ ^ k → ‖g s - g s'‖ ≤ K₀ * ‖s - s'‖
  c₁ : K' * L * R * θ ^ k ≤ (lam - κ) * θ
  c₂ : KN * K₀ * K' * θ ^ k ≤ lam
  c₃ : L * R ≤ (lam - κ) * K' * θ
  c₄ : KN * K₀ ≤ lam * K'

namespace BVData

variable {A B : E → E → E} {f g : E → E} {N₁ N₂ : E → ℝ} {k : ℕ} {θ κ lam K' R L KN K₀ : ℝ}

/-- The sequences with the expected decay. -/
def InX (N₁ N₂ : E → ℝ) (k : ℕ) (θ R : ℝ) (x : ℕ → E × E) : Prop :=
  ∀ j ≤ k, N₂ (x j).1 ≤ R * θ ^ j ∧ N₁ (x j).2 ≤ R * θ ^ (k - j)

/-- The weighted distance is at most `D`. -/
def Close (N₁ N₂ : E → ℝ) (k : ℕ) (κ K' D : ℝ) (x y : ℕ → E × E) : Prop :=
  ∀ j ≤ k, N₂ ((x j).1 - (y j).1) ≤ D * κ ^ j ∧ N₁ ((x j).2 - (y j).2) * (K' * κ ^ j) ≤ D

omit [CompleteSpace E]

theorem θ_lt (h : BVData A B f g N₁ N₂ k θ κ lam K' R L KN K₀) : θ < 1 := by
  rw [← h.κ_sq]; nlinarith [h.κ_pos, h.κ_lt]

theorem mul_pow_le (h : BVData A B f g N₁ N₂ k θ κ lam K' R L KN K₀) (j : ℕ) : R * θ ^ j ≤ R :=
  mul_le_of_le_one_right h.R_nonneg (pow_le_one₀ h.θ_pos.le h.θ_lt.le)

theorem inX_step (h : BVData A B f g N₁ N₂ k θ κ lam K' R L KN K₀) {x : ℕ → E × E}
    (hx : InX N₁ N₂ k θ R x) : InX N₁ N₂ k θ R (bvStep A B f g k x) := by
  intro j hj
  constructor
  · rcases j with _ | i
    · simp only [bvStep, ite_true, pow_zero, mul_one]
      exact h.f_le _ ((h.le₁ _).trans (by simpa using (hx 0 (Nat.zero_le k)).2))
    · simp only [bvStep, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      have h1 := hx i (by omega)
      have h2 := hx (i + 1) hj
      refine (h.B_le _ _ (h1.1.trans (h.mul_pow_le i)) (h2.2.trans (h.mul_pow_le _))).trans ?_
      calc θ * N₂ (x i).1 ≤ θ * (R * θ ^ i) := mul_le_mul_of_nonneg_left h1.1 h.θ_pos.le
        _ = _ := by ring
  · by_cases hjk : j < k
    · simp only [bvStep, hjk, ite_true]
      have h1 := hx j hj
      have h2 := hx (j + 1) hjk
      refine (h.A_le _ _ (h1.1.trans (h.mul_pow_le j)) (h2.2.trans (h.mul_pow_le _))).trans ?_
      calc θ * N₁ (x (j + 1)).2 ≤ θ * (R * θ ^ (k - (j + 1))) :=
            mul_le_mul_of_nonneg_left h2.2 h.θ_pos.le
        _ = R * θ ^ (k - (j + 1) + 1) := by ring
        _ = _ := by congr 2; omega
    · have hjk' : j = k := by omega
      subst hjk'
      simp only [bvStep, lt_irrefl, ite_false, Nat.sub_self, pow_zero, mul_one]
      exact h.g_le _ ((h.le₂ _).trans (hx j le_rfl).1)

theorem N₁_nonneg (h : BVData A B f g N₁ N₂ k θ κ lam K' R L KN K₀) (x : E) : 0 ≤ N₁ x :=
  (norm_nonneg x).trans (h.le₁ x)

theorem N₂_nonneg (h : BVData A B f g N₁ N₂ k θ κ lam K' R L KN K₀) (x : E) : 0 ≤ N₂ x :=
  (norm_nonneg x).trans (h.le₂ x)

theorem close_step (h : BVData A B f g N₁ N₂ k θ κ lam K' R L KN K₀) {x y : ℕ → E × E} {D : ℝ}
    (hD : 0 ≤ D) (hx : InX N₁ N₂ k θ R x) (hy : InX N₁ N₂ k θ R y)
    (hxy : Close N₁ N₂ k κ K' D x y) :
    Close N₁ N₂ k κ K' (lam * D) (bvStep A B f g k x) (bvStep A B f g k y) := by
  have hκ0 := h.κ_pos
  have hθ0 := h.θ_pos
  have hK' := h.K'_pos
  have hθκ : ∀ i : ℕ, θ ^ i = κ ^ i * κ ^ i := fun i => by rw [← h.κ_sq, mul_pow]
  have hKK : 0 ≤ KN * K₀ := mul_nonneg h.KN_nonneg h.K₀_nonneg
  intro j hj
  constructor
  · rcases j with _ | i
    · simp only [bvStep, ite_true, pow_zero, mul_one]
      have hx0 := (hx 0 (Nat.zero_le k)).2
      have hy0 := (hy 0 (Nat.zero_le k)).2
      have h1 := (hxy 0 (Nat.zero_le k)).2
      rw [Nat.sub_zero] at hx0 hy0
      rw [pow_zero, mul_one] at h1
      set δ := N₁ ((x 0).2 - (y 0).2) with hδ
      have hδ0 : 0 ≤ δ := h.N₁_nonneg _
      calc N₂ (f (x 0).2 - f (y 0).2) ≤ KN * ‖f (x 0).2 - f (y 0).2‖ := h.up₂ _
        _ ≤ KN * (K₀ * δ) := by
            refine mul_le_mul_of_nonneg_left ?_ h.KN_nonneg
            exact (h.f_sub _ _ ((h.le₁ _).trans hx0) ((h.le₁ _).trans hy0)).trans
              (mul_le_mul_of_nonneg_left (h.le₁ _) h.K₀_nonneg)
        _ = (KN * K₀) * δ := by ring
        _ ≤ (lam * K') * δ := mul_le_mul_of_nonneg_right h.c₄ hδ0
        _ = lam * (δ * K') := by ring
        _ ≤ lam * D := mul_le_mul_of_nonneg_left h1 h.lam_nonneg
    · simp only [bvStep, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      have hxi := hx i (by omega)
      have hyi := hy i (by omega)
      have hxj := hx (i + 1) hj
      have hyj := hy (i + 1) hj
      have h1 := (hxy i (by omega)).1
      have h2 := (hxy (i + 1) hj).2
      set δ := N₁ ((x (i + 1)).2 - (y (i + 1)).2) with hδ
      have hδ0 : 0 ≤ δ := h.N₁_nonneg _
      refine (h.B_sub _ _ _ _ (hxi.1.trans (h.mul_pow_le _)) (hxj.2.trans (h.mul_pow_le _))
        (hyi.1.trans (h.mul_pow_le _)) (hyj.2.trans (h.mul_pow_le _))).trans ?_
      have e1 : θ * N₂ ((x i).1 - (y i).1) ≤ κ * (κ ^ (i + 1) * D) := by
        calc _ ≤ θ * (D * κ ^ i) := mul_le_mul_of_nonneg_left h1 hθ0.le
          _ = _ := by rw [← h.κ_sq]; ring
      have e2 : L * N₂ (x i).1 * δ ≤ (lam - κ) * (κ ^ (i + 1) * D) := by
        calc L * N₂ (x i).1 * δ ≤ L * (R * θ ^ i) * δ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxi.1 h.L_nonneg) hδ0
          _ = (L * R) * (θ ^ i * δ) := by ring
          _ ≤ ((lam - κ) * K' * θ) * (θ ^ i * δ) :=
              mul_le_mul_of_nonneg_right h.c₃ (by positivity)
          _ = (lam - κ) * (κ ^ (i + 1) * (δ * (K' * κ ^ (i + 1)))) := by
              rw [hθκ, ← h.κ_sq]; ring
          _ ≤ (lam - κ) * (κ ^ (i + 1) * D) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by positivity)) ?_
              by_contra hcon
              have h3 : (lam - κ) * K' * θ < 0 :=
                mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (not_le.1 hcon) hK') hθ0
              exact absurd (h.c₃.trans_lt h3) (not_lt.2 (mul_nonneg h.L_nonneg h.R_nonneg))
      calc _ ≤ κ * (κ ^ (i + 1) * D) + (lam - κ) * (κ ^ (i + 1) * D) := add_le_add e1 e2
        _ = _ := by ring
  · by_cases hjk : j < k
    · simp only [bvStep, hjk, ite_true]
      have hxi := hx j hj
      have hyi := hy j hj
      have hxj := hx (j + 1) hjk
      have hyj := hy (j + 1) hjk
      have h1 := (hxy j hj).1
      have h2 := (hxy (j + 1) hjk).2
      set δ := N₁ ((x (j + 1)).2 - (y (j + 1)).2) with hδ
      have hδ0 : 0 ≤ δ := h.N₁_nonneg _
      have hσ0 : 0 ≤ N₂ ((x j).1 - (y j).1) := h.N₂_nonneg _
      have e0 := h.A_sub _ _ _ _ (hxi.1.trans (h.mul_pow_le _)) (hxj.2.trans (h.mul_pow_le _))
        (hyi.1.trans (h.mul_pow_le _)) (hyj.2.trans (h.mul_pow_le _))
      have e1 : θ * δ * (K' * κ ^ j) ≤ κ * D := by
        calc _ = κ * (δ * (K' * κ ^ (j + 1))) := by rw [← h.κ_sq]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h2 hκ0.le
      have e2 : L * N₁ (x (j + 1)).2 * N₂ ((x j).1 - (y j).1) * (K' * κ ^ j) ≤ (lam - κ) * D := by
        have e3 : L * N₁ (x (j + 1)).2 * N₂ ((x j).1 - (y j).1) * (K' * κ ^ j) ≤
            L * (R * θ ^ (k - (j + 1))) * (D * κ ^ j) * (K' * κ ^ j) := by
          have := h.L_nonneg
          have := h.R_nonneg
          have := h.N₁_nonneg (x (j + 1)).2
          gcongr
          exact hxj.2
        refine e3.trans (le_of_mul_le_mul_right ?_ hθ0)
        have e4 : θ ^ k = θ ^ j * θ ^ (k - (j + 1)) * θ := by
          rw [← pow_add, ← pow_succ]; congr 1; omega
        calc L * (R * θ ^ (k - (j + 1))) * (D * κ ^ j) * (K' * κ ^ j) * θ
            = (K' * L * R * θ ^ k) * D := by rw [e4, hθκ j]; ring
          _ ≤ ((lam - κ) * θ) * D := mul_le_mul_of_nonneg_right h.c₁ hD
          _ = _ := by ring
      calc _ ≤ (θ * δ + L * N₁ (x (j + 1)).2 * N₂ ((x j).1 - (y j).1)) * (K' * κ ^ j) :=
            mul_le_mul_of_nonneg_right e0 (by positivity)
        _ = θ * δ * (K' * κ ^ j) + L * N₁ (x (j + 1)).2 * N₂ ((x j).1 - (y j).1) *
            (K' * κ ^ j) := by ring
        _ ≤ κ * D + (lam - κ) * D := add_le_add e1 e2
        _ = _ := by ring
    · have hjk' : j = k := by omega
      subst hjk'
      simp only [bvStep, lt_irrefl, ite_false]
      have hxk := (hx j le_rfl).1
      have hyk := (hy j le_rfl).1
      have h1 := (hxy j le_rfl).1
      set δ := N₂ ((x j).1 - (y j).1) with hδ
      have e1 : N₁ (g (x j).1 - g (y j).1) ≤ (KN * K₀) * δ := by
        calc _ ≤ KN * ‖g (x j).1 - g (y j).1‖ := h.up₁ _
          _ ≤ KN * (K₀ * δ) := by
              refine mul_le_mul_of_nonneg_left ?_ h.KN_nonneg
              exact (h.g_sub _ _ ((h.le₂ _).trans hxk) ((h.le₂ _).trans hyk)).trans
                (mul_le_mul_of_nonneg_left (h.le₂ _) h.K₀_nonneg)
          _ = _ := by ring
      calc _ ≤ (KN * K₀) * (D * κ ^ j) * (K' * κ ^ j) :=
            mul_le_mul_of_nonneg_right (e1.trans (mul_le_mul_of_nonneg_left h1 hKK))
              (by positivity)
        _ = (KN * K₀ * K' * θ ^ j) * D := by rw [hθκ j]; ring
        _ ≤ lam * D := mul_le_mul_of_nonneg_right h.c₂ hD

/-- **Solution of the boundary value problem.** -/
theorem exists_solution [CompleteSpace E] (h : BVData A B f g N₁ N₂ k θ κ lam K' R L KN K₀) :
    ∃ y : ℕ → E × E, (∀ j ≤ k, ‖(y j).1‖ ≤ R * θ ^ j ∧ ‖(y j).2‖ ≤ R * θ ^ (k - j)) ∧
      (y 0).1 = f (y 0).2 ∧ (y k).2 = g (y k).1 ∧
      (∀ j < k, (y (j + 1)).1 = B (y j).1 (y (j + 1)).2) ∧
      ∀ j < k, (y j).2 = A (y j).1 (y (j + 1)).2 := by
  set T := bvStep A B f g k with hT
  let x : ℕ → ℕ → E × E := fun n => T^[n] 0
  have hxs : ∀ n, x (n + 1) = T (x n) := fun n => Function.iterate_succ_apply' T n 0
  have hR := h.R_nonneg
  have hθ0 := h.θ_pos
  have hκ0 := h.κ_pos
  have hK' := h.K'_pos
  have hKN := h.KN_nonneg
  have hin : ∀ n, InX N₁ N₂ k θ R (x n) := by
    intro n
    induction n with
    | zero =>
      intro j _
      have h1 : N₁ (0 : E) ≤ 0 := by simpa using h.up₁ 0
      have h2 : N₂ (0 : E) ≤ 0 := by simpa using h.up₂ 0
      exact ⟨h2.trans (by positivity), h1.trans (by positivity)⟩
    | succ n ih => rw [hxs]; exact h.inX_step ih
  set D₀ := KN * R * (1 + K') with hD₀
  have hD₀0 : 0 ≤ D₀ := by positivity
  have hclose : ∀ n, Close N₁ N₂ k κ K' (lam ^ n * D₀) (x n) (x (n + 1)) := by
    intro n
    induction n with
    | zero =>
      intro j hj
      have h1 := hin 1 j hj
      have e1 : ((x 0 j).1 - (x (0 + 1) j).1) = -(x 1 j).1 := by
        change (0 : E) - (x 1 j).1 = _; rw [zero_sub]
      have e2 : ((x 0 j).2 - (x (0 + 1) j).2) = -(x 1 j).2 := by
        change (0 : E) - (x 1 j).2 = _; rw [zero_sub]
      have hκ1 : κ ^ j ≤ 1 := pow_le_one₀ hκ0.le h.κ_lt.le
      rw [e1, e2, pow_zero, one_mul]
      constructor
      · calc N₂ (-(x 1 j).1) ≤ KN * ‖-(x 1 j).1‖ := h.up₂ _
          _ ≤ KN * (R * θ ^ j) := by
              rw [norm_neg]
              exact mul_le_mul_of_nonneg_left ((h.le₂ _).trans h1.1) hKN
          _ ≤ KN * (R * κ ^ j) := by
              have : θ ≤ κ := by rw [← h.κ_sq]; nlinarith [h.κ_lt]
              gcongr
          _ ≤ D₀ * κ ^ j := by
              rw [hD₀]
              have : 0 ≤ KN * R * K' * κ ^ j := by positivity
              nlinarith
      · have e3 : N₁ (-(x 1 j).2) ≤ KN * R := by
          calc N₁ (-(x 1 j).2) ≤ KN * ‖-(x 1 j).2‖ := h.up₁ _
            _ ≤ KN * R := by
                rw [norm_neg]
                exact mul_le_mul_of_nonneg_left
                  (((h.le₁ _).trans h1.2).trans (h.mul_pow_le _)) hKN
        calc N₁ (-(x 1 j).2) * (K' * κ ^ j) ≤ KN * R * (K' * 1) := by gcongr
          _ ≤ D₀ := by
              rw [hD₀]
              have : 0 ≤ KN * R := by positivity
              nlinarith
    | succ n ih =>
      have h1 := h.close_step (mul_nonneg (pow_nonneg h.lam_nonneg n) hD₀0) (hin n) (hin (n + 1)) ih
      rw [hxs n, hxs (n + 1), pow_succ', mul_assoc]
      exact h1
  -- the limits
  have hlim : ∀ j, ∃ p : E × E, j ≤ k → Tendsto (fun n => x n j) atTop (𝓝 p) := by
    intro j
    by_cases hj : j ≤ k
    · have c1 : CauchySeq fun n => (x n j).1 := by
        refine cauchySeq_of_le_geometric lam (D₀ * κ ^ j) h.lam_lt fun n => ?_
        rw [dist_eq_norm]
        refine (h.le₂ _).trans ((hclose n j hj).1.trans (le_of_eq ?_))
        ring
      have c2 : CauchySeq fun n => (x n j).2 := by
        refine cauchySeq_of_le_geometric lam (D₀ / (K' * κ ^ j)) h.lam_lt fun n => ?_
        rw [dist_eq_norm]
        refine (h.le₁ _).trans ?_
        have := (hclose n j hj).2
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm D₀]
        exact this
      obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete c1
      obtain ⟨q, hq⟩ := cauchySeq_tendsto_of_complete c2
      exact ⟨(p, q), fun _ => hp.prodMk_nhds hq⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose y hy using hlim
  have hy1 : ∀ j ≤ k, Tendsto (fun n => (x n j).1) atTop (𝓝 (y j).1) := fun j hj =>
    (continuous_fst.tendsto _).comp (hy j hj)
  have hy2 : ∀ j ≤ k, Tendsto (fun n => (x n j).2) atTop (𝓝 (y j).2) := fun j hj =>
    (continuous_snd.tendsto _).comp (hy j hj)
  have b1 : ∀ n, ∀ j ≤ k, ‖(x n j).1‖ ≤ R * θ ^ j := fun n j hj => (h.le₂ _).trans (hin n j hj).1
  have b2 : ∀ n, ∀ j ≤ k, ‖(x n j).2‖ ≤ R * θ ^ (k - j) := fun n j hj =>
    (h.le₁ _).trans (hin n j hj).2
  have hb : ∀ j ≤ k, ‖(y j).1‖ ≤ R * θ ^ j ∧ ‖(y j).2‖ ≤ R * θ ^ (k - j) := fun j hj =>
    ⟨le_of_tendsto (hy1 j hj).norm (Eventually.of_forall fun n => b1 n j hj),
      le_of_tendsto (hy2 j hj).norm (Eventually.of_forall fun n => b2 n j hj)⟩
  -- limits of maps that are Lipschitz on a ball
  have hlip : ∀ (φ : E → E) (z : ℕ → E) (q : E),
      (∀ u u', ‖u‖ ≤ R * θ ^ k → ‖u'‖ ≤ R * θ ^ k → ‖φ u - φ u'‖ ≤ K₀ * ‖u - u'‖) →
      (∀ n, ‖z n‖ ≤ R * θ ^ k) → ‖q‖ ≤ R * θ ^ k → Tendsto z atTop (𝓝 q) →
      Tendsto (fun n => φ (z n)) atTop (𝓝 (φ q)) := by
    intro φ z q hφ hz hq hzq
    rw [tendsto_iff_norm_sub_tendsto_zero] at hzq ⊢
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => hφ _ _ (hz n) hq) ?_
    simpa using hzq.const_mul K₀
  refine ⟨y, hb, ?_, ?_, fun j hj => ?_, fun j hj => ?_⟩
  · have h1 := (tendsto_add_atTop_iff_nat 1).2 (hy1 0 (Nat.zero_le k))
    have h2 := hlip f _ _ h.f_sub (fun n => by simpa using b2 n 0 (Nat.zero_le k))
      (by simpa using (hb 0 (Nat.zero_le k)).2) (hy2 0 (Nat.zero_le k))
    refine tendsto_nhds_unique h1 (h2.congr fun n => ?_)
    rw [hxs, hT]; simp [bvStep]
  · have h1 := (tendsto_add_atTop_iff_nat 1).2 (hy2 k le_rfl)
    have h2 := hlip g _ _ h.g_sub (fun n => b1 n k le_rfl) (hb k le_rfl).1 (hy1 k le_rfl)
    refine tendsto_nhds_unique h1 (h2.congr fun n => ?_)
    rw [hxs, hT]; simp [bvStep]
  · have h1 := (tendsto_add_atTop_iff_nat 1).2 (hy1 (j + 1) hj)
    have h2 := (h.contB.tendsto ((y j).1, (y (j + 1)).2)).comp
      ((hy1 j hj.le).prodMk_nhds (hy2 (j + 1) hj))
    refine tendsto_nhds_unique h1 (h2.congr fun n => ?_)
    rw [hxs, hT]; simp [bvStep]
  · have h1 := (tendsto_add_atTop_iff_nat 1).2 (hy2 j hj.le)
    have h2 := (h.contA.tendsto ((y j).1, (y (j + 1)).2)).comp
      ((hy1 j hj.le).prodMk_nhds (hy2 (j + 1) hj))
    refine tendsto_nhds_unique h1 (h2.congr fun n => ?_)
    rw [hxs, hT]; simp [bvStep, hj]

end BVData

end ContactRigidity
