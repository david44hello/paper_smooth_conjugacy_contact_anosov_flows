-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ContactRigidity.Local.Decay

/-!
# Potentials along an orbit

The jets of the potentials after `j` returns are polynomials over the ring of sequences. Along an
orbit of length `k` that starts on the graph of the first potential, the stable coordinate is the
gradient of the `j`-th potential up to an error that is exponentially small in `k`.
-/

@[expose] public section

open MvPolynomial Filter Topology
open scoped NNReal

namespace ContactRigidity

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem abs_dotProduct_le (x y : ι → ℝ) : |x ⬝ᵥ y| ≤ Fintype.card ι * ‖x‖ * ‖y‖ := by
  calc |x ⬝ᵥ y| ≤ ∑ i, |x i * y i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : ι, ‖x‖ * ‖y‖ := Finset.sum_le_sum fun i _ => by
        rw [abs_mul]
        exact mul_le_mul (norm_le_pi_norm x i) (norm_le_pi_norm y i) (abs_nonneg _) (norm_nonneg _)
    _ = _ := by simp [mul_assoc]

theorem abs_six_le {a b c d e f a' b' c' d' e' f' : ℝ} (ha : |a| ≤ a') (hb : |b| ≤ b')
    (hc : |c| ≤ c') (hd : |d| ≤ d') (he : |e| ≤ e') (hf : |f| ≤ f') :
    |a + b - c - d + e + f| ≤ a' + b' + c' + d' + e' + f' := by
  rw [abs_le] at *
  constructor <;> linarith [ha.1, ha.2, hb.1, hb.2, hc.1, hc.2, hd.1, hd.2, he.1, he.2, hf.1, hf.2]

theorem one_step_arith {n C₁ L K d E η : ℝ} (hn : 0 ≤ n) (hC : 0 ≤ C₁) (hL : 0 ≤ L) (hK : 1 ≤ K)
    (hd : 0 ≤ d) (hE : 0 ≤ E) (hη : 0 ≤ η) (hdE : d ≤ 2 * C₁ * (E + η)) :
    n * d + n * K * d + n * C₁ * d + L * d + K * d + η ≤
      K * ((2 * n + n * C₁ + L + 1) * (2 * C₁) + 1) * (E + η) := by
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have c1 : n * d + n * K * d + n * C₁ * d + L * d + K * d ≤
      K * ((2 * n + n * C₁ + L + 1) * d) := by
    have e1 : 0 ≤ (K - 1) * (n * d) := mul_nonneg (by linarith) (by positivity)
    have e2 : 0 ≤ (K - 1) * (n * C₁ * d) := mul_nonneg (by linarith) (by positivity)
    have e3 : 0 ≤ (K - 1) * (L * d) := mul_nonneg (by linarith) (by positivity)
    nlinarith
  have c2 : K * ((2 * n + n * C₁ + L + 1) * d) ≤
      K * ((2 * n + n * C₁ + L + 1) * (2 * C₁ * (E + η))) := by gcongr
  have c3 : η ≤ K * (E + η) := by nlinarith
  calc _ ≤ K * ((2 * n + n * C₁ + L + 1) * (2 * C₁ * (E + η))) + K * (E + η) := by linarith
    _ = _ := by ring

/-- The value of a potential over the ring of sequences at time `j`. -/
noncomputable def gv (g : MvPolynomial ι RSeq) (j : ℕ) (y : ι → ℝ) : ℝ := eval y (map (evS j) g)

/-- The gradient of a potential over the ring of sequences at time `j`. -/
noncomputable def gd (g : MvPolynomial ι RSeq) (j : ℕ) (y : ι → ℝ) : ι → ℝ :=
  fun i => eval y (map (evS j) (pderiv i g))

/-- The value of a vector of polynomials over the ring of sequences at time `j`. -/
noncomputable def pv (σ : ι → MvPolynomial ι RSeq) (j : ℕ) (y : ι → ℝ) : ι → ℝ :=
  fun i => eval y (map (evS j) (σ i))

omit [Fintype ι] [DecidableEq ι] in
theorem eval_map_sub₁ (Q : MvPolynomial (ι ⊕ ι) RSeq) (σ : ι → MvPolynomial ι RSeq) (j : ℕ)
    (y : ι → ℝ) : eval y (map (evS j) (sub₁ Q σ)) =
      eval (Sum.elim (pv σ j y) y) (map (evS j) Q) := by
  rw [sub₁]
  induction Q using MvPolynomial.induction_on with
  | C z => rw [aeval_C, map_C, eval_C, MvPolynomial.algebraMap_apply, map_C, eval_C]; rfl
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, hp, map_X, eval_X]
    rcases i with i | i <;> simp [pv]

omit [Fintype ι] [DecidableEq ι] in
theorem eval_map_aeval_poly (g : ι → MvPolynomial ι RSeq) (p : MvPolynomial ι RSeq) (j : ℕ)
    (y : ι → ℝ) : eval y (map (evS j) (aeval g p)) = eval (pv g j y) (map (evS j) p) := by
  induction p using MvPolynomial.induction_on with
  | C z => rw [aeval_C, map_C, eval_C, MvPolynomial.algebraMap_apply, map_C, eval_C]; rfl
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, aeval_X, hp, map_X, eval_X]; rfl

/-- The properties of the sequence of potentials that are used along orbits. -/
structure JetSeq (P : LocalModel ι) (g : MvPolynomial ι RSeq) (σ : ι → MvPolynomial ι RSeq)
    (κ : ℕ → ℝ) (M : ℕ) : Prop where
  grad : ∀ j x, ‖x‖ ≤ 1 → ‖pv σ j x - gd g j (pv (ups P.HS σ) j x)‖ ≤ κ j * ‖x‖ ^ M
  val : ∀ j x, ‖x‖ ≤ 1 → |gv g (j + 1) x - (gv g j (pv (ups P.HS σ) j x)
    - pv σ j x ⬝ᵥ pv (ups P.HS σ) j x + pv σ j x ⬝ᵥ x
    + eval (Sum.elim (pv σ j x) x) (map (evS j) P.HS))| ≤ κ j * ‖x‖ ^ M
  step : ∀ j x, ‖x‖ ≤ 1 → ‖gd g (j + 1) x - (pv σ j x
    + fun i => eval (Sum.elim (pv σ j x) x) (map (evS j) (pderiv (.inr i) P.HS)))‖ ≤ κ j * ‖x‖ ^ M
  bound : ∀ j x, ‖x‖ ≤ 1 → ‖pv σ j x‖ ≤ κ j ∧ ‖gd g j x‖ ≤ κ j ∧ |gv g j x| ≤ κ j
  lip : ∀ j x y, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → |gv g j x - gv g j y| ≤ κ j * ‖x - y‖ ∧
    ‖gd g j x - gd g j y‖ ≤ κ j * ‖x - y‖

omit [Fintype ι] [DecidableEq ι] in
theorem gv_shift (g : MvPolynomial ι RSeq) (j : ℕ) (y : ι → ℝ) :
    eval y (map (evS j) (map shiftS g)) = gv g (j + 1) y := by
  rw [gv, MvPolynomial.map_map]; rfl

/-- **The sequence of jets.** For each polynomial `F` without constant term there is a potential
over the ring of sequences that starts with `F` and follows the return map up to high order. -/
theorem exists_jetSeq (P : LocalModel ι) (F : MvPolynomial ι ℝ) (hF : constantCoeff F = 0) (M : ℕ) :
    ∃ (g : MvPolynomial ι RSeq) (σ : ι → MvPolynomial ι RSeq) (C : ℝ) (n : ℕ), 1 ≤ C ∧
      map (evS 0) g = F ∧ JetSeq P g σ (fun k => C * (1 + (k : ℝ)) ^ n) M := by
  classical
  obtain ⟨m, hm0, hm⟩ := exists_pos_le_weights P.w P.w_pos
  set v : ι → ℝ≥0 := fun i => P.w i + m with hv
  have hH : Gain v m P.HS := P.gain_HS hm0 hm
  obtain ⟨vm, hvm0, hvm⟩ : ∃ vm : ℝ≥0, 0 < vm ∧ ∀ i, v i ≤ vm :=
    ⟨1 + ∑ i, v i, by positivity, fun i =>
      (Finset.single_le_sum (fun i _ => by positivity) (Finset.mem_univ i)).trans
        (le_add_of_nonneg_left zero_le_one)⟩
  set c : ℝ≥0 := M * vm + vm with hc
  have hMc : (M : ℝ≥0) * vm ≤ c := le_add_of_nonneg_right (by positivity)
  have hMc' : ∀ i, (M : ℝ≥0) * vm ≤ c - v i := fun i =>
    le_tsub_of_add_le_right (by rw [hc]; gcongr; exact hvm i)
  obtain ⟨g, σ, h1, _, h3, h4⟩ := exists_jet_sequence hH shiftS sumS sumS_zero shiftS_sumS (evS 0)
    evS_zero_sumS (algebraMap ℝ RSeq) (fun x => evS_algebraMap 0 x) c F hF
  -- the five kinds of polynomials
  obtain ⟨C₁, n₁, hC₁, k1⟩ :=
      exists_common_growth (α := ι) (p := fun i k z => ∀ x : ι → ℝ, ‖x‖ ≤ 1 →
      |eval x (map (evS k) (σ i - aeval (ups P.HS σ) (pderiv i g)))| ≤ z * ‖x‖ ^ M)
    (fun i k a b hab h x hx => (h x hx).trans (by gcongr))
    (fun i => exists_growth_high hvm hvm0 hMc (h3 i))
  obtain ⟨C₂, n₂, hC₂, k2⟩ := exists_growth_high hvm hvm0 hMc h4
  have h5 : ∀ i, pderiv i (map shiftS g) - (σ i + sub₁ (pderiv (.inr i) P.HS) σ) ∈
      wIdeal RSeq v (c - v i) := by
    intro i
    have := Ideal.add_mem _ (pderiv_mem_wIdeal h4 i)
      (wIdeal_anti v tsub_le_self (pderiv_jetAct_mem h3 i))
    rw [map_sub] at this
    simpa using this
  obtain ⟨C₃, n₃, hC₃, k3⟩ :=
      exists_common_growth (α := ι) (p := fun i k z => ∀ x : ι → ℝ, ‖x‖ ≤ 1 →
      |eval x (map (evS k) (pderiv i (map shiftS g) - (σ i + sub₁ (pderiv (.inr i) P.HS) σ)))|
        ≤ z * ‖x‖ ^ M)
    (fun i k a b hab h x hx => (h x hx).trans (by gcongr))
    (fun i => exists_growth_high hvm hvm0 (hMc' i) (h5 i))
  have hpoly : ∀ p : MvPolynomial ι RSeq, ∃ (C : ℝ) (m : ℕ), 0 ≤ C ∧ ∀ k, ∀ x y : ι → ℝ,
      ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → |eval x (map (evS k) p)| ≤ C * (1 + (k : ℝ)) ^ m ∧
      |eval x (map (evS k) p) - eval y (map (evS k) p)| ≤ C * (1 + (k : ℝ)) ^ m * ‖x - y‖ :=
    exists_growth_poly
  have hmono : ∀ (p : MvPolynomial ι RSeq) (k : ℕ) (a b : ℝ), a ≤ b →
      (∀ x y : ι → ℝ, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → |eval x (map (evS k) p)| ≤ a ∧
        |eval x (map (evS k) p) - eval y (map (evS k) p)| ≤ a * ‖x - y‖) →
      (∀ x y : ι → ℝ, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → |eval x (map (evS k) p)| ≤ b ∧
        |eval x (map (evS k) p) - eval y (map (evS k) p)| ≤ b * ‖x - y‖) :=
    fun p k a b hab h x y hx hy => ⟨(h x y hx hy).1.trans hab, (h x y hx hy).2.trans (by gcongr)⟩
  obtain ⟨C₄, n₄, hC₄, k4⟩ := exists_common_growth (α := ι) (fun i => hmono (σ i))
    (fun i => hpoly (σ i))
  obtain ⟨C₅, n₅, hC₅, k5⟩ := exists_common_growth (α := ι) (fun i => hmono (pderiv i g))
    (fun i => hpoly (pderiv i g))
  obtain ⟨C₆, n₆, hC₆, k6⟩ := hpoly g
  set C := C₁ + C₂ + C₃ + C₄ + C₅ + C₆ with hC
  set n := n₁ + n₂ + n₃ + n₄ + n₅ + n₆ with hn
  have hC0 : 0 ≤ C := by linarith
  have hκ0 : ∀ k : ℕ, 0 ≤ C * (1 + (k : ℝ)) ^ n := fun k => by positivity
  have l1 : ∀ k : ℕ, C₁ * (1 + (k : ℝ)) ^ n₁ ≤ C * (1 + (k : ℝ)) ^ n := fun k =>
    growth_mono (by linarith) (by linarith) (by omega) k
  have l2 : ∀ k : ℕ, C₂ * (1 + (k : ℝ)) ^ n₂ ≤ C * (1 + (k : ℝ)) ^ n := fun k =>
    growth_mono (by linarith) (by linarith) (by omega) k
  have l3 : ∀ k : ℕ, C₃ * (1 + (k : ℝ)) ^ n₃ ≤ C * (1 + (k : ℝ)) ^ n := fun k =>
    growth_mono (by linarith) (by linarith) (by omega) k
  have l4 : ∀ k : ℕ, C₄ * (1 + (k : ℝ)) ^ n₄ ≤ C * (1 + (k : ℝ)) ^ n := fun k =>
    growth_mono (by linarith) (by linarith) (by omega) k
  have l5 : ∀ k : ℕ, C₅ * (1 + (k : ℝ)) ^ n₅ ≤ C * (1 + (k : ℝ)) ^ n := fun k =>
    growth_mono (by linarith) (by linarith) (by omega) k
  have l6 : ∀ k : ℕ, C₆ * (1 + (k : ℝ)) ^ n₆ ≤ C * (1 + (k : ℝ)) ^ n := fun k =>
    growth_mono (by linarith) (by linarith) (by omega) k
  refine ⟨g, σ, C, n, by linarith, h1, ?_, ?_, ?_, ?_, ?_⟩
  · intro j x hx
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg (hκ0 j) (by positivity))]
    intro i
    have := (k1 i j x hx).trans (mul_le_mul_of_nonneg_right (l1 j) (by positivity))
    rw [map_sub, map_sub, eval_map_aeval_poly] at this
    exact this
  · intro j x hx
    have := (k2 j x hx).trans (mul_le_mul_of_nonneg_right (l2 j) (by positivity))
    rw [map_sub, map_sub, gv_shift] at this
    have e1 : eval x (map (evS j) (jetAct P.HS g σ)) = gv g j (pv (ups P.HS σ) j x)
        - pv σ j x ⬝ᵥ pv (ups P.HS σ) j x + pv σ j x ⬝ᵥ x
        + eval (Sum.elim (pv σ j x) x) (map (evS j) P.HS) := by
      rw [jetAct]
      simp only [map_add, map_sub, map_sum, map_mul, map_X, eval_X, eval_map_aeval_poly,
        eval_map_sub₁]
      rfl
    rw [e1] at this
    exact this
  · intro j x hx
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg (hκ0 j) (by positivity))]
    intro i
    have := (k3 i j x hx).trans (mul_le_mul_of_nonneg_right (l3 j) (by positivity))
    rw [map_sub, map_sub, map_add, map_add, eval_map_sub₁, pderiv_map,
      MvPolynomial.map_map] at this
    exact this
  · intro j x hx
    refine ⟨?_, ?_, (k6 j x x hx hx).1.trans (l6 j)⟩
    · rw [pi_norm_le_iff_of_nonneg (hκ0 j)]
      exact fun i => (k4 i j x x hx hx).1.trans (l4 j)
    · rw [pi_norm_le_iff_of_nonneg (hκ0 j)]
      exact fun i => (k5 i j x x hx hx).1.trans (l5 j)
  · intro j x y hx hy
    refine ⟨(k6 j x y hx hy).2.trans (mul_le_mul_of_nonneg_right (l6 j) (norm_nonneg _)), ?_⟩
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg (hκ0 j) (norm_nonneg _))]
    exact fun i => (k5 i j x y hx hy).2.trans (mul_le_mul_of_nonneg_right (l5 j) (norm_nonneg _))

namespace LocalModel

variable (P : LocalModel ι)

/-- The Lipschitz estimates of the nonlinear terms on a ball. -/
theorem exists_lipschitz (R : ℝ) (hR : 1 ≤ R) : ∃ L, 0 ≤ L ∧ ∀ s s' u : ι → ℝ,
    ‖s‖ ≤ R → ‖s'‖ ≤ R → ‖u‖ ≤ 1 →
    ‖P.dσ s u - P.dσ s' u‖ ≤ L * ‖u‖ * ‖s - s'‖ ∧ ‖P.du s u - P.du s' u‖ ≤ L * ‖s - s'‖ ∧
    |eval (Sum.elim s u) P.h - eval (Sum.elim s' u) P.h| ≤ L * ‖s - s'‖ := by
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  obtain ⟨L₁, hL₁, h1⟩ := exists_common_const (α := ι) (p := fun i C => ∀ s s' u : ι → ℝ,
      ‖s‖ ≤ R → ‖s'‖ ≤ R → ‖u‖ ≤ R → |eval (Sum.elim s u) (pderiv (.inl i) P.h) -
        eval (Sum.elim s' u) (pderiv (.inl i) P.h)| ≤ C * ‖u‖ * ‖s - s'‖)
    (fun i a b hab h s s' u hs hs' hu => (h s s' u hs hs' hu).trans (by gcongr))
    (fun i => exists_lipschitz_mul _ (fun ν hν => (P.mon_inl hν).2) R hR0)
  obtain ⟨L₂, hL₂, h2⟩ := exists_common_const (α := ι) (p := fun i C => ∀ x y : ι ⊕ ι → ℝ,
      ‖x‖ ≤ R → ‖y‖ ≤ R → |eval x (pderiv (.inr i) P.h) - eval y (pderiv (.inr i) P.h)| ≤
        C * ‖x - y‖)
    (fun i a b hab h x y hx hy => (h x y hx hy).trans (by gcongr))
    (fun i => by
      obtain ⟨C, hC, h⟩ := exists_lipschitz_poly (pderiv (.inr i) P.h) R hR0
      exact ⟨C, hC, fun x y hx hy => (h x y hx hy).2⟩)
  obtain ⟨L₃, hL₃, h3⟩ := exists_lipschitz_poly P.h R hR0
  refine ⟨L₁ + L₂ + L₃, by positivity, fun s s' u hs hs' hu => ?_⟩
  have hu' := hu.trans hR
  have e1 := norm_sum_elim_le hR0 hs hu'
  have e2 := norm_sum_elim_le hR0 hs' hu'
  have e3 := norm_sum_elim_sub_left s s' u
  refine ⟨?_, ?_, ?_⟩
  · rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    refine (h1 i s s' u hs hs' hu').trans ?_
    gcongr; linarith
  · rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    refine (h2 i _ _ e1 e2).trans ?_
    gcongr; linarith
  · refine (h3 _ _ e1 e2).2.trans ?_
    gcongr; linarith

theorem Lam_inv_pow_mulVec (j : ℕ) (x : ι → ℝ) :
    (P.Lam⁻¹ ^ j).mulVec ((P.Lam ^ j).mulVec x) = x := by
  rw [Matrix.mulVec_mulVec, Matrix.inv_pow', Matrix.nonsing_inv_mul, Matrix.one_mulVec]
  rw [Matrix.det_pow]; exact P.isUnit_det_Lam.pow _

theorem transpose_pow_mulVec_dotProduct (j : ℕ) (x y : ι → ℝ) :
    (P.Lam.transpose ^ j).mulVec x ⬝ᵥ y = x ⬝ᵥ (P.Lam ^ j).mulVec y := by
  rw [← Matrix.transpose_pow, Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]

/-- One return: the error of the gradient and the change of the first coordinate. -/
theorem one_step {g : MvPolynomial ι RSeq} {σ : ι → MvPolynomial ι RSeq} {κ : ℕ → ℝ} {M : ℕ}
    (hJ : JetSeq P g σ κ M) {C₁ L₂ R L a p K η r : ℝ} (hC₁ : 1 ≤ C₁) (hL₂ : 0 ≤ L₂) (hR : 1 ≤ R)
    (hL : 0 ≤ L) (hK : 1 ≤ K) (hη : 0 ≤ η) (hr1 : r ≤ 1)
    (hΛ : ∀ (k : ℕ) (x : ι → ℝ), ‖(P.Lam ^ k).mulVec x‖ ≤ C₁ * ‖x‖ ∧
      ‖(P.Lam.transpose ^ k).mulVec x‖ ≤ C₁ * ‖x‖)
    (hL₂' : ∀ s s' u : ι → ℝ, ‖s‖ ≤ 2 * r → ‖s'‖ ≤ 2 * r → ‖u‖ ≤ r →
      ‖P.du s u - P.du s' u‖ ≤ L₂ * ‖s - s'‖)
    (hL' : ∀ s s' u : ι → ℝ, ‖s‖ ≤ R → ‖s'‖ ≤ R → ‖u‖ ≤ 1 →
      ‖P.dσ s u - P.dσ s' u‖ ≤ L * ‖u‖ * ‖s - s'‖ ∧
      |eval (Sum.elim s u) P.h - eval (Sum.elim s' u) P.h| ≤ L * ‖s - s'‖)
    {j : ℕ} (hκ : κ j ≤ K) {s u s' u' : ι → ℝ} (hstep : P.VStep s u s' u') (hsr : ‖s‖ ≤ r)
    (hu : ‖u‖ ≤ 1) (hur' : ‖u'‖ ≤ r) (ha : ∀ x, ‖(P.Lam ^ j).mulVec x‖ ≤ a * ‖x‖) (ha0 : 0 ≤ a)
    (hap : a * ‖u'‖ ≤ p) (hX : ‖(P.Lam ^ (j + 1)).mulVec u'‖ ≤ 1)
    (hY : ‖(P.Lam ^ j).mulVec u‖ ≤ 1 / 2)
    (hXη : K * ‖(P.Lam ^ (j + 1)).mulVec u'‖ ^ M ≤ η)
    (hsR : ‖(P.Lam.transpose ^ j).mulVec (pv σ j ((P.Lam ^ (j + 1)).mulVec u'))‖ ≤ R)
    (hp1 : C₁ * K * (p * L) ≤ 1 / 2) (hp2 : p * L * (R + 1) ≤ 1 / 2)
    (hE : 2 * C₁ * (‖s - (P.Lam.transpose ^ j).mulVec (gd g j ((P.Lam ^ j).mulVec u))‖ + η) ≤ r) :
    ‖s' - (P.Lam.transpose ^ (j + 1)).mulVec (gd g (j + 1) ((P.Lam ^ (j + 1)).mulVec u'))‖ + η ≤
      ((C₁ + L₂) * (2 * C₁) + C₁ + 1) *
        (‖s - (P.Lam.transpose ^ j).mulVec (gd g j ((P.Lam ^ j).mulVec u))‖ + η) ∧
    |(u' ⬝ᵥ s' - P.gen s u') - u' ⬝ᵥ s' + gv g (j + 1) ((P.Lam ^ (j + 1)).mulVec u')
        + u ⬝ᵥ s - gv g j ((P.Lam ^ j).mulVec u)| ≤
      K * ((2 * Fintype.card ι + Fintype.card ι * C₁ + L + 1) * (2 * C₁) + 1) *
        (‖s - (P.Lam.transpose ^ j).mulVec (gd g j ((P.Lam ^ j).mulVec u))‖ + η) := by
  obtain ⟨hstep1, hstep2⟩ := hstep
  have hs : ‖s‖ ≤ 1 := hsr.trans hr1
  have hu' : ‖u'‖ ≤ 1 := hur'.trans hr1
  set X := (P.Lam ^ (j + 1)).mulVec u' with hXdef
  set Y := (P.Lam ^ j).mulVec u with hYdef
  set sv := pv σ j X with hsv
  set υ := pv (ups P.HS σ) j X with hυdef
  set s₀ := (P.Lam.transpose ^ j).mulVec sv with hs₀
  set E := ‖s - (P.Lam.transpose ^ j).mulVec (gd g j Y)‖ with hEdef
  have hE0 : 0 ≤ E := norm_nonneg _
  have hC0 : 0 ≤ C₁ := zero_le_one.trans hC₁
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hp0 : 0 ≤ p := (mul_nonneg ha0 (norm_nonneg _)).trans hap
  have hinv : (P.Lam⁻¹ ^ (j + 1)).mulVec X = u' := P.Lam_inv_pow_mulVec _ _
  have hυ : υ = X + (P.Lam ^ j).mulVec (P.dσ s₀ u') := by
    funext i
    have h1 := P.eval_pderiv_inl_HS j sv X i
    rw [hinv] at h1
    rw [hυdef, pv, ups, map_add, map_add, map_X, eval_X, eval_map_sub₁, h1]
    rfl
  have hY' : Y = X + (P.Lam ^ j).mulVec (P.dσ s u') := by
    rw [hYdef, hstep1, Matrix.mulVec_add, Matrix.mulVec_mulVec, ← pow_succ]
  set d := ‖s - s₀‖ with hd
  have hd0 : 0 ≤ d := norm_nonneg _
  have hy : ‖Y - υ‖ ≤ p * L * d := by
    have h1 : Y - υ = (P.Lam ^ j).mulVec (P.dσ s u' - P.dσ s₀ u') := by
      rw [hY', hυ, Matrix.mulVec_sub]; abel
    rw [h1]
    calc _ ≤ a * ‖P.dσ s u' - P.dσ s₀ u'‖ := ha _
      _ ≤ a * (L * ‖u'‖ * d) :=
          mul_le_mul_of_nonneg_left (hL' s s₀ u' (hs.trans hR) hsR hu').1 ha0
      _ = (a * ‖u'‖) * (L * d) := by ring
      _ ≤ p * (L * d) := mul_le_mul_of_nonneg_right hap (by positivity)
      _ = _ := by ring
  have hdR : d ≤ R + 1 := by
    have := norm_sub_le s s₀
    linarith
  have hpL : 0 ≤ p * L := by positivity
  have hυ1 : ‖υ‖ ≤ 1 := by
    have h1 : υ = Y - (Y - υ) := by abel
    have h2 : p * L * d ≤ 1 / 2 := (mul_le_mul_of_nonneg_left hdR hpL).trans hp2
    rw [h1]
    have := norm_sub_le Y (Y - υ)
    linarith
  have hY1 : ‖Y‖ ≤ 1 := by linarith
  have hκη : κ j * ‖X‖ ^ M ≤ η :=
    (mul_le_mul_of_nonneg_right hκ (by positivity)).trans hXη
  have hpL1 : p * L ≤ 1 / 2 := by
    have h1 : 1 ≤ C₁ * K := one_le_mul_of_one_le_of_one_le hC₁ hK
    nlinarith
  have hyd : ‖Y - υ‖ ≤ d := hy.trans (by nlinarith)
  -- the distance of `s` and `s₀`
  have hdE : d ≤ 2 * C₁ * (E + η) := by
    have h1 : s - s₀ = (s - (P.Lam.transpose ^ j).mulVec (gd g j Y)) +
        (P.Lam.transpose ^ j).mulVec (gd g j Y - gd g j υ) -
        (P.Lam.transpose ^ j).mulVec (sv - gd g j υ) := by
      rw [hs₀, Matrix.mulVec_sub, Matrix.mulVec_sub]; abel
    have h2 : ‖(P.Lam.transpose ^ j).mulVec (gd g j Y - gd g j υ)‖ ≤ C₁ * (K * (p * L * d)) := by
      refine ((hΛ j _).2).trans (mul_le_mul_of_nonneg_left ?_ hC0)
      refine ((hJ.lip j Y υ hY1 hυ1).2).trans ?_
      exact (mul_le_mul_of_nonneg_right hκ (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hy hK0)
    have h3 : ‖(P.Lam.transpose ^ j).mulVec (sv - gd g j υ)‖ ≤ C₁ * η := by
      refine ((hΛ j _).2).trans (mul_le_mul_of_nonneg_left ?_ hC0)
      exact (hJ.grad j X hX).trans hκη
    have h4 : d ≤ E + C₁ * (K * (p * L * d)) + C₁ * η := by
      refine (le_of_eq (congrArg norm h1)).trans ?_
      refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) h3)
      exact add_le_add le_rfl h2
    have h5 : C₁ * (K * (p * L * d)) = (C₁ * K * (p * L)) * d := by ring
    have h6 : (C₁ * K * (p * L)) * d ≤ 1 / 2 * d := mul_le_mul_of_nonneg_right hp1 hd0
    nlinarith
  have hd1 : d ≤ r := hdE.trans hE
  have hs₀2 : ‖s₀‖ ≤ 2 * r := by
    have h1 : s₀ = s - (s - s₀) := by abel
    rw [h1]
    have := norm_sub_le s (s - s₀)
    linarith
  constructor
  · -- the gradient
    set hu₁ : ι → ℝ := fun i => eval (Sum.elim sv X) (map (evS j) (pderiv (.inr i) P.HS)) with hu₁d
    have h1 : (P.Lam.transpose ^ (j + 1)).mulVec hu₁ = P.du s₀ u' := by
      funext i
      have := P.eval_pderiv_inr_HS j sv X i
      rw [hinv] at this
      exact this
    have h2 : (P.Lam.transpose ^ (j + 1)).mulVec sv = P.Lam.transpose.mulVec s₀ := by
      rw [hs₀, Matrix.mulVec_mulVec, ← pow_succ']
    have h3 : s' - (P.Lam.transpose ^ (j + 1)).mulVec (gd g (j + 1) X) =
        P.Lam.transpose.mulVec (s - s₀) + (P.du s u' - P.du s₀ u') -
        (P.Lam.transpose ^ (j + 1)).mulVec (gd g (j + 1) X - (sv + hu₁)) := by
      rw [Matrix.mulVec_sub _ (gd g (j + 1) X), Matrix.mulVec_add, Matrix.mulVec_sub, h1, h2,
        hstep2]
      abel
    have h4 : ‖P.Lam.transpose.mulVec (s - s₀)‖ ≤ C₁ * d := by
      have := (hΛ 1 (s - s₀)).2
      rwa [pow_one] at this
    have h5 : ‖P.du s u' - P.du s₀ u'‖ ≤ L₂ * d :=
        hL₂' s s₀ u' (by linarith [norm_nonneg s]) hs₀2 hur'
    have h6 : ‖(P.Lam.transpose ^ (j + 1)).mulVec (gd g (j + 1) X - (sv + hu₁))‖ ≤ C₁ * η :=
      ((hΛ (j + 1) _).2).trans (mul_le_mul_of_nonneg_left ((hJ.step j X hX).trans hκη) hC0)
    have h7 : ‖s' - (P.Lam.transpose ^ (j + 1)).mulVec (gd g (j + 1) X)‖ ≤
        C₁ * d + L₂ * d + C₁ * η := by
      rw [h3]
      exact (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h4 h5)) h6)
    have h8 : (C₁ + L₂) * d ≤ (C₁ + L₂) * (2 * C₁ * (E + η)) :=
      mul_le_mul_of_nonneg_left hdE (by positivity)
    have h9 : 0 ≤ C₁ * E := by positivity
    nlinarith
  · -- the first coordinate
    set H₀ := eval (Sum.elim s₀ u') P.h with hH₀
    have h1 : eval (Sum.elim sv X) (map (evS j) P.HS) = H₀ := by
      rw [P.eval_map_HS, hinv]
    have h2 := (hJ.val j X hX).trans hκη
    rw [h1] at h2
    have h3 : sv ⬝ᵥ X = s₀ ⬝ᵥ P.Lam.mulVec u' := by
      rw [hs₀, P.transpose_pow_mulVec_dotProduct, Matrix.mulVec_mulVec, ← pow_succ]
    have h4 : sv ⬝ᵥ Y = s₀ ⬝ᵥ u := by
      rw [hs₀, P.transpose_pow_mulVec_dotProduct]
    set ρ := gv g (j + 1) X - (gv g j υ - sv ⬝ᵥ υ + sv ⬝ᵥ X + H₀) with hρ
    have h5 : (u' ⬝ᵥ s' - P.gen s u') - u' ⬝ᵥ s' + gv g (j + 1) X + u ⬝ᵥ s - gv g j Y =
        (s - s₀) ⬝ᵥ u + sv ⬝ᵥ (Y - υ) - (s - s₀) ⬝ᵥ P.Lam.mulVec u'
        - (eval (Sum.elim s u') P.h - H₀) + (gv g j υ - gv g j Y) + ρ := by
      rw [hρ, LocalModel.gen, sub_dotProduct, sub_dotProduct, dotProduct_sub, h4, h3,
        dotProduct_comm u s]
      ring
    set n : ℝ := (Fintype.card ι : ℝ) with hn
    have hn0 : 0 ≤ n := Nat.cast_nonneg _
    have b1 : |(s - s₀) ⬝ᵥ u| ≤ n * d := by
      refine (abs_dotProduct_le _ _).trans ?_
      exact mul_le_of_le_one_right (by positivity) hu
    have b2 : |sv ⬝ᵥ (Y - υ)| ≤ n * K * d := by
      refine (abs_dotProduct_le _ _).trans ?_
      have : ‖sv‖ ≤ K := (hJ.bound j X hX).1.trans hκ
      gcongr
    have b3 : |(s - s₀) ⬝ᵥ P.Lam.mulVec u'| ≤ n * C₁ * d := by
      refine (abs_dotProduct_le _ _).trans ?_
      have h6 : ‖P.Lam.mulVec u'‖ ≤ C₁ := by
        have := (hΛ 1 u').1
        rw [pow_one] at this
        exact this.trans (mul_le_of_le_one_right hC0 hu')
      calc n * d * ‖P.Lam.mulVec u'‖ ≤ n * d * C₁ :=
            mul_le_mul_of_nonneg_left h6 (by positivity)
        _ = _ := by ring
    have b4 : |eval (Sum.elim s u') P.h - H₀| ≤ L * d := (hL' s s₀ u' (hs.trans hR) hsR hu').2
    have b5 : |gv g j υ - gv g j Y| ≤ K * d := by
      refine ((hJ.lip j υ Y hυ1 hY1).1).trans ?_
      rw [norm_sub_rev]
      exact mul_le_mul hκ hyd (norm_nonneg _) hK0
    have b6 : |(s - s₀) ⬝ᵥ u + sv ⬝ᵥ (Y - υ) - (s - s₀) ⬝ᵥ P.Lam.mulVec u'
        - (eval (Sum.elim s u') P.h - H₀) + (gv g j υ - gv g j Y) + ρ| ≤
        n * d + n * K * d + n * C₁ * d + L * d + K * d + η :=
      abs_six_le b1 b2 b3 b4 b5 h2
    rw [h5]
    exact b6.trans (one_step_arith hn0 hC0 hL hK hd0 hE0 hη hdE)

end LocalModel

end ContactRigidity
