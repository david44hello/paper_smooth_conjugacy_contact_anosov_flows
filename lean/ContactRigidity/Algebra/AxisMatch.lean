-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ContactRigidity.Algebra.AxisSubst
public import ContactRigidity.Algebra.BalancedLinChange

/-!
# Two families of potentials that agree below one weight

The variables of weight below `b` on both sides are identified, and the two families of potentials
have the same terms of weight below `b`. The changes of coordinates on the second side are
applied to the families.
-/

@[expose] public section

open MvPolynomial
open scoped NNReal

namespace ContactRigidity

variable {ι σ τ : Type} [Fintype ι] [Fintype σ] [Fintype τ] {𝔭 𝔮 : Type*}

/-- The vector `v` lies on the axis `i` and is not zero. -/
def OnAxis {κ : Type*} (v : κ → ℝ) (i : κ) : Prop := v i ≠ 0 ∧ ∀ k, k ≠ i → v k = 0

/-- The linear part of the second family is a polynomial in the linear part of the first one. -/
def IsPolyIn (F : 𝔭 → MvPolynomial ι ℝ) (F' : 𝔭 → MvPolynomial τ ℝ) : Prop :=
  ∃ Q : τ → MvPolynomial ι ℝ, ∀ x t, linPart (F' x) t = eval (linPart (F x)) (Q t)

/-- The variables of weight below `b` on both sides are identified by `j` and `j'`, all stationary
values are equal through weight `c`, and the potentials agree below weight `b`. -/
structure Matches (c b : ℝ≥0) (w : ι → ℝ≥0) (j : σ → ι) (F : 𝔭 → MvPolynomial ι ℝ)
    (G : 𝔮 → MvPolynomial ι ℝ) (ω : τ → ℝ≥0) (j' : σ → τ) (F' : 𝔭 → MvPolynomial τ ℝ)
    (G' : 𝔮 → MvPolynomial τ ℝ) : Prop where
  pos : ∀ i, 0 < w i
  inj : Function.Injective j
  lt : ∀ s, w (j s) < b
  cov : ∀ i, w i < b → ∃ s, j s = i
  pos' : ∀ t, 0 < ω t
  inj' : Function.Injective j'
  wt : ∀ s, ω (j' s) = w (j s)
  cov' : ∀ t, ω t < b → ∃ s, j' s = t
  stat : ∀ x y, SameStat c w (F x) (G y) ω (F' x) (G' y)
  lowF : ∀ x m, monWeight (w ∘ j) m < b →
    (F' x).coeff (m.mapDomain j') = (F x).coeff (m.mapDomain j)
  lowG : ∀ y m, monWeight (w ∘ j) m < b →
    (G' y).coeff (m.mapDomain j') = (G y).coeff (m.mapDomain j)
  zeroF' : ∀ x, constantCoeff (F' x) = 0
  zeroG' : ∀ y, constantCoeff (G' y) = 0

namespace Matches

variable {c b : ℝ≥0} {w : ι → ℝ≥0} {j : σ → ι} {F : 𝔭 → MvPolynomial ι ℝ}
  {G : 𝔮 → MvPolynomial ι ℝ} {ω : τ → ℝ≥0} {j' : σ → τ} {F' : 𝔭 → MvPolynomial τ ℝ}
  {G' : 𝔮 → MvPolynomial τ ℝ}

theorem swap (h : Matches c b w j F G ω j' F' G') : Matches c b w j G F ω j' G' F' where
  pos := h.pos
  inj := h.inj
  lt := h.lt
  cov := h.cov
  pos' := h.pos'
  inj' := h.inj'
  wt := h.wt
  cov' := h.cov'
  stat y x := ((sameStat_swap c w h.pos (G y) (F x)).trans h.pos (h.stat x y)).trans h.pos'
    (sameStat_swap c ω h.pos' (F' x) (G' y))
  lowF := h.lowG
  lowG := h.lowF
  zeroF' := h.zeroG'
  zeroG' := h.zeroF'

theorem wt' (h : Matches c b w j F G ω j' F' G') : ω ∘ j' = w ∘ j := funext h.wt

theorem lin (h : Matches c b w j F G ω j' F' G') (x : 𝔭) :
    linPart (F' x) ∘ j' = linPart (F x) ∘ j := by
  funext s
  have := h.lowF x (Finsupp.single s 1) (by rw [monWeight_single_one]; exact h.lt s)
  rwa [Finsupp.mapDomain_single, Finsupp.mapDomain_single] at this

theorem weight_cut {ρ : Type*} [Fintype ρ] {j₀ : σ → ρ} (hj : Function.Injective j₀)
    {ν : σ → ℝ≥0} {P : MvPolynomial ρ ℝ} {m : σ →₀ ℕ} (hm : (cut hj ν (· = b) P).coeff m ≠ 0) :
    monWeight ν m = b := by
  by_contra hcon
  exact hm (coeff_cut_of_not hj (P := (· = b)) P hcon)

/-- The equation at weight `b`. -/
theorem eqn (h : Matches c b w j F G ω j' F' G') (hb : 0 < b) (hbc : b ≤ c) (x : 𝔭) (y : 𝔮) :
    (∑ i : {i // w i = b}, linPart (F x) i.1 * linPart (G y) i.1) +
      eval (linPart (G y) ∘ j) (cut h.inj (w ∘ j) (· = b) (F x)) +
      eval (linPart (F x) ∘ j) (cut h.inj (w ∘ j) (· = b) (G y)) =
    (∑ t : {t // ω t = b}, linPart (F' x) t.1 * linPart (G' y) t.1) +
      eval (linPart (G y) ∘ j) (cut h.inj' (w ∘ j) (· = b) (F' x)) +
      eval (linPart (F x) ∘ j) (cut h.inj' (w ∘ j) (· = b) (G' y)) := by
  classical
  obtain ⟨a, u, h1⟩ := exists_isCritMod c w h.pos (F x) (G y)
  obtain ⟨a', u', h1'⟩ := exists_isCritMod c ω h.pos' (F' x) (G' y)
  obtain ⟨a₀, u₀, h0⟩ := exists_isCritMod c (w ∘ j) (fun s => h.pos _)
    (cut h.inj (w ∘ j) (· < b) (F x)) (cut h.inj (w ∘ j) (· < b) (G y))
  have hzero : ∀ P : MvPolynomial ι ℝ, ∀ m, monWeight (w ∘ j) m = b →
      (cut h.inj (w ∘ j) (· < b) P).coeff m = 0 := fun P m hm =>
    coeff_cut_of_not h.inj (P := (· < b)) P (by rw [hm]; exact lt_irrefl b)
  have e1 := coeff_critValue_cut h.pos hb hbc h.inj h.lt h.cov
    (fun m hm => coeff_cut_of h.inj (P := (· < b)) (F x) hm)
    (fun m hm => coeff_cut_of h.inj (P := (· < b)) (G y) hm) (hzero _) (hzero _) h1 h0
  have h0' : IsCritMod c (ω ∘ j') (cut h.inj (w ∘ j) (· < b) (F x))
      (cut h.inj (w ∘ j) (· < b) (G y)) a₀ u₀ := by rw [h.wt']; exact h0
  have e2 := coeff_critValue_cut (F₀ := cut h.inj (w ∘ j) (· < b) (F x))
    (G₀ := cut h.inj (w ∘ j) (· < b) (G y)) h.pos' hb hbc h.inj'
    (fun s => by rw [h.wt]; exact h.lt s) h.cov'
    (fun m hm => by
      rw [h.wt'] at hm
      rw [h.lowF x m hm]; exact coeff_cut_of h.inj (P := (· < b)) (F x) hm)
    (fun m hm => by
      rw [h.wt'] at hm
      rw [h.lowG y m hm]; exact coeff_cut_of h.inj (P := (· < b)) (G y) hm)
    (by rw [h.wt']; exact hzero _) (by rw [h.wt']; exact hzero _) h1' h0'
  have e3 := h.stat x y a u a' u' h1 h1' b hbc
  rw [h.wt', h.lin, h.swap.lin] at e2
  rw [AddMonoidAlgebra.coeff_sub_apply] at e1 e2 e3
  have hs : ∀ {ρ : Type} [Fintype ρ] (ν : ρ → ℝ≥0) (f : ρ → ℝ),
      ∑ i : {i // ν i = b}, f i.1 = ∑ i with ν i = b, f i := by
    intro ρ _ ν f
    exact (Finset.sum_subtype _ (by simp) f).symm
  rw [hs w fun i => linPart (F x) i * linPart (G y) i,
    hs ω fun t => linPart (F' x) t * linPart (G' y) t, ← e1, ← e2]
  linarith

/-- The linear coefficients of small weight vanish at a label on an axis of weight at least `b`,
first side. -/
theorem low_zero (h : Matches c b w j F G ω j' F' G') {x : 𝔭} {i : ι}
    (hx : OnAxis (linPart (F x)) i) (hi : b ≤ w i) : linPart (F x) ∘ j = 0 := by
  funext s
  exact hx.2 _ fun hs => absurd (h.lt s) (not_lt.2 (hs ▸ hi))

/-- The same at a label on an axis of the second side. -/
theorem low_zero' (h : Matches c b w j F G ω j' F' G') {x : 𝔭} {t : τ}
    (hx : OnAxis (linPart (F' x)) t) (ht : b ≤ ω t) : linPart (F x) ∘ j = 0 := by
  rw [← h.lin]
  funext s
  exact hx.2 _ fun hs => absurd (h.lt s) (not_lt.2 (h.wt s ▸ hs ▸ ht))

/-- A balanced change of coordinates on the second side. -/
theorem balanced (h : Matches c b w j F G ω j' F' G') (hb : 0 < b) (hbc : b ≤ c)
    (H : MvPolynomial (τ ⊕ τ) ℝ) (hH : IsBalanced ω b H)
    (hlow : ∀ m, H.coeff m ≠ 0 → ∀ t, m (.inl t) ≠ 0 → ω t < b) :
    ∃ (F₁ : 𝔭 → MvPolynomial τ ℝ) (G₁ : 𝔮 → MvPolynomial τ ℝ),
      Matches c b w j F G ω j' F₁ G₁ ∧
      (∀ x t, linPart (F₁ x) t = linPart (F' x) t + linPart (evalFst H (linPart (F' x))) t) ∧
      (∀ y, linPart (G₁ y) = linPart (G' y)) ∧
      (∀ x n, monWeight ω n = b →
        (F₁ x).coeff n = (F' x).coeff n + (evalFst H (linPart (F' x))).coeff n) ∧
      (∀ y n, monWeight ω n = b →
        (G₁ y).coeff n = (G' y).coeff n - (evalSnd H (linPart (G' y))).coeff n) := by
  obtain ⟨Φ, Ψ, hst, hΦ, hΨ⟩ := exists_balanced_change_linPart c ω h.pos' hb hbc H hH
    fun m hm => two_le_sum_of_weight hb (fun t => m (.inl t)) (hH m hm).1 (hlow m hm)
  have hF : ∀ x n, monWeight ω n ≤ b →
      (Φ (F' x)).coeff n = (F' x).coeff n + (evalFst H (linPart (F' x))).coeff n := by
    intro x n hn
    by_contra hcon
    refine absurd ((hΦ (F' x) (h.zeroF' x)).2.1 n ?_) (not_lt.2 hn)
    rw [AddMonoidAlgebra.coeff_sub_apply, AddMonoidAlgebra.coeff_sub_apply]
    intro h0; exact hcon (by linarith)
  have hG : ∀ y n, monWeight ω n ≤ b →
      (Ψ (G' y)).coeff n = (G' y).coeff n - (evalSnd H (linPart (G' y))).coeff n := by
    intro y n hn
    by_contra hcon
    refine absurd ((hΨ (G' y) (h.zeroG' y)).2.1 n ?_) (not_lt.2 hn)
    rw [AddMonoidAlgebra.coeff_add, add_apply, AddMonoidAlgebra.coeff_sub_apply]
    intro h0; exact hcon (by linarith)
  refine ⟨fun x => Φ (F' x), fun y => Ψ (G' y), ?_, fun x t => (hΦ _ (h.zeroF' x)).2.2 t,
    fun y => funext fun t => (hΨ _ (h.zeroG' y)).2.2 t, fun x n hn => hF x n hn.le,
    fun y n hn => hG y n hn.le⟩
  exact {
    pos := h.pos
    inj := h.inj
    lt := h.lt
    cov := h.cov
    pos' := h.pos'
    inj' := h.inj'
    wt := h.wt
    cov' := h.cov'
    stat := fun x y => (h.stat x y).trans h.pos' (hst _ _ (h.zeroF' x) (h.zeroG' y))
    lowF := fun x m hm => by
      have hm' : monWeight ω (m.mapDomain j') < b := by
        rwa [monWeight_mapDomain h.inj', h.wt']
      rw [hF x _ hm'.le, ← h.lowF x m hm]
      have : (evalFst H (linPart (F' x))).coeff (m.mapDomain j') = 0 := by
        by_contra hcon
        exact hm'.ne (monWeight_evalFst hH hcon)
      rw [this, add_zero]
    lowG := fun y m hm => by
      have hm' : monWeight ω (m.mapDomain j') < b := by
        rwa [monWeight_mapDomain h.inj', h.wt']
      rw [hG y _ hm'.le, ← h.lowG y m hm]
      have : (evalSnd H (linPart (G' y))).coeff (m.mapDomain j') = 0 := by
        by_contra hcon
        exact hm'.ne (monWeight_evalSnd hH hcon)
      rw [this, sub_zero]
    zeroF' := fun x => (hΦ _ (h.zeroF' x)).1
    zeroG' := fun y => (hΨ _ (h.zeroG' y)).1 }

end Matches

end ContactRigidity
