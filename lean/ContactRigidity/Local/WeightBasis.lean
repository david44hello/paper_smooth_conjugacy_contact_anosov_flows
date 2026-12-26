-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# Decomposition of a real endomorphism by the modulus of the eigenvalues

A real endomorphism whose complex eigenvalues lie in the punctured open unit disc has a block
diagonal matrix, and on each block all complex eigenvalues have the same modulus `exp (-w)`.
-/

@[expose] public section

open Polynomial Module

namespace ContactRigidity

section Eigen

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem isRoot_charpoly_iff (M : Matrix n n ℂ) (z : ℂ) :
    M.charpoly.IsRoot z ↔ ∃ v : n → ℂ, v ≠ 0 ∧ M.mulVec v = z • v := by
  rw [← Matrix.charpoly_mulVecLin, ← Module.End.hasEigenvalue_iff_isRoot_charpoly]
  constructor
  · intro h
    obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    exact ⟨v, hv.2, by simpa using hv.apply_eq_smul⟩
  · rintro ⟨v, hv, h⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector (x := v)
      ⟨Module.End.mem_eigenspace_iff.2 (by simpa using h), hv⟩

theorem isRoot_map_charpoly_iff (M : Matrix n n ℝ) (z : ℂ) :
    (M.charpoly.map (algebraMap ℝ ℂ)).IsRoot z ↔
      ∃ v : n → ℂ, v ≠ 0 ∧ (M.map (algebraMap ℝ ℂ)).mulVec v = z • v := by
  rw [← Matrix.charpoly_map, isRoot_charpoly_iff]

/-- A real polynomial that annihilates a real matrix vanishes at its complex eigenvalues. -/
theorem aeval_eq_zero_of_isRoot (M : Matrix n n ℝ) (p : ℝ[X]) (hp : aeval M p = 0) (z : ℂ)
    (hz : (M.charpoly.map (algebraMap ℝ ℂ)).IsRoot z) : aeval z p = 0 := by
  obtain ⟨v, hv, h⟩ := (isRoot_map_charpoly_iff M z).1 hz
  have h1 : aeval (M.map (algebraMap ℝ ℂ)) p = 0 := by
    have h2 := aeval_algHom_apply (Algebra.ofId ℝ ℂ).mapMatrix M p
    rw [hp, map_zero] at h2
    exact h2
  have h3 : ∀ q : ℝ[X], (aeval (M.map (algebraMap ℝ ℂ)) q).mulVec v = aeval z q • v := by
    intro q
    induction q using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, Matrix.add_mulVec, hp, hq, add_smul]
    | monomial k a =>
      have h4 : ∀ k : ℕ, ((M.map (algebraMap ℝ ℂ)) ^ k).mulVec v = z ^ k • v := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, h, smul_smul, pow_succ]
      rw [aeval_monomial, aeval_monomial, ← Matrix.mulVec_mulVec, h4, Matrix.mulVec_smul,
        Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec, smul_comm,
        ← smul_smul, algebraMap_smul]
  have h5 := h3 p
  rw [h1, Matrix.zero_mulVec] at h5
  exact (smul_eq_zero.1 h5.symm).resolve_right hv

/-- All complex roots of an irreducible real polynomial have the same modulus. -/
theorem norm_eq_of_irreducible {r : ℝ[X]} (hr : Irreducible r) {z z' : ℂ} (hz : aeval z r = 0)
    (hz' : aeval z' r = 0) : ‖z'‖ = ‖z‖ := by
  let q : ℝ[X] := X ^ 2 - C (2 * z.re) * X + C (‖z‖ ^ 2)
  have hq : ∀ y : ℂ, aeval y q = (y - z) * (y - (starRingEnd ℂ) z) := by
    intro y
    have h1 : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * (starRingEnd ℂ) z := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have h2 : ((2 * z.re : ℝ) : ℂ) = z + (starRingEnd ℂ) z := by
      rw [Complex.add_conj]
    have h3 : aeval y q = y ^ 2 - ((2 * z.re : ℝ) : ℂ) * y + ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      have h4 : ∀ a : ℝ, aeval y (C a) = (a : ℂ) := fun a => by rw [aeval_C]; rfl
      rw [show q = X ^ 2 - C (2 * z.re) * X + C (‖z‖ ^ 2) from rfl, map_add, map_sub, map_mul, h4,
        h4, map_pow, aeval_X]
    rw [h3, h1, h2]
    ring
  have h1 : r ∣ q := by
    have h2 := minpoly.eq_of_irreducible hr hz
    have h3 : minpoly ℝ z ∣ q := minpoly.dvd ℝ z (by rw [hq, sub_self, zero_mul])
    rw [← h2] at h3
    exact (dvd_mul_right _ _).trans h3
  have h4 : aeval z' q = 0 := by
    obtain ⟨s, hs⟩ := h1
    rw [hs, map_mul, hz', zero_mul]
  rw [hq] at h4
  rcases mul_eq_zero.1 h4 with h5 | h5
  · rw [sub_eq_zero.1 h5]
  · rw [sub_eq_zero.1 h5, Complex.norm_conj]

end Eigen

theorem aeval_restrict_apply {V : Type*} [AddCommGroup V] [Module ℝ V] (T : V →ₗ[ℝ] V)
    (p : Submodule ℝ V) (hp : ∀ x ∈ p, T x ∈ p) (q : ℝ[X]) (x : p) :
    ((aeval (T.restrict hp) q x : p) : V) = aeval T q x := by
  induction q using Polynomial.induction_on' with
  | add a b ha hb => simp [ha, hb]
  | monomial k a =>
    have h1 : ∀ k : ℕ, ((((T.restrict hp) ^ k) x : p) : V) = (T ^ k) x := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp, ← ih]; rfl
    simp [aeval_monomial, h1, Module.algebraMap_end_apply]

/-- The property of a basis that is adapted to the moduli of the eigenvalues. -/
def IsWeightBasis {V κ : Type*} [AddCommGroup V] [Module ℝ V] [Fintype κ] [DecidableEq κ]
    (T : V →ₗ[ℝ] V) (b : Basis κ ℝ V) (w : κ → ℝ) : Prop :=
  (∀ i, 0 < w i) ∧ (∀ i j, LinearMap.toMatrix b b T i j ≠ 0 → w i = w j) ∧
    ∀ z : ℂ, ((Matrix.of fun i j => Real.exp (w i) * LinearMap.toMatrix b b T i j).charpoly.map
      (algebraMap ℝ ℂ)).IsRoot z → ‖z‖ = 1

theorem exists_isWeightBasis (N : ℕ) : ∀ (V : Type) [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (T : V →ₗ[ℝ] V), finrank ℝ V = N →
    (∀ z : ℂ, aeval z (minpoly ℝ T) = 0 → 0 < ‖z‖ ∧ ‖z‖ < 1) →
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (b : Basis κ ℝ V) (w : κ → ℝ),
      IsWeightBasis T b w := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro V _ _ _ T hN hT
  classical
  set m := minpoly ℝ T with hm
  have hmT : aeval T m = 0 := minpoly.aeval ℝ T
  have hm0 : m ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral T)
  rcases subsingleton_or_nontrivial V with hV | hV
  · refine ⟨Empty, inferInstance, inferInstance, Basis.empty V, fun _ => 1, fun i => i.elim,
      fun i => i.elim, fun z hz => ?_⟩
    simp [Matrix.charpoly_isEmpty] at hz
  obtain ⟨r, hr, hrm⟩ := WfDvdMonoid.exists_irreducible_factor (minpoly.not_isUnit ℝ T) hm0
  replace hrm : r ∣ m := hrm
  obtain ⟨q, hq1, hq2⟩ :=
      (FiniteMultiplicity.of_not_isUnit hr.not_isUnit hm0).exists_eq_pow_mul_and_not_dvd
  set k := multiplicity r m with hk
  have hcop : IsCoprime (r ^ k) q := (hr.coprime_iff_not_dvd.2 hq2).pow_left
  have hdisj := disjoint_ker_aeval_of_isCoprime T hcop
  have hsup := sup_ker_aeval_eq_ker_aeval_mul_of_coprime T hcop
  rw [← hq1, hmT, LinearMap.ker_zero] at hsup
  set p₁ := LinearMap.ker (aeval T (r ^ k)) with hp₁
  set p₂ := LinearMap.ker (aeval T q) with hp₂
  have hcompl : IsCompl p₁ p₂ := ⟨hdisj, codisjoint_iff.2 hsup⟩
  have hinv : ∀ (s : ℝ[X]), ∀ x ∈ LinearMap.ker (aeval T s), T x ∈ LinearMap.ker (aeval T s) := by
    intro s x hx
    rw [LinearMap.mem_ker] at hx ⊢
    have h1 : aeval T s (T x) = aeval T (s * X) x := by simp
    rw [h1, mul_comm, map_mul, mul_apply_eq_comp, hx, map_zero]
  by_cases h2 : p₂ = ⊥
  · -- a single modulus
    have h1 : p₁ = ⊤ := by rw [← hsup, h2, sup_bot_eq]
    have h3 : aeval T (r ^ k) = 0 := LinearMap.ker_eq_top.1 h1
    obtain ⟨z₀, hz₀⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ r
      (Polynomial.degree_pos_of_irreducible hr).ne'
    have h4 := hT z₀ (by obtain ⟨s, hs⟩ := hrm; rw [hs, map_mul, hz₀, zero_mul])
    let b := Module.finBasis ℝ V
    refine ⟨_, inferInstance, inferInstance, b, fun _ => -Real.log ‖z₀‖,
      fun _ => by have := Real.log_neg h4.1 h4.2; linarith, fun _ _ _ => rfl, fun z hz => ?_⟩
    set M := LinearMap.toMatrix b b T with hMdef
    obtain ⟨v, hv, h5⟩ := (isRoot_map_charpoly_iff _ z).1 hz
    have hexp : Real.exp (-Real.log ‖z₀‖) = ‖z₀‖⁻¹ := by rw [Real.exp_neg, Real.exp_log h4.1]
    have h6 : (Matrix.of fun i j => Real.exp (-Real.log ‖z₀‖) * M i j).map (algebraMap ℝ ℂ) =
        ((‖z₀‖⁻¹ : ℝ) : ℂ) • M.map (algebraMap ℝ ℂ) := by
      ext i j
      simp [hexp]
    rw [h6, Matrix.smul_mulVec] at h5
    have hne : ((‖z₀‖⁻¹ : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (inv_pos.2 h4.1).ne'
    have h7 : (M.map (algebraMap ℝ ℂ)).mulVec v = (((‖z₀‖⁻¹ : ℝ) : ℂ)⁻¹ * z) • v := by
      rw [← smul_smul, ← h5, smul_smul, inv_mul_cancel₀ hne, one_smul]
    have h8 : aeval M (r ^ k) = 0 := by
      have h9 := aeval_algHom_apply (LinearMap.toMatrixAlgEquiv b).toAlgHom T (r ^ k)
      rw [h3, map_zero] at h9
      exact h9
    have h10 := aeval_eq_zero_of_isRoot M _ h8 _ ((isRoot_map_charpoly_iff M _).2 ⟨v, hv, h7⟩)
    rw [map_pow] at h10
    have h11 := norm_eq_of_irreducible hr hz₀ (eq_zero_of_pow_eq_zero h10)
    rw [norm_mul, norm_inv, Complex.norm_real, norm_inv, norm_norm, inv_inv] at h11
    have h12 := h4.1.ne'
    field_simp at h11
    exact h11
  · -- two invariant complements
    have h1 : p₁ ≠ ⊥ := by
      intro h1
      have h3 : p₂ = ⊤ := by rw [← hsup, h1, bot_sup_eq]
      have h4 : m ∣ q := minpoly.dvd ℝ T (LinearMap.ker_eq_top.1 h3)
      exact hq2 (hrm.trans h4)
    have hlt : ∀ p p' : Submodule ℝ V, IsCompl p p' → p' ≠ ⊥ → finrank ℝ p < N := by
      intro p p' hpp' h3
      rw [← hN]
      refine Submodule.finrank_lt fun h4 => h3 ?_
      have h5 := hpp'.disjoint
      rwa [h4, top_disjoint] at h5
    have hroot : ∀ (p : Submodule ℝ V) (hp : ∀ x ∈ p, T x ∈ p) (z : ℂ),
        aeval z (minpoly ℝ (T.restrict hp)) = 0 → 0 < ‖z‖ ∧ ‖z‖ < 1 := by
      intro p hp z hz
      refine hT z ?_
      have h3 : minpoly ℝ (T.restrict hp) ∣ m := by
        refine minpoly.dvd ℝ _ (LinearMap.ext fun x => Subtype.ext ?_)
        rw [aeval_restrict_apply, hmT]
        rfl
      obtain ⟨s, hs⟩ := h3
      rw [hs, map_mul, hz, zero_mul]
    obtain ⟨κ₁, _, _, b₁, w₁, hw₁, hb₁, hu₁⟩ := ih _ (hlt p₁ p₂ hcompl h2) p₁
      (T.restrict (hinv (r ^ k))) rfl (hroot p₁ _)
    obtain ⟨κ₂, _, _, b₂, w₂, hw₂, hb₂, hu₂⟩ := ih _ (hlt p₂ p₁ hcompl.symm h1) p₂
      (T.restrict (hinv q)) rfl (hroot p₂ _)
    let e := Submodule.prodEquivOfIsCompl p₁ p₂ hcompl
    let b := (b₁.prod b₂).map e
    have hM : LinearMap.toMatrix b b T = Matrix.fromBlocks
        (LinearMap.toMatrix b₁ b₁ (T.restrict (hinv (r ^ k)))) 0 0
        (LinearMap.toMatrix b₂ b₂ (T.restrict (hinv q))) := by
      rw [← LinearMap.toMatrix_prodMap,
        ← Submodule.conj_symm_prodEquivOfIsCompl_eq_prodMap_restrict hcompl (hinv (r ^ k)) (hinv q)]
      ext i j
      simp [b, e, LinearMap.toMatrix_apply, LinearEquiv.conj_apply]
    refine ⟨κ₁ ⊕ κ₂, inferInstance, inferInstance, b, Sum.elim w₁ w₂, ?_, ?_, ?_⟩
    · rintro (i | i)
      · exact hw₁ i
      · exact hw₂ i
    · rw [hM]
      rintro (i | i) (j | j) h
      · exact hb₁ i j h
      · exact absurd rfl h
      · exact absurd rfl h
      · exact hb₂ i j h
    · intro z hz
      have h3 : (Matrix.of fun i j => Real.exp (Sum.elim w₁ w₂ i) *
          LinearMap.toMatrix b b T i j) = Matrix.fromBlocks
          (Matrix.of fun i j => Real.exp (w₁ i) *
            LinearMap.toMatrix b₁ b₁ (T.restrict (hinv (r ^ k))) i j) 0 0
          (Matrix.of fun i j => Real.exp (w₂ i) *
            LinearMap.toMatrix b₂ b₂ (T.restrict (hinv q)) i j) := by
        rw [hM]
        ext (i | i) (j | j) <;> simp
      rw [h3, Matrix.charpoly_fromBlocks_zero₁₂, Polynomial.map_mul, root_mul] at hz
      exact hz.elim (hu₁ z) (hu₂ z)

/-- A basis indexed by `Fin d` that is adapted to the moduli of the eigenvalues. -/
theorem exists_weight_basis {d : ℕ} {V : Type} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (T : V →ₗ[ℝ] V) (hd : finrank ℝ V = d)
    (hT : ∀ z : ℂ, aeval z (minpoly ℝ T) = 0 → 0 < ‖z‖ ∧ ‖z‖ < 1) :
    ∃ (b : Basis (Fin d) ℝ V) (w : Fin d → ℝ), IsWeightBasis T b w := by
  obtain ⟨κ, _, _, b, w, hw, hb, hu⟩ := exists_isWeightBasis _ V T rfl hT
  have h1 : Fintype.card κ = d := by rw [← hd, finrank_eq_card_basis b]
  let e : κ ≃ Fin d := Fintype.equivFinOfCardEq h1
  have h2 : LinearMap.toMatrix (b.reindex e) (b.reindex e) T =
      Matrix.reindex e e (LinearMap.toMatrix b b T) := by
    ext i j
    simp [LinearMap.toMatrix_apply]
  refine ⟨b.reindex e, fun i => w (e.symm i), fun i => hw _, fun i j h => hb _ _ ?_, fun z hz => ?_⟩
  · rw [h2] at h
    exact h
  · refine hu z ?_
    have h3 : (Matrix.of fun i j => Real.exp (w (e.symm i)) *
        LinearMap.toMatrix (b.reindex e) (b.reindex e) T i j) = Matrix.reindex e e
        (Matrix.of fun i j => Real.exp (w i) * LinearMap.toMatrix b b T i j) := by
      rw [h2]
      ext i j
      simp
    rwa [h3, Matrix.charpoly_reindex] at hz

end ContactRigidity
