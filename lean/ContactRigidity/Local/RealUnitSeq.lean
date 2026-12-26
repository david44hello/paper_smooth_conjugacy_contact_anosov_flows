-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ContactRigidity.Analysis.UnitSeq
public import ContactRigidity.Algebra.Filtration

/-!
# Real exponential polynomials with unit frequencies

The real sequences in the algebra `UnitSeq` form a ring that is closed under shifts and partial
sums and that contains the entries of the powers of a matrix with unit spectrum.
-/

@[expose] public section

open Filter Topology Polynomial
open scoped NNReal

namespace ContactRigidity

/-- The real sequences in `UnitSeq`. -/
def rSeqAlg : Subalgebra ℝ (ℕ → ℝ) where
  carrier := {x | (fun k => (x k : ℂ)) ∈ UnitSeq}
  mul_mem' := by
    intro x y hx hy
    have := UnitSeq.mul_mem hx hy
    refine (congrArg (· ∈ UnitSeq) ?_).mp this
    funext k; simp
  add_mem' := by
    intro x y hx hy
    have := UnitSeq.add_mem hx hy
    refine (congrArg (· ∈ UnitSeq) ?_).mp this
    funext k; simp
  algebraMap_mem' r := by
    have := UnitSeq.algebraMap_mem (r : ℂ)
    refine (congrArg (· ∈ UnitSeq) ?_).mp this
    funext k; simp

/-- The ring of real sequences in `UnitSeq`. -/
def RSeq : Type := rSeqAlg

noncomputable instance : CommRing RSeq := inferInstanceAs (CommRing rSeqAlg)

noncomputable instance : Algebra ℝ RSeq := inferInstanceAs (Algebra ℝ rSeqAlg)

/-- The value at `j`. -/
def evS (j : ℕ) : RSeq →+* ℝ where
  toFun x := x.1 j
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem evS_apply (j : ℕ) (x : RSeq) : evS j x = x.1 j := rfl

theorem evS_algebraMap (j : ℕ) (r : ℝ) : evS j (algebraMap ℝ RSeq r) = r := rfl

theorem rSeq_ext {x y : RSeq} (h : ∀ j, evS j x = evS j y) : x = y :=
  Subtype.ext (funext h)

theorem succ_mem_unitSeq {x : ℕ → ℂ} (hx : x ∈ UnitSeq) : (fun k => x (k + 1)) ∈ UnitSeq := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨z, hz, rfl⟩ | hx
    · have h1 : (fun k : ℕ => z ^ k) ∈ UnitSeq := Algebra.subset_adjoin (Or.inl ⟨z, hz, rfl⟩)
      have h2 := UnitSeq.smul_mem h1 z
      refine (congrArg (· ∈ UnitSeq) ?_).mp h2
      funext k; simp [pow_succ, mul_comm]
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      have h1 : (fun k : ℕ => (k : ℂ)) ∈ UnitSeq := Algebra.subset_adjoin (Or.inr rfl)
      have h2 := UnitSeq.add_mem h1 UnitSeq.one_mem
      refine (congrArg (· ∈ UnitSeq) ?_).mp h2
      funext k; simp
  | algebraMap r => exact UnitSeq.algebraMap_mem r
  | add x y _ _ h1 h2 => exact UnitSeq.add_mem h1 h2
  | mul x y _ _ h1 h2 => exact UnitSeq.mul_mem h1 h2

/-- The shift of sequences. -/
def shiftS : RSeq →+* RSeq where
  toFun x := ⟨fun k => x.1 (k + 1), succ_mem_unitSeq x.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem evS_shiftS (j : ℕ) (x : RSeq) : evS j (shiftS x) = evS (j + 1) x := rfl

theorem sum_mem_rSeq (x : RSeq) : (fun k => ∑ i ∈ Finset.range k, x.1 i) ∈ rSeqAlg := by
  have := mem_unitSeq_of_recurrence (n := Unit) 1
    (by intro z hz
        have h1 := isRoot_of_mem_roots hz
        rw [Matrix.charpoly_one] at h1
        simp [sub_eq_zero] at h1
        simp [h1])
    (fun k _ => ((∑ i ∈ Finset.range k, x.1 i : ℝ) : ℂ)) (fun k _ => ((x.1 k : ℝ) : ℂ))
    (fun _ => x.2) (by
      intro k; funext u
      simp [Finset.sum_range_succ]) ()
  exact this

/-- Partial sums. -/
def sumS (x : RSeq) : RSeq := ⟨_, sum_mem_rSeq x⟩

theorem sumS_zero : sumS 0 = 0 := by
  refine rSeq_ext fun j => ?_
  rw [map_zero, evS_apply]
  change ∑ i ∈ Finset.range j, (0 : RSeq).1 i = 0
  exact Finset.sum_eq_zero fun i _ => rfl

theorem shiftS_sumS (x : RSeq) : shiftS (sumS x) = sumS x + x := by
  refine rSeq_ext fun j => ?_
  rw [map_add]
  exact Finset.sum_range_succ _ _

theorem evS_zero_sumS (x : RSeq) : evS 0 (sumS x) = 0 :=
  Finset.sum_range_zero (fun i => x.1 i)

theorem exists_bound_rSeq (x : RSeq) :
    ∃ (C : ℝ) (m : ℕ), 0 ≤ C ∧ ∀ k, |evS k x| ≤ C * (1 + (k : ℝ)) ^ m := by
  obtain ⟨C, m, hC, h⟩ := exists_bound_of_mem_unitSeq x.2
  refine ⟨C, m, hC, fun k => ?_⟩
  have h1 := h k
  rw [Complex.norm_real] at h1
  exact h1

/-- All complex eigenvalues have modulus one. -/
def UnitSpec {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℝ) : Prop :=
  ∀ z : ℂ, (M.charpoly.map (algebraMap ℝ ℂ)).IsRoot z → ‖z‖ = 1

section Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem UnitSpec.transpose {M : Matrix n n ℝ} (h : UnitSpec M) : UnitSpec M.transpose := by
  intro z hz
  rw [Matrix.charpoly_transpose] at hz
  exact h z hz

theorem isRoot_charpoly_map_iff (M : Matrix n n ℝ) (z : ℂ) :
    (M.charpoly.map (algebraMap ℝ ℂ)).IsRoot z ↔
      (Matrix.scalar n z - M.map (algebraMap ℝ ℂ)).det = 0 := by
  rw [← Matrix.charpoly_map, IsRoot.def, Matrix.eval_charpoly]

theorem UnitSpec.isUnit_det {M : Matrix n n ℝ} (h : UnitSpec M) : IsUnit M.det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  have h1 : (M.charpoly.map (algebraMap ℝ ℂ)).IsRoot 0 := by
    rw [isRoot_charpoly_map_iff, map_zero, zero_sub, Matrix.det_neg]
    have : (M.map (algebraMap ℝ ℂ)).det = algebraMap ℝ ℂ M.det := (RingHom.map_det _ _).symm
    rw [this, h0]; simp
  simpa using h 0 h1

theorem UnitSpec.inv {M : Matrix n n ℝ} (h : UnitSpec M) : UnitSpec M⁻¹ := by
  intro z hz
  rw [isRoot_charpoly_map_iff] at hz
  have hM := h.isUnit_det
  set A := M.map (algebraMap ℝ ℂ) with hA
  set A' := M⁻¹.map (algebraMap ℝ ℂ) with hA'
  have hAA : A' * A = 1 := by
    rw [hA, hA', ← Matrix.map_mul, Matrix.nonsing_inv_mul _ hM]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  have h1 : (z • A - 1).det = 0 := by
    have : z • A - 1 = (Matrix.scalar n z - A') * A := by
      rw [sub_mul, hAA, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, Matrix.smul_mul,
        Matrix.one_mul]
    rw [this, Matrix.det_mul, hz, zero_mul]
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_smul, zero_sub, Matrix.det_neg, Matrix.det_one, mul_one] at h1
    exact absurd h1 (pow_ne_zero _ (by norm_num))
  have h2 : (Matrix.scalar n z⁻¹ - A).det = 0 := by
    have : Matrix.scalar n z⁻¹ - A = (-z⁻¹) • (z • A - 1) := by
      rw [smul_sub, smul_smul, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal,
        neg_mul, inv_mul_cancel₀ hz0]
      simp [sub_eq_add_neg, add_comm]
    rw [this, Matrix.det_smul, h1, mul_zero]
  have h3 := h z⁻¹ ((isRoot_charpoly_map_iff _ _).2 h2)
  rw [norm_inv, inv_eq_one] at h3
  exact h3

theorem pow_mem_rSeq {M : Matrix n n ℝ} (h : UnitSpec M) (i j : n) :
    (fun k => (M ^ k) i j) ∈ rSeqAlg := by
  have := mem_unitSeq_of_recurrence (M.map (algebraMap ℝ ℂ))
    (by intro z hz
        have h1 := isRoot_of_mem_roots hz
        rw [Matrix.charpoly_map] at h1
        exact h z h1)
    (fun k i => (((M ^ k) i j : ℝ) : ℂ)) (fun _ _ => 0) (fun _ => UnitSeq.zero_mem) (by
      intro k; funext i
      rw [pow_succ', Matrix.mul_apply]
      simp [Matrix.mulVec, dotProduct]) i
  exact this

/-- The entry of the powers as an element of the ring of sequences. -/
def powS {M : Matrix n n ℝ} (h : UnitSpec M) (i j : n) : RSeq := ⟨_, pow_mem_rSeq h i j⟩

theorem evS_powS {M : Matrix n n ℝ} (h : UnitSpec M) (i j : n) (k : ℕ) :
    evS k (powS h i j) = (M ^ k) i j := rfl

end Matrix

/-- Different exponential rates separate. -/
theorem rSeq_eq_zero_of_isLittleO (S : Finset ℝ≥0) (B : ℝ≥0) (hS : ∀ b ∈ S, b ≤ B)
    (x : ℝ≥0 → RSeq) (h : (fun k : ℕ => ∑ b ∈ S, Real.exp (-(b * k)) * evS k (x b)) =o[atTop]
      fun k : ℕ => Real.exp (-(B * k))) : ∀ b ∈ S, x b = 0 := by
  classical
  have h1 := eq_zero_of_sum_exp_isLittleO (S.map ⟨((↑) : ℝ≥0 → ℝ), NNReal.coe_injective⟩) B
    (by simpa using hS) (fun r k => ((evS k (x r.toNNReal) : ℝ) : ℂ))
    (fun b _ => (x b.toNNReal).2) (by
      rw [← Asymptotics.isLittleO_norm_left] at h ⊢
      refine h.congr_left fun k => ?_
      rw [Finset.sum_map, ← Complex.norm_real]
      congr 1
      push_cast
      simp)
  intro b hb
  have h2 := h1 b (by simpa using hb)
  refine rSeq_ext fun j => ?_
  have h3 := congrFun h2 j
  rw [Real.toNNReal_coe] at h3
  rw [map_zero]
  exact Complex.ofReal_eq_zero.1 h3

end ContactRigidity
