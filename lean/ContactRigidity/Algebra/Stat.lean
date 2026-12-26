-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# Stationary values in a ring of formal times

For potentials `F, G` in finitely many variables with positive weights `w`, the stationary value of
`F (D u) + G s - s · u` is studied in the algebra of finite sums `∑ x_c t^c`, `c ≥ 0`, modulo the
terms of exponent larger than a bound `c`. Here `D` multiplies the `i`-th coordinate by `t ^ w i`
and `s = D a`.
-/

@[expose] public section

open MvPolynomial
open scoped NNReal

namespace ContactRigidity

variable {𝕜 : Type*} [CommRing 𝕜]

/-- Finite sums `∑ x_c t^c` with real exponents `c ≥ 0`. -/
abbrev TimeRing (𝕜 : Type*) [CommRing 𝕜] : Type _ := AddMonoidAlgebra 𝕜 ℝ≥0

/-- The element `t ^ c`. -/
noncomputable def tpow (𝕜 : Type*) [CommRing 𝕜] (c : ℝ≥0) : TimeRing 𝕜 :=
  AddMonoidAlgebra.single c 1

/-- The elements in which only exponents larger than `c` occur. -/
def highIdeal (𝕜 : Type*) [CommRing 𝕜] (c : ℝ≥0) : Ideal (TimeRing 𝕜) where
  carrier := {f | ∀ a, a ≤ c → f.coeff a = 0}
  add_mem' := by
    intro f g hf hg a ha
    simp [hf a ha, hg a ha]
  zero_mem' := by intro a _; rfl
  smul_mem' := by
    classical
    intro g f hf a ha
    rw [smul_eq_mul, AddMonoidAlgebra.coeff_mul]
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
    dsimp only
    split_ifs with hxy
    · have hya : y ≤ a := hxy ▸ le_add_of_nonneg_left (by positivity)
      rw [hf y (hya.trans ha), mul_zero]
    · rfl

variable {ι : Type*} [Fintype ι]

/-- The dilation `x_i ↦ t ^ w i * x_i`. -/
noncomputable def dil (w : ι → ℝ≥0) (x : ι → TimeRing 𝕜) : ι → TimeRing 𝕜 :=
  fun i => tpow 𝕜 (w i) * x i

/-- `(a, u)` solves `a = ∇F (D u)`, `u = ∇G (D a)` up to exponents larger than `c`. -/
structure IsCritMod (c : ℝ≥0) (w : ι → ℝ≥0) (F G : MvPolynomial ι 𝕜)
    (a u : ι → TimeRing 𝕜) : Prop where
  left : ∀ i, a i - aeval (dil w u) (pderiv i F) ∈ highIdeal 𝕜 c
  right : ∀ i, u i - aeval (dil w a) (pderiv i G) ∈ highIdeal 𝕜 c

/-- The value `F (D u) + G (D a) - (D a) · u`. -/
noncomputable def critValue (w : ι → ℝ≥0) (F G : MvPolynomial ι 𝕜) (a u : ι → TimeRing 𝕜) :
    TimeRing 𝕜 :=
  aeval (dil w u) F + aeval (dil w a) G - ∑ i, tpow 𝕜 (w i) * a i * u i

/-- Two pairs of potentials, possibly in different variables with different weights, have the same
stationary value through exponent `c`. -/
def SameStat {ι' : Type*} [Fintype ι'] (c : ℝ≥0) (w : ι → ℝ≥0) (F G : MvPolynomial ι 𝕜)
    (w' : ι' → ℝ≥0) (F' G' : MvPolynomial ι' 𝕜) : Prop :=
  ∀ a u a' u', IsCritMod c w F G a u → IsCritMod c w' F' G' a' u' →
    critValue w F G a u - critValue w' F' G' a' u' ∈ highIdeal 𝕜 c

/-- The linear coefficients of a potential. -/
noncomputable def linPart (F : MvPolynomial ι 𝕜) : ι → 𝕜 := fun i => F.coeff (Finsupp.single i 1)

/-! ### The filtration by exponents -/

/-- The elements in which, up to exponent `c`, only exponents at least `e` occur. -/
def filIdeal (𝕜 : Type*) [CommRing 𝕜] (c e : ℝ≥0) : Ideal (TimeRing 𝕜) where
  carrier := {f | ∀ a, a ≤ c → a < e → f.coeff a = 0}
  add_mem' := by
    intro f g hf hg a ha hae
    simp [hf a ha hae, hg a ha hae]
  zero_mem' := by intro a _ _; rfl
  smul_mem' := by
    classical
    intro g f hf a ha hae
    rw [smul_eq_mul, AddMonoidAlgebra.coeff_mul]
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
    dsimp only
    split_ifs with hxy
    · have hya : y ≤ a := hxy ▸ le_add_of_nonneg_left (by positivity)
      rw [hf y (hya.trans ha) (hya.trans_lt hae), mul_zero]
    · rfl

theorem highIdeal_le_filIdeal (c e : ℝ≥0) : highIdeal 𝕜 c ≤ filIdeal 𝕜 c e :=
  fun _ hf a ha _ => hf a ha

theorem filIdeal_le_highIdeal {c e : ℝ≥0} (h : c < e) : filIdeal 𝕜 c e ≤ highIdeal 𝕜 c :=
  fun _ hf a ha => hf a ha (ha.trans_lt h)

theorem mem_filIdeal_zero (c : ℝ≥0) (f : TimeRing 𝕜) : f ∈ filIdeal 𝕜 c 0 :=
  fun _ _ ha => absurd ha (not_lt.2 (by positivity))

theorem tpow_mul_mem_filIdeal {c e m r : ℝ≥0} (hmr : m ≤ r) {f : TimeRing 𝕜}
    (hf : f ∈ filIdeal 𝕜 c e) : tpow 𝕜 r * f ∈ filIdeal 𝕜 c (e + m) := by
  classical
  intro a ha hae
  rw [tpow, AddMonoidAlgebra.coeff_mul]
  refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y _ => ?_
  dsimp only
  split_ifs with hxy
  · have hxr : x = r := by
      by_contra hne
      exact (Finsupp.mem_support_iff.1 hx) (by
        simp [AddMonoidAlgebra.coeff_single, hne])
    subst hxr
    have hya : y ≤ a := hxy ▸ le_add_of_nonneg_left (by positivity)
    have hye : y < e := by
      by_contra hcon
      have h1 : e + m ≤ x + y := by
        rw [add_comm x y]; exact add_le_add (not_lt.1 hcon) hmr
      exact absurd hae (not_lt.2 (hxy ▸ h1))
    rw [hf y (hya.trans ha) hye, mul_zero]
  · rfl

theorem aeval_sub_mem {τ : Type*} {A : Type*} [CommRing A] [Algebra 𝕜 A] (I : Ideal A)
    {x y : τ → A} (h : ∀ i, x i - y i ∈ I) (P : MvPolynomial τ 𝕜) :
    aeval x P - aeval y P ∈ I := by
  rw [← Ideal.Quotient.eq]
  have key : ∀ z : τ → A, Ideal.Quotient.mk I (aeval z P)
      = aeval (fun i => Ideal.Quotient.mk I (z i)) P := by
    intro z
    have := MvPolynomial.map_aeval (R := 𝕜) z (Ideal.Quotient.mk I) P
    rw [this, MvPolynomial.aeval_def]
    rfl
  rw [key, key]
  congr 2
  funext i
  exact Ideal.Quotient.eq.2 (h i)

omit [Fintype ι] in
theorem aeval_dil_sub_mem {c e m : ℝ≥0} {w : ι → ℝ≥0} (hm : ∀ i, m ≤ w i)
    {x y : ι → TimeRing 𝕜} (h : ∀ i, x i - y i ∈ filIdeal 𝕜 c e) (P : MvPolynomial ι 𝕜) :
    aeval (dil w x) P - aeval (dil w y) P ∈ filIdeal 𝕜 c (e + m) := by
  refine aeval_sub_mem _ (fun i => ?_) P
  have : dil w x i - dil w y i = tpow 𝕜 (w i) * (x i - y i) := by simp [dil, mul_sub]
  rw [this]
  exact tpow_mul_mem_filIdeal (hm i) (h i)

theorem exists_pos_le_weights (w : ι → ℝ≥0) (hw : ∀ i, 0 < w i) : ∃ m, 0 < m ∧ ∀ i, m ≤ w i := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨1, one_pos, fun i => (hι.false i).elim⟩
  · obtain ⟨i, hi⟩ := Finite.exists_min w
    exact ⟨w i, hw i, hi⟩

theorem critValue_sub_mem (I : Ideal (TimeRing 𝕜)) (w : ι → ℝ≥0) (F G : MvPolynomial ι 𝕜)
    {a u a' u' : ι → TimeRing 𝕜} (ha : ∀ i, a i - a' i ∈ I) (hu : ∀ i, u i - u' i ∈ I) :
    critValue w F G a u - critValue w F G a' u' ∈ I := by
  have h1 : aeval (dil w u) F - aeval (dil w u') F ∈ I :=
    aeval_sub_mem I (fun i => by
      simpa [dil, mul_sub] using I.mul_mem_left (tpow 𝕜 (w i)) (hu i)) F
  have h2 : aeval (dil w a) G - aeval (dil w a') G ∈ I :=
    aeval_sub_mem I (fun i => by
      simpa [dil, mul_sub] using I.mul_mem_left (tpow 𝕜 (w i)) (ha i)) G
  have h3 : ∑ i, (tpow 𝕜 (w i) * a i * u i - tpow 𝕜 (w i) * a' i * u' i) ∈ I := by
    refine I.sum_mem fun i _ => ?_
    have : tpow 𝕜 (w i) * a i * u i - tpow 𝕜 (w i) * a' i * u' i =
        (tpow 𝕜 (w i) * u i) * (a i - a' i) + (tpow 𝕜 (w i) * a' i) * (u i - u' i) := by ring
    rw [this]
    exact I.add_mem (I.mul_mem_left _ (ha i)) (I.mul_mem_left _ (hu i))
  have : critValue w F G a u - critValue w F G a' u' =
      (aeval (dil w u) F - aeval (dil w u') F) + (aeval (dil w a) G - aeval (dil w a') G)
        - ∑ i, (tpow 𝕜 (w i) * a i * u i - tpow 𝕜 (w i) * a' i * u' i) := by
    rw [Finset.sum_sub_distrib]; simp only [critValue]; ring
  rw [this]
  exact I.sub_mem (I.add_mem h1 h2) h3

/-! ### Existence and uniqueness of critical pairs -/

theorem exists_isCritMod (c : ℝ≥0) (w : ι → ℝ≥0) (hw : ∀ i, 0 < w i) (F G : MvPolynomial ι 𝕜) :
    ∃ a u, IsCritMod c w F G a u := by
  obtain ⟨m, hm, hmw⟩ := exists_pos_le_weights w hw
  let T : (ι → TimeRing 𝕜) × (ι → TimeRing 𝕜) → (ι → TimeRing 𝕜) × (ι → TimeRing 𝕜) := fun p =>
    (fun i => aeval (dil w p.2) (pderiv i F), fun i => aeval (dil w p.1) (pderiv i G))
  have key : ∀ n : ℕ, (∀ i, (T^[n] (0, 0)).1 i - (T^[n + 1] (0, 0)).1 i ∈ filIdeal 𝕜 c (n • m)) ∧
      ∀ i, (T^[n] (0, 0)).2 i - (T^[n + 1] (0, 0)).2 i ∈ filIdeal 𝕜 c (n • m) := by
    intro n
    induction n with
    | zero =>
      simp only [zero_smul]
      exact ⟨fun i => mem_filIdeal_zero c _, fun i => mem_filIdeal_zero c _⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply' T (n + 1), Function.iterate_succ_apply' T n, succ_nsmul]
      rw [Function.iterate_succ_apply' T n] at ih
      exact ⟨fun i => aeval_dil_sub_mem hmw ih.2 _, fun i => aeval_dil_sub_mem hmw ih.1 _⟩
  obtain ⟨N, hN⟩ : ∃ N : ℕ, c < N • m := by
    obtain ⟨N, hN⟩ := exists_lt_nsmul hm c
    exact ⟨N, hN⟩
  refine ⟨(T^[N] (0, 0)).1, (T^[N] (0, 0)).2, ⟨fun i => ?_, fun i => ?_⟩⟩
  · have := filIdeal_le_highIdeal hN ((key N).1 i)
    rwa [Function.iterate_succ_apply' T N] at this
  · have := filIdeal_le_highIdeal hN ((key N).2 i)
    rwa [Function.iterate_succ_apply' T N] at this

theorem IsCritMod.unique {c : ℝ≥0} {w : ι → ℝ≥0} (hw : ∀ i, 0 < w i) {F G : MvPolynomial ι 𝕜}
    {a u a' u' : ι → TimeRing 𝕜} (h : IsCritMod c w F G a u) (h' : IsCritMod c w F G a' u') :
    (∀ i, a i - a' i ∈ highIdeal 𝕜 c) ∧ ∀ i, u i - u' i ∈ highIdeal 𝕜 c := by
  obtain ⟨m, hm, hmw⟩ := exists_pos_le_weights w hw
  have step : ∀ (e : ℝ≥0) (x x' y y' : ι → TimeRing 𝕜) (P : MvPolynomial ι 𝕜) (i : ι),
      x i - aeval (dil w y) (pderiv i P) ∈ highIdeal 𝕜 c →
      x' i - aeval (dil w y') (pderiv i P) ∈ highIdeal 𝕜 c →
      (∀ j, y j - y' j ∈ filIdeal 𝕜 c e) → x i - x' i ∈ filIdeal 𝕜 c (e + m) := by
    intro e x x' y y' P i h1 h2 h3
    have h4 := aeval_dil_sub_mem hmw h3 (pderiv i P)
    have : x i - x' i = (x i - aeval (dil w y) (pderiv i P))
        - (x' i - aeval (dil w y') (pderiv i P))
        + (aeval (dil w y) (pderiv i P) - aeval (dil w y') (pderiv i P)) := by ring
    rw [this]
    exact Ideal.add_mem _ (highIdeal_le_filIdeal c _ (Ideal.sub_mem _ h1 h2)) h4
  have key : ∀ n : ℕ, (∀ i, a i - a' i ∈ filIdeal 𝕜 c (n • m)) ∧
      ∀ i, u i - u' i ∈ filIdeal 𝕜 c (n • m) := by
    intro n
    induction n with
    | zero => simp only [zero_smul]; exact ⟨fun i => mem_filIdeal_zero c _, fun i =>
        mem_filIdeal_zero c _⟩
    | succ n ih =>
      rw [succ_nsmul]
      exact ⟨fun i => step _ a a' u u' F i (h.left i) (h'.left i) ih.2,
        fun i => step _ u u' a a' G i (h.right i) (h'.right i) ih.1⟩
  obtain ⟨N, hN⟩ := exists_lt_nsmul hm c
  exact ⟨fun i => filIdeal_le_highIdeal hN ((key N).1 i),
    fun i => filIdeal_le_highIdeal hN ((key N).2 i)⟩

/-! ### Equality of stationary values -/

theorem sameStat_refl (c : ℝ≥0) (w : ι → ℝ≥0) (hw : ∀ i, 0 < w i) (F G : MvPolynomial ι 𝕜) :
    SameStat c w F G w F G := by
  intro a u a' u' h h'
  obtain ⟨h1, h2⟩ := h.unique hw h'
  exact critValue_sub_mem _ w F G h1 h2

theorem SameStat.symm {ι' : Type*} [Fintype ι'] {c : ℝ≥0} {w : ι → ℝ≥0} {F G : MvPolynomial ι 𝕜}
    {w' : ι' → ℝ≥0} {F' G' : MvPolynomial ι' 𝕜} (h : SameStat c w F G w' F' G') :
    SameStat c w' F' G' w F G := by
  intro a u a' u' h1 h2
  rw [← neg_sub]
  exact neg_mem (h a' u' a u h2 h1)

theorem SameStat.trans {ι' ι'' : Type*} [Fintype ι'] [Fintype ι''] {c : ℝ≥0} {w : ι → ℝ≥0}
    {F G : MvPolynomial ι 𝕜} {w' : ι' → ℝ≥0} (hw' : ∀ i, 0 < w' i) {F' G' : MvPolynomial ι' 𝕜}
    {w'' : ι'' → ℝ≥0} {F'' G'' : MvPolynomial ι'' 𝕜} (h : SameStat c w F G w' F' G')
    (h' : SameStat c w' F' G' w'' F'' G'') : SameStat c w F G w'' F'' G'' := by
  intro a u a'' u'' h1 h2
  obtain ⟨a', u', h3⟩ := exists_isCritMod c w' hw' F' G'
  have := Ideal.add_mem _ (h a u a' u' h1 h3) (h' a' u' a'' u'' h3 h2)
  simpa using this

/-- Exchanging the two potentials keeps the stationary value. -/
theorem sameStat_swap (c : ℝ≥0) (w : ι → ℝ≥0) (hw : ∀ i, 0 < w i) (F G : MvPolynomial ι 𝕜) :
    SameStat c w F G w G F := by
  intro a u a' u' h h'
  have h1 : IsCritMod c w F G u' a' := ⟨h'.right, h'.left⟩
  have h2 := sameStat_refl c w hw F G a u u' a' h h1
  have h3 : critValue w G F a' u' = critValue w F G u' a' := by
    simp only [critValue]
    rw [add_comm (aeval (dil w u') G)]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  rwa [h3]

/-- The chain rule for a linear substitution. -/
theorem pderiv_aeval_linear {ι' : Type*} [Fintype ι'] [DecidableEq ι'] (N : ι → ι' → 𝕜) (j : ι')
    (P : MvPolynomial ι 𝕜) :
    pderiv j (aeval (fun i => ∑ k, C (N i k) * X k) P : MvPolynomial ι' 𝕜) =
      ∑ i, C (N i j) * aeval (fun i => ∑ k, C (N i k) * X k) (pderiv i P) := by
  classical
  have hX : ∀ i : ι, pderiv j (∑ k, C (N i k) * X k : MvPolynomial ι' 𝕜) = C (N i j) := by
    intro i
    rw [map_sum, Finset.sum_eq_single j]
    · simp [Derivation.leibniz]
    · intro k _ hk
      simp [Derivation.leibniz, pderiv_X_of_ne hk]
    · simp
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, hp, hX, map_add]
    simp only [mul_add, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single i]
      · simp; ring
      · intro k _ hk
        simp [pderiv_X_of_ne (Ne.symm hk)]
      · simp
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring

/-- A dual pair of linear changes that respect the weights keeps the stationary value. -/
theorem sameStat_linear {ι' : Type*} [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] (c : ℝ≥0)
    (w : ι → ℝ≥0) (hw : ∀ i, 0 < w i) (w' : ι' → ℝ≥0) (_hw' : ∀ i, 0 < w' i)
    (L : Matrix ι' ι 𝕜) (L' : Matrix ι ι' 𝕜) (h1 : L * L' = 1) (h2 : L' * L = 1)
    (hL : ∀ j i, L j i ≠ 0 → w' j = w i) (hL' : ∀ i j, L' i j ≠ 0 → w' j = w i)
    (F G : MvPolynomial ι 𝕜) :
    SameStat c w F G w'
      (aeval (fun i => ∑ j, C (L j i) * X j) F) (aeval (fun i => ∑ j, C (L' i j) * X j) G) := by
  classical
  intro a u a' u' h h'
  let am : 𝕜 →+* TimeRing 𝕜 := algebraMap 𝕜 (TimeRing 𝕜)
  -- the pair on the first side that belongs to `(a', u')`
  let u₀ : ι → TimeRing 𝕜 := fun i => ∑ j, am (L j i) * u' j
  let a₀ : ι → TimeRing 𝕜 := fun i => ∑ j, am (L' i j) * a' j
  have hdu : ∀ i, dil w u₀ i = ∑ j, am (L j i) * dil w' u' j := by
    intro i
    simp only [dil, u₀, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hz : L j i = 0
    · simp [am, hz]
    · rw [hL j i hz]; ring
  have hda : ∀ i, dil w a₀ i = ∑ j, am (L' i j) * dil w' a' j := by
    intro i
    simp only [dil, a₀, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hz : L' i j = 0
    · simp [am, hz]
    · rw [hL' i j hz]; ring
  have hsubF : ∀ P : MvPolynomial ι 𝕜,
      aeval (dil w' u') (aeval (fun i => ∑ j, C (L j i) * X j) P : MvPolynomial ι' 𝕜)
        = aeval (dil w u₀) P := by
    intro P
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    congr 2
    funext i
    simp [hdu i, am, map_sum]
  have hsubG : ∀ P : MvPolynomial ι 𝕜,
      aeval (dil w' a') (aeval (fun i => ∑ j, C (L' i j) * X j) P : MvPolynomial ι' 𝕜)
        = aeval (dil w a₀) P := by
    intro P
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    congr 2
    funext i
    simp [hda i, am, map_sum]
  have horth1 : ∀ i k, ∑ j, am (L' i j) * am (L j k) = if i = k then 1 else 0 := by
    intro i k
    have := congrFun (congrFun h2 i) k
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    calc ∑ j, am (L' i j) * am (L j k) = am (∑ j, L' i j * L j k) := by
          rw [map_sum]; exact Finset.sum_congr rfl fun j _ => (map_mul am _ _).symm
      _ = _ := by
          rw [this]; split_ifs
          · exact map_one am
          · exact map_zero am
  have horth2 : ∀ k j, ∑ i, am (L k i) * am (L' i j) = if k = j then 1 else 0 := by
    intro k j
    have := congrFun (congrFun h1 k) j
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    calc ∑ i, am (L k i) * am (L' i j) = am (∑ i, L k i * L' i j) := by
          rw [map_sum]; exact Finset.sum_congr rfl fun i _ => (map_mul am _ _).symm
      _ = _ := by
          rw [this]; split_ifs
          · exact map_one am
          · exact map_zero am
  have hcrit : IsCritMod c w F G a₀ u₀ := by
    constructor
    · intro i
      have hsum : a₀ i - aeval (dil w u₀) (pderiv i F) = ∑ j, am (L' i j) *
          (a' j - aeval (dil w' u') (pderiv j
            (aeval (fun i => ∑ j, C (L j i) * X j) F : MvPolynomial ι' 𝕜))) := by
        simp only [mul_sub, Finset.sum_sub_distrib]
        congr 1
        have : ∀ j, aeval (dil w' u') (pderiv j
            (aeval (fun i => ∑ j, C (L j i) * X j) F : MvPolynomial ι' 𝕜))
            = ∑ k, am (L j k) * aeval (dil w u₀) (pderiv k F) := by
          intro j
          rw [pderiv_aeval_linear (fun i j => L j i) j F, map_sum]
          exact Finset.sum_congr rfl fun k _ => by
            rw [map_mul, hsubF, aeval_C]
        simp only [this, Finset.mul_sum]
        rw [Finset.sum_comm]
        simp only [← mul_assoc, ← Finset.sum_mul, horth1]
        simp
      rw [hsum]
      exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (h'.left j)
    · intro i
      have hsum : u₀ i - aeval (dil w a₀) (pderiv i G) = ∑ j, am (L j i) *
          (u' j - aeval (dil w' a') (pderiv j
            (aeval (fun i => ∑ j, C (L' i j) * X j) G : MvPolynomial ι' 𝕜))) := by
        simp only [mul_sub, Finset.sum_sub_distrib]
        congr 1
        have : ∀ j, aeval (dil w' a') (pderiv j
            (aeval (fun i => ∑ j, C (L' i j) * X j) G : MvPolynomial ι' 𝕜))
            = ∑ k, am (L' k j) * aeval (dil w a₀) (pderiv k G) := by
          intro j
          rw [pderiv_aeval_linear (fun i j => L' i j) j G, map_sum]
          exact Finset.sum_congr rfl fun k _ => by
            rw [map_mul, hsubG, aeval_C]
        simp only [this, Finset.mul_sum]
        rw [Finset.sum_comm]
        have horth1' : ∀ k, ∑ j, am (L j i) * am (L' k j) = if k = i then 1 else 0 := by
          intro k
          rw [← horth1 k i]
          exact Finset.sum_congr rfl fun j _ => mul_comm _ _
        simp only [← mul_assoc, ← Finset.sum_mul, horth1']
        simp
      rw [hsum]
      exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (h'.right j)
  have hval : critValue w' (aeval (fun i => ∑ j, C (L j i) * X j) F)
      (aeval (fun i => ∑ j, C (L' i j) * X j) G) a' u' = critValue w F G a₀ u₀ := by
    simp only [critValue, hsubF, hsubG]
    congr 1
    have hterm : ∀ i, tpow 𝕜 (w i) * a₀ i * u₀ i =
        ∑ j, ∑ k, (am (L k i) * am (L' i j)) * (tpow 𝕜 (w' j) * a' j * u' k) := by
      intro i
      have h3 : tpow 𝕜 (w i) * a₀ i = ∑ j, am (L' i j) * (tpow 𝕜 (w' j) * a' j) := hda i
      rw [h3, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [u₀, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    simp only [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, horth2]
    simp
  rw [hval]
  exact sameStat_refl c w hw F G a u a₀ u₀ h hcrit

end ContactRigidity
