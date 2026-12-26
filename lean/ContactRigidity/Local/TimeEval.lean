-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ContactRigidity.Local.Bounds

/-!
# Evaluation of formal times

An element `∑ x_c t^c` over the ring of sequences has at `t = exp (-k)` the value
`∑ x_c (k) exp (-c k)`. Elements that contain only exponents larger than `B` give sequences that are
negligible compared with `exp (-B k)`.
-/

@[expose] public section

open MvPolynomial Filter Topology
open scoped NNReal

namespace ContactRigidity

/-! ### Negligible sequences -/

/-- The sequence decays with a rate that is strictly better than `exp (-B k)`. -/
def Negl (B : ℝ) (f : ℕ → ℝ) : Prop :=
  ∃ (C : ℝ) (n : ℕ) (r : ℝ), 0 ≤ C ∧ 0 ≤ r ∧ r < Real.exp (-B) ∧
    ∀ k : ℕ, |f k| ≤ C * (1 + (k : ℝ)) ^ n * r ^ k

theorem Negl.mono {B : ℝ} {f g : ℕ → ℝ} (hg : Negl B g) (h : ∀ k, |f k| ≤ |g k|) : Negl B f := by
  obtain ⟨C, n, r, hC, hr, hrB, hb⟩ := hg
  exact ⟨C, n, r, hC, hr, hrB, fun k => (h k).trans (hb k)⟩

theorem negl_zero (B : ℝ) : Negl B fun _ => 0 :=
  ⟨0, 0, 0, le_rfl, le_rfl, Real.exp_pos _, fun k => by simp⟩

theorem Negl.add {B : ℝ} {f g : ℕ → ℝ} (hf : Negl B f) (hg : Negl B g) :
    Negl B fun k => f k + g k := by
  obtain ⟨C, n, r, hC, hr, hrB, hb⟩ := hf
  obtain ⟨C', n', r', hC', hr', hrB', hb'⟩ := hg
  refine ⟨C + C', n + n', max r r', by positivity, le_max_of_le_left hr, max_lt hrB hrB',
    fun k => (abs_add_le _ _).trans ?_⟩
  have h1 := growth_mono hC (le_refl C) (Nat.le_add_right n n') k
  have h2 := growth_mono hC' (le_refl C') (Nat.le_add_left n' n) k
  have h3 : r ^ k ≤ max r r' ^ k := pow_le_pow_left₀ hr (le_max_left _ _) k
  have h4 : r' ^ k ≤ max r r' ^ k := pow_le_pow_left₀ hr' (le_max_right _ _) k
  rw [add_mul, add_mul]
  refine add_le_add ((hb k).trans ?_) ((hb' k).trans ?_)
  · exact mul_le_mul h1 h3 (by positivity) (by positivity)
  · exact mul_le_mul h2 h4 (by positivity) (by positivity)

theorem Negl.growth_mul {B : ℝ} {f g : ℕ → ℝ} (hf : Negl B f) {D : ℝ} {m : ℕ} (hD : 0 ≤ D)
    (hg : ∀ k : ℕ, |g k| ≤ D * (1 + (k : ℝ)) ^ m) : Negl B fun k => g k * f k := by
  obtain ⟨C, n, r, hC, hr, hrB, hb⟩ := hf
  refine ⟨D * C, m + n, r, by positivity, hr, hrB, fun k => ?_⟩
  rw [abs_mul]
  calc _ ≤ (D * (1 + (k : ℝ)) ^ m) * (C * (1 + (k : ℝ)) ^ n * r ^ k) :=
        mul_le_mul (hg k) (hb k) (abs_nonneg _) (by positivity)
    _ = _ := by ring

theorem Negl.const_mul {B : ℝ} {f : ℕ → ℝ} (hf : Negl B f) (D : ℝ) :
    Negl B fun k => D * f k :=
  hf.growth_mul (D := |D|) (m := 0) (abs_nonneg D) fun k => by simp

theorem Negl.abs {B : ℝ} {f : ℕ → ℝ} (hf : Negl B f) : Negl B fun k => |f k| :=
  hf.mono fun k => by simp

theorem Negl.sum {B : ℝ} {α : Type*} (s : Finset α) {f : α → ℕ → ℝ}
    (hf : ∀ a ∈ s, Negl B (f a)) : Negl B fun k => ∑ a ∈ s, f a k := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using negl_zero B
  | insert a s ha ih =>
    have := (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))
    simpa only [Finset.sum_insert ha] using this

theorem Negl.isLittleO {B : ℝ} {f : ℕ → ℝ} (hf : Negl B f) :
    f =o[atTop] fun k : ℕ => Real.exp (-(B * k)) := by
  obtain ⟨C, n, r, hC, hr, hrB, hb⟩ := hf
  have hexp : ∀ k : ℕ, Real.exp (-(B * k)) = Real.exp (-B) ^ k := fun k => by
    rw [← Real.exp_natCast_mul]; congr 1; ring
  rw [Asymptotics.isLittleO_iff_tendsto' (Eventually.of_forall fun k h =>
    absurd h (Real.exp_pos _).ne')]
  have hq0 : 0 ≤ r / Real.exp (-B) := div_nonneg hr (Real.exp_pos _).le
  have hq1 : r / Real.exp (-B) < 1 := (div_lt_one (Real.exp_pos _)).2 hrB
  refine squeeze_zero_norm (fun k => ?_) (tendsto_growth_mul_pow C n hq0 hq1)
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.exp_pos _), hexp, div_pow, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (hb k) (by positivity)

/-! ### Evaluation at `t = exp (-k)` -/

/-- The powers `exp (-c k)`. -/
noncomputable def expHom (k : ℕ) : Multiplicative ℝ≥0 →* ℝ where
  toFun c := Real.exp (-((Multiplicative.toAdd c : ℝ≥0) : ℝ) * k)
  map_one' := by simp
  map_mul' a b := by
    rw [← Real.exp_add]; congr 1; rw [toAdd_mul]; push_cast; ring

/-- The value at `t = exp (-k)` with the coefficients taken at `k`. -/
noncomputable def evT (k : ℕ) : TimeRing RSeq →+* ℝ :=
  AddMonoidAlgebra.liftNCRingHom (evS k) (expHom k) (fun _ _ => Commute.all _ _)

theorem evT_single (k : ℕ) (c : ℝ≥0) (z : RSeq) :
    evT k (AddMonoidAlgebra.single c z) = evS k z * Real.exp (-(c : ℝ) * k) :=
  AddMonoidAlgebra.liftNCRingHom_single _ _ _ _ _

theorem evT_tpow (k : ℕ) (c : ℝ≥0) : evT k (tpow RSeq c) = Real.exp (-(c : ℝ) * k) := by
  rw [tpow, evT_single, map_one, one_mul]

theorem evT_algebraMap (k : ℕ) (z : RSeq) :
    evT k (algebraMap RSeq (TimeRing RSeq) z) = evS k z := by
  have : algebraMap RSeq (TimeRing RSeq) z = AddMonoidAlgebra.single 0 z := by simp
  rw [this, evT_single]; simp

theorem evT_eq_sum (k : ℕ) (f : TimeRing RSeq) :
    evT k f = ∑ c ∈ f.coeff.support, evS k (f.coeff c) * Real.exp (-(c : ℝ) * k) := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single f]
  rw [Finsupp.sum, map_sum]
  exact Finset.sum_congr rfl fun c _ => evT_single _ _ _

theorem evT_aeval {τ : Type*} (k : ℕ) (x : τ → TimeRing RSeq) (p : MvPolynomial τ RSeq) :
    evT k (aeval x p) = eval (fun i => evT k (x i)) (map (evS k) p) := by
  induction p using MvPolynomial.induction_on with
  | C z => rw [aeval_C, map_C, eval_C, evT_algebraMap]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, aeval_X, hp, map_X, eval_X]

theorem exp_neg_mul_le_one (c : ℝ≥0) (k : ℕ) : Real.exp (-(c : ℝ) * k) ≤ 1 := by
  rw [Real.exp_le_one_iff]
  have : (0 : ℝ) ≤ (c : ℝ) * k := by positivity
  linarith

theorem evT_growth (f : TimeRing RSeq) :
    ∃ (C : ℝ) (m : ℕ), 0 ≤ C ∧ ∀ k, |evT k f| ≤ C * (1 + (k : ℝ)) ^ m := by
  classical
  obtain ⟨C, m, hC, h⟩ := exists_common_growth (α := f.coeff.support)
    (p := fun c k z => |evS k (f.coeff c.1)| ≤ z) (fun _ _ _ _ h1 h2 => h2.trans h1)
    (fun c => exists_bound_rSeq (f.coeff c.1))
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  refine ⟨f.coeff.support.card * C, m, by positivity, fun k => ?_⟩
  rw [evT_eq_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ _c ∈ f.coeff.support, C * (1 + (k : ℝ)) ^ m := Finset.sum_le_sum fun c hc => by
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        calc _ ≤ C * (1 + (k : ℝ)) ^ m * 1 :=
              mul_le_mul (h ⟨c, hc⟩ k) (exp_neg_mul_le_one c k) (Real.exp_pos _).le (by positivity)
          _ = _ := mul_one _
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring

theorem evT_negl {B : ℝ≥0} {f : TimeRing RSeq} (hf : f ∈ highIdeal RSeq B) :
    Negl B fun k => evT k f := by
  simp only [evT_eq_sum]
  refine Negl.sum _ fun c hc => ?_
  have hBc : B < c := by
    by_contra h
    exact (Finsupp.mem_support_iff.1 hc) (hf c (not_lt.1 h))
  obtain ⟨C, m, hC, h⟩ := exists_bound_rSeq (f.coeff c)
  refine ⟨C, m, Real.exp (-c), hC, (Real.exp_pos _).le,
    Real.exp_lt_exp.2 (neg_lt_neg (by exact_mod_cast hBc)), fun k => ?_⟩
  rw [abs_mul, abs_of_pos (Real.exp_pos _), ← Real.exp_natCast_mul]
  have : (k : ℝ) * -(c : ℝ) = -(c : ℝ) * k := by ring
  rw [this]
  exact mul_le_mul_of_nonneg_right (h k) (Real.exp_pos _).le

/-! ### Specialization of the coefficients at `0` -/

/-- The coefficients at `k = 0`. -/
noncomputable def mapT : TimeRing RSeq →+* TimeRing ℝ := AddMonoidAlgebra.mapRingHom ℝ≥0 (evS 0)

theorem coeff_mapT (f : TimeRing RSeq) (c : ℝ≥0) : (mapT f).coeff c = evS 0 (f.coeff c) :=
  AddMonoidAlgebra.coeff_mapRingHom _ _ _

theorem mapT_tpow (c : ℝ≥0) : mapT (tpow RSeq c) = tpow ℝ c := by
  rw [mapT, tpow, AddMonoidAlgebra.mapRingHom_single, map_one, tpow]

theorem mapT_mem {c : ℝ≥0} {f : TimeRing RSeq} (hf : f ∈ highIdeal RSeq c) :
    mapT f ∈ highIdeal ℝ c := fun a ha => by rw [coeff_mapT, hf a ha, map_zero]

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
theorem mapT_aeval_dil (w : ι → ℝ≥0) (x : ι → TimeRing RSeq) (p : MvPolynomial ι RSeq) :
    mapT (aeval (dil w x) p) = aeval (dil w fun i => mapT (x i)) (map (evS 0) p) := by
  induction p using MvPolynomial.induction_on with
  | C z =>
    have h1 : algebraMap RSeq (TimeRing RSeq) z = AddMonoidAlgebra.single 0 z := by simp
    have h2 : algebraMap ℝ (TimeRing ℝ) (evS 0 z) = AddMonoidAlgebra.single 0 (evS 0 z) := by simp
    rw [aeval_C, map_C, aeval_C, h1, h2, mapT, AddMonoidAlgebra.mapRingHom_single]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, aeval_X, hp, map_X, dil, mapT_tpow]

omit [Fintype ι] in
theorem IsCritMod.mapT {c : ℝ≥0} {w : ι → ℝ≥0} {g G : MvPolynomial ι RSeq}
    {a u : ι → TimeRing RSeq} (h : IsCritMod c w g G a u) :
    IsCritMod c w (map (evS 0) g) (map (evS 0) G) (fun i => ContactRigidity.mapT (a i))
      (fun i => ContactRigidity.mapT (u i)) := by
  constructor
  · intro i
    have := mapT_mem (h.left i)
    rwa [map_sub, mapT_aeval_dil, ← pderiv_map] at this
  · intro i
    have := mapT_mem (h.right i)
    rwa [map_sub, mapT_aeval_dil, ← pderiv_map] at this

theorem mapT_critValue (w : ι → ℝ≥0) (g G : MvPolynomial ι RSeq) (a u : ι → TimeRing RSeq) :
    mapT (critValue w g G a u) = critValue w (map (evS 0) g) (map (evS 0) G)
      (fun i => mapT (a i)) (fun i => mapT (u i)) := by
  simp only [critValue, map_sub, map_add, map_sum, map_mul, mapT_aeval_dil, mapT_tpow]

end ContactRigidity
