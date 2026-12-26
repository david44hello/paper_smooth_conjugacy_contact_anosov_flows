-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ContactRigidity.Defs.Anosov

/-!
# Continuous cocycles over a flow

A cocycle `c` over a flow `φ` satisfies `c (s + t, v) = c (s, φ^t v) + c (t, v)`. The integral of
`c (1, ·)` along an orbit is `c`, up to the coboundary of the mean `∫₀¹ c (s, v) ds`. So `c` is a
coboundary if `c (1, ·)` is the derivative of a function along the flow. An orbit equivalence whose
change of time differs from the identity by a coboundary can be changed along the orbits to a
conjugacy with the same time.
-/

@[expose] public section

open Set MeasureTheory Topology

namespace ContactRigidity

section Cocycle

variable {V : Type*} [TopologicalSpace V] {φ : Flow ℝ V} {c : ℝ → V → ℝ}

/-- The mean of a cocycle over the unit time interval. -/
noncomputable def cocycleMean (c : ℝ → V → ℝ) (v : V) : ℝ := ∫ s in (0 : ℝ)..1, c s v

theorem continuous_cocycleMean [FirstCountableTopology V] [LocallyCompactSpace V]
    (hc : Continuous (Function.uncurry c)) : Continuous (cocycleMean c) := by
  have h1 : Continuous (Function.uncurry fun (v : V) (s : ℝ) => c s v) :=
    hc.comp (continuous_snd.prodMk continuous_fst)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h1 0 1

/-- The integral of `c (1, ·)` along an orbit is `c`, up to the coboundary of the mean. -/
theorem integral_cocycle (hc : Continuous (Function.uncurry c))
    (hadd : ∀ s t v, c (s + t) v = c s (φ t v) + c t v) (t : ℝ) (v : V) :
    ∫ s in (0 : ℝ)..t, c 1 (φ s v) = c t v + cocycleMean c (φ t v) - cocycleMean c v := by
  have h0 : ∀ w, Continuous fun s => c s w := fun w =>
    hc.comp (continuous_id.prodMk continuous_const)
  have hi : ∀ w a b, IntervalIntegrable (fun s => c s w) volume a b := fun w a b =>
    (h0 w).intervalIntegrable a b
  have h1 : ∀ s, c 1 (φ s v) = c (s + 1) v - c s v := fun s => by
    rw [add_comm, hadd 1 s v]
    ring
  have h2 : ∫ s in (0 : ℝ)..t, c (s + 1) v = ∫ s in (1 : ℝ)..(t + 1), c s v := by
    rw [intervalIntegral.integral_comp_add_right (fun s => c s v), zero_add]
  have h3 : ∫ s in t..(t + 1), c s v = cocycleMean c (φ t v) + c t v := by
    have h4 := intervalIntegral.integral_comp_add_right (a := 0) (b := 1) (fun s => c s v) t
    rw [zero_add, add_comm 1 t] at h4
    rw [← h4]
    simp only [hadd]
    rw [intervalIntegral.integral_add (hi _ _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, one_smul]
    rfl
  have h5 := intervalIntegral.integral_add_adjacent_intervals (hi v 0 1) (hi v 1 (t + 1))
  have h6 := intervalIntegral.integral_add_adjacent_intervals (hi v 0 t) (hi v t (t + 1))
  simp only [h1]
  have h8 : IntervalIntegrable (fun s => c (s + 1) v) volume 0 t :=
    ((h0 v).comp (continuous_add_const 1)).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub h8 (hi v 0 t), h2]
  have h7 : cocycleMean c v = ∫ s in (0 : ℝ)..1, c s v := rfl
  linarith

end Cocycle

/-- An orbit equivalence `F` with the change of time `t + u (φ^t v) - u v` gives the conjugacy
`v ↦ φ'^{-u v} (F v)` with the same time. -/
theorem exists_conjugacy_of_coboundary {V V' : Type*} [TopologicalSpace V] [TopologicalSpace V']
    {φ : Flow ℝ V} {φ' : Flow ℝ V'} (F : V ≃ₜ V') {τ : V → ℝ ≃o ℝ}
    (hF : ∀ v t, F (φ t v) = φ' (τ v t) (F v)) {u : V → ℝ} (hu : Continuous u)
    (hτ : ∀ v t, τ v t = t + u (φ t v) - u v) :
    ∃ H : V ≃ₜ V', (∀ v, H v = φ' (-u v) (F v)) ∧ ∀ t v, H (φ t v) = φ' t (H v) := by
  have hconj : ∀ t v, φ' (-u (φ t v)) (F (φ t v)) = φ' t (φ' (-u v) (F v)) := fun t v => by
    rw [hF, ← φ'.map_add, ← φ'.map_add, hτ]
    congr 1
    ring
  let H : V ≃ₜ V' :=
    { toFun := fun v => φ' (-u v) (F v)
      invFun := fun w => φ (u (F.symm w)) (F.symm w)
      left_inv := fun v => by
        obtain ⟨t, ht⟩ := (τ v).surjective (-u v)
        have h1 : F.symm (φ' (-u v) (F v)) = φ t v := by
          rw [← ht, ← hF, F.symm_apply_apply]
        have h2 : u (φ t v) = -t := by
          have h3 := hτ v t
          linarith
        show φ (u (F.symm (φ' (-u v) (F v)))) (F.symm (φ' (-u v) (F v))) = v
        rw [h1, h2, ← φ.map_add, neg_add_cancel, φ.map_zero_apply]
      right_inv := fun w => by
        show φ' (-u (φ (u (F.symm w)) (F.symm w))) (F (φ (u (F.symm w)) (F.symm w))) = w
        rw [hconj, ← φ'.map_add, add_neg_cancel, φ'.map_zero_apply, F.apply_symm_apply]
      continuous_toFun := φ'.continuous hu.neg F.continuous
      continuous_invFun := φ.continuous (hu.comp F.symm.continuous) F.symm.continuous }
  exact ⟨H, fun v => rfl, hconj⟩

end ContactRigidity
