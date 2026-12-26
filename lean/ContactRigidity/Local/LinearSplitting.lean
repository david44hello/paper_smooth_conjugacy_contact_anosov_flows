-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ContactRigidity.Local.NormalForm

/-!
# Symplectic coordinates adapted to a hyperbolic splitting

Two complementary Lagrangian subspaces of `ℝᵈ × ℝᵈ` are carried to the two coordinate axes by a
linear symplectic map. If the subspaces are invariant under a linear map that contracts the first
and expands the second one, then the map becomes a pair `(S, U)` in the new coordinates, a power of
`S` and a power of `U⁻¹` have norm less than one.
-/

@[expose] public section

open Filter Topology Module
open scoped ContDiff

namespace ContactRigidity

variable {d : ℕ}

/-- The standard symplectic form as a bilinear map. -/
noncomputable def sympB (d : ℕ) :
    (Model d × Model d) →ₗ[ℝ] (Model d × Model d) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ stdSymp
    (fun a b c => by
      simp only [stdSymp, Prod.fst_add, Prod.snd_add, inner_add_left, inner_add_right]; ring)
    (fun c a b => by
      simp only [stdSymp, Prod.smul_fst, Prod.smul_snd, real_inner_smul_left,
        real_inner_smul_right, smul_eq_mul]; ring)
    (fun a b c => by
      simp only [stdSymp, Prod.fst_add, Prod.snd_add, inner_add_left, inner_add_right]; ring)
    (fun c a b => by
      simp only [stdSymp, Prod.smul_fst, Prod.smul_snd, real_inner_smul_left,
        real_inner_smul_right, smul_eq_mul]; ring)

theorem sympB_apply (v w : Model d × Model d) : sympB d v w = stdSymp v w := rfl

theorem stdSymp_swap (v w : Model d × Model d) : stdSymp v w = -stdSymp w v := by
  simp [stdSymp]

theorem eq_zero_of_stdSymp {v : Model d × Model d} (h : ∀ w, stdSymp v w = 0) : v = 0 := by
  have h1 := h (-v.2, v.1)
  simp only [stdSymp, inner_neg_left, sub_neg_eq_add] at h1
  have h2 : (0 : ℝ) ≤ inner ℝ v.1 v.1 := real_inner_self_nonneg
  have h3 : (0 : ℝ) ≤ inner ℝ v.2 v.2 := real_inner_self_nonneg
  exact Prod.ext (inner_self_eq_zero (𝕜 := ℝ).1 (by linarith))
    (inner_self_eq_zero (𝕜 := ℝ).1 (by linarith))

theorem injective_of_stdSymp {L : Model d × Model d →ₗ[ℝ] Model d × Model d}
    (h : ∀ v w, stdSymp (L v) (L w) = stdSymp v w) : Function.Injective L := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => eq_zero_of_stdSymp fun w => ?_
  rw [← h, hv, ← sympB_apply, map_zero, LinearMap.zero_apply]

theorem continuous_stdSymp :
    Continuous fun p : (Model d × Model d) × (Model d × Model d) => stdSymp p.1 p.2 := by
  unfold stdSymp
  fun_prop

/-- Complementary Lagrangian subspaces go to the axes under a linear symplectic map. -/
theorem exists_symplectic_axes (Ls Lu : Submodule ℝ (Model d × Model d))
    (hs : finrank ℝ Ls = d) (hu : finrank ℝ Lu = d) (hsup : Ls ⊔ Lu = ⊤)
    (h1 : ∀ v ∈ Ls, ∀ w ∈ Ls, stdSymp v w = 0) (h2 : ∀ v ∈ Lu, ∀ w ∈ Lu, stdSymp v w = 0) :
    ∃ Θ : (Model d × Model d) ≃L[ℝ] (Model d × Model d),
      (∀ v w, stdSymp (Θ v) (Θ w) = stdSymp v w) ∧ (∀ s, Θ.symm (s, 0) ∈ Ls) ∧
      (∀ u, Θ.symm (0, u) ∈ Lu) ∧ (∀ v ∈ Ls, (Θ v).2 = 0) ∧ ∀ v ∈ Lu, (Θ v).1 = 0 := by
  have hd : finrank ℝ (Model d) = d := finrank_euclideanSpace_fin
  let a : Model d ≃ₗ[ℝ] Ls := LinearEquiv.ofFinrankEq _ _ (by rw [hs, hd])
  let β : Lu →ₗ[ℝ] Model d := (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap ∘ₗ
    LinearMap.pi fun i => (sympB d (a (EuclideanSpace.single i 1))).comp Lu.subtype
  have hβ : ∀ s y, inner ℝ s (β y) = stdSymp (a s : Model d × Model d) y := by
    intro s y
    have h3 : s = ∑ i, s i • EuclideanSpace.single i (1 : ℝ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    have h4 : ∀ i, β y i = stdSymp (a (EuclideanSpace.single i 1) : Model d × Model d) y :=
      fun i => rfl
    conv_rhs => rw [h3]
    rw [map_sum, ← sympB_apply]
    simp only [map_smul, Submodule.coe_sum, Submodule.coe_smul, map_sum, LinearMap.sum_apply,
      LinearMap.smul_apply, sympB_apply, smul_eq_mul]
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [h4]; simp [mul_comm]
  have hinj : Function.Injective β := by
    refine (injective_iff_map_eq_zero _).2 fun y hy => Subtype.ext ?_
    refine eq_zero_of_stdSymp fun w => ?_
    obtain ⟨s, hs', u, hu', rfl⟩ := Submodule.mem_sup.1 (hsup ▸ Submodule.mem_top : w ∈ Ls ⊔ Lu)
    have h5 : stdSymp s (y : Model d × Model d) = 0 := by
      have h6 := hβ (a.symm ⟨s, hs'⟩) y
      rw [hy, inner_zero_right, LinearEquiv.apply_symm_apply] at h6
      exact h6.symm
    have h7 : stdSymp (y : Model d × Model d) (s + u) = stdSymp (y : Model d × Model d) s +
      stdSymp (y : Model d × Model d) u := map_add (sympB d y) s u
    rw [h7, stdSymp_swap, h5, h2 _ y.2 _ hu']
    simp
  have hbij : Function.Bijective β :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rw [hu, hd])).1 hinj⟩
  let b : Lu ≃ₗ[ℝ] Model d := LinearEquiv.ofBijective β hbij
  have hb : ∀ s u, stdSymp (a s : Model d × Model d) (b.symm u : Model d × Model d) =
      inner ℝ s u := by
    intro s u
    rw [← hβ]
    exact congrArg (inner ℝ s) (b.apply_symm_apply u)
  let T : Model d × Model d →ₗ[ℝ] Model d × Model d :=
    (Ls.subtype ∘ₗ a.toLinearMap).coprod (Lu.subtype ∘ₗ b.symm.toLinearMap)
  have hT : ∀ v, T v = (a v.1 : Model d × Model d) + (b.symm v.2 : Model d × Model d) :=
    fun v => rfl
  have hTs : ∀ v w, stdSymp (T v) (T w) = stdSymp v w := by
    intro v w
    have h3 : stdSymp (T v) (T w) =
        (stdSymp (a v.1 : Model d × Model d) (a w.1) +
          stdSymp (a v.1 : Model d × Model d) (b.symm w.2)) +
        (stdSymp (b.symm v.2 : Model d × Model d) (a w.1) +
          stdSymp (b.symm v.2 : Model d × Model d) (b.symm w.2)) := by
      rw [hT, hT]
      simp only [← sympB_apply, map_add, LinearMap.add_apply]
      ring
    rw [h3, h1 _ (a v.1).2 _ (a w.1).2, h2 _ (b.symm v.2).2 _ (b.symm w.2).2, hb,
      stdSymp_swap (b.symm v.2 : Model d × Model d), hb]
    simp only [stdSymp]
    ring
  let Te : (Model d × Model d) ≃ₗ[ℝ] (Model d × Model d) :=
    LinearEquiv.ofInjectiveEndo T (injective_of_stdSymp hTs)
  let Θ : (Model d × Model d) ≃L[ℝ] (Model d × Model d) := Te.toContinuousLinearEquiv.symm
  have hΘ : ∀ v, Θ.symm v = T v := fun v => rfl
  have hΘT : ∀ v, Θ (T v) = v := fun v => by rw [← hΘ, Θ.apply_symm_apply]
  refine ⟨Θ, fun v w => ?_, fun s => ?_, fun u => ?_, fun v hv => ?_, fun v hv => ?_⟩
  · rw [← hTs, ← hΘ, ← hΘ, Θ.symm_apply_apply, Θ.symm_apply_apply]
  · rw [hΘ, hT]
    simp
  · rw [hΘ, hT]
    simp
  · have h3 : v = T (a.symm ⟨v, hv⟩, 0) := by rw [hT]; simp
    rw [h3, hΘT]
  · have h3 : v = T (0, b ⟨v, hv⟩) := by rw [hT]; simp
    rw [h3, hΘT]

/-- If all orbits of a linear map tend to zero, then a power has norm less than one. -/
theorem exists_norm_pow_lt_one {S : Model d →L[ℝ] Model d}
    (h : ∀ v, Tendsto (fun n : ℕ => (S ^ n) v) atTop (𝓝 0)) : ∃ n : ℕ, ‖S ^ n‖ < 1 := by
  have h1 : Tendsto (fun n : ℕ => ∑ i : Fin d, ‖(S ^ n) (EuclideanSpace.single i 1)‖) atTop
      (𝓝 0) := by
    have h2 := tendsto_finsetSum (Finset.univ : Finset (Fin d)) fun i _ =>
      (h (EuclideanSpace.single i 1)).norm
    simpa using h2
  obtain ⟨n, hn⟩ := (h1.eventually_lt_const one_pos).exists
  refine ⟨n, lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _
    (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun v => ?_) hn⟩
  have h3 : v = ∑ i, v i • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [h3]
  rw [map_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [map_smul, norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le v i) (norm_nonneg _)

theorem clm_pow_succ_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : E →L[ℝ] E)
    (n : ℕ) (v : E) : (F ^ (n + 1)) v = F ((F ^ n) v) := by
  rw [pow_succ']
  rfl

/-- A linear symplectic map with a hyperbolic splitting becomes a pair `(S, U)`. -/
theorem exists_hyperbolic_axes (D E : Model d × Model d →L[ℝ] Model d × Model d)
    (hED : ∀ v, E (D v) = v) (hDE : ∀ v, D (E v) = v)
    (hD : ∀ v w, stdSymp (D v) (D w) = stdSymp v w) (Ls Lu : Submodule ℝ (Model d × Model d))
    (hs : finrank ℝ Ls = d) (hu : finrank ℝ Lu = d) (hsup : Ls ⊔ Lu = ⊤)
    (hDs : ∀ v ∈ Ls, D v ∈ Ls) (hDu : ∀ v ∈ Lu, D v ∈ Lu) (hEu : ∀ v ∈ Lu, E v ∈ Lu)
    (hcs : ∀ v ∈ Ls, Tendsto (fun n : ℕ => (D ^ n) v) atTop (𝓝 0))
    (hcu : ∀ v ∈ Lu, Tendsto (fun n : ℕ => (E ^ n) v) atTop (𝓝 0)) :
    ∃ (Θ : (Model d × Model d) ≃L[ℝ] (Model d × Model d)) (S U : Model d →L[ℝ] Model d),
      (∀ v w, stdSymp (Θ v) (Θ w) = stdSymp v w) ∧ (∀ v ∈ Ls, (Θ v).2 = 0) ∧
      (∀ v ∈ Lu, (Θ v).1 = 0) ∧ (∀ v, Θ (D (Θ.symm v)) = (S v.1, U v.2)) ∧
      (∃ n : ℕ, ‖S ^ n‖ < 1) ∧ ∃ (V : Model d →L[ℝ] Model d) (n : ℕ),
        V.comp U = ContinuousLinearMap.id ℝ _ ∧ U.comp V = ContinuousLinearMap.id ℝ _ ∧
          ‖V ^ n‖ < 1 := by
  -- the subspaces are Lagrangian
  have hDn : ∀ (n : ℕ) v w, stdSymp ((D ^ n) v) ((D ^ n) w) = stdSymp v w := by
    intro n
    induction n with
    | zero => intro v w; simp
    | succ n ih =>
      intro v w
      rw [clm_pow_succ_apply, clm_pow_succ_apply, hD, ih]
  have hE : ∀ v w, stdSymp (E v) (E w) = stdSymp v w := fun v w => by
    rw [← hD, hDE, hDE]
  have hEn : ∀ (n : ℕ) v w, stdSymp ((E ^ n) v) ((E ^ n) w) = stdSymp v w := by
    intro n
    induction n with
    | zero => intro v w; simp
    | succ n ih =>
      intro v w
      rw [clm_pow_succ_apply, clm_pow_succ_apply, hE, ih]
  have h0 : stdSymp (0 : Model d × Model d) 0 = 0 := by simp [stdSymp]
  have key : ∀ (F : Model d × Model d →L[ℝ] Model d × Model d)
      (_ : ∀ (n : ℕ) v w, stdSymp ((F ^ n) v) ((F ^ n) w) = stdSymp v w) (v w : Model d × Model d)
      (_ : Tendsto (fun n : ℕ => (F ^ n) v) atTop (𝓝 0))
      (_ : Tendsto (fun n : ℕ => (F ^ n) w) atTop (𝓝 0)), stdSymp v w = 0 := by
    intro F hF v w hv hw
    have h1 := (continuous_stdSymp.tendsto ((0 : Model d × Model d), (0 : Model d × Model d))).comp
      (hv.prodMk_nhds hw)
    simp only [Function.comp_def, hF, h0] at h1
    exact tendsto_nhds_unique tendsto_const_nhds h1
  obtain ⟨Θ, hΘ, hsm, hum, hs0, hu0⟩ := exists_symplectic_axes Ls Lu hs hu hsup
    (fun v hv w hw => key D hDn v w (hcs v hv) (hcs w hw))
    (fun v hv w hw => key E hEn v w (hcu v hv) (hcu w hw))
  let L : (Model d × Model d →L[ℝ] Model d × Model d) → Model d × Model d →L[ℝ] Model d × Model d :=
    fun F => (Θ : Model d × Model d →L[ℝ] Model d × Model d).comp (F.comp
      (Θ.symm : Model d × Model d →L[ℝ] Model d × Model d))
  let S : Model d →L[ℝ] Model d :=
    (ContinuousLinearMap.fst ℝ _ _).comp ((L D).comp (ContinuousLinearMap.inl ℝ _ _))
  let U : Model d →L[ℝ] Model d :=
    (ContinuousLinearMap.snd ℝ _ _).comp ((L D).comp (ContinuousLinearMap.inr ℝ _ _))
  let V : Model d →L[ℝ] Model d :=
    (ContinuousLinearMap.snd ℝ _ _).comp ((L E).comp (ContinuousLinearMap.inr ℝ _ _))
  have hS : ∀ s, Θ (D (Θ.symm (s, 0))) = (S s, 0) := fun s =>
    Prod.ext rfl (hs0 _ (hDs _ (hsm s)))
  have hU : ∀ u, Θ (D (Θ.symm (0, u))) = (0, U u) := fun u =>
    Prod.ext (hu0 _ (hDu _ (hum u))) rfl
  have hV : ∀ u, Θ (E (Θ.symm (0, u))) = (0, V u) := fun u =>
    Prod.ext (hu0 _ (hEu _ (hum u))) rfl
  have hSn : ∀ (n : ℕ) s, (D ^ n) (Θ.symm (s, 0)) = Θ.symm ((S ^ n) s, 0) := by
    intro n
    induction n with
    | zero => intro s; simp
    | succ n ih =>
      intro s
      rw [clm_pow_succ_apply, clm_pow_succ_apply, ih,
        ← hS, Θ.symm_apply_apply]
  have hVn : ∀ (n : ℕ) u, (E ^ n) (Θ.symm (0, u)) = Θ.symm (0, (V ^ n) u) := by
    intro n
    induction n with
    | zero => intro s; simp
    | succ n ih =>
      intro s
      rw [clm_pow_succ_apply, clm_pow_succ_apply, ih,
        ← hV, Θ.symm_apply_apply]
  have hS1 : ∀ s, Tendsto (fun n : ℕ => (S ^ n) s) atTop (𝓝 0) := by
    intro s
    have h1 := ((continuous_fst.comp Θ.continuous).tendsto 0).comp (hcs _ (hsm s))
    simpa [Function.comp_def, hSn] using h1
  have hV1 : ∀ u, Tendsto (fun n : ℕ => (V ^ n) u) atTop (𝓝 0) := by
    intro s
    have h1 := ((continuous_snd.comp Θ.continuous).tendsto 0).comp (hcu _ (hum s))
    simpa [Function.comp_def, hVn] using h1
  refine ⟨Θ, S, U, hΘ, hs0, hu0, fun v => ?_, exists_norm_pow_lt_one hS1, V, ?_⟩
  · have h1 : v = (v.1, 0) + (0, v.2) := by simp
    conv_lhs => rw [h1]
    rw [map_add, map_add, map_add, hS, hU]
    simp
  · obtain ⟨n, hn⟩ := exists_norm_pow_lt_one hV1
    refine ⟨n, ?_, ?_, hn⟩
    · ext1 u
      have h1 : Θ (E (Θ.symm (Θ (D (Θ.symm (0, u)))))) = (0, u) := by
        rw [Θ.symm_apply_apply, hED, Θ.apply_symm_apply]
      rw [hU, hV] at h1
      exact congrArg Prod.snd h1
    · ext1 u
      have h1 : Θ (D (Θ.symm (Θ (E (Θ.symm (0, u)))))) = (0, u) := by
        rw [Θ.symm_apply_apply, hDE, Θ.apply_symm_apply]
      rw [hV, hU] at h1
      exact congrArg Prod.snd h1

end ContactRigidity
