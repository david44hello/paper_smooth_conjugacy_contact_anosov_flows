-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ContactRigidity.Local.NormalFormStep
public import ContactRigidity.Local.NormalFormDefect
public import ContactRigidity.Local.NormalForm
public import ContactRigidity.Local.LinearPart

/-!
# Proof of the balanced normal form

The induction over the degree gives a smooth symplectic change of coordinates after which the germ
agrees with a balanced local model to any prescribed order. The theorem on finite jets then
gives the conjugacy.
-/

@[expose] public section

open MvPolynomial Filter Topology Asymptotics
open scoped NNReal ContDiff

namespace ContactRigidity

section Induction

variable {ι : Type} [Fintype ι] [DecidableEq ι] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `linFst` as a linear map. -/
noncomputable def linFstL (Λ : Matrix ι ι ℝ) : (ι ⊕ ι → ℝ) →L[ℝ] (ι ⊕ ι → ℝ) :=
  toFstL.comp ((ContinuousLinearMap.id ℝ _).prod (quadL Λ))

/-- `linSnd` as a linear map. -/
noncomputable def linSndL (Λ : Matrix ι ι ℝ) : (ι ⊕ ι → ℝ) →L[ℝ] (ι ⊕ ι → ℝ) :=
  toSndL.comp ((ContinuousLinearMap.id ℝ _).prod (quadL Λ))

theorem linFstL_apply (Λ : Matrix ι ι ℝ) (z : ι ⊕ ι → ℝ) : linFstL Λ z = linFst Λ z :=
  toFstL_apply _

theorem linSndL_apply (Λ : Matrix ι ι ℝ) (z : ι ⊕ ι → ℝ) : linSndL Λ z = linSnd Λ z :=
  toSndL_apply _

theorem mix_lin (Λ : Matrix ι ι ℝ) (z : ι ⊕ ι → ℝ) : mix (linFst Λ z) (linSnd Λ z) = z :=
  mix_to _ _

/-- The defect of the quadratic part as a linear map. -/
noncomputable def errL (Λ : Matrix ι ι ℝ) :
    (ι ⊕ ι → ℝ) × (ι ⊕ ι → ℝ) →L[ℝ] (ι ⊕ ι → ℝ) := swpL - (quadL Λ).comp mixL

theorem genErr_quad (Λ : Matrix ι ι ℝ) (x y : ι ⊕ ι → ℝ) :
    genErr (quad Λ) x y = errL Λ (x, y) := by
  rw [genErr_eq]
  rfl

theorem genErr_quad_lin (Λ : Matrix ι ι ℝ) (z : ι ⊕ ι → ℝ) :
    genErr (quad Λ) (linFst Λ z) (linSnd Λ z) = 0 := by
  funext j
  rw [genErr, mix_lin, linFst, linSnd, swp_to, quadL_apply, sub_self]
  rfl

/-- **The induction over the degree.** `B` is the linear part of the change of coordinates and
`l` parametrizes the space by the mixed linear coordinates. -/
theorem exists_balanced_jet {w : ι → ℝ} {Λ : Matrix ι ι ℝ}
    (hΛ : ∀ i j, Λ i j ≠ 0 → w i = w j)
    (hunit : ∀ z : ℂ, ((Matrix.of fun i j => Real.exp (w j) * Λ i j).charpoly.map
      (algebraMap ℝ ℂ)).IsRoot z → ‖z‖ = 1)
    {Ω : E → E → ℝ} {f : E → E} (hf0 : f 0 = 0) (hf : ContDiffAt ℝ ∞ f 0)
    (hfs : IsSympGerm Ω Ω f) (B : E →L[ℝ] (ι ⊕ ι → ℝ)) (hB : ∀ v v', symp (B v) (B v') = Ω v v')
    (l : (ι ⊕ ι → ℝ) →L[ℝ] E) (hl : ∀ z, B (l z) = linFst Λ z)
    (hl' : ∀ z, B (fderiv ℝ f 0 (l z)) = linSnd Λ z) (m : ℕ) (hm : 2 ≤ m) :
    ∃ (χ : E → ι ⊕ ι → ℝ) (h : MvPolynomial (ι ⊕ ι) ℝ), χ 0 = 0 ∧ ContDiffAt ℝ ∞ χ 0 ∧
      IsSympGerm Ω symp χ ∧ fderiv ℝ χ 0 = B ∧ MinDeg 3 h ∧
      IsWeightedHomogeneous (splitWeight w) h 0 ∧
      (fun z => genErr (quad Λ + h) (χ (l z)) (χ (f (l z)))) =O[𝓝 0] fun z => ‖z‖ ^ m := by
  have hl0 : ContinuousAt l 0 := l.continuous.continuousAt
  have hls : ContDiffAt ℝ ∞ l 0 := l.contDiff.contDiffAt
  have hfl : ContDiffAt ℝ ∞ (fun z => f (l z)) 0 :=
    ContDiffAt.comp 0 (by rwa [map_zero]) hls
  have hfl0 : f (l 0) = 0 := by rw [map_zero, hf0]
  -- the two germs for a change of coordinates `χ`
  have hgerm : ∀ χ : E → ι ⊕ ι → ℝ, χ 0 = 0 → ContDiffAt ℝ ∞ χ 0 → fderiv ℝ χ 0 = B →
      ContDiffAt ℝ ∞ (fun z => χ (l z)) 0 ∧ ContDiffAt ℝ ∞ (fun z => χ (f (l z))) 0 ∧
      ((fun z => χ (l z) - linFst Λ z) =O[𝓝 0] fun z => ‖z‖ ^ 2) ∧
      ((fun z => χ (f (l z)) - linSnd Λ z) =O[𝓝 0] fun z => ‖z‖ ^ 2) := by
    intro χ h0 hs hd
    have h1 : ContDiffAt ℝ ∞ (fun z => χ (l z)) 0 := ContDiffAt.comp 0 (by rwa [map_zero]) hls
    have h2 : ContDiffAt ℝ ∞ (fun z => χ (f (l z))) 0 := ContDiffAt.comp 0 (by rwa [hfl0]) hfl
    have h3 : HasFDerivAt χ B 0 := by
      rw [← hd]
      exact (hs.differentiableAt (by simp)).hasFDerivAt
    have h4 : HasFDerivAt (fun z => χ (l z)) (B.comp l) 0 :=
      HasFDerivAt.comp 0 (by rwa [map_zero]) l.hasFDerivAt
    have h5 : HasFDerivAt (fun z => f (l z)) ((fderiv ℝ f 0).comp l) 0 :=
      HasFDerivAt.comp 0 (by rw [map_zero]; exact (hf.differentiableAt (by simp)).hasFDerivAt)
        l.hasFDerivAt
    have h6 : HasFDerivAt (fun z => χ (f (l z))) (B.comp ((fderiv ℝ f 0).comp l)) 0 :=
      HasFDerivAt.comp 0 (by rwa [hfl0]) h5
    refine ⟨h1, h2, ?_, ?_⟩
    · refine (isBigO_sub_fderiv h1 (by rw [map_zero, h0])).congr_left fun z => ?_
      rw [h4.fderiv, ContinuousLinearMap.comp_apply, hl]
    · refine (isBigO_sub_fderiv h2 (by rw [hfl0, h0])).congr_left fun z => ?_
      rw [h6.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hl']
  induction m, hm using Nat.le_induction with
  | base =>
    have hBd : fderiv ℝ B 0 = B := B.fderiv
    refine ⟨B, 0, map_zero _, B.contDiff.contDiffAt, ?_, hBd, fun s hs => absurd (by simp) hs,
      isWeightedHomogeneous_zero _ _ _, ?_⟩
    · refine Eventually.of_forall fun z v v' => ?_
      rw [B.fderiv, hB]
    · obtain ⟨-, -, h3, h4⟩ := hgerm B (map_zero _) B.contDiff.contDiffAt hBd
      have h6 : (fun z => errL Λ (B (l z) - linFst Λ z, B (f (l z)) - linSnd Λ z)) =O[𝓝 0]
          fun z => ‖z‖ ^ 2 :=
        (ContinuousLinearMap.isBigO_comp (errL Λ)
          (fun z => (B (l z) - linFst Λ z, B (f (l z)) - linSnd Λ z)) (𝓝 0)).trans
          (h3.prod_left h4)
      refine h6.congr_left fun z => ?_
      rw [add_zero, ← Prod.mk_sub_mk, map_sub, ← genErr_quad, ← genErr_quad, genErr_quad_lin,
        sub_zero]
  | succ m hm ih =>
    obtain ⟨χ, h, h0, hs, hsymp, hd, hh, hhw, hE⟩ := ih
    obtain ⟨hx, hy, hx', hy'⟩ := hgerm χ h0 hs hd
    -- the two germs pull back the symplectic form to the same form
    have hlt := tendsto_zero hl0 (map_zero l)
    have hxy : ∀ᶠ z in 𝓝 0, ∀ v v',
        symp (fderiv ℝ (fun z => χ (l z)) z v) (fderiv ℝ (fun z => χ (l z)) z v') =
        symp (fderiv ℝ (fun z => χ (f (l z))) z v) (fderiv ℝ (fun z => χ (f (l z))) z v') := by
      have h1 : IsSympGerm Ω symp (fun z => χ (f z)) :=
        hsymp.comp (n := ⊤) le_top hfs hs hf hf0
      have h2 : ContDiffAt ℝ ∞ (fun z => χ (f z)) 0 := ContDiffAt.comp 0 (by rwa [hf0]) hf
      filter_upwards [hlt.eventually hsymp, hlt.eventually h1,
        hlt.eventually (eventually_differentiableAt (n := ⊤) le_top hs),
        hlt.eventually (eventually_differentiableAt (n := ⊤) le_top h2)] with z h3 h4 h5 h6 v v'
      have h7 : HasFDerivAt (fun z => χ (l z)) _ z := h5.hasFDerivAt.comp z l.hasFDerivAt
      have h8 : HasFDerivAt (fun z => χ (f (l z))) _ z := h6.hasFDerivAt.comp z l.hasFDerivAt
      rw [h7.fderiv, h8.fderiv]
      simp only [ContinuousLinearMap.comp_apply]
      rw [h3, h4]
    have hμ : (fun z => mix (χ (l z)) (χ (f (l z))) - z) =O[𝓝 0] fun z => ‖z‖ ^ 2 := by
      refine (isBigO_mix hx' hy').congr_left fun z => ?_
      funext j
      rcases j with j | j <;> simp [mix, linFst, linSnd, toFst, toSnd]
    obtain ⟨H, hH, hHE⟩ := exists_defect_poly (quad Λ + h) hx hy hμ hxy hE
    obtain ⟨φ, g, hφ, hg, hgw, hHg⟩ := exists_cohomological hΛ hunit H hH
    have hφ' : MinDeg (m + 1) φ := minDeg_of_isHomogeneous hφ
    have hg' : MinDeg (m + 1) g := minDeg_of_isHomogeneous hg
    obtain ⟨θ, hθ0, hθs, hθsymp, hθrel, -⟩ := exists_quad_germ (Λ := (1 : Matrix ι ι ℝ)) (h := φ)
      (by simp) (hφ'.mono (by omega))
    have hθd : fderiv ℝ θ 0 = ContinuousLinearMap.id ℝ _ := by
      have h1 := (isBigO_change hφ' hθ0 hθs hθrel
        (isBigO_pi.2 isBigO_coord : (fun z : ι ⊕ ι → ℝ => z) =O[𝓝 0] fun z => ‖z‖ ^ 1)).2.1
      have h2 : HasFDerivAt (fun z => θ z - z) (0 : (ι ⊕ ι → ℝ) →L[ℝ] (ι ⊕ ι → ℝ)) 0 :=
        IsBigO.hasFDerivAt (n := m) (by simpa using h1) (by omega)
      have h3 := (h2.add (hasFDerivAt_id 0)).fderiv
      rw [zero_add] at h3
      rw [← h3]
      congr 1
      funext z
      simp
    refine ⟨fun z => θ (χ z), h + g, by change θ (χ 0) = 0; rw [h0, hθ0],
        ContDiffAt.comp 0 (by rwa [h0]) hs,
      hθsymp.comp (n := ⊤) le_top hsymp hθs hs h0, ?_, hh.add (hg'.mono (by omega)),
      hhw.add hgw, ?_⟩
    · have h1 : HasFDerivAt χ B 0 := by
        rw [← hd]
        exact (hs.differentiableAt (by simp)).hasFDerivAt
      have h2 : HasFDerivAt θ (ContinuousLinearMap.id ℝ _) (χ 0) := by
        rw [h0, ← hθd]
        exact (hθs.differentiableAt (by simp)).hasFDerivAt
      have h3 : HasFDerivAt (fun z => θ (χ z)) _ 0 := h2.comp 0 h1
      rw [h3.fderiv, ContinuousLinearMap.id_comp]
    · exact isBigO_genErr_change hm hx' hy' hh hφ' hg' hHE hHg hθ0 hθs hθrel

end Induction

/-- Differences of the values of a smooth germ along two maps that tend to `0`. -/
theorem isBigO_sub_comp {W E E' : Type*} [NormedAddCommGroup W] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] {F : E → E'}
    (hF : ContDiffAt ℝ ∞ F 0) {a b : W → E} (ha : Tendsto a (𝓝 0) (𝓝 0))
    (hb : Tendsto b (𝓝 0) (𝓝 0)) {n : ℕ} (hab : (fun z => a z - b z) =O[𝓝 0] fun z => ‖z‖ ^ n) :
    (fun z => F (a z) - F (b z)) =O[𝓝 0] fun z => ‖z‖ ^ n := by
  have h1 := (hF.hasStrictFDerivAt_fderiv (by simp)).isBigO_sub
  exact (h1.comp_tendsto (ha.prodMk_nhds hb)).trans hab

/-- If the defect vanishes to order `m`, then the second germ agrees with the generated germ to
order `m`. -/
theorem isBigO_sub_of_genErr {ι W : Type} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup W]
    {J : MvPolynomial (ι ⊕ ι) ℝ} {N : (ι ⊕ ι → ℝ) → ι ⊕ ι → ℝ} (hN : ContDiffAt ℝ ∞ N 0)
    (hJ : ∀ᶠ q : (ι ⊕ ι → ℝ) × (ι ⊕ ι → ℝ) in 𝓝 0,
      q.2 = N (q.1 - toFst 0 (genErr J q.1 q.2)) + toSnd 0 (genErr J q.1 q.2))
    {x y : W → ι ⊕ ι → ℝ} (hx : Tendsto x (𝓝 0) (𝓝 0)) (hy : Tendsto y (𝓝 0) (𝓝 0)) {m : ℕ}
    (hm : 1 ≤ m) (hE : (fun z => genErr J (x z) (y z)) =O[𝓝 0] fun z => ‖z‖ ^ m) :
    (fun z => N (x z) - y z) =O[𝓝 0] fun z => ‖z‖ ^ m := by
  have h1 : (fun z => toFst 0 (genErr J (x z) (y z))) =O[𝓝 0] fun z => ‖z‖ ^ m := by
    refine isBigO_pi.2 fun j => ?_
    rcases j with j | j
    · exact isBigO_zero _ _
    · exact isBigO_pi.1 hE (.inl j)
  have h2 : (fun z => toSnd 0 (genErr J (x z) (y z))) =O[𝓝 0] fun z => ‖z‖ ^ m := by
    refine isBigO_pi.2 fun j => ?_
    rcases j with j | j
    · exact isBigO_pi.1 hE (.inr j)
    · exact isBigO_zero _ _
  have h3 : Tendsto (fun z => toFst 0 (genErr J (x z) (y z))) (𝓝 0) (𝓝 0) := by
    refine h1.trans_tendsto ?_
    have h4 : Tendsto (fun z : W => ‖z‖ ^ m) (𝓝 0) (𝓝 (‖(0 : W)‖ ^ m)) :=
      (continuous_norm.pow m).tendsto 0
    rwa [norm_zero, zero_pow (by omega)] at h4
  have h4 : Tendsto (fun z => x z - toFst 0 (genErr J (x z) (y z))) (𝓝 0) (𝓝 0) := by
    simpa using hx.sub h3
  have h5 := isBigO_sub_comp hN hx h4 (n := m) (h1.congr_left fun z => by simp)
  refine (h5.sub h2).congr' ?_ EventuallyEq.rfl
  filter_upwards [(hx.prodMk_nhds hy).eventually hJ] with z hz
  conv_rhs => rw [hz]
  abel

/-- **The balanced normal form of a hyperbolic symplectic germ.** -/
theorem exists_normal_form (hBLW : SymplecticFiniteJetTheorem) {d : ℕ}
    (f : Model d × Model d → Model d × Model d) (hf0 : f 0 = 0) (hf : ContDiffAt ℝ ∞ f 0)
    (hs : IsSymplecticAtZero f) (S U : Model d →L[ℝ] Model d)
    (hD : ∀ v, fderiv ℝ f 0 v = (S v.1, U v.2))
    (hS : ∃ n : ℕ, ‖S ^ n‖ < 1) (hU : ∃ (V : Model d →L[ℝ] Model d) (n : ℕ),
      V.comp U = ContinuousLinearMap.id ℝ _ ∧ U.comp V = ContinuousLinearMap.id ℝ _ ∧
        ‖V ^ n‖ < 1) :
    ∃ (w : Fin d → ℝ≥0) (Lam : Matrix (Fin d) (Fin d) ℝ), ∀ ℓ : ℕ, 1 ≤ ℓ →
      ∃ (P : LocalModel (Fin d)) (ψ : Model d × Model d → Model d × Model d)
        (A A' : Model d ≃L[ℝ] Model d), P.w = w ∧ P.Lam = Lam ∧
        ψ 0 = 0 ∧ ContDiffAt ℝ ℓ ψ 0 ∧ IsSymplecticAtZero ψ ∧
        (∀ v, fderiv ℝ ψ 0 v = (A v.1, A' v.2)) ∧
        ∀ᶠ z in 𝓝 0, P.PlaneStep (ψ z) (ψ (f z)) := by
  obtain ⟨V, nV, hVU, -, hVn⟩ := hU
  have hVU' : ∀ x, V (U x) = x := fun x => DFunLike.congr_fun hVU x
  have hSU : ∀ a b, inner ℝ (S a) (U b) = inner ℝ a b := fun a b => by
    have h1 := hs.self_of_nhds (a, 0) (0, b)
    rw [hD, hD] at h1
    simpa [stdSymp] using h1
  obtain ⟨w, Λ, A, A', hw, hΛw, hΛdet, hunit, hAA', hAS, hAU⟩ := exists_linear_part S hS U hSU
  refine ⟨fun i => ⟨w i, (hw i).le⟩, Λ, fun ℓ hℓ => ?_⟩
  -- the linear change of coordinates
  let B : (Model d × Model d) ≃L[ℝ] (Fin d ⊕ Fin d → ℝ) := (A.prodCongr A').trans (coordE d)
  have hBapp : ∀ v, B v = Sum.elim (fun i => A v.1 i) fun i => A' v.2 i := fun v => rfl
  have hB : ∀ v v', symp (B v) (B v') = stdSymp v v' := fun v v' => by
    change symp (coordE d (A v.1, A' v.2)) (coordE d (A v'.1, A' v'.2)) = _
    rw [symp_coordE, stdSymp, stdSymp, hAA', hAA']
  have hinj : Function.Injective (linFstL Λ) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    rw [linFstL_apply, linFst, quadL_apply, polyGrad_quad] at hv
    have h3 : (Λ.mulVec fun i => v (.inr i)) = 0 := funext fun i => congrFun hv (.inr i)
    have h5 : (fun i => v (.inr i)) = 0 := by
      have h6 := congrArg Λ⁻¹.mulVec h3
      rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hΛdet, Matrix.one_mulVec,
        Matrix.mulVec_zero] at h6
    funext j
    rcases j with j | j
    · exact congrFun hv (.inl j)
    · exact congrFun h5 j
  let lin : (Fin d ⊕ Fin d → ℝ) ≃L[ℝ] (Fin d ⊕ Fin d → ℝ) :=
    ContinuousLinearEquiv.ofBijective (linFstL Λ) (LinearMap.ker_eq_bot.2 hinj)
      (LinearMap.range_eq_top.2 (LinearMap.injective_iff_surjective.1 hinj))
  have hlin : ∀ z, lin z = linFst Λ z := fun z => linFstL_apply Λ z
  let l : (Fin d ⊕ Fin d → ℝ) ≃L[ℝ] (Model d × Model d) := lin.trans B.symm
  have hl : ∀ z, B (l z) = linFst Λ z := fun z => by
    change B (B.symm (lin z)) = _
    rw [B.apply_symm_apply, hlin]
  have hl' : ∀ z, B (fderiv ℝ f 0 (l z)) = linSnd Λ z := fun z => by
    have h1 := hl z
    rw [hBapp] at h1
    have h2 : (fun i => A (l z).1 i) = fun i => z (.inl i) :=
      funext fun i => congrFun h1 (.inl i)
    have h3 : (fun i => A' (l z).2 i) = Λ.mulVec fun i => z (.inr i) := by
      funext i
      have h4 := congrFun h1 (.inr i)
      rw [linFst, quadL_apply, polyGrad_quad] at h4
      exact h4
    have h5 : (fun i => A' (U (l z).2) i) = fun i => z (.inr i) := by
      have h6 := congrArg Λ⁻¹.mulVec ((hAU (l z).2).trans h3)
      rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hΛdet,
        Matrix.one_mulVec, Matrix.one_mulVec] at h6
    rw [hD, hBapp, linSnd, quadL_apply, polyGrad_quad]
    funext j
    rcases j with j | j
    · have h6 := congrFun (hAS (l z).1) j
      rw [h2] at h6
      exact h6
    · exact congrFun h5 j
  -- hyperbolicity and the order of the jets
  have hhyp : ∀ z : ℂ, ((LinearMap.charpoly (fderiv ℝ f 0 : Model d × Model d →ₗ[ℝ] _)).map
      (algebraMap ℝ ℂ)).IsRoot z → ‖z‖ ≠ 1 := by
    intro z hz
    have h1 : (fderiv ℝ f 0 : Model d × Model d →ₗ[ℝ] Model d × Model d) =
        (S : Model d →ₗ[ℝ] Model d).prodMap (U : Model d →ₗ[ℝ] Model d) :=
      LinearMap.ext fun v => hD v
    rw [h1] at hz
    exact norm_ne_one_of_isRoot hS hVU' ⟨nV, hVn⟩ hz
  obtain ⟨k, hk⟩ := hBLW d f hf0 hf hs hhyp ℓ hℓ
  obtain ⟨χ, h, hχ0, hχ, hχs, hχd, hh, hhw, hE⟩ := exists_balanced_jet hΛw hunit hf0 hf
    (Ω := stdSymp) hs (B : Model d × Model d →L[ℝ] (Fin d ⊕ Fin d → ℝ)) hB
    (l : (Fin d ⊕ Fin d → ℝ) →L[ℝ] Model d × Model d) hl hl' (k + 2) (by omega)
  obtain ⟨N, hN0, hN, hNs, hN1, hN2⟩ := exists_quad_germ hΛdet hh
  obtain ⟨η, hη0, hη, hηs, -, hη1, hη2⟩ := hχs.exists_inverse (n := ⊤) le_top hχ hχ0 B hχd
  have htχ := tendsto_zero hχ.continuousAt hχ0
  have htN := tendsto_zero hN.continuousAt hN0
  have htf := tendsto_zero hf.continuousAt hf0
  have htl : Tendsto l (𝓝 0) (𝓝 0) := by simpa using l.continuous.tendsto 0
  have htl' : Tendsto l.symm (𝓝 0) (𝓝 0) := by simpa using l.symm.continuous.tendsto 0
  -- the germ of the model in the old coordinates
  let g : Model d × Model d → Model d × Model d := fun z => η (N (χ z))
  have hNχ : ContDiffAt ℝ ∞ (fun z => N (χ z)) 0 := ContDiffAt.comp 0 (by rwa [hχ0]) hχ
  have hNχ0 : N (χ 0) = 0 := by rw [hχ0, hN0]
  have hg0 : g 0 = 0 := by change η (N (χ 0)) = 0; rw [hNχ0, hη0]
  have hg : ContDiffAt ℝ ∞ g 0 :=
    ContDiffAt.comp (g := η) (f := fun z => N (χ z)) 0 (by rwa [hNχ0]) hNχ
  have hgs : IsSympGerm stdSymp stdSymp g :=
    hηs.comp (n := ⊤) le_top (hNs.comp (n := ⊤) le_top hχs hN hχ hχ0) hη hNχ hNχ0
  have hgf : (fun z => g z - f z) =O[𝓝 0] fun z => ‖z‖ ^ (k + 1 + 1) := by
    have h1 := isBigO_sub_of_genErr hN hN2 (htχ.comp htl) (htχ.comp (htf.comp htl))
      (by omega : 1 ≤ k + 2) hE
    have h2 := isBigO_sub_comp hη (htN.comp (htχ.comp htl)) (htχ.comp (htf.comp htl)) h1
    have h3 : (fun z => g (l z) - f (l z)) =O[𝓝 0] fun z => ‖z‖ ^ (k + 2) := by
      refine h2.congr' ?_ EventuallyEq.rfl
      filter_upwards [(htf.comp htl).eventually hη1] with z hz
      change η (N (χ (l z))) - η (χ (f (l z))) = _
      have hz' : η (χ (f (l z))) = f (l z) := hz
      rw [hz']
    refine ((h3.comp_tendsto htl').congr_left fun z => ?_).trans ?_
    · change g (l (l.symm z)) - f (l (l.symm z)) = _
      rw [l.apply_symm_apply]
    · exact (ContinuousLinearMap.isBigO_id
        (l.symm : Model d × Model d →L[ℝ] (Fin d ⊕ Fin d → ℝ)) _).norm_norm.pow _
  have hjet : ∀ i ≤ k, iteratedFDeriv ℝ i g 0 = iteratedFDeriv ℝ i f 0 := by
    intro i hi
    have h1 : iteratedFDeriv ℝ i (g - f) 0 = 0 :=
      iteratedFDeriv_eq_zero (k + 1) (hg.sub hf) hgf i (by omega)
    rw [iteratedFDeriv_sub_apply (contDiffAt_infty.1 hg i) (contDiffAt_infty.1 hf i)] at h1
    exact sub_eq_zero.1 h1
  obtain ⟨ψ₀, hψ0, hψ, hψd, hψs, hψ1⟩ := hk g hg0 hg hgs hjet
  have hℓ' : (1 : ℕ∞) ≤ (ℓ : ℕ∞) := by exact_mod_cast hℓ
  obtain ⟨ψ₁, hψ₁0, hψ₁, hψ₁s, hψ₁d, hψ₁l, hψ₁r⟩ := IsSympGerm.exists_inverse
    (Ω := stdSymp) (Ω' := stdSymp) (n := (ℓ : ℕ∞)) hℓ' hψs hψ hψ0 (ContinuousLinearEquiv.refl ℝ _)
    hψd
  -- the model
  let P : LocalModel (Fin d) :=
    { w := fun i => ⟨w i, (hw i).le⟩
      Lam := Λ
      h := h
      w_pos := fun i => hw i
      Lam_weight := fun i j hij => NNReal.eq (hΛw i j hij)
      Lam_unit := hunit
      h_balanced := fun m hm => by
        have h1 := hhw hm
        rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type] at h1
        simp only [splitWeight, Sum.elim_inl, Sum.elim_inr, nsmul_eq_mul, mul_neg,
          Finset.sum_neg_distrib] at h1
        refine NNReal.eq ?_
        push_cast
        change ∑ i, (m (.inl i) : ℝ) * w i = ∑ i, (m (.inr i) : ℝ) * w i
        linarith
      h_degree := fun m hm => by
        have h1 := hh m hm
        rwa [Finsupp.degree_eq_sum] at h1 }
  have hχℓ : ContDiffAt ℝ ℓ χ 0 := contDiffAt_infty.1 hχ ℓ
  have hχψ : ContDiffAt ℝ ℓ (fun z => χ (ψ₁ z)) 0 := ContDiffAt.comp 0 (by rwa [hψ₁0]) hψ₁
  have hχψ0 : χ (ψ₁ 0) = 0 := by rw [hψ₁0, hχ0]
  have hℓ0 : (ℓ : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (by omega : ℓ ≠ 0)
  refine ⟨P, fun z => (coordE d).symm (χ (ψ₁ z)), A, A', rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · change (coordE d).symm (χ (ψ₁ 0)) = 0
    rw [hχψ0, map_zero]
  · exact (coordE d).symm.contDiff.contDiffAt.comp 0 hχψ
  · have h1 : IsSympGerm symp stdSymp (coordE d).symm := by
      refine Eventually.of_forall fun z v v' => ?_
      rw [(coordE d).symm.fderiv]
      change stdSymp ((coordE d).symm v) ((coordE d).symm v') = _
      rw [← symp_coordE, ContinuousLinearEquiv.apply_symm_apply,
        ContinuousLinearEquiv.apply_symm_apply]
    exact h1.comp (n := (ℓ : ℕ∞)) hℓ' (hχs.comp (n := (ℓ : ℕ∞)) hℓ' hψ₁s hχℓ hψ₁ hψ₁0)
      (coordE d).symm.contDiff.contDiffAt hχψ hχψ0
  · intro v
    have h1 : HasFDerivAt ψ₁ (ContinuousLinearMap.id ℝ _) 0 := by
      have h2 := (hψ₁.differentiableAt hℓ0).hasFDerivAt
      rw [hψ₁d] at h2
      exact h2
    have h2 : HasFDerivAt χ (B : Model d × Model d →L[ℝ] (Fin d ⊕ Fin d → ℝ)) (ψ₁ 0) := by
      rw [hψ₁0, ← hχd]
      exact (hχ.differentiableAt (by simp)).hasFDerivAt
    have h3 : HasFDerivAt (fun z => (coordE d).symm (χ (ψ₁ z))) _ 0 :=
      (coordE d).symm.hasFDerivAt.comp 0 (h2.comp 0 h1)
    rw [h3.fderiv]
    change (coordE d).symm (coordE d (A v.1, A' v.2)) = _
    rw [ContinuousLinearEquiv.symm_apply_apply]
  · have ht₁ := tendsto_zero hψ₁.continuousAt hψ₁0
    have htg := tendsto_zero hg.continuousAt hg0
    filter_upwards [hψ₁r, ht₁.eventually hψ1, (htg.comp ht₁).eventually hψ₁l,
      (htχ.comp ht₁).eventually hN1, (htN.comp (htχ.comp ht₁)).eventually hη2] with z h1 h2 h3 h4 h5
    have h6 : χ (ψ₁ (f z)) = N (χ (ψ₁ z)) := by
      have h7 : f z = ψ₀ (g (ψ₁ z)) := by rw [← h2, h1]
      have h8 : ψ₁ (ψ₀ (g (ψ₁ z))) = g (ψ₁ z) := h3
      rw [h7, h8]
      exact h5
    have h7 : genErr (quad Λ + h) (χ (ψ₁ z)) (N (χ (ψ₁ z))) = 0 := h4
    rw [← h6] at h7
    constructor
    · intro i
      have h8 := congrFun h7 (.inl i)
      simp only [genErr, polyGrad_add, Pi.add_apply, polyGrad_quad, Sum.elim_inl] at h8
      exact sub_eq_zero.1 h8
    · intro i
      have h8 := congrFun h7 (.inr i)
      simp only [genErr, polyGrad_add, Pi.add_apply, polyGrad_quad, Sum.elim_inr] at h8
      exact sub_eq_zero.1 h8

end ContactRigidity
