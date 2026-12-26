-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ContactRigidity.Local.GermAsymptotics

/-!
# Symplectic germs from generating functions

A polynomial `J (σ, u)` whose mixed derivative at `0` is invertible generates the smooth
symplectic germ `(σ, υ) ↦ (s, u)`, `υ = ∂_σ J (σ, u)`, `s = ∂_u J (σ, u)`.
-/

@[expose] public section

open MvPolynomial Filter Topology Asymptotics
open scoped ContDiff

namespace ContactRigidity

/-- A germ at `0` that carries the bilinear form `Ω` to the form `Ω'`. -/
def IsSympGerm {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
    [NormedSpace ℝ E'] (Ω : E → E → ℝ) (Ω' : E' → E' → ℝ) (f : E → E') : Prop :=
  ∀ᶠ z in 𝓝 0, ∀ v v', Ω' (fderiv ℝ f z v) (fderiv ℝ f z v') = Ω v v'

section Germs

variable {E E' E'' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  {Ω : E → E → ℝ} {Ω' : E' → E' → ℝ} {Ω'' : E'' → E'' → ℝ}

theorem eventually_differentiableAt {n : ℕ∞} (hn : 1 ≤ n) {f : E → E'} (hf : ContDiffAt ℝ n f 0) :
    ∀ᶠ z in 𝓝 0, DifferentiableAt ℝ f z := by
  have h1 : ContDiffAt ℝ 1 f 0 := hf.of_le (by exact_mod_cast hn)
  filter_upwards [h1.eventually (by simp)] with z hz
  exact hz.differentiableAt (by simp)

omit [NormedSpace ℝ E] [NormedSpace ℝ E'] in
theorem tendsto_zero {f : E → E'} (hf : ContinuousAt f 0) (h0 : f 0 = 0) :
    Tendsto f (𝓝 0) (𝓝 0) := by
  have h1 := hf.tendsto
  rwa [h0] at h1

theorem IsSympGerm.comp {n : ℕ∞} (hn : 1 ≤ n) {g : E' → E''} {f : E → E'}
    (hg : IsSympGerm Ω' Ω'' g) (hf : IsSympGerm Ω Ω' f) (hgs : ContDiffAt ℝ n g 0)
    (hfs : ContDiffAt ℝ n f 0) (h0 : f 0 = 0) : IsSympGerm Ω Ω'' (fun z => g (f z)) := by
  have ht := tendsto_zero hfs.continuousAt h0
  filter_upwards [hf, ht.eventually hg, eventually_differentiableAt hn hfs,
    ht.eventually (eventually_differentiableAt hn hgs)] with z h1 h2 h3 h4 v v'
  have h5 : HasFDerivAt (fun z => g (f z)) _ z := h4.hasFDerivAt.comp z h3.hasFDerivAt
  rw [h5.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h2, h1]

/-- The inverse of a symplectic germ. -/
theorem IsSympGerm.exists_inverse [CompleteSpace E] {n : ℕ∞} (hn : 1 ≤ n) {f : E → E'}
    (hf : IsSympGerm Ω Ω' f) (hfs : ContDiffAt ℝ n f 0) (h0 : f 0 = 0) (L : E ≃L[ℝ] E')
    (hL : fderiv ℝ f 0 = L) :
    ∃ g : E' → E, g 0 = 0 ∧ ContDiffAt ℝ n g 0 ∧ IsSympGerm Ω' Ω g ∧
      fderiv ℝ g 0 = L.symm ∧ (∀ᶠ z in 𝓝 0, g (f z) = z) ∧ ∀ᶠ y in 𝓝 0, f (g y) = y := by
  have hn0 : (n : WithTop ℕ∞) ≠ 0 := by
    have h1 : n ≠ 0 := (zero_lt_one.trans_le hn).ne'
    exact_mod_cast h1
  have hf' : HasFDerivAt f (L : E →L[ℝ] E') 0 := by
    rw [← hL]
    exact (hfs.differentiableAt hn0).hasFDerivAt
  let e := hfs.toOpenPartialHomeomorph f hf' hn0
  have h0e : (0 : E) ∈ e.source := hfs.mem_toOpenPartialHomeomorph_source hf' hn0
  have h0t : (0 : E') ∈ e.target := by
    have h1 := e.map_source h0e
    rwa [show e 0 = f 0 from rfl, h0] at h1
  have hg0 : e.symm 0 = 0 := by
    have h1 := e.left_inv h0e
    rwa [show e 0 = f 0 from rfl, h0] at h1
  have hgs : ContDiffAt ℝ n e.symm 0 := by
    have h1 := hfs.to_localInverse hf' hn0
    rw [h0] at h1
    exact h1
  have hl : ∀ᶠ z in 𝓝 0, e.symm (f z) = z := e.eventually_left_inverse h0e
  have hr : ∀ᶠ y in 𝓝 0, f (e.symm y) = y := e.eventually_right_inverse h0t
  have ht := tendsto_zero hgs.continuousAt hg0
  have hder : ∀ᶠ y in 𝓝 0, ∀ v, fderiv ℝ f (e.symm y) (fderiv ℝ e.symm y v) = v := by
    filter_upwards [hr.eventually_nhds, eventually_differentiableAt hn hgs,
      ht.eventually (eventually_differentiableAt hn hfs)] with y h1 h2 h3 v
    have h4 := (h3.hasFDerivAt.comp y h2.hasFDerivAt).unique
      ((hasFDerivAt_id y).congr_of_eventuallyEq h1)
    exact DFunLike.congr_fun h4 v
  refine ⟨e.symm, hg0, hgs, ?_, ?_, hl, hr⟩
  · filter_upwards [ht.eventually hf, hder] with y h1 h2 v v'
    rw [← h1, h2, h2]
  · ext v
    have h1 := hder.self_of_nhds v
    rw [hg0, hL] at h1
    exact (L.eq_symm_apply).2 h1

end Germs

variable {ι : Type} [Fintype ι]

/-- The standard symplectic form in the coordinates `(s, u)`. -/
def symp (v v' : ι ⊕ ι → ℝ) : ℝ := ∑ i, (v (.inl i) * v' (.inr i) - v' (.inl i) * v (.inr i))

/-- The coordinates `(σ, u)` of the pair `(σ, υ)`, `(s, u)`. -/
def mix (x y : ι ⊕ ι → ℝ) : ι ⊕ ι → ℝ := Sum.elim (fun i => x (.inl i)) fun i => y (.inr i)

/-- The coordinates `(υ, s)` of the pair `(σ, υ)`, `(s, u)`. -/
def swp (x y : ι ⊕ ι → ℝ) : ι ⊕ ι → ℝ := Sum.elim (fun i => x (.inr i)) fun i => y (.inl i)

/-- The pair is recovered from the coordinates `(σ, u)` and `(υ, s)`. -/
def toFst (p q : ι ⊕ ι → ℝ) : ι ⊕ ι → ℝ := Sum.elim (fun i => p (.inl i)) fun i => q (.inl i)

/-- The pair is recovered from the coordinates `(σ, u)` and `(υ, s)`. -/
def toSnd (p q : ι ⊕ ι → ℝ) : ι ⊕ ι → ℝ := Sum.elim (fun i => q (.inr i)) fun i => p (.inr i)

/-- A choice of coordinates of a pair as a linear map. -/
noncomputable def selL (c : ι ⊕ ι → (ι ⊕ ι) ⊕ (ι ⊕ ι)) :
    (ι ⊕ ι → ℝ) × (ι ⊕ ι → ℝ) →L[ℝ] (ι ⊕ ι → ℝ) :=
  ContinuousLinearMap.pi fun j => Sum.elim
    (fun i => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ⊕ ι => ℝ) i).comp
      (ContinuousLinearMap.fst ℝ _ _))
    (fun i => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ⊕ ι => ℝ) i).comp
      (ContinuousLinearMap.snd ℝ _ _)) (c j)

/-- `mix` as a linear map. -/
noncomputable def mixL : (ι ⊕ ι → ℝ) × (ι ⊕ ι → ℝ) →L[ℝ] (ι ⊕ ι → ℝ) :=
  selL (Sum.elim (fun i => .inl (.inl i)) fun i => .inr (.inr i))

/-- `swp` as a linear map. -/
noncomputable def swpL : (ι ⊕ ι → ℝ) × (ι ⊕ ι → ℝ) →L[ℝ] (ι ⊕ ι → ℝ) :=
  selL (Sum.elim (fun i => .inl (.inr i)) fun i => .inr (.inl i))

/-- `toFst` as a linear map. -/
noncomputable def toFstL : (ι ⊕ ι → ℝ) × (ι ⊕ ι → ℝ) →L[ℝ] (ι ⊕ ι → ℝ) :=
  selL (Sum.elim (fun i => .inl (.inl i)) fun i => .inr (.inl i))

/-- `toSnd` as a linear map. -/
noncomputable def toSndL : (ι ⊕ ι → ℝ) × (ι ⊕ ι → ℝ) →L[ℝ] (ι ⊕ ι → ℝ) :=
  selL (Sum.elim (fun i => .inr (.inr i)) fun i => .inl (.inr i))

omit [Fintype ι] in
theorem mixL_apply (p : (ι ⊕ ι → ℝ) × (ι ⊕ ι → ℝ)) : mixL p = mix p.1 p.2 := by
  funext j; rcases j with j | j <;> rfl

omit [Fintype ι] in
theorem swpL_apply (p : (ι ⊕ ι → ℝ) × (ι ⊕ ι → ℝ)) : swpL p = swp p.1 p.2 := by
  funext j; rcases j with j | j <;> rfl

omit [Fintype ι] in
theorem toFstL_apply (p : (ι ⊕ ι → ℝ) × (ι ⊕ ι → ℝ)) : toFstL p = toFst p.1 p.2 := by
  funext j; rcases j with j | j <;> rfl

omit [Fintype ι] in
theorem toSndL_apply (p : (ι ⊕ ι → ℝ) × (ι ⊕ ι → ℝ)) : toSndL p = toSnd p.1 p.2 := by
  funext j; rcases j with j | j <;> rfl

omit [Fintype ι] in
theorem mix_to (p q : ι ⊕ ι → ℝ) : mix (toFst p q) (toSnd p q) = p := by
  funext j; rcases j with j | j <;> rfl

omit [Fintype ι] in
theorem swp_to (p q : ι ⊕ ι → ℝ) : swp (toFst p q) (toSnd p q) = q := by
  funext j; rcases j with j | j <;> rfl

/-- The difference of the two symplectic forms in the mixed coordinates. -/
theorem symp_sub_symp (a a' b b' : ι ⊕ ι → ℝ) : symp a a' - symp b b' =
    ∑ j, mix a b j * swp a' b' j - ∑ j, mix a' b' j * swp a b j := by
  simp only [symp, mix, swp, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Finset.sum_sub_distrib]
  have h1 : ∑ i, b (.inr i) * b' (.inl i) = ∑ i, b' (.inl i) * b (.inr i) :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have h2 : ∑ i, b' (.inr i) * b (.inl i) = ∑ i, b (.inl i) * b' (.inr i) :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [h1, h2]
  ring

/-- The gradient of a polynomial. -/
noncomputable def polyGrad (J : MvPolynomial (ι ⊕ ι) ℝ) (p : ι ⊕ ι → ℝ) : ι ⊕ ι → ℝ :=
  fun j => eval p (pderiv j J)

/-- The second derivative of a polynomial. -/
noncomputable def polyHess (J : MvPolynomial (ι ⊕ ι) ℝ) (p : ι ⊕ ι → ℝ) :
    (ι ⊕ ι → ℝ) →L[ℝ] (ι ⊕ ι → ℝ) :=
  ContinuousLinearMap.pi fun k => ∑ j, eval p (pderiv j (pderiv k J)) •
    (ContinuousLinearMap.proj j : (ι ⊕ ι → ℝ) →L[ℝ] ℝ)

theorem polyHess_apply (J : MvPolynomial (ι ⊕ ι) ℝ) (p v : ι ⊕ ι → ℝ) (k : ι ⊕ ι) :
    polyHess J p v k = ∑ j, eval p (pderiv j (pderiv k J)) * v j := by
  simp [polyHess]

theorem hasFDerivAt_polyGrad (J : MvPolynomial (ι ⊕ ι) ℝ) (p : ι ⊕ ι → ℝ) :
    HasFDerivAt (polyGrad J) (polyHess J p) p :=
  hasFDerivAt_pi.2 fun k => hasFDerivAt_eval_mvPolynomial (pderiv k J) p

theorem contDiff_polyGrad {n : WithTop ℕ∞} (J : MvPolynomial (ι ⊕ ι) ℝ) :
    ContDiff ℝ n (polyGrad J) :=
  contDiff_pi.2 fun k => contDiff_eval_mvPolynomial (pderiv k J)

theorem polyHess_symm (J : MvPolynomial (ι ⊕ ι) ℝ) (p v v' : ι ⊕ ι → ℝ) :
    ∑ k, v k * polyHess J p v' k = ∑ k, v' k * polyHess J p v k := by
  simp only [polyHess_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  rw [pderiv_comm]
  ring

/-- The defect of the relation `υ = ∂_σ J (σ, u)`, `s = ∂_u J (σ, u)` at the pair `x = (σ, υ)`,
`y = (s, u)`. -/
noncomputable def genErr (J : MvPolynomial (ι ⊕ ι) ℝ) (x y : ι ⊕ ι → ℝ) : ι ⊕ ι → ℝ :=
  fun j => swp x y j - polyGrad J (mix x y) j

omit [Fintype ι] in
/-- The defect relates a pair to a pair on the graph. -/
theorem genErr_spec (J : MvPolynomial (ι ⊕ ι) ℝ) (x y : ι ⊕ ι → ℝ) :
    x - toFst 0 (genErr J x y) = toFst (mix x y) (polyGrad J (mix x y)) ∧
    y = toSnd (mix x y) (polyGrad J (mix x y)) + toSnd 0 (genErr J x y) := by
  constructor
  · funext j
    rcases j with j | j <;> simp [toFst, genErr, mix, swp]
  · funext j
    rcases j with j | j <;> simp [toSnd, genErr, mix, swp]

/-- **Symplectic germs from generating functions.** -/
theorem exists_gen_germ (J : MvPolynomial (ι ⊕ ι) ℝ) (hJ0 : polyGrad J 0 = 0)
    (hJ : ∀ v : ι ⊕ ι → ℝ, (∀ i, v (.inl i) = 0) → (∀ i, polyHess J 0 v (.inl i) = 0) → v = 0) :
    ∃ N : (ι ⊕ ι → ℝ) → ι ⊕ ι → ℝ, N 0 = 0 ∧ ContDiffAt ℝ ∞ N 0 ∧ IsSympGerm symp symp N ∧
      (∀ᶠ z in 𝓝 0, genErr J z (N z) = 0) ∧
      ∀ᶠ q : (ι ⊕ ι → ℝ) × (ι ⊕ ι → ℝ) in 𝓝 0,
        q.2 = N (q.1 - toFst 0 (genErr J q.1 q.2)) + toSnd 0 (genErr J q.1 q.2) := by
  let Φ : (ι ⊕ ι → ℝ) → ι ⊕ ι → ℝ := fun p => toFst p (polyGrad J p)
  let Φ' : (ι ⊕ ι → ℝ) → ι ⊕ ι → ℝ := fun p => toSnd p (polyGrad J p)
  have hpair : ∀ p, HasFDerivAt (fun p => (p, polyGrad J p))
      ((ContinuousLinearMap.id ℝ _).prod (polyHess J p)) p := fun p =>
    (hasFDerivAt_id p).prodMk (hasFDerivAt_polyGrad J p)
  have hpairs : ContDiff ℝ ∞ (fun p => (p, polyGrad J p)) :=
      contDiff_id.prodMk (contDiff_polyGrad J)
  have hΦL : Φ = fun p => toFstL (p, polyGrad J p) := by
    funext p; rw [toFstL_apply]
  have hΦL' : Φ' = fun p => toSndL (p, polyGrad J p) := by
    funext p; rw [toSndL_apply]
  have hΦd : ∀ p, HasFDerivAt Φ
      (toFstL.comp ((ContinuousLinearMap.id ℝ _).prod (polyHess J p))) p := fun p => by
    rw [hΦL]
    exact toFstL.hasFDerivAt.comp p (hpair p)
  have hΦd' : ∀ p, HasFDerivAt Φ'
      (toSndL.comp ((ContinuousLinearMap.id ℝ _).prod (polyHess J p))) p := fun p => by
    rw [hΦL']
    exact toSndL.hasFDerivAt.comp p (hpair p)
  have hΦs : ContDiff ℝ ∞ Φ := by
    rw [hΦL]
    exact toFstL.contDiff.comp hpairs
  have hΦs' : ContDiff ℝ ∞ Φ' := by
    rw [hΦL']
    exact toSndL.contDiff.comp hpairs
  have hΦ0 : Φ 0 = 0 := by
    funext j
    rcases j with j | j <;> simp [Φ, toFst, hJ0]
  have hΦ0' : Φ' 0 = 0 := by
    funext j
    rcases j with j | j <;> simp [Φ', toSnd, hJ0]
  -- the derivative at `0` is an isomorphism
  let D := toFstL.comp ((ContinuousLinearMap.id ℝ _).prod (polyHess J 0))
  have hDapp : ∀ v, D v = toFst v (polyHess J 0 v) := fun v => by
    change toFstL (v, polyHess J 0 v) = _
    rw [toFstL_apply]
  have hinj : Function.Injective D := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    rw [hDapp] at hv
    exact hJ v (fun i => congrFun hv (.inl i)) fun i => congrFun hv (.inr i)
  let L : (ι ⊕ ι → ℝ) ≃L[ℝ] (ι ⊕ ι → ℝ) := ContinuousLinearEquiv.ofBijective D
    (LinearMap.ker_eq_bot.2 hinj)
    (LinearMap.range_eq_top.2 (LinearMap.injective_iff_surjective.1 hinj))
  have hL : (L : (ι ⊕ ι → ℝ) →L[ℝ] (ι ⊕ ι → ℝ)) = D := rfl
  have hΦ' : HasFDerivAt Φ (L : (ι ⊕ ι → ℝ) →L[ℝ] (ι ⊕ ι → ℝ)) 0 := hΦd 0
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let e := hΦs.contDiffAt.toOpenPartialHomeomorph Φ hΦ' hn
  have h0e : (0 : ι ⊕ ι → ℝ) ∈ e.source := hΦs.contDiffAt.mem_toOpenPartialHomeomorph_source hΦ' hn
  have h0t : (0 : ι ⊕ ι → ℝ) ∈ e.target := by
    have h1 := e.map_source h0e
    rwa [show e 0 = Φ 0 from rfl, hΦ0] at h1
  have hg0 : e.symm 0 = 0 := by
    have h1 := e.left_inv h0e
    rwa [show e 0 = Φ 0 from rfl, hΦ0] at h1
  have hgs : ContDiffAt ℝ ∞ e.symm 0 := by
    have h1 := hΦs.contDiffAt.to_localInverse hΦ' hn
    rw [hΦ0] at h1
    exact h1
  have hl : ∀ᶠ z in 𝓝 0, e.symm (Φ z) = z := e.eventually_left_inverse h0e
  have hr : ∀ᶠ y in 𝓝 0, Φ (e.symm y) = y := e.eventually_right_inverse h0t
  refine ⟨fun z => Φ' (e.symm z), ?_, ?_, ?_, ?_, ?_⟩
  · change Φ' (e.symm 0) = 0
    rw [hg0, hΦ0']
  · exact hΦs'.contDiffAt.comp 0 hgs
  · filter_upwards [hr.eventually_nhds, eventually_differentiableAt (n := ⊤) le_top hgs]
      with z h1 h2 v v'
    have h3 := ((hΦd (e.symm z)).comp z h2.hasFDerivAt).unique
      ((hasFDerivAt_id z).congr_of_eventuallyEq h1)
    have h4 : HasFDerivAt (fun z => Φ' (e.symm z)) _ z :=
      (hΦd' (e.symm z)).comp z h2.hasFDerivAt
    have h5 : ∀ v, v = toFst (fderiv ℝ e.symm z v)
        (polyHess J (e.symm z) (fderiv ℝ e.symm z v)) := fun v => by
      have h6 := DFunLike.congr_fun h3 v
      refine h6.symm.trans ?_
      change toFstL (fderiv ℝ e.symm z v, polyHess J (e.symm z) (fderiv ℝ e.symm z v)) = _
      rw [toFstL_apply]
    have h6 : ∀ v, fderiv ℝ (fun z => Φ' (e.symm z)) z v = toSnd (fderiv ℝ e.symm z v)
        (polyHess J (e.symm z) (fderiv ℝ e.symm z v)) := fun v => by
      rw [h4.fderiv]
      change toSndL (fderiv ℝ e.symm z v, polyHess J (e.symm z) (fderiv ℝ e.symm z v)) = _
      rw [toSndL_apply]
    have h7 : ∀ a a' : ι ⊕ ι → ℝ, symp (toSnd a (polyHess J (e.symm z) a))
        (toSnd a' (polyHess J (e.symm z) a')) = symp (toFst a (polyHess J (e.symm z) a))
        (toFst a' (polyHess J (e.symm z) a')) := fun a a' => by
      symm
      rw [← sub_eq_zero, symp_sub_symp, mix_to, mix_to, swp_to, swp_to, polyHess_symm, sub_self]
    rw [h6, h6, h7, ← h5, ← h5]
  · filter_upwards [hr] with z hz
    funext j
    have h1 : z = toFst (e.symm z) (polyGrad J (e.symm z)) := hz.symm
    change swp z (toSnd (e.symm z) (polyGrad J (e.symm z))) j -
      polyGrad J (mix z (toSnd (e.symm z) (polyGrad J (e.symm z)))) j = 0
    have h2 : ∀ z', z' = toFst (e.symm z) (polyGrad J (e.symm z)) →
        swp z' (toSnd (e.symm z) (polyGrad J (e.symm z))) j -
          polyGrad J (mix z' (toSnd (e.symm z) (polyGrad J (e.symm z)))) j = 0 := by
      rintro z' rfl
      rw [mix_to, swp_to, sub_self]
    exact h2 z h1
  · have h1 : Tendsto (fun q : (ι ⊕ ι → ℝ) × (ι ⊕ ι → ℝ) => mix q.1 q.2) (𝓝 0) (𝓝 0) := by
      have h2 := (mixL (ι := ι)).continuous.tendsto 0
      rw [map_zero] at h2
      exact h2.congr fun q => mixL_apply q
    filter_upwards [h1.eventually hl] with q hq
    obtain ⟨h3, h4⟩ := genErr_spec J q.1 q.2
    conv_lhs => rw [h4]
    rw [h3]
    change _ = Φ' (e.symm (Φ (mix q.1 q.2))) + _
    rw [hq]

end ContactRigidity
