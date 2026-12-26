-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ContactRigidity.Marked.VolLinear
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import TauCeti.Geometry.Symplectic.Cotangent.StrongDual
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Liouville
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Codisc
public import TauCeti.Geometry.Symplectic.Manifold.LiouvilleMeasure
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
public import TauCeti.Topology.FiberBundle.Countable
public import TauCeti.Topology.VectorBundle.ZeroSection

/-!
# The Liouville measure of the unit disc bundle

The Liouville measure of the set of covectors `p` of norm at most one over a set `A ⊆ M` is a
constant multiple of the Riemannian volume of `A`. The constant depends on the dimension only. The
zero section is left out, it is not needed.
-/

@[expose] public section

open scoped Manifold ContDiff Topology ENNReal
open TauCeti Bundle Module Set MeasureTheory

namespace ContactRigidity

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {n : ℕ} [hn : Fact (finrank ℝ (E × (E →L[ℝ] ℝ)) = 2 * n)]

section Coefficient

variable (E n) in
/-- The value of the volume form `ωⁿ / n!` of the standard symplectic form of `E × E*` on the basis
that normalizes the Lebesgue measure of a chart. -/
def standardCoeff : ℝ :=
  ((strongDualCotangentSymplecticForm (V := E)).constSmooth.volumeForm n).val 0
    (finBasisOfFinrankEq ℝ (E × (E →L[ℝ] ℝ)) hn.out)

theorem standardCoeff_ne_zero : standardCoeff E n ≠ 0 := by
  have h1 := (SymplecticForm.isNondegenerate_constSmooth
    (strongDualCotangentSymplecticForm (V := E))).volumeForm_apply_ne_zero hn.out 0
  intro h
  refine h1 (ContinuousAlternatingMap.toAlternatingMap_injective ?_)
  exact (AlternatingMap.map_basis_eq_zero_iff
    (finBasisOfFinrankEq ℝ (E × (E →L[ℝ] ℝ)) hn.out) _).1 h

/-- The volume form of the canonical symplectic form has constant coefficients in the charts of the
cotangent bundle. -/
theorem inChartAt_volumeForm (z₀ : CotangentBundle I M) {w : E × (E →L[ℝ] ℝ)}
    (hw : w ∈ (extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z₀).target) :
    RoughForm.inChartAt ((CotangentBundle.symplecticForm I M).volumeForm n).val z₀ w
      (finBasisOfFinrankEq ℝ (E × (E →L[ℝ] ℝ)) hn.out) = standardCoeff E n := by
  set D := mfderivWithin 𝓘(ℝ, E × (E →L[ℝ] ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
    (extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z₀).symm (range (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))) w with hD
  have h1 : ((CotangentBundle.symplecticForm I M).val
      ((extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z₀).symm w)).compContinuousLinearMap D =
      (strongDualCotangentSymplecticForm (V := E)).constSmooth.val 0 := by
    ext v
    have h2 := CotangentBundle.inChartAt_symplecticForm_apply z₀ hw v
    have h3 := SymplecticForm.constSmooth_apply (strongDualCotangentSymplecticForm (V := E)) 0
      (v 0) (v 1)
    refine ((RoughForm.inChartAt_apply _ z₀ w v).symm.trans h2).trans (h3.symm.trans ?_)
    refine (SmoothBundleForm.eval₂_apply _ _ _ _).trans ?_
    refine congrArg ((strongDualCotangentSymplecticForm (V := E)).constSmooth.val 0) ?_
    ext i : 1
    fin_cases i <;> rfl
  have h2 := ContinuousAlternatingMap.wedgePow_compContinuousLinearMap
    ((CotangentBundle.symplecticForm I M).val
      ((extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z₀).symm w)) D n
  rw [h1] at h2
  rw [RoughForm.inChartAt_apply, SmoothTwoForm.volumeForm_apply, standardCoeff,
    SmoothTwoForm.volumeForm_apply]
  exact congrArg (fun φ : (E × (E →L[ℝ] ℝ)) [⋀^Fin (2 * n)]→L[ℝ] ℝ =>
    ((n.factorial : ℝ)⁻¹) • φ (finBasisOfFinrankEq ℝ (E × (E →L[ℝ] ℝ)) hn.out)) h2

/-- In a chart, the Liouville measure of the cotangent bundle is a constant multiple of the Lebesgue
measure. -/
theorem liouvilleMeasure_of_subset_chart [MeasurableSpace (CotangentBundle I M)]
    [BorelSpace (CotangentBundle I M)] [LindelofSpace (CotangentBundle I M)]
        [mE : MeasurableSpace (E × (E →L[ℝ] ℝ))]
    [bE : BorelSpace (E × (E →L[ℝ] ℝ))] (z₀ : CotangentBundle I M) {S : Set (CotangentBundle I M)}
    (hS : MeasurableSet S) (hSz : S ⊆ (extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z₀).source) :
    (CotangentBundle.symplecticForm I M).liouvilleMeasure n S =
      ENNReal.ofReal |standardCoeff E n| *
        (finBasisOfFinrankEq ℝ (E × (E →L[ℝ] ℝ)) hn.out).addHaar
          (extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z₀ '' S) := by
  obtain rfl : mE = extChartAtMeasurableSpaceE := bE.measurable_eq
  let _ : MeasurableSpace (E × (E →L[ℝ] ℝ)) := extChartAtMeasurableSpaceE
  have : BorelSpace (E × (E →L[ℝ] ℝ)) := ⟨rfl⟩
  rw [SmoothTwoForm.liouvilleMeasure_apply_of_subset hS hSz, ← setLIntegral_const]
  refine setLIntegral_congr_fun (hS.image_extChartAt (I := I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z₀ hSz) fun w
      hw => ?_
  obtain ⟨z, hz, rfl⟩ := hw
  rw [inChartAt_volumeForm z₀ ((extChartAt _ z₀).map_source (hSz hz))]

end Coefficient

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]

variable (I M) in
/-- The nonzero covectors of norm at most one. -/
def puncturedDisc : Set (CotangentBundle I M) := {z | z.snd ≠ 0 ∧ ‖z.snd‖ ≤ 1}

theorem measurableSet_puncturedDisc [I.Boundaryless]
    [MeasurableSpace (CotangentBundle I M)] [BorelSpace (CotangentBundle I M)] :
    MeasurableSet (puncturedDisc I M) := by
  have h : puncturedDisc I M =
      zeroSectionCompl (E →L[ℝ] ℝ) (fun x : M => TangentSpace I x →L[ℝ] ℝ) ∩
      CotangentBundle.codiscBundle I M := by
    ext z
    rw [mem_inter_iff, mem_zeroSectionCompl, CotangentBundle.mem_codiscBundle]
    rfl
  rw [h]
  exact (isOpen_zeroSectionCompl _ _).measurableSet.inter
    CotangentBundle.isClosed_codiscBundle.measurableSet

/-- The tangent chart at `α`, at a point `x` of the chart domain. -/
def chartFrame (α : M) {x : M} (hx : x ∈ (chartAt H α).source) : E ≃L[ℝ] TangentSpace I x :=
  ((trivializationAt E (TangentSpace I) α).continuousLinearEquivAt ℝ x
    (by simpa only [TangentBundle.trivializationAt_baseSet] using hx)).symm

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
theorem coe_chartFrame (α : M) {x : M} (hx : x ∈ (chartAt H α).source) :
    (chartFrame (I := I) α hx : E →L[ℝ] TangentSpace I x) =
      (trivializationAt E (TangentSpace I) α).symmL ℝ x :=
  Trivialization.symm_continuousLinearEquivAt_eq' _ _

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
theorem gram_chartFrame (α : M) {x : M} (hx : x ∈ (chartAt H α).source) :
    √(Matrix.gram ℝ fun i => chartFrame (I := I) α hx (finBasis ℝ E i)).det =
      chartVolumeDensity (I := I) α x := by
  rw [chartVolumeDensity_def]
  congr 2
  ext i j
  rw [Riemannian.Tensor.chartGramMatrix_apply, Matrix.gram_apply,
    Riemannian.Tensor.chartLocalFrame_eq_symmL, Riemannian.Tensor.chartLocalFrame_eq_symmL,
    ← coe_chartFrame α hx]
  rfl

omit [FiniteDimensional ℝ E] [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
/-- The unit covectors over a point, read in a chart. -/
theorem preimage_image_disc (α : M) {A : Set M} (hAα : A ⊆ (chartAt H α).source) {x : M}
    (hx : x ∈ A) :
    Prod.mk (extChartAt I α x) ⁻¹' (extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
      (⟨α, 0⟩ : CotangentBundle I M) '' (TotalSpace.proj ⁻¹' A ∩ puncturedDisc I M)) =
      dualBall (chartFrame (I := I) α (hAα hx)) := by
  set T := chartFrame (I := I) α (hAα hx) with hT
  have hT1 : (trivializationAt E (TangentSpace I) α).symmL ℝ x = (T : E →L[ℝ] TangentSpace I x) :=
    (coe_chartFrame α (hAα hx)).symm
  ext η
  constructor
  · rintro ⟨⟨y, p⟩, ⟨hy, hp0, hp1⟩, he⟩
    rw [CotangentBundle.extChartAt_apply] at he
    obtain ⟨he1, he2⟩ := Prod.mk.inj he
    have hyx : y = x := (extChartAt I α).injOn (by rw [extChartAt_source]; exact hAα hy)
      (by rw [extChartAt_source]; exact hAα hx) he1
    subst hyx
    have h1 : p ∘L (T : E →L[ℝ] TangentSpace I y) = η := by
      rw [← hT1]
      exact he2
    have h2 : η ∘L (T.symm : TangentSpace I y →L[ℝ] E) = p := by
      rw [← h1]
      ext v
      simp
    refine ⟨fun h => hp0 ?_, ?_⟩
    · rw [h, ContinuousLinearMap.zero_comp] at h2
      exact h2.symm
    · rw [h2]
      exact hp1
  · rintro ⟨h0, h1⟩
    refine ⟨⟨x, η ∘L (T.symm : TangentSpace I x →L[ℝ] E)⟩, ⟨hx, fun h => h0 ?_, h1⟩, ?_⟩
    · ext v
      have h2 := DFunLike.congr_fun h (T v)
      simpa using h2
    · rw [CotangentBundle.extChartAt_apply]
      refine Prod.ext rfl ?_
      dsimp only
      rw [hT1]
      ext v
      change η (T.symm (T v)) = η v
      rw [T.symm_apply_apply]

variable [MeasurableSpace E] [BorelSpace E]

variable (E n) in
/-- The factor between the Liouville measure of the unit disc bundle and the Riemannian volume. -/
def discFactor : ℝ≥0∞ :=
  ENNReal.ofReal |standardCoeff E n| *
    (Measure.addHaarScalarFactor (finBasisOfFinrankEq ℝ (E × (E →L[ℝ] ℝ)) hn.out).addHaar
      ((finBasis ℝ E).addHaar.prod (finBasis ℝ (E →L[ℝ] ℝ)).addHaar) : ℝ≥0∞) *
    (finBasis ℝ (E →L[ℝ] ℝ)).addHaar (dualBall (ContinuousLinearEquiv.refl ℝ E))

theorem discFactor_ne_zero [Nontrivial E] : discFactor E n ≠ 0 := by
  refine mul_ne_zero (mul_ne_zero ?_ ?_) (haar_dualBall_ne_zero _)
  · simpa using standardCoeff_ne_zero (E := E) (n := n)
  · exact ENNReal.coe_ne_zero.2 (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _).ne'

theorem discFactor_ne_top : discFactor E n ≠ ⊤ :=
  ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.coe_ne_top)
    (haar_dualBall_ne_top _)

variable [LindelofSpace M] [MeasurableSpace M] [BorelSpace M] [IsManifold I 1 M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [MeasurableSpace (CotangentBundle I M)] [BorelSpace (CotangentBundle I M)]
  [LindelofSpace (CotangentBundle I M)]

omit [IsManifold I ∞ M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [MeasurableSpace (CotangentBundle I M)] [BorelSpace (CotangentBundle I M)]
  [LindelofSpace (CotangentBundle I M)] in
theorem riemannianVolume_eq_chart (α : M) {A : Set M} (hA : MeasurableSet A)
    (hAα : A ⊆ (chartAt H α).source) :
    riemannianVolume I M A = ∫⁻ y in extChartAt I α '' A,
      ENNReal.ofReal (chartVolumeDensity (I := I) α ((extChartAt I α).symm y))
        ∂(finBasis ℝ E).addHaar := by
  obtain rfl : ‹MeasurableSpace E› = extChartAtMeasurableSpaceE := ‹BorelSpace E›.measurable_eq
  exact riemannianVolume_apply_eq_setLIntegral_of_subset hAα hA

theorem liouvilleMeasure_disc_of_subset [I.Boundaryless] (α : M) {A : Set M} (hA : MeasurableSet A)
    (hAα : A ⊆ (chartAt H α).source) :
    ENNReal.ofReal √(Matrix.gram ℝ (finBasis ℝ E)).det *
      (CotangentBundle.symplecticForm I M).liouvilleMeasure n
        (TotalSpace.proj ⁻¹' A ∩ puncturedDisc I M) =
      discFactor E n * riemannianVolume I M A := by
  set z₀ : CotangentBundle I M := ⟨α, 0⟩ with hz₀
  set S := TotalSpace.proj ⁻¹' A ∩ puncturedDisc I M with hS
  have hproj : Measurable (TotalSpace.proj : CotangentBundle I M → M) :=
    (FiberBundle.continuous_proj (E →L[ℝ] ℝ) (fun x : M => TangentSpace I x →L[ℝ] ℝ)).measurable
  have hSm : MeasurableSet S := (hproj hA).inter measurableSet_puncturedDisc
  have hSz : S ⊆ (extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z₀).source := by
    rintro z ⟨hz, -⟩
    have h1 : z.proj ∈ (trivializationAt (E →L[ℝ] ℝ)
        (fun x : M => TangentSpace I x →L[ℝ] ℝ) α).baseSet := by
      simpa [hom_trivializationAt_baseSet] using hAα hz
    rw [extChartAt_source, FiberBundle.chartedSpace_chartAt]
    have h2 := Trivialization.coe_fst' _ h1
    simp only [mfld_simps]
    exact ⟨h1, by rw [h2]; exact hAα hz⟩
  have hSi := hSm.image_extChartAt (I := I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z₀ hSz
  have hAi : MeasurableSet (extChartAt I α '' A) :=
    hA.image_extChartAt α (by rwa [extChartAt_source])
  rw [liouvilleMeasure_of_subset_chart z₀ hSm hSz, Measure.isAddLeftInvariant_eq_smul
    (finBasisOfFinrankEq ℝ (E × (E →L[ℝ] ℝ)) hn.out).addHaar
      ((finBasis ℝ E).addHaar.prod (finBasis ℝ (E →L[ℝ] ℝ)).addHaar)]
  set β := (finBasisOfFinrankEq ℝ (E × (E →L[ℝ] ℝ)) hn.out).addHaar
  set b := (finBasis ℝ E).addHaar
  set ρ := (finBasis ℝ (E →L[ℝ] ℝ)).addHaar with hρ
  set S' := extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z₀ '' S with hS'
  set g := ENNReal.ofReal √(Matrix.gram ℝ (finBasis ℝ E)).det
  set r := ρ (dualBall (ContinuousLinearEquiv.refl ℝ E)) with hr
  have h1 : (b.prod ρ) S' = ∫⁻ q in extChartAt I α '' A, ρ (Prod.mk q ⁻¹' S') ∂b := by
    rw [Measure.prod_apply hSi]
    refine (setLIntegral_eq_of_support_subset ?_).symm
    intro q hq
    by_contra hqA
    refine hq ?_
    have h2 : Prod.mk q ⁻¹' S' = ∅ := by
      refine eq_empty_of_forall_notMem ?_
      rintro η ⟨z, ⟨hz, -⟩, he⟩
      rw [CotangentBundle.extChartAt_apply] at he
      exact hqA ⟨z.proj, hz, (Prod.mk.inj he).1⟩
    change ρ (Prod.mk q ⁻¹' S') = 0
    rw [h2, measure_empty]
  have h2 : g * (b.prod ρ) S' = r * riemannianVolume I M A := by
    rw [h1, riemannianVolume_eq_chart α hA hAα, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ (haar_dualBall_ne_top ρ)]
    refine setLIntegral_congr_fun hAi fun q hq => ?_
    obtain ⟨x, hx, rfl⟩ := hq
    have h3 := haar_dualBall ρ (chartFrame (I := I) α (hAα hx)) (finBasis ℝ E)
    rw [gram_chartFrame, ← preimage_image_disc α hAα hx] at h3
    rw [(extChartAt I α).left_inv (by rw [extChartAt_source]; exact hAα hx), mul_comm r]
    exact h3
  have h3 : discFactor E n = ENNReal.ofReal |standardCoeff E n| *
      (Measure.addHaarScalarFactor β (b.prod ρ) : ℝ≥0∞) * r := rfl
  rw [smul_apply, ENNReal.smul_def, smul_eq_mul, h3, mul_assoc _ r, ← h2]
  ring

/-- The Liouville measure of the unit disc bundle is the Riemannian volume of the base times a
constant. -/
theorem liouvilleMeasure_disc [I.Boundaryless] :
    ENNReal.ofReal √(Matrix.gram ℝ (finBasis ℝ E)).det *
      (CotangentBundle.symplecticForm I M).liouvilleMeasure n (puncturedDisc I M) =
      discFactor E n * riemannianVolume I M univ := by
  obtain ⟨t, ht, hcover⟩ := LindelofSpace.elim_nhds_subcover (fun x : M => (chartAt H x).source)
    fun x => chart_source_mem_nhds H x
  have : Countable t := ht.to_subtype
  have hproj : Measurable (TotalSpace.proj : CotangentBundle I M → M) :=
    (FiberBundle.continuous_proj (E →L[ℝ] ℝ) (fun x : M => TangentSpace I x →L[ℝ] ℝ)).measurable
  have hdisc := measurableSet_puncturedDisc (I := I) (M := M)
  have h : ENNReal.ofReal √(Matrix.gram ℝ (finBasis ℝ E)).det •
      (((CotangentBundle.symplecticForm I M).liouvilleMeasure n).restrict (puncturedDisc I M)).map
        TotalSpace.proj = discFactor E n • riemannianVolume I M := by
    refine Measure.ext_of_iUnion_eq_univ (s := fun x : t => (chartAt H (x : M)).source) ?_ ?_
    · rw [← hcover, biUnion_eq_iUnion]
    · intro α
      ext A hA
      have ho : MeasurableSet (chartAt H (α : M)).source :=
          (chartAt H (α : M)).open_source.measurableSet
      rw [Measure.restrict_apply hA, Measure.restrict_apply hA, smul_apply,
        smul_apply, Measure.map_apply hproj (hA.inter ho),
        Measure.restrict_apply (hproj (hA.inter ho)), smul_eq_mul, smul_eq_mul]
      exact liouvilleMeasure_disc_of_subset (α : M) (hA.inter ho) inter_subset_right
  have h2 := congrArg (fun μ : Measure M => μ univ) h
  simpa [Measure.map_apply hproj MeasurableSet.univ] using h2

end

end ContactRigidity
