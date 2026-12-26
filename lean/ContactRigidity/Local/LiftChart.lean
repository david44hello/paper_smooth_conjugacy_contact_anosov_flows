-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ContactRigidity.Local.ContactLift
public import ContactRigidity.Local.NormalCoord

/-!
# The coordinate change `(q, p, z) ↦ (z + G (q, p), g (q, p))`

For a symplectic germ `g` with the primitive `G` this map is a local diffeomorphism at `0`.
-/

@[expose] public section

open Filter Topology MvPolynomial Metric Set
open scoped ContDiff

namespace ContactRigidity

variable {d : ℕ}

/-- The map `(q, p, z) ↦ (z + G (q, p), g (q, p))`. -/
noncomputable def liftMap (g : Model d × Model d → Model d × Model d) (G : Model d × Model d → ℝ)
    (c : DCoord d) : Coord d :=
  (c.2.2 + G (plane d c), crd (g (plane d c)).1, crd (g (plane d c)).2)

theorem liftMap_zero {g : Model d × Model d → Model d × Model d} {G : Model d × Model d → ℝ}
    (hg : g 0 = 0) (hG : G 0 = 0) : liftMap g G 0 = 0 := by
  have h1 : plane d (0 : DCoord d) = 0 := map_zero _
  have h2 : crd (0 : Model d) = 0 := rfl
  simp only [liftMap, h1, hg, hG, Prod.fst_zero, Prod.snd_zero, h2, add_zero]
  rfl

theorem contDiffAt_liftMap {g : Model d × Model d → Model d × Model d} {G : Model d × Model d → ℝ}
    {n : WithTop ℕ∞} (hg : ContDiffAt ℝ n g 0) (hG : ContDiffAt ℝ n G 0) :
    ContDiffAt ℝ n (liftMap g G) 0 := by
  have h1 : plane d (0 : DCoord d) = 0 := map_zero _
  have h2 : ContDiffAt ℝ n (fun c : DCoord d => g (plane d c)) 0 :=
    ContDiffAt.comp (0 : DCoord d) (by rwa [h1]) (plane d).contDiff.contDiffAt
  have h3 : ContDiffAt ℝ n (fun c : DCoord d => G (plane d c)) 0 :=
    ContDiffAt.comp (0 : DCoord d) (by rwa [h1]) (plane d).contDiff.contDiffAt
  exact ((contDiffAt_snd.snd).add h3).prodMk
    (((crdL d).contDiff.contDiffAt.comp (0 : DCoord d) h2.fst).prodMk
      ((crdL d).contDiff.contDiffAt.comp (0 : DCoord d) h2.snd))

theorem fderiv_liftMap {g : Model d × Model d → Model d × Model d} {G : Model d × Model d → ℝ}
    {c : DCoord d} (hg : DifferentiableAt ℝ g (plane d c))
    (hG : HasFDerivAt G (liouv g (plane d c)) (plane d c)) :
    DifferentiableAt ℝ (liftMap g G) c ∧ ∀ ξ, fderiv ℝ (liftMap g G) c ξ =
      (ξ.2.2 + liouv g (plane d c) (plane d ξ), crd (fderiv ℝ g (plane d c) (plane d ξ)).1,
        crd (fderiv ℝ g (plane d c) (plane d ξ)).2) := by
  have h2 : HasFDerivAt (fun c : DCoord d => g (plane d c))
      ((fderiv ℝ g (plane d c)).comp (plane d)) c := hg.hasFDerivAt.comp c (plane d).hasFDerivAt
  have h3 : HasFDerivAt (fun c : DCoord d => G (plane d c))
      ((liouv g (plane d c)).comp (plane d)) c := hG.comp c (plane d).hasFDerivAt
  have h4 : HasFDerivAt (fun c : DCoord d => c.2.2) ((ContinuousLinearMap.snd ℝ _ _).comp
      (ContinuousLinearMap.snd ℝ _ _)) c := hasFDerivAt_snd.snd
  have h5 := (h4.add h3).prodMk (((crdL d).hasFDerivAt.comp c h2.fst).prodMk
    ((crdL d).hasFDerivAt.comp c h2.snd))
  have h6 : HasFDerivAt (liftMap g G) _ c := h5
  refine ⟨h6.differentiableAt, fun ξ => ?_⟩
  rw [h6.fderiv]
  rfl

theorem exists_liftMap_inverse {g : Model d × Model d → Model d × Model d}
    {G : Model d × Model d → ℝ} {n : WithTop ℕ∞} (hn : n ≠ 0) (hg0 : g 0 = 0) (hG0 : G 0 = 0)
    (hg : ContDiffAt ℝ n g 0) (hGn : ContDiffAt ℝ n G 0) (hG : HasFDerivAt G (liouv g 0) 0)
    (hs : ∀ v w, stdSymp (fderiv ℝ g 0 v) (fderiv ℝ g 0 w) = stdSymp v w) :
    ∃ Li : Coord d → DCoord d, Li 0 = 0 ∧ ContDiffAt ℝ n Li 0 ∧
      (∀ᶠ c in 𝓝 0, Li (liftMap g G c) = c) ∧ ∀ᶠ c in 𝓝 0, liftMap g G (Li c) = c := by
  have h1 : plane d (0 : DCoord d) = 0 := map_zero _
  have h0 := liftMap_zero hg0 hG0
  have hJ := contDiffAt_liftMap hg hGn
  obtain ⟨hd, hd1⟩ := fderiv_liftMap (c := (0 : DCoord d)) (g := g) (G := G)
    (by rw [h1]; exact hg.differentiableAt hn) (by rwa [h1])
  rw [h1] at hd1
  have hinj : Function.Injective (fderiv ℝ (liftMap g G) 0) := by
    refine (injective_iff_map_eq_zero _).2 fun ξ hξ => ?_
    rw [hd1] at hξ
    have h2 : fderiv ℝ g 0 (plane d ξ) = 0 := by
      refine Prod.ext ((crdL d).injective ?_) ((crdL d).injective ?_)
      · exact (congrArg (fun c : Coord d => c.2.1) hξ).trans (map_zero (crdL d)).symm
      · exact (congrArg (fun c : Coord d => c.2.2) hξ).trans (map_zero (crdL d)).symm
    have h3 : plane d ξ = 0 :=
      injective_of_stdSymp (L := (fderiv ℝ g 0).toLinearMap) hs (h2.trans (map_zero _).symm)
    have h4 : ξ.2.2 + liouv g 0 (plane d ξ) = 0 := congrArg (fun c : Coord d => c.1) hξ
    rw [h3, map_zero, add_zero] at h4
    have h5 : ξ.1 = 0 := congrArg (fun w : Model d × Model d => w.1) h3
    have h6 : ξ.2.1 = 0 := congrArg (fun w : Model d × Model d => w.2) h3
    exact Prod.ext h5 (Prod.ext h6 h4)
  have hrank : Module.finrank ℝ (DCoord d) = Module.finrank ℝ (Coord d) := by
    simp [Module.finrank_prod]
    ring
  have hsurj : Function.Surjective (fderiv ℝ (liftMap g G) 0) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (fderiv ℝ (liftMap g G) 0).toLinearMap) hrank).1 hinj
  let L : DCoord d ≃L[ℝ] Coord d := ContinuousLinearEquiv.ofBijective (fderiv ℝ (liftMap g G) 0)
    (LinearMap.ker_eq_bot.2 hinj) (LinearMap.range_eq_top.2 hsurj)
  have hL : HasFDerivAt (liftMap g G) (L : DCoord d →L[ℝ] Coord d) 0 := hd.hasFDerivAt
  have hstrict := hJ.hasStrictFDerivAt hL hn
  refine ⟨hJ.localInverse hL hn, ?_, ?_, ?_, ?_⟩
  · have h2 := hJ.localInverse_apply_image hL hn
    rwa [h0] at h2
  · have h2 := hJ.to_localInverse hL hn
    rwa [h0] at h2
  · exact hstrict.eventually_left_inverse
  · have h2 := hstrict.eventually_right_inverse
    rwa [h0] at h2

end ContactRigidity
