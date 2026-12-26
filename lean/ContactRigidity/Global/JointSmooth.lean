-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ContactRigidity.Analysis.BddDeriv

/-!
# Families of smooth maps with jointly continuous derivatives

A family `F p : E → G` is jointly smooth at `(p, s)` if near this point all maps are smooth in the
second variable and all their derivatives are continuous in both variables. The class is closed
under composition, products and continuous changes of the parameter.
-/

@[expose] public section

open Metric Set Filter Topology
open scoped ContDiff

namespace ContactRigidity

variable {P P' E F G H : Type*} [TopologicalSpace P] [TopologicalSpace P']
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Near `q` the maps `F p` are smooth, and all their derivatives are continuous at `q` in both
variables. -/
structure JointSmoothAt (F : P → E → G) (q : P × E) : Prop where
  smooth : ∀ k : ℕ, ∀ᶠ q' in 𝓝 q, ContDiffAt ℝ k (F q'.1) q'.2
  cont : ∀ i : ℕ, ContinuousAt (fun q' : P × E => iteratedFDeriv ℝ i (F q'.1) q'.2) q

namespace JointSmoothAt

theorem contDiffAt {f : P → E → G} {q : P × E} (h : JointSmoothAt f q) :
    ContDiffAt ℝ ∞ (f q.1) q.2 :=
  contDiffAt_infty.2 fun k => (h.smooth k).self_of_nhds

theorem continuousAt {f : P → E → G} {q : P × E} (h : JointSmoothAt f q) :
    ContinuousAt (fun q' : P × E => f q'.1 q'.2) q :=
  ContinuousAt.comp (f := fun q' : P × E => iteratedFDeriv ℝ 0 (f q'.1) q'.2)
    (continuousMultilinearCurryFin0 ℝ E G).continuous.continuousAt (h.cont 0)

/-- A smooth map as a constant family. -/
theorem const {f : E → G} {q : P × E} (h : ∀ k : ℕ, ContDiffAt ℝ k f q.2) :
    JointSmoothAt (fun _ : P => f) q where
  smooth k := (continuous_snd.tendsto q).eventually
    ((h k).eventually (WithTop.coe_injective.ne (ENat.natCast_ne_top k)))
  cont i := ContinuousAt.comp (f := fun q' : P × E => q'.2) (x := q)
    ((h i).iteratedFDeriv_right (m := 0) (i := i) (by simp)).continuousAt continuousAt_snd

theorem congr {f g : P → E → G} {q : P × E} (h : JointSmoothAt f q)
    (hfg : ∀ᶠ q' in 𝓝 q, g q'.1 =ᶠ[𝓝 q'.2] f q'.1) : JointSmoothAt g q where
  smooth k := by
    filter_upwards [h.smooth k, hfg] with q' h1 h2 using h1.congr_of_eventuallyEq h2
  cont i := by
    refine (h.cont i).congr ?_
    filter_upwards [hfg] with q' h2
    exact ((h2.iteratedFDeriv ℝ i).eq_of_nhds).symm

/-- A continuous change of the parameter. -/
theorem reparam {f : P → E → G} {g : P' → P} {p : P'} {s : E} (h : JointSmoothAt f (g p, s))
    (hg : ContinuousAt g p) : JointSmoothAt (fun p => f (g p)) (p, s) := by
  have h1 : ContinuousAt (fun q : P' × E => (g q.1, q.2)) (p, s) :=
    (ContinuousAt.comp (x := (p, s)) hg continuousAt_fst).prodMk continuousAt_snd
  exact ⟨fun k => h1.eventually (h.smooth k), fun i =>
    ContinuousAt.comp (f := fun q : P' × E => (g q.1, q.2)) (x := (p, s)) (h.cont i) h1⟩

theorem prodMk {f : P → E → F} {g : P → E → G} {q : P × E} (hf : JointSmoothAt f q)
    (hg : JointSmoothAt g q) : JointSmoothAt (fun p s => (f p s, g p s)) q where
  smooth k := by
    filter_upwards [hf.smooth k, hg.smooth k] with q' h1 h2 using h1.prodMk h2
  cont i := by
    have h1 : ContinuousAt (fun q' : P × E => (iteratedFDeriv ℝ i (f q'.1) q'.2).prod
        (iteratedFDeriv ℝ i (g q'.1) q'.2)) q :=
      (ContinuousMultilinearMap.prodL ℝ (fun _ : Fin i => E) F G).continuous.continuousAt.comp
        ((hf.cont i).prodMk (hg.cont i))
    refine h1.congr ?_
    filter_upwards [hf.smooth i, hg.smooth i] with q' h2 h3
    exact (iteratedFDeriv_prodMk h2 h3 le_rfl).symm

/-- **Composition** in the second variable. -/
theorem comp {f : P → E → F} {g : P → F → G} {p : P} {s : E} (hg : JointSmoothAt g (p, f p s))
    (hf : JointSmoothAt f (p, s)) : JointSmoothAt (fun p s => g p (f p s)) (p, s) := by
  have h1 : ContinuousAt (fun q : P × E => (q.1, f q.1 q.2)) (p, s) :=
    continuousAt_fst.prodMk hf.continuousAt
  refine ⟨fun k => ?_, fun i => ?_⟩
  · filter_upwards [hf.smooth k, h1.eventually (hg.smooth k)] with q h2 h3
    exact h3.comp q.2 h2
  · have h2 : ContinuousAt (fun q : P × E => (ftaylorSeries ℝ (g q.1) (f q.1 q.2)).taylorComp
        (ftaylorSeries ℝ (f q.1) q.2) i) (p, s) := by
      unfold FormalMultilinearSeries.taylorComp
      refine tendsto_finsetSum _ fun c _ => ?_
      have h3 : ContinuousAt (fun q : P × E => iteratedFDeriv ℝ c.length (g q.1) (f q.1 q.2))
          (p, s) := ContinuousAt.comp (f := fun q : P × E => (q.1, f q.1 q.2)) (x := (p, s))
            (hg.cont c.length) h1
      have h4 : ContinuousAt (fun q : P × E => fun j : Fin c.length =>
          iteratedFDeriv ℝ (c.partSize j) (f q.1) q.2) (p, s) :=
        continuousAt_pi.2 fun j => hf.cont _
      have h5 := (c.compAlongOrderedFinpartitionL ℝ E F G).continuous.continuousAt.comp h3
      exact h5.eval h4
    refine h2.congr ?_
    filter_upwards [hf.smooth i, h1.eventually (hg.smooth i)] with q h3 h4
    exact (iteratedFDeriv_comp (g := g q.1) (f := f q.1) h4 h3 le_rfl).symm

/-- Continuity on an open product gives joint smoothness at its points. -/
theorem of_continuousOn {f : P → E → G} {U : Set P} {V : Set E} (hV : IsOpen V)
    (hs : ∀ p ∈ U, ContDiffOn ℝ ∞ (f p) V)
    (hc : ∀ i : ℕ, ContinuousOn (fun q : P × E => iteratedFDeriv ℝ i (f q.1) q.2) (U ×ˢ V))
    {p : P} {s : E} (hp : U ∈ 𝓝 p) (hsV : s ∈ V) : JointSmoothAt f (p, s) where
  smooth k := by
    filter_upwards [prod_mem_nhds hp (hV.mem_nhds hsV)] with q hq
    exact ((hs q.1 hq.1).contDiffAt (hV.mem_nhds hq.2)).of_le
      (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤))
  cont i := (hc i).continuousAt (prod_mem_nhds hp (hV.mem_nhds hsV))

end JointSmoothAt

end ContactRigidity
