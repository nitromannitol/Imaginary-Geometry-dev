import IGBlueprint.Lib.N28_2LoopCover

set_option autoImplicit false
noncomputable section

open Set

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- Every closed loop and its past are determined by the physical
prefix. This permits the finite closure chain on the plane reference
to be read from the proper stopped exit sample. -/
theorem closes_of_prefix_eq {a b : PlaneRay} {T u t : ℝ}
    (he : EqOn a.η b.η (Iic T)) (ht : t ≤ T) (hc : a.closes u t) : b.closes u t := by
  obtain ⟨hut,hpos,hinj,hzero,hinside,hdom⟩ := hc
  have hI : Icc u t ⊆ Iic T := fun x hx => hx.2.trans ht
  have htrace : a.trace t = b.trace t := by
    unfold PlaneRay.trace
    rw [(he.mono (Iic_subset_Iic.2 ht)).image_eq]
  have hC : a.η '' Icc u t = b.η '' Icc u t := (he.mono hI).image_eq
  refine ⟨hut,?_,?_,?_,?_,?_⟩
  · rwa [← he (hut.le.trans ht),← he ht]
  · intro x hx y hy hxy
    apply hinj hx hy
    rw [he (hx.2.le.trans ht),he (hy.2.le.trans ht),hxy]
  · rwa [← hC]
  · rwa [← hC]
  · unfold PlaneRay.domain at hdom ⊢
    rwa [← htrace,← hC]

/-- Cleanness at a closure is a prefix property, including the
short incoming slit and its complete earlier history. -/
theorem clean_of_prefix_eq {a b : PlaneRay} {T t : ℝ}
    (he : EqOn a.η b.η (Iic T)) (ht : t ≤ T) (hc : a.clean t) : b.clean t := by
  obtain ⟨s,u,hsu,hclose,hdis,hinj,hdis'⟩ := hc
  have huT := hclose.1.le.trans ht
  have hsT := hsu.le.trans huT
  have hTrace (r : ℝ) (hr : r ≤ T) : a.trace r = b.trace r := by
    unfold PlaneRay.trace
    rw [(he.mono (Iic_subset_Iic.2 hr)).image_eq]
  have hC : a.η '' Icc u t = b.η '' Icc u t := (he.mono (show Icc u t ⊆ Iic T from fun _ hx => hx.2.trans ht)).image_eq
  have hL : a.η '' Ioo u t = b.η '' Ioo u t := (he.mono (show Ioo u t ⊆ Iic T from fun _ hx => hx.2.le.trans ht)).image_eq
  refine ⟨s,u,hsu,closes_of_prefix_eq he ht hclose,?_,?_,?_⟩
  · rwa [← hC,← hTrace s hsT]
  · intro x hx y hy hxy
    apply hinj hx hy
    rw [he (hx.2.trans huT),he (hy.2.trans huT),hxy]
  · rwa [← hL,← hTrace u huT]

/-- The finite-chain transition also transfers on an unchanged
stopped physical prefix. -/
theorem nextLoop_of_prefix_eq {a b : PlaneRay} {T s t : ℝ}
    (he : EqOn a.η b.η (Iic T)) (ht : t ≤ T) (hc : a.nextLoop s t) : b.nextLoop s t := by
  obtain ⟨hinj,u,hu,hclose⟩ := hc
  refine ⟨?_,u,hu,closes_of_prefix_eq he ht hclose⟩
  intro x hx y hy hxy
  apply hinj hx hy
  rw [he (hx.2.le.trans ht),he (hy.2.le.trans ht),hxy]

end IGBlueprint.Lib.N28_2
