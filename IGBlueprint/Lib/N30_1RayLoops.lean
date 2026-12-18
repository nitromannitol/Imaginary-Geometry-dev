import IGBlueprint.Lib.N30_1EarlyLoopReduction
import IGBlueprint.S28Loops

/-! The actual closed ray traversal in 28.1 is a Jordan loop, and
its excluded seed is on its bounded side. These are the geometric
inputs for compact truncation of the stopped prefixes. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open InteractingSLE.Foundations.ThetaCurve
open InteractingSLE.WangWu (jordanIn jordanOut JordanSides)
open LQGMetric.JordanMap (IsJordanCurve)

namespace IGBlueprint.Lib.N30_1RayLoops

/-- A continuous closed real-interval traversal, injective off its
repeated terminal endpoint, is a Jordan curve. Split at its midpoint
into two simple arcs traversed from the common starting point. -/
theorem isJordanCurve_image_loop {η : ℝ → ℂ} {u t : ℝ} (hut : u < t)
    (hc : ContinuousOn η (Icc u t)) (hi : InjOn η (Ico u t)) (he : η u = η t) :
    IsJordanCurve (η '' Icc u t) := by
  let m := (u+t)/2
  have hum : u < m := by dsimp [m]; linarith
  have hmt : m < t := by dsimp [m]; linarith
  let a := N30_1Disk.sub η u m
  let b (v : ℝ) := η (t+v*(m-t))
  have haM : MapsTo (fun v : ℝ => u+v*(m-u)) (Icc 0 1) (Icc u m) := by
    intro v hv
    constructor <;> nlinarith [hv.1,hv.2,hum.le]
  have hbM : MapsTo (fun v : ℝ => t+v*(m-t)) (Icc 0 1) (Icc m t) := by
    intro v hv
    constructor <;> nlinarith [hv.1,hv.2,hmt.le]
  have hi₁ : InjOn η (Icc u m) := hi.mono (show Icc u m ⊆ Ico u t from fun v hv => ⟨hv.1,hv.2.trans_lt hmt⟩)
  have hi₂ : InjOn η (Icc m t) := by
    intro x hx y hy hxy
    by_cases hxT : x = t
    · subst x
      by_cases hyT : y = t
      · exact hyT.symm
      · have h := hi ⟨le_rfl,hut⟩ ⟨hum.le.trans hy.1,lt_of_le_of_ne hy.2 hyT⟩ (he.trans hxy)
        exact (hum.not_ge (h ▸ hy.1)).elim
    · by_cases hyT : y = t
      · subst y
        have h := hi ⟨hum.le.trans hx.1,lt_of_le_of_ne hx.2 hxT⟩ ⟨le_rfl,hut⟩ (hxy.trans he.symm)
        exact (hum.not_ge (h ▸ hx.1)).elim
      · exact hi ⟨hum.le.trans hx.1,lt_of_le_of_ne hx.2 hxT⟩ ⟨hum.le.trans hy.1,lt_of_le_of_ne hy.2 hyT⟩ hxy
  have ha : IsArcFrom a (η u) (η m) := by
    refine ⟨(hc.mono (Icc_subset_Icc le_rfl hmt.le)).comp (by fun_prop) haM,?_ ,?_,?_⟩
    · intro x hx y hy h
      have hh := hi₁ (haM hx) (haM hy) h
      dsimp at hh
      exact mul_right_cancel₀ (sub_ne_zero.2 hum.ne') (add_left_cancel hh)
    · simp [a,N30_1Disk.sub]
    · simp [a,N30_1Disk.sub]
  have hb : IsArcFrom b (η u) (η m) := by
    refine ⟨(hc.mono (Icc_subset_Icc hum.le le_rfl)).comp (by fun_prop) hbM,?_ ,?_,?_⟩
    · intro x hx y hy h
      have hh := hi₂ (hbM hx) (hbM hy) h
      dsimp at hh
      exact (mul_left_cancel₀ (sub_ne_zero.2 hmt.ne)) (by
        calc
          (m-t)*x = x*(m-t) := mul_comm _ _
          _ = y*(m-t) := add_left_cancel hh
          _ = (m-t)*y := mul_comm _ _)
    · simp [b,he]
    · simp [b]
  have haEq : arc a = η '' Icc u m := N30_1Disk.arc_sub hum.le
  have hbEq : arc b = η '' Icc m t := by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨q,hq,rfl⟩
      exact ⟨_,hbM hq,rfl⟩
    · rintro _ ⟨q,hq,rfl⟩
      have htM : 0 < t-m := sub_pos.2 hmt
      refine ⟨(t-q)/(t-m),⟨div_nonneg (sub_nonneg.2 hq.2) htM.le,
        (div_le_one htM).2 (by linarith [hq.1])⟩,?_⟩
      dsimp [b]
      congr 1
      rw [show m-t = -(t-m) by ring,mul_neg,div_mul_cancel₀ _ htM.ne']
      ring
  have hmeet : arc a ∩ arc b ⊆ {η u,η m} := by
    rw [haEq,hbEq]
    rintro z ⟨⟨x,hx,hxz⟩,⟨y,hy,hyz⟩⟩
    by_cases hyT : y = t
    · subst y
      exact Or.inl (hyz.symm.trans he.symm)
    · have h := hi ⟨hx.1,hx.2.trans_lt hmt⟩ ⟨hum.le.trans hy.1,lt_of_le_of_ne hy.2 hyT⟩
        (hxz.trans hyz.symm)
      have hxM : x = m := le_antisymm hx.2 (h.symm ▸ hy.1)
      exact Or.inr (hxz.symm.trans (congrArg η hxM))
  have hJ := isJordanCurve_arc_union ha hb hmeet
  rwa [haEq,hbEq,← image_union,Icc_union_Icc_eq_Icc hum.le hmt.le] at hJ

/-- The unbounded planar side reaches the spherical component of the
pole. -/
theorem pt_mem_unboundedComp_of_jordanOut {J : Set ℂ} (hJ : IsJordanCurve J)
    {z : ℂ} (hz : z ∈ jordanOut J) :
    pt z ∈ unboundedComp J := by
  obtain ⟨-,_,_,_,_,hpre,hunbounded,_,_⟩ := JordanSides hJ
  let C := pt '' jordanOut J
  have hf : ∃ᶠ z in cocompact ℂ, z ∈ jordanOut J := by
    intro hn
    apply hunbounded
    apply Bornology.isBounded_def.2
    rwa [Metric.cobounded_eq_cocompact]
  have hpole : pole ∈ closure C := by
    have ht := OnePoint.tendsto_coe_infty (X := ℂ)
    rw [Filter.coclosedCompact_eq_cocompact] at ht
    exact mem_closure_of_frequently_of_tendsto (hf.mono fun z hz => mem_image_of_mem pt hz) ht
  have hCpre : IsPreconnected C := hpre.image pt OnePoint.continuous_coe.continuousOn
  have hpre' : IsPreconnected (insert pole C) :=
    hCpre.subset_closure (subset_insert _ _) (insert_subset hpole subset_closure)
  have hsub : insert pole C ⊆ (pt '' J)ᶜ := by
    rintro _ (rfl | ⟨x,hx,rfl⟩) ⟨y,hy,he⟩
    · exact OnePoint.coe_ne_infty y he
    · exact hx.1 (OnePoint.coe_injective he ▸ hy)
  exact hpre'.subset_connectedComponentIn (mem_insert _ _) hsub
    (Or.inr (mem_image_of_mem pt hz))

/-- A closed ray traversal in 28.1 is a Jordan loop whose seed is
strictly on the bounded side. -/
theorem closes_jordan {e : PlaneRay} {u t : ℝ} (hc : ContinuousOn e.η (Icc u t))
    (h : e.closes u t) :
    IsJordanCurve (e.η '' Icc u t) ∧ 0 ∈ jordanIn (e.η '' Icc u t) := by
  obtain ⟨hut,he,hi,hzero,hpole,-⟩ := h
  have hJ := isJordanCurve_image_loop hut hc hi he
  refine ⟨hJ,?_⟩
  have h0 : (0 : ℂ) ∈ jordanIn (e.η '' Icc u t) ∪ jordanOut (e.η '' Icc u t) :=
    InteractingSLE.WangWu.compl_eq_jordanIn_union_jordanOut _ ▸ hzero
  exact h0.resolve_right (fun h => hpole (pt_mem_unboundedComp_of_jordanOut hJ h))

end IGBlueprint.Lib.N30_1RayLoops
