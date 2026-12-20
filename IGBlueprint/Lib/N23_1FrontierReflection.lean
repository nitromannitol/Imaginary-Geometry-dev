import IGBlueprint.Lib.N23_1FrontierInduction
import IGBlueprint.Lib.N23_1CoverReflection

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real ComplexConjugate

namespace IGBlueprint.Lib.N23_1
open IGBlueprint IGBlueprint.Lib Complex

/-- Deck strands are exchanged by reflection of the normalized lift. -/
theorem liftedStrand_neg_mem {W : Angle} {t : ℝ≥0} (hW : Continuous W)
    (hg : ∀ r ≤ t, diskGenerated W r) (j : ℤ) (z : ℂ) :
    z ∈ liftedStrand (fun r => -W r) t j ↔ -conj z ∈ liftedStrand W t (-j) := by
  constructor
  · rintro ⟨r,hr,rfl⟩
    refine ⟨r,hr,?_⟩
    change radialCoverTip W r + _ = -conj (radialCoverTip (fun r => -W r) r + _)
    rw [radialCoverTip_neg hW hg hr.2]
    simp only [map_add,map_neg,Complex.conj_conj,Complex.conj_ofReal]
    push_cast
    ring
  · rintro ⟨r,hr,he⟩
    refine ⟨r,hr,?_⟩
    change radialCoverTip (fun r => -W r) r + _ = z
    rw [radialCoverTip_neg hW hg hr.2]
    have h := congrArg (fun z : ℂ => -conj z) he
    change -conj (radialCoverTip W r + (2*π*((-j : ℤ) : ℝ) : ℝ)) = -conj (-conj z) at h
    simp only [map_add,map_neg,Complex.conj_conj,Complex.conj_ofReal,neg_neg] at h
    push_cast at h
    push_cast
    linear_combination h

/-- Reflection interchanges the two periodic shore unions. -/
theorem liftedLeft_neg_mem {W : Angle} {t : ℝ≥0} (hW : Continuous W)
    (hg : ∀ r ≤ t, diskGenerated W r) (j : ℤ) (z : ℂ) :
    z ∈ liftedLeft (fun r => -W r) t j ↔ -conj z ∈ liftedRight W t (-j) := by
  constructor
  · rintro (⟨r,hr,rfl⟩ | hz)
    · apply Or.inl
      refine ⟨-r,?_,by simp⟩
      simp only [mem_Iic] at hr
      simp only [mem_Ici,Int.cast_neg]
      linarith
    · obtain ⟨k,hk⟩ := mem_iUnion.1 hz
      exact liftedStrand_subset_right (show -j ≤ -k.1 by omega) ((liftedStrand_neg_mem hW hg k.1 z).1 hk)
  · rintro (⟨r,hr,he⟩ | hz)
    · apply Or.inl
      refine ⟨-r,?_,?_⟩
      · simp only [mem_Ici,Int.cast_neg] at hr
        simp only [mem_Iic]; linarith
      · have h := congrArg (fun z : ℂ => -conj z) he
        simpa using h
    · obtain ⟨k,hk⟩ := mem_iUnion.1 hz
      apply liftedStrand_subset_left (show -k.1 ≤ j by omega)
      apply (liftedStrand_neg_mem hW hg (-k.1) z).2
      simpa using hk

theorem liftedRight_neg_mem {W : Angle} {t : ℝ≥0} (hW : Continuous W)
    (hg : ∀ r ≤ t, diskGenerated W r) (j : ℤ) (z : ℂ) :
    z ∈ liftedRight (fun r => -W r) t j ↔ -conj z ∈ liftedLeft W t (-j) := by
  constructor
  · rintro (⟨r,hr,rfl⟩ | hz)
    · apply Or.inl
      refine ⟨-r,?_,by simp⟩
      simp only [mem_Ici] at hr
      simp only [mem_Iic,Int.cast_neg]
      linarith
    · obtain ⟨k,hk⟩ := mem_iUnion.1 hz
      exact liftedStrand_subset_left (show -k.1 ≤ -j by omega) ((liftedStrand_neg_mem hW hg k.1 z).1 hk)
  · rintro (⟨r,hr,he⟩ | hz)
    · apply Or.inl
      refine ⟨-r,?_,?_⟩
      · simp only [mem_Iic,Int.cast_neg] at hr
        simp only [mem_Ici]; linarith
      · have h := congrArg (fun z : ℂ => -conj z) he
        simpa using h
    · obtain ⟨k,hk⟩ := mem_iUnion.1 hz
      apply liftedStrand_subset_right (show j ≤ -k.1 by omega)
      apply (liftedStrand_neg_mem hW hg (-k.1) z).2
      simpa using hk

/-- Reflection reverses the adjacent intervals and exchanges their two
force-separated portions, preserving the full periodic invariant. -/
theorem PeriodicFrontier.neg {W g : Angle} {t : ℝ≥0} (h : PeriodicFrontier W g t)
    (hW : Continuous W) (hg : ∀ r ≤ t, diskGenerated W r) :
    PeriodicFrontier (fun r => -W r) (fun r => 2*π-g r) t := by
  let V : Angle := fun r => -W r
  let f : Angle := fun r => 2*π-g r
  have hD (u : ℝ≥0) (j : ℤ) : liftedDriver V u j = -liftedDriver W u (-j) := by
    dsimp [V,liftedDriver]; push_cast; ring
  have hF (j : ℤ) : liftedForce V f t j = -liftedForce W g t (-j-1) := by
    dsimp [V,f,liftedForce,liftedDriver]; push_cast; ring
  have hn (j : ℤ) : -(j+1) = -j-1 := by omega
  have hI (j : ℤ) (r : ℝ) (hr : r ∈ Icc (liftedDriver V t j) (liftedDriver V t (j+1))) :
      -r ∈ Icc (liftedDriver W t (-j-1)) (liftedDriver W t (-j-1+1)) := by
    rw [hD,hD,hn] at hr
    have he : -j-1+1 = -j := by omega
    rw [he]
    exact ⟨by linarith [hr.2],by linarith [hr.1]⟩
  have hG (r : ℝ) : radialCoverInv V t r = -conj (radialCoverInv W t ((-r : ℝ) : ℂ)) := by
    rw [show radialCoverInv V t r = -conj (radialCoverInv W t (-conj (r : ℂ))) from radialCoverInv_neg hW hg le_rfl (by simp)]
    simp
  constructor
  · intro r hr q hq he
    apply h.lift_inj hr hq
    change radialCoverTip V r = radialCoverTip V q at he
    rw [show radialCoverTip V r = -conj (radialCoverTip W r) from radialCoverTip_neg hW hg hr.2,
      show radialCoverTip V q = -conj (radialCoverTip W q) from radialCoverTip_neg hW hg hq.2] at he
    exact Complex.conjCLE.injective (neg_injective he)
  · intro j r hr q hq he
    change radialCoverInv V t r = radialCoverInv V t q at he
    rw [hG,hG] at he
    exact neg_injective (h.interval_inj (-j-1) (hI j r hr) (hI j q hq)
      (Complex.conjCLE.injective (neg_injective he)))
  · intro j r hr
    have hm := h.interval_image (-j-1) (hI j r hr)
    have he : -j-1+1 = -j := by omega
    rw [he] at hm
    change radialCoverInv V t r ∈ _
    rw [hG]
    rcases hm with (hK | ⟨v,hv,hvG⟩) | hK
    · apply Or.inr
      apply (liftedStrand_neg_mem hW hg (j+1) _).2
      simpa [hn] using hK
    · apply Or.inl; apply Or.inr
      refine ⟨-v,?_,?_⟩
      · change -v ∈ Icc (liftedDriver V 0 j) (liftedDriver V 0 (j+1))
        rw [hD,hD,hn]
        change v ∈ Icc (liftedDriver W 0 (-j-1)) (liftedDriver W 0 (-j-1+1)) at hv
        rw [he] at hv
        exact ⟨by linarith [hv.2],by linarith [hv.1]⟩
      · change (v : ℂ) = radialCoverInv W t ((-r : ℝ) : ℂ) at hvG
        rw [←hvG]; simp
    · apply Or.inl; apply Or.inl
      apply (liftedStrand_neg_mem hW hg j _).2
      simpa using hK
  · intro j r hr hm
    have he : -j-1+1 = -j := by omega
    have hr' : -r ∈ Ioc (liftedForce W g t (-j-1)) (liftedDriver W t (-j-1+1)) := by
      rw [he]
      rw [hD,hF] at hr
      exact ⟨by linarith [hr.2],by linarith [hr.1]⟩
    apply h.after_force (-j-1) (-r) hr'
    change radialCoverInv V t r ∈ _ at hm
    rw [hG] at hm
    have hh := (liftedRight_neg_mem hW hg (j+1) _).1 hm
    simpa [hn] using hh
  · intro j r hr hm
    have hr' : -r ∈ Ico (liftedDriver W t (-j-1)) (liftedForce W g t (-j-1)) := by
      rw [hF,hD,hn] at hr
      exact ⟨by linarith [hr.2],by linarith [hr.1]⟩
    apply h.before_force (-j-1) (-r) hr'
    change radialCoverInv V t r ∈ _ at hm
    rw [hG] at hm
    have hh := (liftedLeft_neg_mem hW hg j _).1 hm
    have he : -j-1+1 = -j := by omega
    simpa [he] using hh

end IGBlueprint.Lib.N23_1
