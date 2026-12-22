import IGBlueprint.Lib.N27_1_Outward
import IGBlueprint.Lib.N27_1_OuterLegs
import IGBlueprint.Lib.N27_1_HalfBounds
import IGBlueprint.Lib.N27_1_LegRadius

/-! Node 27.1, card 228: the escape path stays in the disc of radius two. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib LQGMetric
open TipCut

theorem BoundedLegs {p : ℂ} (ht : dist p Complex.I = 1/2)
    {s : ℝ} (hs : s = 1 ∨ s = -1) (hsp : 0 ≤ s*p.re) :
    ∃ W : Set ℂ, IsConnected W ∧ W ⊆ freeSide s ∧ W ⊆ ball 0 2 ∧ p ∈ closure W ∧ (0 : ℂ) ∈ closure W := by
  have hO := Outward ht hs hsp
  have hL := OuterLegs ht hs hsp
  simp only at hL
  have hR := LegRadius ht hs hsp
  simp only at hR
  obtain ⟨r1, r2, r3⟩ := hR
  obtain ⟨hV, hD⟩ := hL
  let f : ℝ → ℂ := fun t => p + ((s*t : ℝ) : ℂ)
  let v : ℝ → ℂ := fun t => ((p.re + s : ℝ) : ℂ) + (t : ℂ)*Complex.I
  let g : ℝ → ℂ := fun t => (t : ℂ)*v (1/4)
  have hf : Continuous f :=
    continuous_const.add (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))
  have hv : Continuous v :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hg : Continuous g := Complex.continuous_ofReal.mul continuous_const
  have hpim : (1/4 : ℝ) ≤ p.im := by
    have := (HalfBounds (mem_closedBall.2 ht.le)).2.2.1
    linarith
  have c1 : IsConnected (f '' Ioc 0 1) := (isConnected_Ioc zero_lt_one).image f hf.continuousOn
  have c2 : IsConnected (v '' Icc (1/4) p.im) := (isConnected_Icc hpim).image v hv.continuousOn
  have c3 : IsConnected (g '' Ioc 0 1) := (isConnected_Ioc zero_lt_one).image g hg.continuousOn
  have j1 : f 1 = v p.im := by
    apply Complex.ext <;> simp [f, v]
  have j2 : v (1/4) = g 1 := by simp [g]
  have u1 : IsConnected (f '' Ioc 0 1 ∪ v '' Icc (1/4) p.im) :=
    IsConnected.union ⟨f 1, mem_image_of_mem f ⟨zero_lt_one, le_rfl⟩,
      by rw [j1]; exact mem_image_of_mem v ⟨hpim, le_rfl⟩⟩ c1 c2
  have u2 : IsConnected ((f '' Ioc 0 1 ∪ v '' Icc (1/4) p.im) ∪ g '' Ioc 0 1) :=
    IsConnected.union ⟨v (1/4), Or.inr (mem_image_of_mem v ⟨le_rfl, hpim⟩),
      by rw [j2]; exact mem_image_of_mem g ⟨zero_lt_one, le_rfl⟩⟩ u1 c3
  have h0 : (0:ℝ) ∈ closure (Ioc (0:ℝ) 1) := by
    rw [closure_Ioc zero_ne_one]
    exact ⟨le_rfl, zero_le_one⟩
  refine ⟨_, u2, ?_, ?_, ?_, ?_⟩
  · rintro z ((⟨t, ht', rfl⟩ | ⟨t, ht', rfl⟩) | ⟨t, ht', rfl⟩)
    · exact hO t ht'
    · exact hV t ht'
    · exact hD t ht'
  · rintro z ((⟨t, ht', rfl⟩ | ⟨t, ht', rfl⟩) | ⟨t, ht', rfl⟩)
    · exact mem_ball_zero_iff.2 (r1 t ⟨ht'.1.le, ht'.2⟩)
    · exact mem_ball_zero_iff.2 (r2 t ht')
    · exact mem_ball_zero_iff.2 (r3 t ⟨ht'.1.le, ht'.2⟩)
  · refine closure_mono (subset_union_left.trans subset_union_left) ?_
    have e : f 0 = p := by simp [f]
    have h := map_mem_closure hf h0 (mapsTo_image f (Ioc (0:ℝ) 1))
    rwa [e] at h
  · refine closure_mono subset_union_right ?_
    have e : g 0 = 0 := by simp [g]
    have h := map_mem_closure hg h0 (mapsTo_image g (Ioc (0:ℝ) 1))
    rwa [e] at h


end IGBlueprint.Lib.N27_1
