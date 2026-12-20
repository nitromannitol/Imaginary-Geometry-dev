import IGBlueprint.Lib.N6_4IntTips
import IGBlueprint.Lib.N6_4Real
import IGBlueprint.Lib.N6_4Launch
import IGBlueprint.Lib.N6_4Marks
import IGBlueprint.Lib.N6_4Sup
import IGBlueprint.Lib.N15_6

/-! Node 6.4, flow-line locality through a matched chart. Under a coupling of
two paired laws whose fields agree through a matched chart, almost surely a
half-plane chord of the first law whose trace stays in the chart domain,
read through the chart, is the chord of the second law. The common launch
starts the agreement; it continues at real tips through the boundary
continuation and at interior tips through the interior continuation in a
countable family of fitting caps covering the chart domain; the supremum
argument concludes. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N6_4

open IGBlueprint

/-- **Flow-line locality through a matched chart.** -/
theorem ae_map_eq_of_cover {k : ℝ} (hk : ordinary k) (h41 : N4_6.Launch41 k) {v w : Word}
    (hv : v.legal) (hw : w.legal) (hvr : v.ready) (hwr : w.ready)
    (he : ∀ s, v.cum s 0 = w.cum s 0) (M : MatchChart v w) (h0 : (0 : ℝ) ∈ M.I)
    (hf0 : M.f 0 = 0) (hI : Ioi 0 ⊆ M.I) (hΦp : M.Φ pole = pole)
    {J : Measure ((Curve × HField) × (Curve × HField))} (hJ : IsProbabilityMeasure J)
    (h1 : J.map Prod.fst ≪ paired k w) (h2 : J.map Prod.snd ≪ paired k v)
    (hrel : ∀ᵐ p ∂J, restrictField M.W p.2.2 = coordField M.W M.f M.a (chi k) p.1.2)
    {ι : Type} [Countable ι] (Cs : ι → Cap) (xs ρs : ι → ℝ) (ss : ι → Side)
    (hCs : ∀ i, (Cs i).valid) (hfits : ∀ i, CapFitsOn M (ss i) (Cs i) (xs i) (ρs i))
    (hcover : ∀ z ∈ points M.W, ∃ i, ∃ q ∈ points (Cs i).inside, z = aff (xs i) (ρs i) q) :
    ∀ᵐ p ∂J, halfChord p.2.1 → halfChord p.1.1 → p.2.1.Simple → p.1.1.Simple →
      ∀ K : Set Sph, IsCompact K → p.2.1.trace ⊆ K → ContinuousOn M.Φ K → InjOn M.Φ K →
      p.2.1.trace ⊆ (fun z : ℂ => pt z) '' (points M.W ∪ Complex.ofReal '' M.I) ∪ {pole} →
      p.2.1.map M.Φ = p.1.1 := by
  have hstart := ae_opening_prefix hk hv hw he M h0 hf0 h1 h2 hrel
  have hreal := ae_real_tips hk hv hvr hwr M hJ h1 h2 hrel
  have hint := ae_all_iff.2 fun i =>
    ae_int_tips hk h41 hv.1 hvr hwr M hI h1 h2 hrel (hCs i) (hfits i)
  have hmarks : ∀ᵐ p ∂J, ∀ x ∈ v.marks, x ≠ 0 → x ∉ p.2.1.realTrace := by
    have h := ae_miss_marks hk hv
    rw [← IGBlueprint.Lib.N15_6.paired_fst hk.1 hv.1] at h
    exact ae_of_ae_map measurable_snd.aemeasurable
      (h2.ae_le (ae_of_ae_map measurable_fst.aemeasurable h))
  filter_upwards [hstart,hreal,hint,hmarks] with p hst hre hin hmk
  intro hX hY hXs hYs K hK hXK hΦ hΦi hXP
  have hnp (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) (hu1 : u < 1) : p.2.1.run u ≠ pole := by
    intro hp
    have e : p.2.1.run u = p.2.1.run 1 := hp.trans hX.2.1.symm
    have := hXs hu ⟨zero_le_one,le_rfl⟩ e
    linarith
  have hin' (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) (hu1 : u < 1) :
      p.2.1.run u ∈ (fun z : ℂ => pt z) '' (points M.W ∪ Complex.ofReal '' M.I) := by
    rcases hXP (mem_image_of_mem p.2.1.run hu) with h | h
    · exact h
    · exact absurd h (hnp u hu hu1)
  apply map_eq_of_prefix_growth hK hXK hΦ hΦi hXs hYs
  · change M.Φ p.2.1.start = p.1.1.start
    rw [hX.1,hY.1,M.Φ_pt 0 (Or.inr ⟨0,h0,Complex.ofReal_zero⟩),hf0]
  · change M.Φ p.2.1.finish = p.1.1.finish
    rw [hX.2.1,hY.2.1]
    exact hΦp
  · exact hst hX hY hXs
  · intro t ht s' hs hpre
    have hpre_sub : p.2.1.run '' Icc 0 t ⊆
        (fun z : ℂ => pt z) '' (points M.W ∪ Complex.ofReal '' M.I) := by
      rintro _ ⟨u,hu,rfl⟩
      exact hin' u ⟨hu.1,hu.2.trans ht.2.le⟩ (hu.2.trans_lt ht.2)
    obtain ⟨z,hz,hzt⟩ := hin' t ⟨ht.1.le,ht.2.le⟩ ht.2
    rcases hz with hzW | ⟨y0,hy0,rfl⟩
    · obtain ⟨i,q,hq,rfl⟩ := hcover z hzW
      exact hin i K hK hXK hΦ hΦi hXs hYs t ht s' hs hpre hpre_sub q hq hzt.symm
    · have hne0 : y0 ≠ 0 := by
        intro hy
        have e : p.2.1.run t = p.2.1.run 0 := by
          have e1 : p.2.1.run t = pt ((y0 : ℝ) : ℂ) := hzt.symm
          have e2 : p.2.1.run 0 = pt 0 := hX.1
          rw [e1,e2,hy,Complex.ofReal_zero]
        have := hXs ⟨ht.1.le,ht.2.le⟩ ⟨le_rfl,zero_le_one⟩ e
        exact absurd this ht.1.ne'
      have hnm : y0 ∉ v.marks := by
        intro hm
        apply hmk y0 hm hne0
        show realPt y0 ∈ p.2.1.trace
        have e1 : realPt y0 = p.2.1.run t := hzt
        rw [e1]
        exact mem_image_of_mem p.2.1.run ⟨ht.1.le,ht.2.le⟩
      exact hre K hK hXK hΦ hΦi hXs hYs hX.2.2 t ht s' hs hpre y0 hy0 hnm hne0 hzt.symm

end IGBlueprint.Lib.N6_4
