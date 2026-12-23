import IGBlueprint.Lib.N79_1FsvTxt
import IGBlueprint.Lib.N79_1StubPrefix
import IGBlueprint.Lib.N36_3Chord
import IGBlueprint.Lib.N79_1ForGen
import IGBlueprint.Lib.N40_2RepStaD

/-!
# Node 79.1, second line: `ClockStep`

`exists_good`: between any two times the path is at some time in the punctured disc, since its domain shrinks strictly. `clock_unique`: if `T < T'` at some time, then right after it
`T'` runs over points which the line has visited before, and the trace of the line does not grow.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N79_1Fsv

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Fog IGBlueprint.Lib.N79_1Fob

variable {p : PairParameters}

theorem zero_off {W : Angle} {t : ℝ≥0} (hg : diskGenerated W t) : (0 : ℂ) ∈ D \ radialTip W '' Icc 0 t := by
  have hb : BijOn (radialInv W t) D (radialDomain W t) := hg.2.2.1
  have hU : radialDomain W t = connectedComponentIn (D \ radialTip W '' Icc 0 t) 0 := hg.2.2.2.2.2
  by_contra h
  have h1 := hb.mapsTo (Metric.mem_ball_self one_pos : (0 : ℂ) ∈ D)
  rw [hU, connectedComponentIn_eq_empty h] at h1
  exact h1

/-- **The path is in the punctured disc at a dense set of times.** -/
theorem exists_good {W : Angle} (hg : ∀ t, diskGenerated W t) {a b : ℝ≥0} (hab : a < b) :
    ∃ s ∈ Ioo a b, radialTip W s ∈ D \ {0} := by
  obtain ⟨c, hac, hcb⟩ := exists_between hab
  obtain ⟨d, hcd, hdb⟩ := exists_between hcb
  by_contra hno
  push Not at hno
  have h0 : ∀ s, radialTip W s ≠ 0 := fun s h => (zero_off (hg s)).2 ⟨s, ⟨zero_le, le_rfl⟩, h⟩
  have he : D \ radialTip W '' Icc 0 d = D \ radialTip W '' Icc 0 c := by
    refine Subset.antisymm (sdiff_subset_sdiff_right (image_mono (Icc_subset_Icc_right hcd.le))) fun z hz => ⟨hz.1, ?_⟩
    rintro ⟨s, hs, rfl⟩
    rcases le_or_gt s c with h | h
    · exact hz.2 ⟨s, ⟨hs.1, h⟩, rfl⟩
    · exact hno s ⟨hac.trans h, hs.2.trans_lt hdb⟩ ⟨hz.1, h0 s⟩
  have h1 : radialDomain W d = connectedComponentIn (D \ radialTip W '' Icc 0 d) 0 := (hg d).2.2.2.2.2
  have h2 : radialDomain W c = connectedComponentIn (D \ radialTip W '' Icc 0 c) 0 := (hg c).2.2.2.2.2
  exact N36_3.radialDomain_ne (hg c) (hg d) hcd (by rw [h1, h2, he])

theorem clock_le {v : ℝ} {k : Smp p} {r : Radial} (hG : (two p k).generated) (hg : ∀ t, diskGenerated r.W t) {T T' : ℝ≥0 → ℝ}
    (hT : Clock p v k r T) (hT' : Clock p v k r T') {t : ℝ≥0} (ht : 0 < t) : T' t ≤ T t := by
  by_contra h
  rw [not_le] at h
  set e := two p k
  have hηc : Continuous e.η := continuous_iff_continuousAt.2 fun x =>
    ((hG (x + 1)).2.2.1.continuousAt (Iic_mem_nhds (by linarith)))
  have cT : ∀ s : ℝ≥0, 0 < s → ContinuousAt T s := fun s hs => hT.1.continuousAt (Ioi_mem_nhds hs)
  have cT' : ∀ s : ℝ≥0, 0 < s → ContinuousAt T' s := fun s hs => hT'.1.continuousAt (Ioi_mem_nhds hs)
  -- the two clocks run along the same points
  have key : ∀ s : ℝ≥0, 0 < s → e.η (T' s) = e.η (T s) := fun s hs => by
    by_contra hne
    have h0 : ContinuousAt (fun x => e.η (T' x) - e.η (T x)) s :=
      (ContinuousAt.comp (g := e.η) hηc.continuousAt (cT' s hs)).sub (ContinuousAt.comp (g := e.η) hηc.continuousAt (cT s hs))
    have h1 : ∀ᶠ x in 𝓝 s, e.η (T' x) ≠ e.η (T x) := (h0.eventually_ne (sub_ne_zero.2 hne)).mono fun x hx => sub_ne_zero.1 hx
    obtain ⟨b, hb, hb'⟩ := (mem_nhdsGE_iff_exists_Ico_subset).1 (mem_nhdsWithin_of_mem_nhds h1)
    obtain ⟨x, hx, hxg⟩ := exists_good hg hb
    have hx0 : 0 < x := hs.trans hx.1
    exact hb' ⟨hx.1.le, hx.2⟩ ((hT'.2.2 x hx0 hxg).symm.trans (hT.2.2 x hx0 hxg))
  -- right after `t` the clock `T` is still below `T' t`
  obtain ⟨b, hb, hb'⟩ := (mem_nhdsGE_iff_exists_Ico_subset).1 (mem_nhdsWithin_of_mem_nhds ((cT t ht).eventually_lt continuousAt_const h))
  obtain ⟨s, hts, hsb⟩ := exists_between (show t < b from hb)
  have hs0 : 0 < s := ht.trans hts
  have hlt : T' t < T' s := hT'.2.1 ht hs0 hts
  have htr : e.trace (T' s) = e.trace (T' t) := by
    refine Subset.antisymm ?_ (insert_subset_insert (image_mono (Iic_subset_Iic.2 hlt.le)))
    rintro _ (rfl | ⟨x, hx, rfl⟩)
    · exact mem_insert _ _
    rcases le_or_gt x (T' t) with h1 | h1
    · exact mem_insert_of_mem _ ⟨x, h1, rfl⟩
    have hIcc : Icc t s ⊆ Ioi 0 := fun y hy => ht.trans_le hy.1
    obtain ⟨y, hy, rfl⟩ := intermediate_value_Icc hts.le (hT'.1.mono hIcc) ⟨h1.le, hx⟩
    have hy0 : 0 < y := hIcc hy
    exact mem_insert_of_mem _ ⟨T y, mem_Iic.2 (le_of_lt (show T y < T' t from hb' ⟨hy.1, hy.2.trans_lt hsb⟩)), (key y hy0).symm⟩
  have h2 := N26_1.reciprocalDisk_time_unique (mem_insert 0 _) ((hG (T' s)).2.2.2 _ le_rfl).2.1.1
    (htr ▸ ((hG (T' t)).2.2.2 _ le_rfl).2.1.1)
  exact hlt.ne' h2

/-- **`ClockStep`.** -/
theorem clockStep : ClockStep := by
  intro p hp v Y _ hY
  have hG : ∀ᵐ k ∂wpField (ps p).r, (two p k).generated := N79_1For.ae_two (Q := fun x => x.1.generated) hp (N40_2Rep.ae_generated (ps_good hp))
  filter_upwards [hY, hG] with k hk hk2 T T' hT hT' t ht
  exact le_antisymm (clock_le hk2 hk.gen hT' hT ht) (clock_le hk2 hk.gen hT hT' ht)

end IGBlueprint.Lib.N79_1Fsv
