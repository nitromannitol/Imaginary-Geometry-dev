import MoT.S06P2D

/-!
# P5a, part B: one path; the bands of successive trials (text §6.2, `09-marks.tex` lines 160 to 163, 176)

The area of the band `(1,2) × (0,π)` in front of a cut is the left area after two units less the left area after one unit; after
two units one is still before the next trial; the bands are disjoint, so their areas add up to at most the area of the block.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S06P5A

open Anc6 Sk06 S06P2

variable {γ : ℝ} {Ω : Type} {D : ℝ≥0 → Ω → ℝ} {S : ℕ → Ω → ℝ≥0} {H : ℝ≥0 → Ω → Fld quantumStrip} {pos : ℝ≥0 → Ω → ℝ} {ω : Ω}

theorem measurableSet_packBand : MeasurableSet packBand := by
  have h : packBand = points quantumStrip ∩ Complex.re ⁻¹' Ioo (1 : ℝ) 2 := by
    ext z; rw [S06O2.points_strip]; rfl
  rw [h]
  exact quantumStrip.isOpen.measurableSet.inter (Complex.measurable_re measurableSet_Ioo)

/-- The band in front of `s`: left area after two units less left area after one unit. -/
theorem band_eq (p : Path γ D S H pos ω) {s u v : ℝ≥0} (hu : Together D S ω s u) (hu' : pos u ω - pos s ω = 1)
    (hv : Together D S ω s v) (hv' : pos v ω - pos s ω = 2) :
    leftArea H γ u ω + qArea γ (H s ω) packBand = leftArea H γ v ω := by
  have hA := p.area s (tg_left hu).1 (tg_left hu).2
  rw [p.left_eq hu, p.left_eq hv, hu', hv', ← measure_inter_add_sdiff {z : ℂ | z.re < 2} (measurableSet_re_lt 1)]
  congr 1
  · congr 1; ext z; simp only [mem_inter_iff, mem_ofPred_eq]; constructor
    · intro h; exact ⟨by linarith, h⟩
    · exact fun h => h.2
  · refine le_antisymm (measure_mono fun z hz => ⟨hz.2.2, not_lt.2 hz.2.1.le⟩) ?_
    calc _ ≤ qArea γ (H s ω) (packBand ∪ ({z | z.re = 1} ∪ (points quantumStrip)ᶜ)) := measure_mono fun z hz => by
          by_cases h1 : z ∈ points quantumStrip
          · rcases (not_lt.1 hz.2 : (1 : ℝ) ≤ z.re).eq_or_lt with h2 | h2
            · exact Or.inr (Or.inl h2.symm)
            · exact Or.inl ⟨S06O2.points_strip ▸ h1, h2, hz.1⟩
          · exact Or.inr (Or.inr h1)
      _ ≤ _ := (measure_union_le _ _).trans (by
          rw [measure_union_null (hA.2.2 1) hA.1.1, add_zero])

/-- Two units after a cut one is still before any later cut which, if it is in the same gap, is three units away. -/
theorem lt_next (p : Path γ D S H pos ω) {s v t : ℝ≥0} (hv : Together D S ω s v) (hv' : pos v ω - pos s ω = 2)
    (hst : s < t) (h : Together D S ω s t → pos s ω + 3 ≤ pos t ω) : v < t := by
  obtain ⟨g, hg⟩ := p.exists_gap (tg_left hv).1 (tg_left hv).2
  have hvg := mem_gap g hg hv
  by_contra hn
  rw [not_lt] at hn
  have htg : t ∈ Ioo g.1.1 g.1.2 := ⟨hg.1.trans hst, hn.trans_lt hvg.2⟩
  have h1 := h (p.together g hg htg)
  have h2 := (p.cut g).2.1.monotoneOn htg hvg hn
  change pos t ω ≤ pos v ω at h2
  linarith

/-- **"Since the bands are disjoint."** -/
theorem sum_band (p : Path γ D S H pos ω) {n j : ℕ} {s : ℕ → ℝ≥0} (h0 : ∀ m < n, S 0 ω ≤ s m ∧ 0 < D (s m) ω) (h1 : ∀ m < n, s m < S j ω)
    (h2 : ∀ m k, m < k → k < n → Together D S ω (s m) (s k) → pos (s m) ω + 2 < pos (s k) ω) :
    ∑ m ∈ Finset.range n, qArea γ (H (s m) ω) packBand ≤ blockArea D S H γ j ω := by
  have key : ∀ g : Gap D S ω, ∑ m ∈ Finset.range n, (if s m ∈ Ioo g.1.1 g.1.2 then qArea γ (H (s m) ω) packBand else 0) ≤
      if g.1.2 ≤ S j ω then g.area γ H else 0 := fun g => by
    rw [← Finset.sum_filter]
    by_cases hg : g.1.2 ≤ S j ω
    · rw [ite_eq_left hg]
      have hm := mid_mem g
      let B : ℕ → Set ℂ := fun m => (fun z : ℂ => z - ((pos (s m) ω - pos g.mid ω : ℝ) : ℂ)) ⁻¹' packBand
      have hB : ∀ m, MeasurableSet (B m) := fun m => (by fun_prop : Measurable _) measurableSet_packBand
      have e : ∀ m ∈ (Finset.range n).filter (fun m => s m ∈ Ioo g.1.1 g.1.2), qArea γ (H (s m) ω) packBand = qArea γ (H g.mid ω) (B m) :=
        fun m hm' => by
          have h := p.together g hm (Finset.mem_filter.1 hm').2
          rw [p.chart _ _ h, qArea_slide _ (p.area _ (tg_left h).1 (tg_left h).2).1, Measure.map_apply (by fun_prop) measurableSet_packBand]
      have hre : ∀ m z, z ∈ B m → pos (s m) ω - pos g.mid ω + 1 < z.re ∧ z.re < pos (s m) ω - pos g.mid ω + 2 := fun m z hz => by
        have h3 := hz.2
        simp only [Complex.sub_re, Complex.ofReal_re, mem_Ioo] at h3
        constructor <;> linarith [h3.1, h3.2]
      have hlt : ∀ m ∈ (Finset.range n).filter (fun m => s m ∈ Ioo g.1.1 g.1.2), ∀ k ∈ (Finset.range n).filter (fun m => s m ∈ Ioo g.1.1 g.1.2),
          m < k → Disjoint (B m) (B k) := fun m hm' k hk hmk => by
        rw [Finset.mem_filter, Finset.mem_range] at hm' hk
        refine disjoint_left.2 fun z h3 h4 => ?_
        linarith [(hre m z h3).2, (hre k z h4).1, h2 m k hmk hk.1 (p.together g hm'.2 hk.2)]
      rw [Finset.sum_congr rfl e, ← measure_biUnion_finset (fun m hm' k hk hne => ?_) fun m _ => hB m]
      · exact measure_mono (subset_univ _)
      · rcases lt_or_gt_of_ne hne with h | h
        · exact hlt m hm' k hk h
        · exact (hlt k hk m hm' h).symm
    · rw [ite_eq_right hg, Finset.filter_eq_empty_iff.2 fun m hm' h => hg (p.gap_end g h (h1 m (Finset.mem_range.1 hm'))), Finset.sum_empty]
  calc _ ≤ ∑ m ∈ Finset.range n, ∑' g : Gap D S ω, (if s m ∈ Ioo g.1.1 g.1.2 then qArea γ (H (s m) ω) packBand else 0) :=
        Finset.sum_le_sum fun m hm => by
          obtain ⟨g, hg⟩ := p.exists_gap (h0 m (Finset.mem_range.1 hm)).1 (h0 m (Finset.mem_range.1 hm)).2
          refine le_trans ?_ (ENNReal.le_tsum g)
          rw [ite_eq_left hg]
    _ = ∑' g : Gap D S ω, ∑ m ∈ Finset.range n, (if s m ∈ Ioo g.1.1 g.1.2 then qArea γ (H (s m) ω) packBand else 0) :=
        (Summable.tsum_finsetSum fun _ _ => ENNReal.summable).symm
    _ ≤ _ := ENNReal.tsum_le_tsum key

end MoT.S06P5A
