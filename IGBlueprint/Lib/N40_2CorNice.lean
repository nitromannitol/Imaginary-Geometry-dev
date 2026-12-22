import IGBlueprint.Lib.N40_2CorEvent
import IGBlueprint.Lib.N40_2CorInj
import IGBlueprint.Lib.N28_1FinRadGood

/-!
# Node 40.2, corrected form: the contact rule along the whole path of a strict word

`Nice W X`: every restart of `W` is generated, `X` solves the force equation, and the contact rule holds.
`ae_nice`: the paths of a strict word are nice with the gap of the source.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_2Cor
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N23_1 RadSew IGBlueprint.Lib.N23_1Fin
open IGBlueprint.Lib.N28_1Fin IGBlueprint.Lib.N21_1Pair IGBlueprint.Lib.N24_2Fin

structure Nice (W X : Angle) : Prop where
  gen : AllGen W
  force : ForceEq W X
  past : PastRule W X
  next : NextRule W X

variable {q μ : ℝ} {j : ℕ} {a : CircleWord} {r : Radial}

theorem pre_cut (r : Radial) (a : CircleWord) (t : ℝ≥0) (n : ℕ) : pre (r.atCut a t) n = pre a n := by
  unfold pre
  refine (Fintype.sum_equiv (cutLabel r a t) _ _ fun i => ?_).symm
  rw [cutLabel_ρ, cutLabel_val]

theorem suf_cut (r : Radial) (a : CircleWord) (t : ℝ≥0) (n : ℕ) : suf (r.atCut a t) n = suf a n := by
  unfold suf
  refine (Fintype.sum_equiv (cutLabel r a t) _ _ fun i => ?_).symm
  rw [cutLabel_ρ, cutLabel_val]

/-- Strict words stay strict at every cut. -/
theorem Strict.cut (h : Strict q j a) {t : ℝ≥0} (ho : (r.atCut a t).ordered) : Strict q j (r.atCut a t) where
  ord := ho
  lt := by rw [cutWord_length]; exact h.lt
  pre n := by rw [pre_cut]; exact h.pre n
  suf n := by rw [suf_cut]; exact h.suf n
  npre n hn := by rw [pre_cut]; exact h.npre n hn
  nsuf n hn := by rw [suf_cut]; exact h.nsuf n hn

/-- A measurable event which holds for every word of a class holds for the rest at a fixed time, if the
cut words stay in the class. -/
theorem ae_rest (hq : 0 < q) (ha : a.legal) {S : Set Radial} (hS : MeasurableSet S) {C : CircleWord → Prop}
    (hC : ∀ᵐ r ∂radial q μ a, ∀ t, C (r.atCut a t)) (hP : ∀ b, C b → ∀ᵐ r ∂radial q μ b, r ∈ S) (t : ℝ≥0) :
    ∀ᵐ r ∂radial q μ a, r.rest t ∈ S := by
  obtain ⟨ε, hε, hcl⟩ := N35_2Fin.exists_cls ha
  have hlife : ∀ᵐ r ∂radial q μ a, r.life = ⊤ := (ae_rg (μ := μ) hq hε hcl).mono fun r h => h.good.life
  have hν : (radial q μ a).restrict {r | (t:ℝ≥0∞) < r.life} = radial q μ a :=
    Measure.restrict_eq_self_of_ae_mem (hlife.mono fun r h => by
      change (t:ℝ≥0∞) < r.life
      rw [h]; exact ENNReal.coe_lt_top)
  have hGiven := radialMarkov_given_all (μ := μ) hq ha.1 (fun _ => t) (N21_2Fin.recordStop_const t)
  have he := hGiven.2.2.2.2 univ Sᶜ MeasurableSet.univ hS.compl
  simp only [mem_univ, true_and, preimage_univ, Measure.restrict_univ, Radial.record] at he
  rw [hν] at he
  rw [ae_iff]
  change (radial q μ a) {r | r.rest t ∈ Sᶜ} = 0
  rw [he, lintegral_congr_ae (g := fun _ => 0), lintegral_zero]
  filter_upwards [hC] with r hr
  exact ae_iff.1 (hP _ (hr t))

/-- The events at rational cuts give the contact rule. -/
theorem contact_of_events {X : Angle} (hA : AllGen r.W) {c : ℝ} (hX : ∀ t, X t = r.V j t + c - r.W t)
    (h : ∀ s : ℚ, r.rest (s : ℝ).toNNReal ∈ WinEvent j c) : ContactRule r.W X := by
  intro t₀ ε hε
  have huc := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t₀+1)).uniformContinuousOn_of_continuous hA.cont.continuousOn
  obtain ⟨δ, hδ, hδc⟩ := Metric.uniformContinuousOn_iff.1 huc (1/128) (by norm_num)
  let τ : ℝ := min (δ/2) (1/131072)
  have hτ0 : 0 < τ := lt_min (half_pos hδ) (by norm_num)
  have hτδ : τ < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hτκ : τ ≤ 1/131072 := min_le_right _ _
  obtain ⟨s, hsq, hst, hsε, hsτ⟩ : ∃ s : ℚ, 0 ≤ s ∧ ((s = 0 ∧ t₀ = 0) ∨ (s : ℝ) < t₀) ∧ (t₀ : ℝ)-ε < s ∧
      (t₀ : ℝ) < s+τ := by
    by_cases ht : t₀ = 0
    · exact ⟨0, le_rfl, Or.inl ⟨rfl, ht⟩, by rw [ht]; simpa using hε, by rw [ht]; simpa using hτ0⟩
    · have ht' : (0 : ℝ) < t₀ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht)
      obtain ⟨s, hs1, hs2⟩ := exists_rat_btwn (show max 0 (max ((t₀ : ℝ)-ε) (t₀-τ)) < (t₀ : ℝ) from
        max_lt ht' (max_lt (by linarith) (by linarith)))
      have h0 := (le_max_left _ _).trans_lt hs1
      have h1 := ((le_max_left _ _).trans (le_max_right 0 _)).trans_lt hs1
      have h2 := ((le_max_right _ _).trans (le_max_right 0 _)).trans_lt hs1
      exact ⟨s, by exact_mod_cast h0.le, Or.inr hs2, h1, by linarith⟩
  have hs0 : (0 : ℝ) ≤ s := by exact_mod_cast hsq
  let s' := (s : ℝ).toNNReal
  have hs' : (s' : ℝ) = s := Real.coe_toNNReal _ hs0
  have hst' : s' ≤ t₀ := by
    rw [← NNReal.coe_le_coe, hs']
    rcases hst with h | h
    · rw [h.1, h.2]; simp
    · exact h.le
  obtain ⟨d, hd1, hd2⟩ := exists_rat_btwn (show max 0 ((t₀ : ℝ)-s) < τ from max_lt hτ0 (by linarith))
  have hd0 : (0 : ℝ) < d := (le_max_left _ _).trans_lt hd1
  have hdt := (le_max_right 0 _).trans_lt hd1
  have hdc : ((d : ℝ).toNNReal : ℝ) = d := Real.coe_toNNReal _ hd0.le
  have hAr : AllGen (r.rest s').W := N28_1Fin.allGen_shift hA s'
  have hosc : ∀ u ≤ (d : ℝ).toNNReal, |(r.rest s').W u - (r.rest s').W 0| ≤ 1/128 := by
    intro u hu
    have hu' : (u : ℝ) ≤ d := by rw [← hdc]; exact NNReal.coe_le_coe.2 hu
    have hu1 : u ≤ 1 := NNReal.coe_le_coe.1 (by rw [NNReal.coe_one]; linarith)
    have h := hδc (s'+u) ⟨zero_le, add_le_add hst' hu1⟩ s' ⟨zero_le, hst'.trans (by simp)⟩ (by
      rw [NNReal.dist_eq, NNReal.coe_add, add_sub_cancel_left, abs_of_nonneg u.coe_nonneg]
      linarith)
    rw [Real.dist_eq] at h
    simpa only [Radial.rest, add_zero] using h.le
  have hR := rule_of_mem (X := fun t => X (s'+t)) hAr (by simpa only [Radial.rest] using hX (s'+0)) (h s)
    (by exact_mod_cast hd0) (by linarith) hosc
  refine ⟨s', (d : ℝ).toNNReal, ?_, by rw [hs']; exact hsε, ?_, ?_⟩
  · rcases hst with h | h
    · left
      refine ⟨?_, h.2⟩
      change ((s : ℚ) : ℝ).toNNReal = 0
      rw [h.1]; simp
    · right
      rw [← NNReal.coe_lt_coe, hs']; exact h
  · rw [← NNReal.coe_lt_coe, NNReal.coe_add, hs', hdc]; linarith
  · unfold WindowRule at hR ⊢
    rw [N23_1Fin.shiftW_zero] at hR
    simp only [add_zero, Radial.rest] at hR
    exact hR

/-- **The paths of a strict word are nice.** -/
theorem ae_nice (hq : ordinary q) (h : Strict q j a) (μ : ℝ) :
    ∀ᵐ r ∂radial q μ a, Nice r.W (r.gap a ⟨j, h.lt⟩) := by
  obtain ⟨ε, hε, hcl⟩ := N35_2Fin.exists_cls h.legal
  have hC : ∀ᵐ r ∂radial q μ a, ∀ t, Strict q j (r.atCut a t) ∧
      ∀ hl : j < (r.atCut a t).data.length, (r.atCut a t).offset ⟨j, hl⟩ = a.offset ⟨j, h.lt⟩ := by
    filter_upwards [ae_rg (μ := μ) hq.1 hε hcl] with r hr t
    exact ⟨h.cut (hr.good.cut t).ord, fun hl => cutLabel_offset r a t ⟨j, h.lt⟩⟩
  have hgen : ∀ b : CircleWord, b.legal → ∀ᵐ r ∂radial q μ b, AllGen r.W := by
    intro b hb
    obtain ⟨ε', hε', hcl'⟩ := N35_2Fin.exists_cls hb
    filter_upwards [ae_rg (μ := μ) hq.1 hε' hcl', ae_radialValidityEvent (μ := μ) hq.1 hb.1] with r h1 h2
    exact allGen_of_event h1.good.life ⟨h1.good.contW, h1.good.contV⟩ h2
  have hev : ∀ᵐ r ∂radial q μ a, ∀ s : ℚ, r.rest (s : ℝ).toNNReal ∈ WinEvent j (a.offset ⟨j, h.lt⟩) := by
    refine ae_all_iff.2 fun s => ae_rest (C := fun b => Strict q j b ∧
      ∀ hl : j < b.data.length, b.offset ⟨j, hl⟩ = a.offset ⟨j, h.lt⟩) hq.1 h.legal
      (measurableSet_winEvent _ _) hC ?_ _
    rintro b ⟨hb, hoff⟩
    obtain ⟨ε', hε', hcl'⟩ := N35_2Fin.exists_cls hb.legal
    filter_upwards [hgen b hb.legal, ae_short hq hb μ] with r h1 h2
    exact mem_winEvent (X := r.gap b ⟨j, hb.lt⟩) h1 (by unfold Radial.gap; rw [hoff hb.lt]) h2
  filter_upwards [ae_rg (μ := μ) hq.1 hε hcl, hgen a h.legal, hev] with r h1 h2 h3
  have hrule := contact_of_events (X := r.gap a ⟨j, h.lt⟩) h2 (c := a.offset ⟨j, h.lt⟩) (fun t => rfl) h3
  obtain ⟨B, -, -, hrun, hW⟩ := h1.good.run
  refine ⟨h2, ⟨hrun.cont _, hrun.mem _, hrun.nc _, fun t => ?_⟩, past_of_contact hrule, next_of_contact hrule⟩
  have e1 := hrun.eq ⟨j, h.lt⟩ t
  have e2 := hW t
  have e3 : ∑ i, a.ρ i / 2 * cotInt (r.gap a i) t = (∑ i, a.ρ i * cotInt (r.gap a i) t) / 2 := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [e3] at e1
  linarith

end IGBlueprint.Lib.N40_2Cor
