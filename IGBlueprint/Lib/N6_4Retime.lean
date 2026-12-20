import IGBlueprint.Lib.N3_2Subcurve
import IGBlueprint.Lib.N4_5B
import IGBlueprint.Lib.N7_1Curve

/-! Node 6.4: equal parts of two simple curves have increasing corresponding
times. The holder times of two chords with the same end arcs are compared
through this correspondence. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N6_4
open IGBlueprint IGBlueprint.Lib

local notation "I" => unitInterval

/-- A simple curve is determined by its trace and its two ends. -/
theorem eq_of_trace {z z' : Curve} (hz : z.Simple) (hz' : z'.Simple) (ht : z.trace = z'.trace)
    (h0 : z.start = z'.start) (h1 : z.finish = z'.finish) : z = z' := by
  have e := N7_1C.ofRaw_eq_of_range (N7_1C.injective_rep hz) (N7_1C.injective_rep hz')
    (by rw [← N7_1C.trace_eq_range, ← N7_1C.trace_eq_range]; exact ht)
    (by rw [N7_1C.rep_zero, N7_1C.rep_zero]; exact h0)
    (by rw [N7_1C.rep_one, N7_1C.rep_one]; exact h1)
  rwa [N17_2Chart.ofRaw_rep, N17_2Chart.ofRaw_rep] at e

/-- The continuous injective parameter change of an arc inside a simple trace. -/
theorem subarc_param {p l : RawCurve} (hp : Function.Injective p) (hl : Function.Injective l)
    (ha : range p ⊆ range l) :
    ∃ f : I → I, Continuous f ∧ Function.Injective f ∧ ∀ t, l (f t) = p t := by
  choose f hf using fun t => ha (mem_range_self t)
  have he : l ∘ f = p := funext hf
  refine ⟨f, ?_, fun u v e => hp (by rw [← hf, ← hf, e]), hf⟩
  rw [(l.continuous.isClosedEmbedding hl).isEmbedding.continuous_iff, he]
  exact p.continuous

/-- The canonical parameter of a part of a simple curve, read in the times of the curve. -/
theorem part_param {c : Curve} (hc : c.Simple) {s₁ s₂ : ℝ} (h₁ : 0 ≤ s₁) (hs : s₁ < s₂)
    (h₂ : s₂ ≤ 1) :
    ∃ f : I → I, StrictMono f ∧ Continuous f ∧ (f 0 : ℝ) = s₁ ∧ (f 1 : ℝ) = s₂ ∧
      ∀ t, c.rep (f t) = (c.part s₁ s₂).rep t := by
  have hz := N4_5B.simple_part hc h₁ hs h₂
  have hsub : range (c.part s₁ s₂).rep ⊆ range c.rep := by
    rw [← N7_1C.trace_eq_range, ← N7_1C.trace_eq_range, N15_1.trace_part c h₁ hs.le h₂]
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨t, ⟨h₁.trans ht.1, ht.2.trans h₂⟩, rfl⟩
  obtain ⟨f, hfc, hfi, hf⟩ :=
    subarc_param (N7_1C.injective_rep hz) (N7_1C.injective_rep hc) hsub
  have h0 : (f 0 : ℝ) = s₁ := by
    have e : c.rep (f 0) = c.rep ⟨s₁, h₁, hs.le.trans h₂⟩ := by
      rw [hf, N7_1C.rep_zero, ← N1_2.run_eq_rep]
      exact N1_1J.part_start c s₁ s₂
    exact congrArg Subtype.val (N7_1C.injective_rep hc e)
  have h1 : (f 1 : ℝ) = s₂ := by
    have e : c.rep (f 1) = c.rep ⟨s₂, h₁.trans hs.le, h₂⟩ := by
      rw [hf, N7_1C.rep_one, ← N1_2.run_eq_rep]
      exact N1_1J.part_finish c s₁ s₂
    exact congrArg Subtype.val (N7_1C.injective_rep hc e)
  have hle : f 0 ≤ f 1 := by
    show (f 0 : ℝ) ≤ (f 1 : ℝ)
    rw [h0, h1]
    exact hs.le
  exact ⟨f, hfc.strictMono_of_inj_boundedOrder hle hfi, hfc, h0, h1, hf⟩

/-- **Increasing corresponding times.** Equal parts of two simple curves
correspond through a strictly increasing bijection of their time intervals. -/
theorem retime {c d : Curve} (hc : c.Simple) (hd : d.Simple) {s₁ s₂ t₁ t₂ : ℝ}
    (hs₁ : 0 ≤ s₁) (hs : s₁ < s₂) (hs₂ : s₂ ≤ 1) (ht₁ : 0 ≤ t₁) (ht : t₁ < t₂) (ht₂ : t₂ ≤ 1)
    (he : c.part s₁ s₂ = d.part t₁ t₂) :
    ∃ φ : ℝ → ℝ, StrictMonoOn φ (Icc s₁ s₂) ∧ MapsTo φ (Icc s₁ s₂) (Icc t₁ t₂) ∧
      SurjOn φ (Icc s₁ s₂) (Icc t₁ t₂) ∧ φ s₁ = t₁ ∧ φ s₂ = t₂ ∧
      ∀ σ ∈ Icc s₁ s₂, d.run (φ σ) = c.run σ := by
  obtain ⟨f, hfm, hfc, hf0, hf1, hf⟩ := part_param hc hs₁ hs hs₂
  obtain ⟨g, hgm, hgc, hg0, hg1, hg⟩ := part_param hd ht₁ ht ht₂
  have hrange : ∀ {F : I → I}, StrictMono F → Continuous F → ∀ {x y : ℝ}, (F 0 : ℝ) = x →
      (F 1 : ℝ) = y → ∀ σ ∈ Icc x y, ∃ r : I, (F r : ℝ) = σ := by
    intro F hFm hFc x y hx hy σ hσ
    have hσI : σ ∈ I := ⟨le_trans (by rw [← hx]; exact (F 0).2.1) hσ.1,
      le_trans hσ.2 (by rw [← hy]; exact (F 1).2.2)⟩
    have hmem : (⟨σ, hσI⟩ : I) ∈ range F := by
      rw [N3_2.arc_range hFc hFm.injective, uIcc_of_le (hFm.monotone unitInterval.nonneg')]
      exact ⟨show (F 0 : ℝ) ≤ σ by rw [hx]; exact hσ.1,
        show σ ≤ (F 1 : ℝ) by rw [hy]; exact hσ.2⟩
    obtain ⟨r, hr⟩ := hmem
    exact ⟨r, congrArg Subtype.val hr⟩
  have hfr := hrange hfm hfc hf0 hf1
  have hgr := hrange hgm hgc hg0 hg1
  have hfI : ∀ q : I, (f q : ℝ) ∈ Icc s₁ s₂ := fun q =>
    ⟨by rw [← hf0]; exact (hfm.monotone unitInterval.nonneg' : f 0 ≤ f q),
      by rw [← hf1]; exact (hfm.monotone unitInterval.le_one' : f q ≤ f 1)⟩
  have hgI : ∀ q : I, (g q : ℝ) ∈ Icc t₁ t₂ := fun q =>
    ⟨by rw [← hg0]; exact (hgm.monotone unitInterval.nonneg' : g 0 ≤ g q),
      by rw [← hg1]; exact (hgm.monotone unitInterval.le_one' : g q ≤ g 1)⟩
  have hfr' : ∀ σ : ℝ, ∃ q : I, σ ∈ Icc s₁ s₂ → (f q : ℝ) = σ := by
    intro σ
    by_cases h : σ ∈ Icc s₁ s₂
    · obtain ⟨q, hq⟩ := hfr σ h
      exact ⟨q, fun _ => hq⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose r hr using hfr'
  have hrf : ∀ q : I, r (f q) = q := fun q =>
    hfm.injective (Subtype.ext (hr _ (hfI q)))
  have hrm : StrictMonoOn r (Icc s₁ s₂) := by
    intro x hx y hy hxy
    refine lt_of_not_ge fun h => ?_
    have h' : (f (r y) : ℝ) ≤ (f (r x) : ℝ) := hfm.monotone h
    rw [hr x hx, hr y hy] at h'
    exact absurd hxy (not_lt.2 h')
  have hr0 : r s₁ = 0 := hfm.injective (Subtype.ext ((hr s₁ ⟨le_rfl, hs.le⟩).trans hf0.symm))
  have hr1 : r s₂ = 1 := hfm.injective (Subtype.ext ((hr s₂ ⟨hs.le, le_rfl⟩).trans hf1.symm))
  refine ⟨fun σ => (g (r σ) : ℝ), fun x hx y hy hxy => (hgm (hrm hx hy hxy) : g (r x) < g (r y)),
    fun σ _ => hgI (r σ), ?_, ?_, ?_, ?_⟩
  · intro τ hτ
    obtain ⟨q, hq⟩ := hgr τ hτ
    refine ⟨f q, hfI q, ?_⟩
    show (g (r (f q)) : ℝ) = τ
    rw [hrf, hq]
  · show (g (r s₁) : ℝ) = t₁
    rw [hr0, hg0]
  · show (g (r s₂) : ℝ) = t₂
    rw [hr1, hg1]
  · intro σ hσ
    show d.run (g (r σ) : ℝ) = c.run σ
    rw [N1_2.run_eq_rep, hg, ← he, ← hf, ← N1_2.run_eq_rep, hr σ hσ]

/-- Corresponding subparts of equal parts are equal. -/
theorem retime_part {c d : Curve} (hc : c.Simple) (hd : d.Simple) {s₁ s₂ t₁ t₂ : ℝ}
    {φ : ℝ → ℝ} (hm : StrictMonoOn φ (Icc s₁ s₂)) (hmaps : MapsTo φ (Icc s₁ s₂) (Icc t₁ t₂))
    (hsurj : SurjOn φ (Icc s₁ s₂) (Icc t₁ t₂)) (ht₁ : 0 ≤ t₁) (ht₂ : t₂ ≤ 1)
    (hs₁ : 0 ≤ s₁) (hs₂ : s₂ ≤ 1)
    (hrun : ∀ σ ∈ Icc s₁ s₂, d.run (φ σ) = c.run σ) {x y : ℝ} (hx : s₁ ≤ x) (hxy : x < y)
    (hy : y ≤ s₂) :
    d.part (φ x) (φ y) = c.part x y ∧ c.run '' Icc x y = d.run '' Icc (φ x) (φ y) := by
  have hxI : x ∈ Icc s₁ s₂ := ⟨hx, hxy.le.trans hy⟩
  have hyI : y ∈ Icc s₁ s₂ := ⟨hx.trans hxy.le, hy⟩
  have hφ : φ x < φ y := hm hxI hyI hxy
  have hφx := hmaps hxI
  have hφy := hmaps hyI
  have htr : c.run '' Icc x y = d.run '' Icc (φ x) (φ y) := by
    apply Subset.antisymm
    · rintro _ ⟨σ, hσ, rfl⟩
      have hσI : σ ∈ Icc s₁ s₂ := ⟨hx.trans hσ.1, hσ.2.trans hy⟩
      exact ⟨φ σ, ⟨hm.monotoneOn hxI hσI hσ.1, hm.monotoneOn hσI hyI hσ.2⟩, hrun σ hσI⟩
    · rintro _ ⟨τ, hτ, rfl⟩
      obtain ⟨σ, hσI, rfl⟩ := hsurj ⟨hφx.1.trans hτ.1, hτ.2.trans hφy.2⟩
      refine ⟨σ, ⟨?_, ?_⟩, (hrun σ hσI).symm⟩
      · exact (hm.le_iff_le hxI hσI).1 hτ.1
      · exact (hm.le_iff_le hσI hyI).1 hτ.2
  refine ⟨eq_of_trace (N4_5B.simple_part hd (ht₁.trans hφx.1) hφ (hφy.2.trans ht₂))
    (N4_5B.simple_part hc (hs₁.trans hx) hxy (hy.trans hs₂)) ?_ ?_ ?_, htr⟩
  · rw [N15_1.trace_part d (ht₁.trans hφx.1) hφ.le (hφy.2.trans ht₂),
      N15_1.trace_part c (hs₁.trans hx) hxy.le (hy.trans hs₂), htr]
  · rw [N1_1J.part_start, N1_1J.part_start, hrun x hxI]
  · rw [N1_1J.part_finish, N1_1J.part_finish, hrun y hyI]

end IGBlueprint.Lib.N6_4
