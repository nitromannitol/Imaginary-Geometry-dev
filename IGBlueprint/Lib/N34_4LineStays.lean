import IGBlueprint.Lib.N34_4NoCross
import IGBlueprint.Lib.N28_4NoSplit
import IGBlueprint.Lib.N28_4TwoSeedDefs
import IGBlueprint.Lib.N29_1Y
import IGBlueprint.Lib.N29_1Z

/-! A logarithmic line which obeys the contact rule against a proper wall, with a height
difference in `π χ ℤ`, and which starts on one side of the wall, stays in the closure of that
side. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_4 (Tame MeetRuleAt)
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet SidePair StraightChart)

private theorem side_closure {f : ℝ → ℂ} (hf : ProperLine f) {S S' : Set ℂ}
    (hS : SidePair f S S') :
    closure S ∩ S' = ∅ ∧ closure S' ∩ S = ∅ ∧ range f ⊆ closure S ∧ range f ⊆ closure S' := by
  obtain ⟨hSo, hSo', hd, -⟩ := hS.props hf
  have h1 := hf.subset_closure_sides
  have hr : range f ⊆ closure S ∧ range f ⊆ closure S' := by
    rcases hS with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨h1.trans inter_subset_left, h1.trans inter_subset_right⟩
    · exact ⟨h1.trans inter_subset_right, h1.trans inter_subset_left⟩
  exact ⟨((hd.closure_left hSo').inter_eq), ((hd.symm.closure_left hSo).inter_eq), hr.1, hr.2⟩

/-- A point of both closed sides is on the line. -/
private theorem mem_range_of_closures {f : ℝ → ℂ} (hf : ProperLine f) {S S' : Set ℂ}
    (hS : SidePair f S S') {w : ℂ} (h : w ∈ closure S) (h' : w ∈ closure S') : w ∈ range f := by
  by_contra hw
  obtain ⟨-, -, -, hcov⟩ := hS.props hf
  obtain ⟨h1, h2, -⟩ := side_closure hf hS
  have : w ∈ S ∪ S' := by rw [hcov]; exact hw
  rcases this with hm | hm
  · exact (eq_empty_iff_forall_notMem.1 h2 w) ⟨h', hm⟩
  · exact (eq_empty_iff_forall_notMem.1 h1 w) ⟨h, hm⟩

/-- The parameter of a point of a proper line depends continuously on the point. -/
private theorem param_tendsto {f : ℝ → ℂ} (hf : ProperLine f) {α : Type*} {l : Filter α}
    {q : α → ℝ} {s : ℝ} (h : Tendsto (fun x => f (q x)) l (𝓝 (f s))) : Tendsto q l (𝓝 s) := by
  rw [Metric.tendsto_nhds]
  intro d hd
  obtain ⟨δ, hδ, hsep⟩ := N29_1.ProperLine.exists_sep hf s hd
  filter_upwards [Metric.tendsto_nhds.1 h δ hδ] with x hx
  rw [Real.dist_eq]
  by_contra hc
  have := hsep (q x) (not_lt.1 hc)
  rw [dist_eq_norm] at hx
  linarith

theorem line_stays {f β : ℝ → ℂ} (hf : ProperLine f) (hβ : Continuous β) (a b : Passage) (z : ℂ)
    (ha : a.pos = fun u => Complex.exp (f u) + z) (hb : b.pos = fun v => Complex.exp (β v) + z)
    {k : ℝ} (hk : flowing k) (hrule : MeetRuleAt k a b)
    (hoff : ∃ n : ℤ, b.offset - a.offset = n * (π * chi k)) {S S' : Set ℂ}
    (hS : SidePair f S S') (h0 : ∀ᶠ v in atBot, β v ∈ S) : ∀ v, β v ∈ closure S := by
  by_contra hcon
  push Not at hcon
  obtain ⟨v₁, hv₁⟩ := hcon
  set G := {r : ℝ | ∀ v ≤ r, β v ∈ closure S} with hG
  have hGne : G.Nonempty := by
    obtain ⟨V, hV⟩ := eventually_atBot.1 h0
    exact ⟨V, fun v hv => subset_closure (hV v hv)⟩
  have hGbdd : BddAbove G := ⟨v₁, fun r hr => le_of_not_gt fun h => hv₁ (hr v₁ h.le)⟩
  set T := sSup G with hT
  have hlt : ∀ v < T, β v ∈ closure S := by
    intro v hv
    obtain ⟨r, hr, hvr⟩ := exists_lt_of_lt_csSup hGne hv
    exact hr v hvr.le
  have hTmem : β T ∈ closure S := by
    have hc : IsClosed (β ⁻¹' closure S) := isClosed_closure.preimage hβ
    have : closure (Iio T) ⊆ β ⁻¹' closure S := hc.closure_subset_iff.2 hlt
    rw [closure_Iio] at this
    exact this self_mem_Iic
  have hext : ∀ δ > 0, ¬ ∀ v ∈ Icc T (T + δ), β v ∈ closure S := by
    intro δ hδ h
    have : T + δ ∈ G := by
      intro v hv
      rcases lt_or_ge v T with h1 | h1
      · exact hlt v h1
      · exact h v ⟨h1, hv⟩
    have := le_csSup hGbdd this
    rw [← hT] at this
    linarith
  have hext' : ¬ ∀ᶠ v in 𝓝 T, β v ∈ closure S := by
    intro h
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 h
    refine hext (δ / 2) (half_pos hδ) fun v hv => hball ?_
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
  obtain ⟨hSo, hSo', -, hcov⟩ := hS.props hf
  obtain ⟨hcS, hcS', hrS, hrS'⟩ := side_closure hf hS
  have hTr : β T ∈ range f := by
    by_contra hw
    have : β T ∈ S ∪ S' := by rw [hcov]; exact hw
    rcases this with hm | hm
    · have h1 : ∀ᶠ v in 𝓝 T, β v ∈ S := hβ.continuousAt.preimage_mem_nhds (hSo.mem_nhds hm)
      exact hext' (h1.mono fun v hv => subset_closure hv)
    · exact (eq_empty_iff_forall_notMem.1 hcS _) ⟨hTmem, hm⟩
  obtain ⟨s, hs⟩ := hTr
  have hmeet : a.pos s = b.pos T := by rw [ha, hb]; simp only [hs]
  obtain ⟨A, B, hA, hB, hAp, hBp, ⟨j, hj⟩, hin, hrl⟩ := hrule s T hmeet
  by_cases hm : A.matchedOut B k s T
  · obtain ⟨u, -, v, -, hsu, hTv, hag⟩ := hm
    obtain ⟨-, ψ, -, hψc, hψ0, -, heq⟩ := N28_4.match_of_piece hB hA hTv hsu hag.1.symm
    have hfψ : ContinuousOn (fun r => f (ψ r)) (Icc T v) := hf.cont.comp_continuousOn hψc
    have hmemT : T ∈ Icc T v := left_mem_Icc.2 hTv.le
    have h1 : ∀ᶠ r in 𝓝[Icc T v] T, β r ∈ ball (β T) 1 :=
      nhdsWithin_le_nhds (hβ.continuousAt.preimage_mem_nhds (ball_mem_nhds _ one_pos))
    have h2 : ∀ᶠ r in 𝓝[Icc T v] T, f (ψ r) ∈ ball (β T) 1 := by
      have h3 := (hfψ T hmemT).preimage_mem_nhdsWithin (ball_mem_nhds (f (ψ T)) one_pos)
      rw [hψ0, hs] at h3
      exact h3
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 (h1.and h2)
    set δ' := min (δ / 2) (v - T) with hδ'
    have hδ'0 : 0 < δ' := lt_min (half_pos hδ) (by linarith)
    refine hext δ' hδ'0 fun r hr => ?_
    have hrv : r ∈ Icc T v := ⟨hr.1, hr.2.trans (by linarith [min_le_right (δ / 2) (v - T)])⟩
    have hrb : r ∈ ball T δ := by
      rw [mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hr.1], by linarith [hr.2, min_le_left (δ / 2) (v - T)]⟩
    obtain ⟨hb1, hb2⟩ := hball ⟨hrb, hrv⟩
    have he : Complex.exp (f (ψ r)) = Complex.exp (β r) := by
      have := heq hrv
      simp only [Function.comp, hAp, hBp, ha, hb] at this
      exact add_right_cancel this
    have := N29_1.exp_injOn_ball (β T) hb2 hb1 he
    exact hrS ⟨ψ r, this⟩
  · have hns : ¬ A.sameIn B s T := fun h => hm (hin h).2
    have hr := hrl hns
    obtain ⟨e, d, hsig⟩ := hr.1
    obtain ⟨-, -, hcr, hmt, hos⟩ := hr.2.1 e d hsig
    have hoff' : ∃ n : ℤ, B.offset - A.offset = n * (π * chi k) := by
      obtain ⟨n, hn⟩ := hoff
      refine ⟨n + 2 * j, ?_⟩
      rw [hj, hn]
      unfold period
      push_cast
      ring
    obtain ⟨n, hn⟩ := hoff'
    have hpos : 0 < e.sign * d := by
      rcases lt_trichotomy (e.sign * d) 0 with h | h | h
      · exact absurd (hcr.1 h) (no_crossing_of_rule hk hr hn e)
      · exact absurd (hmt.1 h) hm
      · exact h
    obtain ⟨⟨-, F, hF, hon⟩, N, hN, V, hV, hnc⟩ := hos.1 hpos
    have hF' : F.straight (({ I := univ, pos := f, arg := fun _ _ => 0, offset := 0 } :
        Passage).project z) s := by
      have hp : (({ I := univ, pos := f, arg := fun _ _ => 0, offset := 0 } :
          Passage).project z).pos = A.pos := by
        rw [hAp, ha]; rfl
      unfold Flattening.straight at hF ⊢
      rw [hp]
      exact hF
    have hchart := N29_1.projectStraightChart hF'
    obtain ⟨W, hW, Sp, Sm, hpair, hW'⟩ := N29_1.two_sided hf hchart
    have hWT : ∀ᶠ u in 𝓝 T, β u ∈ W := by
      rw [show f s = β T from hs] at hW
      exact hβ.continuousAt.preimage_mem_nhds hW
    have hheight : ∀ u, F.height e B u = -e.sign * (F.F (Complex.exp (β u) + z)).im := by
      intro u
      unfold Flattening.height
      rw [hBp, hb]
    have hside : ∃ S₀ S₁, SidePair f S₀ S₁ ∧ ∀ᶠ u in 𝓝 T, β u ∈ closure S₀ := by
      have hcases : e.sign = 1 ∨ e.sign = -1 := by
        cases e <;> simp [Side.sign, Side.select]
      have hrp := side_closure hf hpair
      rcases hcases with h | h
      · refine ⟨Sm, Sp, ?_, ?_⟩
        · rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inr ⟨h2, h1⟩
          · exact Or.inl ⟨h2, h1⟩
        · filter_upwards [hWT, hon] with u hu hh
          rw [hheight, h] at hh
          obtain ⟨-, hneg, hzero⟩ := hW' _ hu
          rcases lt_or_eq_of_le (show (F.F (Complex.exp (β u) + z)).im ≤ 0 by linarith)
            with h3 | h3
          · exact subset_closure (hneg h3)
          · exact hrp.2.2.2 (hzero h3)
      · refine ⟨Sp, Sm, hpair, ?_⟩
        filter_upwards [hWT, hon] with u hu hh
        rw [hheight, h] at hh
        obtain ⟨hp', -, hzero⟩ := hW' _ hu
        rcases lt_or_eq_of_le (show 0 ≤ (F.F (Complex.exp (β u) + z)).im by linarith)
          with h3 | h3
        · exact subset_closure (hp' h3)
        · exact hrp.2.2.1 (hzero h3.symm)
    obtain ⟨S₀, S₁, hpair₀, h₀⟩ := hside
    have h01 : S₀ = S ∨ S₀ = S' := by
      rcases hS with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hpair₀ with ⟨h3, -⟩ | ⟨h3, -⟩
      · exact Or.inl (h3.trans h1.symm)
      · exact Or.inr (h3.trans h2.symm)
      · exact Or.inr (h3.trans h2.symm)
      · exact Or.inl (h3.trans h1.symm)
    rcases h01 with h01 | h01
    · exact hext' (h01 ▸ h₀)
    -- the line runs along the wall just before the meeting
    set q : ℝ → ℝ := fun r => Function.invFun f (β r) with hq
    have hq_of : ∀ r, β r ∈ range f → f (q r) = β r := fun r hr => Function.invFun_eq hr
    have hon' : ∀ᶠ u in 𝓝[<] T, β u ∈ range f := by
      filter_upwards [nhdsWithin_le_nhds h₀, self_mem_nhdsWithin] with u hu hlu
      exact mem_range_of_closures hf hS (hlt u hlu) (h01 ▸ hu)
    have hqT : Tendsto q (𝓝[<] T) (𝓝 s) := by
      apply param_tendsto hf
      rw [hs]
      exact ((hβ.tendsto T).mono_left nhdsWithin_le_nhds).congr'
        (hon'.mono fun u hu => (hq_of u hu).symm)
    obtain ⟨c, hcT, hc⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hon'
    have h4 : ∀ᶠ u in 𝓝[<] T, q u ∈ interior N ∧ u ∈ interior V ∧ u ∈ Ioo c T := by
      have h5 : ∀ᶠ u in 𝓝 T, u ∈ interior V := interior_mem_nhds.2 hV
      have h6 : ∀ᶠ u in 𝓝[<] T, u ∈ Ioo c T := Ioo_mem_nhdsLT hcT
      exact (hqT.eventually (interior_mem_nhds.2 hN)).and
        ((h5.filter_mono nhdsWithin_le_nhds).and h6)
    obtain ⟨u₀, hqN, huV, hu₀⟩ := h4.exists
    set p := q u₀ with hp
    have hfp : f p = β u₀ := hq_of u₀ (hc hu₀)
    have hmeet' : a.pos p = b.pos u₀ := by rw [ha, hb]; simp only [hfp]
    obtain ⟨A', B', hA', hB', hAp', hBp', -, hin', hrl'⟩ := hrule p u₀ hmeet'
    have hm' : ¬ A'.matchedOut B' k p u₀ := by
      rintro ⟨u, -, v, -, hpu, huv, hag⟩
      refine hnc p (interior_subset hqN) u₀ (interior_subset huV)
        ⟨u, by rw [hA.all]; trivial, v, by rw [hB.all]; trivial, hpu, huv, ?_⟩
      have h1 : A.piece p u = A'.piece p u := by
        unfold Passage.piece; rw [hAp, hAp']
      have h2 : B.piece u₀ v = B'.piece u₀ v := by
        unfold Passage.piece; rw [hBp, hBp']
      rw [h1, h2]; exact hag.1
    have hr' := hrl' fun h => hm' (hin' h).2
    obtain ⟨e', d', -, F', hF'', hfrom, -⟩ := hr'.1
    obtain ⟨-, -, N', hN', -, him⟩ := hF''
    have hqu : Tendsto q (𝓝[<] u₀) (𝓝 p) := by
      apply param_tendsto hf
      rw [hfp]
      refine ((hβ.tendsto u₀).mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds hu₀.1 hu₀.2)] with u hu
      exact (hq_of u (hc hu)).symm
    have hzero : ∀ᶠ u in 𝓝[<] u₀, ¬ 0 < F'.height e' B' u := by
      filter_upwards [hqu.eventually hN',
        nhdsWithin_le_nhds (Ioo_mem_nhds hu₀.1 hu₀.2)] with u hu hu'
      have h1 : B'.pos u = A'.pos (q u) := by
        rw [hBp', hAp', ha, hb]; simp only [hq_of u (hc hu')]
      unfold Flattening.height
      rw [h1, him (q u) hu]
      simp
    obtain ⟨u, h1, h2⟩ := (hfrom.2.and_eventually hzero).exists
    exact h2 h1

end IGBlueprint.Lib.N34_4
