import IGBlueprint.Lib.N79_1RulStyCal
import IGBlueprint.Lib.N79_1RulStyGeo
import IGBlueprint.Lib.N29_13FinGap

/-!
# Step 1b of 79.1, `StayStep`: one calibration for all lines

`calStep_of_line : CalLineStep → CalStep`. The turns of a line up to a time are read off its past (`secants_clock`), and up to a time below `1` a graph line is a
stopped line. So `CalLineStep` is the only calibration which is needed.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N79_1RulSty

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N79_1RulOrd
open IGBlueprint.Lib.N29_1 (ProperLine)
open IGBlueprint.Lib.N79_1Cross (ext value_pt)

/-- **Turns are read off the past**, whatever the clock. -/
theorem secants_clock {f g : ℝ → ℂ} (hf : ProperLine f) (hg : ProperLine g) {φ : ℝ → ℝ} {T : ℝ} (hc : Continuous φ) (hm : StrictMono φ)
    (hl : Tendsto φ atBot atBot) (h : ∀ t ≤ T, g t = f (φ t)) {s t : ℝ} (hst : s < t) (ht : t ≤ T) :
    logSecants univ g s t = logSecants univ f (φ s) (φ t) := by
  obtain ⟨⟨f1, f2⟩, f3⟩ := N29_1.logSecants_spec hf
  obtain ⟨⟨g1, g2⟩, g3⟩ := N29_1.logSecants_spec hg
  obtain ⟨n, hn⟩ := N29_13Fin.lift_const (S := Iio t) (f := fun r => logSecants univ g r t) (g := fun r => logSecants univ f (φ r) (φ t))
    (B := fun r => g t - g r) isPreconnected_Iio ⟨s, hst⟩
    (g1.comp (f := fun r : ℝ => (r, t)) (by fun_prop) fun r hr => ⟨mem_univ _, mem_univ _, hr⟩)
    (f1.comp (f := fun r : ℝ => (φ r, φ t)) (by fun_prop) fun r hr => ⟨mem_univ _, mem_univ _, hm hr⟩)
    (fun r hr => g2 (r, t) ⟨mem_univ _, mem_univ _, hr⟩)
    (fun r hr => by
      rw [h t ht, h r ((le_of_lt hr).trans ht)]
      exact f2 (φ r, φ t) ⟨mem_univ _, mem_univ _, hm hr⟩)
  obtain ⟨r, r1, r2, r3⟩ := ((g3 t).and ((hl.eventually (f3 (φ t))).and (eventually_lt_atBot t))).exists
  have h1 := hn r r3
  simp only [r1, r2] at h1
  rw [h t ht, h r (r3.le.trans ht)] at h1
  have h2 : fullTurn * (n : ℝ) = 0 := by linarith
  have h3 := hn s hst
  simp only [h2, add_zero] at h3
  exact h3

/-- **`CalStep` from the calibration of the stopped lines.** -/
theorem calStep_of_line (hC : CalLineStep) : CalStep := by
  intro p hp hL I hI hs s c z δ η ε hz h1 h2 h3 hU F hF Ω _ P _ h G b
  have hM : 0 < I.modulus := hI.2.2.2.1
  have hgl : P.map h = I.gaussian p := b.law.2
  have l2 : ∀ᵐ h ∂I.gaussian p, ∀ n : ℕ, 1/((n:ℝ)+1) < I.modulus → ∃ A, I.lineBefore p h s A ∧
      (∃ w, A.finish = pt w ∧ w.re = lev I n) ∧ A.firstTime (pt '' {z : ℂ | z.re = lev I n}) = 1 :=
    ae_all_iff.2 fun n => by
      by_cases hn : 1/((n:ℝ)+1) < I.modulus
      · exact ((hL I hI hs).2.1 s n hn).mono fun h hh _ => hh
      · exact Eventually.of_forall fun h h' => absurd h' hn
  have l3 := (hL I hI hs).2.2.1
  rw [← hgl] at l2 l3
  filter_upwards [hC p hp hL I hI hs s c z δ η ε hz h1 h2 h3 hU F hF Ω P h G b, ae_of_ae_map b.law.1 l2, ae_of_ae_map b.law.1 l3]
    with ω hc h4 h5 A hA a' b' ha hab hb hsub i hi f f1 f2 f3 u v hu huv hv
  have GA := graph_of hM hA
  have hb0 : 0 < b' := ha.trans hab
  obtain ⟨n, hn, hlt⟩ := N79_1Rul.Loc.below_level hI hA (t := b') ⟨hb0.le, hb⟩
  obtain ⟨B, hB, hw, hB1⟩ := h4 n hn
  obtain ⟨T, hT, e⟩ := h5 s B A hB hA
  have hstr : Strand p I (h ω) s B := ⟨hB, lev I n, sub_pos.2 hn, strand_of hM hB (sub_pos.2 hn) hw hB1⟩
  obtain ⟨m, -, GB⟩ := hstr.2
  have hbT : b' < T := by
    by_contra hcon
    have h6 := hlt T ⟨hT.1, not_lt.1 hcon⟩
    obtain ⟨w, hw, hwr⟩ := hw
    have h7 : A.run T = pt w := by rw [← hw, ← e, N31_6.finish_part]
    rw [h7, value_pt, hwr] at h6
    exact lt_irrefl _ h6
  have hT0 : 0 < T := hb0.trans hbT
  have hrun : ∀ t ∈ Icc (0:ℝ) 1, ext B t = ext A (T * t) := fun t ht => by
    rw [Graph.ext_mid ht, Graph.ext_mid ⟨mul_nonneg hT.1 ht.1, (mul_le_of_le_one_left ht.1 hT.2).trans ht.2⟩, ← e, N48_3Fin.part_run A hT ht]
  have hdiv : ∀ x, T * (x / T) = x := fun x => mul_div_cancel₀ _ hT0.ne'
  have hsub' : (B.part (a' / T) (b' / T)).subarc (I.localRay p s (win (ball c δ)) (win (ball c η)) (win (ball c ε)) z (h ω)) := by
    rw [← e, N50_2Fin.TailE.part_part A hT ⟨div_nonneg ha.le hT0.le, (div_le_one hT0).2 (hab.trans hbT).le⟩
      ⟨div_nonneg hb0.le hT0.le, (div_le_one hT0).2 hbT.le⟩, hdiv, hdiv]
    exact hsub
  have hmap : MapsTo (fun x => T * x) (Ioo (a' / T) (b' / T)) (Ioo a' b') := fun x hx =>
    ⟨by have := hx.1; rwa [div_lt_iff₀' hT0] at this, by have := hx.2; rwa [lt_div_iff₀' hT0] at this⟩
  have key := hc B hstr (a' / T) (b' / T) (div_pos ha hT0) (div_lt_div_of_pos_right hab hT0) ((div_lt_one hT0).2 hbT) hsub' i hi
    (fun x => f (T * x)) (f1.comp (by fun_prop) hmap) (fun x hx y hy hxy => f2 (hmap hx) (hmap hy) (mul_lt_mul_of_pos_left hxy hT0))
    (fun x hx => by
      have hx0 : 0 < x := (div_pos ha hT0).trans hx.1
      have hx1 : x < 1 := hx.2.trans ((div_lt_one hT0).2 hbT)
      rw [hrun x ⟨hx0.le, hx1.le⟩]
      exact f3 _ (hmap hx))
    (u / T) (v / T) (div_lt_div_of_pos_right hu hT0) (div_lt_div_of_pos_right huv hT0) (div_lt_div_of_pos_right hv hT0)
  simp only [hdiv] at key
  rw [← key]
  -- the clock of the stopped line
  set φ : ℝ → ℝ := fun t => min t 0 + T * max t 0 with hφ
  have p1 : ∀ t, 0 ≤ t → φ t = T * t := fun t ht => by simp only [hφ, min_eq_right ht, max_eq_left ht, zero_add]
  have p2 : ∀ t, t ≤ 0 → φ t = t := fun t ht => by simp only [hφ, min_eq_left ht, max_eq_right ht, mul_zero, add_zero]
  have hmono : StrictMono φ := fun x y hxy => by
    rcases le_total 0 x with hx | hx
    · rw [p1 x hx, p1 y (hx.trans hxy.le)]; exact mul_lt_mul_of_pos_left hxy hT0
    · rcases le_or_gt y 0 with hy | hy
      · rw [p2 x hx, p2 y hy]; exact hxy
      · rw [p2 x hx, p1 y hy.le]; exact hx.trans_lt (mul_pos hT0 hy)
  have hlim : Tendsto φ atBot atBot := tendsto_id.congr' (by filter_upwards [eventually_le_atBot 0] with t ht using (p2 t ht).symm)
  have hext : ∀ t ≤ 1, ext B t = ext A (φ t) := fun t ht => by
    rcases lt_or_ge t 0 with h0 | h0
    · rw [p2 t h0.le, Graph.ext_neg t h0, Graph.ext_neg t h0, GA.start, GB.start]
    · rw [p1 t h0]; exact hrun t ⟨h0, ht⟩
  have hd0 : ∀ g : ℝ → ℂ, deck 0 ∘ g = g := fun g => funext fun t => deck_zero _
  have hu0 : 0 ≤ u / T := div_nonneg (ha.trans hu).le hT0.le
  have hv0 : 0 ≤ v / T := div_nonneg ((ha.trans hu).trans huv).le hT0.le
  show logSecants univ (ext A) u v = logSecants univ (ext B) (u / T) (v / T)
  rw [secants_clock GA.proper GB.proper (by fun_prop) hmono hlim hext (div_lt_div_of_pos_right huv hT0) ((div_le_one hT0).2 (hv.trans hbT).le),
    p1 _ hu0, p1 _ hv0, hdiv, hdiv]

end IGBlueprint.Lib.N79_1RulSty
