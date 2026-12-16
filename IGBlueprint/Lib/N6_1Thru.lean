import IGBlueprint.Lib.N6_1Agree

/-!
# Node 6.1: the two stopped paths of one sample agree

`Pair.through_eq`: if the trace of `a` enters the boxes before both lifetimes, the traces agree up
to the entry (`path_through_eq`); otherwise the lifetimes agree (the threshold conditions agree at
a limit time, `thr_iff_le`, and the path of Definition 2.1 is never at a threshold before its
lifetime but is at its lifetime), so the traces and the paths agree.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N6_1

open IGBlueprint InteractingSLE InteractingSLE.Sec2 MartChar MartChar.RealFlow
open IGBlueprint.Lib.PathMeasurable

namespace Pair

variable {q : ℝ} {L : Boxes} {w v : Word} {δ : ℝ} {a a' : Stage} {b b' : ℝ≥0 → ℝ} {T : ℝ≥0}

theorem not_thr (hP : Pair q L w v a a' b b' T) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life) :
    ¬ ForceWord.ThresholdCondition w.ρL w.ρR (a.W t) (fun i => a.toDrive.left w i t)
      (fun j => a.toDrive.right w j t) :=
  hP.pw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t ht

theorem not_thr' (hP : Pair q L w v a a' b b' T) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < a'.life) :
    ¬ ForceWord.ThresholdCondition v.ρL v.ρR (a'.W t) (fun i => a'.toDrive.left v i t)
      (fun j => a'.toDrive.right v j t) :=
  hP.pv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t ht

theorem life_pos' (h : L.comparison w v δ) (hP : Pair q L w v a a' b b' T) : 0 < a'.life := by
  rcases eq_or_ne a'.life 0 with h0 | h0
  · exact absurd (hP.pv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h0) h.2.2.2.2.1.2
  · exact pos_iff_ne_zero.2 h0

/-- The threshold condition at a time `T₀ ≤ ζ` before which the trace stays out of the boxes, in
terms of the geometric images. -/
theorem thr_geom (h : L.comparison w v δ) (hP : Pair q L w v a a' b b' T) {T₀ : ℝ≥0}
    (hT0 : 0 < T₀) (hT : (T₀ : ℝ≥0∞) ≤ a.life)
    (hU : ∀ s : ℝ≥0, s < T₀ → pt (a.η s) ∉ L.union) :
    ForceWord.ThresholdCondition v.ρL v.ρR (a.W T₀) (fun i => imgL v a.realDriver i T₀)
        (fun j => imgR v a.realDriver j T₀) ↔
      ForceWord.ThresholdCondition w.ρL w.ρR (a.W T₀) (fun i => imgL w a.realDriver i T₀)
        (fun j => imgR w a.realDriver j T₀) := by
  have := thr_iff_le h hP.hg hP.hW hP.hW0 hT0 hT hU
  rw [realDriver_coe] at this
  exact this

/-- **The two stopped paths of one sample agree.** -/
theorem through_eq (hq : 0 < q) (h : L.comparison w v δ) (hP : Pair q L w v a a' b b' T) :
    a'.path.through L.union = a.path.through L.union := by
  set E := {s : ℝ≥0 | pt (a.η s) ∈ L.union} with hEdef
  have hE : IsClosed E := (isClosed_union L).preimage (OnePoint.continuous_coe.comp hP.hη)
  have hW0' : a'.W 0 = 0 := hP.pv.1
  by_cases hA : ∃ s ∈ E, (s : ℝ≥0∞) < a.life ∧ (s : ℝ≥0∞) < a'.life
  · obtain ⟨s, hsE, hsa, hsa'⟩ := hA
    have hne : E.Nonempty := ⟨s, hsE⟩
    set s0 := sInf E with hs0
    have hs0E : s0 ∈ E := hE.csInf_mem hne (OrderBot.bddBelow E)
    have hs0s : s0 ≤ s := csInf_le (OrderBot.bddBelow E) hsE
    have hbefore : ∀ r < s0, pt (a.η r) ∉ L.union := fun r hr hrE =>
      not_le.2 hr (csInf_le (OrderBot.bddBelow E) hrE)
    have hs0a : (s0 : ℝ≥0∞) < a.life := lt_of_le_of_lt (by exact_mod_cast hs0s) hsa
    have hs0a' : (s0 : ℝ≥0∞) < a'.life := lt_of_le_of_lt (by exact_mod_cast hs0s) hsa'
    have hlt : ∀ {r : ℝ≥0}, r ≤ s0 → (r : ℝ≥0∞) < a.life ∧ (r : ℝ≥0∞) < a'.life := fun hr =>
      ⟨lt_of_le_of_lt (by exact_mod_cast hr) hs0a, lt_of_le_of_lt (by exact_mod_cast hr) hs0a'⟩
    have hWlt : ∀ r < s0, a'.W r = a.W r := fun r hr =>
      (hP.agree hq h (hlt hr.le).1 (hlt hr.le).2 fun u hu => hbefore u (lt_of_le_of_lt hu hr)).1
    have hWag : ∀ r ≤ s0, a'.W r = a.W r := by
      intro r hr
      rcases lt_or_eq_of_le hr with hr' | hr'
      · exact hWlt r hr'
      · rw [hr']
        rcases eq_or_ne s0 0 with h0 | h0
        · rw [h0, hW0', hP.hW0]
        · replace h0 := pos_iff_ne_zero.2 h0
          exact Assembly.eq_of_eqOn_Iio h0 hP.hW'.continuousOn hP.hW.continuousOn hWlt
    have hηag : ∀ r ≤ s0, a'.η r = a.η r := by
      intro r hr
      obtain ⟨h1, h2⟩ := hlt hr
      rw [← LP.traceAt_eq_of_isGeneratingTrace hP.hg'.1 hP.hW'.continuousOn hW0' h2,
        ← LP.traceAt_eq_of_isGeneratingTrace hP.hg.1 hP.hW.continuousOn hP.hW0 h1]
      exact LP.traceAt_congr fun u hu => hWag u (hu.trans hr)
    exact (path_through_eq (good_of_generated hP.hg) (good_of_generated hP.hg') hs0E hbefore
      hηag).symm
  · push Not at hA
    have hnoE : ∀ s : ℝ≥0, (s : ℝ≥0∞) < a.life → (s : ℝ≥0∞) < a'.life →
        pt (a.η s) ∉ L.union := fun s h1 h2 hs => not_le.2 h2 (hA s hs h1)
    have hag : ∀ t : ℝ≥0, (t : ℝ≥0∞) < a.life → (t : ℝ≥0∞) < a'.life →
        a'.W t = a.W t ∧ (∀ i, a'.toDrive.left v i t = imgL v a.realDriver i t) ∧
          ∀ j, a'.toDrive.right v j t = imgR v a.realDriver j t := fun t h1 h2 =>
      hP.agree hq h h1 h2 fun s hs =>
        hnoE s (lt_of_le_of_lt (by exact_mod_cast hs) h1) (lt_of_le_of_lt (by exact_mod_cast hs) h2)
    have hlife : a.life = a'.life := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · -- `a` dies first: its threshold carries over to `v`, but `a'` is alive
        have hfin : a.life ≠ ⊤ := (lt_of_lt_of_le hlt le_top).ne
        set T₀ := a.life.toNNReal with hT₀
        have hT₀e : (T₀ : ℝ≥0∞) = a.life := ENNReal.coe_toNNReal hfin
        have hT0 : 0 < T₀ := by
          have : (T : ℝ≥0∞) < T₀ := by rw [hT₀e]; exact hP.Tl
          exact lt_of_le_of_lt bot_le (by exact_mod_cast this)
        have hT₀' : (T₀ : ℝ≥0∞) < a'.life := by rw [hT₀e]; exact hlt
        have hbef : ∀ t < T₀, (t : ℝ≥0∞) < a.life ∧ (t : ℝ≥0∞) < a'.life := fun t ht =>
          ⟨by rw [← hT₀e]; exact_mod_cast ht,
            lt_trans (by rw [← hT₀e]; exact_mod_cast ht) hlt⟩
        have hU : ∀ s : ℝ≥0, s < T₀ → pt (a.η s) ∉ L.union := fun s hs =>
          hnoE s (hbef s hs).1 (hbef s hs).2
        have hthw := hP.pw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 T₀ hT0 hT₀e _ _ _
          (hP.tendsto_w hT₀e.le)
        have hthv := (hP.thr_geom h hT0 hT₀e.le hU).2 hthw
        obtain ⟨e0, eL, eR⟩ := hP.agree_at hT0 hT₀' fun t ht => hag t (hbef t ht).1 (hbef t ht).2
        apply hP.not_thr' hT₀'
        have e1 : (fun i => a'.toDrive.left v i T₀) = fun i => imgL v a.realDriver i T₀ :=
          funext eL
        have e2 : (fun j => a'.toDrive.right v j T₀) = fun j => imgR v a.realDriver j T₀ :=
          funext eR
        rw [e0, e1, e2]
        exact hthv
      · -- `a'` dies first: its threshold carries over to `w`, but `a` is alive
        have hfin : a'.life ≠ ⊤ := (lt_of_lt_of_le hlt le_top).ne
        set T₀ := a'.life.toNNReal with hT₀
        have hT₀e : (T₀ : ℝ≥0∞) = a'.life := ENNReal.coe_toNNReal hfin
        have hT0 : 0 < T₀ := by
          have := life_pos' h hP
          rw [← hT₀e] at this
          exact_mod_cast this
        have hT₀a : (T₀ : ℝ≥0∞) < a.life := by rw [hT₀e]; exact hlt
        have hbef : ∀ t < T₀, (t : ℝ≥0∞) < a.life ∧ (t : ℝ≥0∞) < a'.life := fun t ht =>
          ⟨lt_trans (by rw [← hT₀e]; exact_mod_cast ht) hlt, by rw [← hT₀e]; exact_mod_cast ht⟩
        have hU : ∀ s : ℝ≥0, s < T₀ → pt (a.η s) ∉ L.union := fun s hs =>
          hnoE s (hbef s hs).1 (hbef s hs).2
        have hthv := hP.pv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 T₀ hT0 hT₀e _ _ _
          (hP.tendsto_v fun t ht => hag t (hbef t ht).1 (hbef t ht).2)
        have hthw := (hP.thr_geom h hT0 hT₀a.le hU).1 hthv
        apply hP.not_thr hT₀a
        have e1 : (fun i => a.toDrive.left w i T₀) = fun i => imgL w a.realDriver i T₀ :=
          funext fun i => path_imgL hP.pw_upTo hP.hW hT₀a i
        have e2 : (fun j => a.toDrive.right w j T₀) = fun j => imgR w a.realDriver j T₀ :=
          funext fun j => path_imgR hP.pw_upTo hP.hW hT₀a j
        rw [e1, e2]
        exact hthw
    -- the traces agree
    have hWlt : ∀ t : ℝ≥0, (t : ℝ≥0∞) < a.life → a'.W t = a.W t := fun t ht =>
      (hag t ht (hlife ▸ ht)).1
    have hηlt : ∀ t : ℝ≥0, (t : ℝ≥0∞) < a.life → a'.η t = a.η t := by
      intro t ht
      rw [← LP.traceAt_eq_of_isGeneratingTrace hP.hg'.1 hP.hW'.continuousOn hW0' (hlife ▸ ht),
        ← LP.traceAt_eq_of_isGeneratingTrace hP.hg.1 hP.hW.continuousOn hP.hW0 ht]
      exact LP.traceAt_congr fun u hu => hWlt u (lt_of_le_of_lt (by exact_mod_cast hu) ht)
    have hηeq : a'.η = a.η := by
      funext t
      by_cases ht : (t : ℝ≥0∞) < a.life
      · exact hηlt t ht
      · push Not at ht
        have hfin : a.life ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top ht
        set ℓ := a.life.toNNReal with hℓ
        have hℓe : (ℓ : ℝ≥0∞) = a.life := ENNReal.coe_toNNReal hfin
        rw [hP.hg'.2.2.1 t (hlife ▸ ht), hP.hg.2.2.1 t ht, ← hlife]
        show a'.η ℓ = a.η ℓ
        rcases eq_or_ne ℓ 0 with h0 | h0
        · rw [h0, hP.hg'.1.1, hP.hg.1.1]
        · replace h0 := pos_iff_ne_zero.2 h0
          exact Assembly.eq_of_eqOn_Iio (f := fun s => (a'.η s).re) h0
              (Complex.continuous_re.comp hP.hη').continuousOn
              (Complex.continuous_re.comp hP.hη).continuousOn
              (fun s hs => by
                show (a'.η s).re = (a.η s).re
                rw [hηlt s (by rw [← hℓe]; exact_mod_cast hs)])
            |> fun hre => Complex.ext hre (Assembly.eq_of_eqOn_Iio (f := fun s => (a'.η s).im) h0
              (Complex.continuous_im.comp hP.hη').continuousOn
              (Complex.continuous_im.comp hP.hη).continuousOn
              (fun s hs => by
                show (a'.η s).im = (a.η s).im
                rw [hηlt s (by rw [← hℓe]; exact_mod_cast hs)]))
    rw [path_eq_raw (good_of_generated hP.hg'), path_eq_raw (good_of_generated hP.hg),
      N61_1.raw_congr hηeq hlife.symm]

end Pair

end IGBlueprint.Lib.N6_1
