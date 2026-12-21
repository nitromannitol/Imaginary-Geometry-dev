import IGBlueprint.Lib.N24_5K
import IGBlueprint.Lib.N22_1PrefixRead
import IGBlueprint.Lib.N27_1TipRead

/-! Node 27.1 (board draft, igc-c2): **the prefix curve at a stop determines the stop time, the
path up to the stop, and the tip angle.** This is the prefix version of Lib `N24_5K`, which treats
the whole path.

* `image_rawPrefix`: initial pieces of the raw prefix (Lib `N22_1.rawPrefix`) are the traces
  `pt '' e.trace (s + log u)`.
* `match_time`: for equal prefix curves, every trace of the first prefix is a trace of the second,
  with matching tips (Lib `N24_5.exists_match` on curves of matching cost `0`).
* `time_eq_of_trace_eq`: equal traces have equal capacity times (Lib
  `N24_5Ray.exp_le_of_reciprocalDisk`, both ways).
* `eq_of_prefixTo`: `e.prefixTo s = e'.prefixTo s'` gives `s = s'` and `η` equal on `Iic s`.
* `lifted_w_eq_of_prefixTo`: with `TipRead`, for normalized rays and `s ≥ 0` the tip angle of the
  lifted opening, `(e.lifted ρ s).w`, is a function of the prefix curve. `cis` of it is such a
  function at every stop.

This is the deterministic uniqueness input for a Borel tip reader from the chain state through
Lib `N22_1.recovers_of_decoded_conull_fiber_unique`. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.CurveBorel

attribute [local instance] sphMetric sph_secondCountable

local notation "I" => unitInterval

namespace PrefixPath

theorem rawPrefix_apply {e : PlaneRay} (he : e ∈ N22_1.PrefixRegular) (s : ℝ) (t : I) :
    N22_1.rawPrefix (s, e) t = N22_1.prefixFun e s t := by
  simp [N22_1.rawPrefix, he]

theorem prefixFun_pos (e : PlaneRay) (s : ℝ) {t : ℝ} (ht : 0 < t) :
    N22_1.prefixFun e s t = pt (e.η (s + Real.log t)) := by
  unfold N22_1.prefixFun
  rw [if_neg (not_le.2 ht)]

theorem prefixFun_zero (e : PlaneRay) (s : ℝ) : N22_1.prefixFun e s ((0 : I) : ℝ) = pt 0 := by
  unfold N22_1.prefixFun
  rw [if_pos (show ((0 : I) : ℝ) ≤ 0 by simp)]

/-- **Initial pieces of the raw prefix are traces.** -/
theorem image_rawPrefix {e : PlaneRay} (he : e ∈ N22_1.PrefixRegular) (s : ℝ) {u : I}
    (hu : 0 < (u : ℝ)) :
    N22_1.rawPrefix (s, e) '' Iic u = pt '' e.trace (s + Real.log u) := by
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [rawPrefix_apply he]
    by_cases h0 : (x : ℝ) ≤ 0
    · have hx0 : x = 0 := Subtype.ext (le_antisymm h0 x.2.1)
      rw [hx0, prefixFun_zero]
      exact ⟨0, mem_insert _ _, rfl⟩
    · have hx0 : 0 < (x : ℝ) := lt_of_not_ge h0
      rw [prefixFun_pos e s hx0]
      refine ⟨e.η (s + Real.log x), mem_insert_of_mem _ ⟨_, ?_, rfl⟩, rfl⟩
      show s + Real.log x ≤ s + Real.log u
      have hxu : (x : ℝ) ≤ u := hx
      have := Real.log_le_log hx0 hxu
      linarith
  · rintro ⟨z, hz, rfl⟩
    rcases hz with rfl | ⟨r, hr, rfl⟩
    · refine ⟨0, (show (0 : I) ≤ u from u.2.1), ?_⟩
      rw [rawPrefix_apply he, prefixFun_zero]
    · have hr' : r ≤ s + Real.log u := hr
      have hx0 : 0 < Real.exp (r - s) := Real.exp_pos _
      have hxu : Real.exp (r - s) ≤ u := by
        have h1 : r - s ≤ Real.log u := by linarith
        calc Real.exp (r - s) ≤ Real.exp (Real.log u) := Real.exp_le_exp.2 h1
          _ = u := Real.exp_log hu
      have hx1 : Real.exp (r - s) ≤ 1 := hxu.trans u.2.2
      refine ⟨⟨Real.exp (r - s), ⟨hx0.le, hx1⟩⟩, ?_, ?_⟩
      · show Real.exp (r - s) ≤ (u : ℝ)
        exact hxu
      · rw [rawPrefix_apply he]
        show N22_1.prefixFun e s (Real.exp (r - s)) = pt (e.η r)
        rw [prefixFun_pos e s hx0, Real.log_exp, show s + (r - s) = r by ring]

/-- **Equal traces have equal capacity times.** -/
theorem time_eq_of_trace_eq {e e' : PlaneRay} (hg : e.generated) (hg' : e'.generated)
    {r r' : ℝ} (h : e.trace r = e'.trace r') : r = r' := by
  have h1 := (N24_5Scale.inv_spec hg r).1
  have h2 := (N24_5Scale.inv_spec hg' r').1
  rw [← h] at h2
  have hK := N24_5Ray.zero_mem_trace e r
  have a1 := N24_5Ray.exp_le_of_reciprocalDisk hK h1 h2
  have a2 := N24_5Ray.exp_le_of_reciprocalDisk hK h2 h1
  have := Real.exp_injective (le_antisymm a1 a2)
  linarith

/-- **Matching times.** For equal prefix curves, each trace of the first prefix is a trace of the
second, with the same tip. -/
theorem match_time {e e' : PlaneRay} (hg : e.generated)
    (he : e ∈ N22_1.PrefixRegular) (he' : e' ∈ N22_1.PrefixRegular) {s s' : ℝ}
    (h : e.prefixTo s = e'.prefixTo s') {r : ℝ} (hr : r ≤ s) :
    ∃ r' ≤ s', e.trace r = e'.trace r' ∧ e'.η r' = e.η r := by
  have hm : matchCost (N22_1.rawPrefix (s, e)) (N22_1.rawPrefix (s', e')) = 0 :=
    N24_5.matchCost_zero_of_eq (by
      show N22_1.prefixRead (s, e) = N22_1.prefixRead (s', e')
      rw [N22_1.prefixRead_eq he, N22_1.prefixRead_eq he', h])
  have hu0 : 0 < Real.exp (r - s) := Real.exp_pos _
  have hu1 : Real.exp (r - s) ≤ 1 := by
    have h1 : r - s ≤ 0 := by linarith
    calc Real.exp (r - s) ≤ Real.exp 0 := Real.exp_le_exp.2 h1
      _ = 1 := Real.exp_zero
  obtain ⟨v, hv, himg⟩ := N24_5.exists_match hm ⟨Real.exp (r - s), ⟨hu0.le, hu1⟩⟩
  have hlogu : s + Real.log (Real.exp (r - s)) = r := by
    rw [Real.log_exp]
    ring
  rw [image_rawPrefix he s (u := ⟨Real.exp (r - s), ⟨hu0.le, hu1⟩⟩) hu0] at himg
  have himg' : pt '' e.trace r = N22_1.rawPrefix (s', e') '' Iic v := by
    have hh : s + Real.log ((⟨Real.exp (r - s), ⟨hu0.le, hu1⟩⟩ : I) : ℝ) = r := hlogu
    rw [hh] at himg
    exact himg
  -- the matching time is positive
  have hv0 : 0 < (v : ℝ) := by
    refine lt_of_le_of_ne v.2.1 fun h0 => ?_
    have hv0' : v = 0 := Subtype.ext h0.symm
    rw [hv0'] at himg'
    have hz : ∀ x ≤ r, e.η x = 0 := by
      intro x hx
      have hmem : pt (e.η x) ∈ N22_1.rawPrefix (s', e') '' Iic 0 := by
        rw [← himg']
        exact ⟨e.η x, mem_insert_of_mem _ ⟨x, hx, rfl⟩, rfl⟩
      obtain ⟨y, hy, hye⟩ := hmem
      have hy0 : y = 0 := le_antisymm hy (show (0 : I) ≤ y from y.2.1)
      rw [hy0, rawPrefix_apply he', prefixFun_zero] at hye
      exact (OnePoint.coe_injective hye).symm
    exact N24_5Ray.not_const_eta hg (show r - 1 < r by linarith) fun x hx => by
      rw [hz x hx.2, hz (r - 1) (by linarith)]
  refine ⟨s' + Real.log v, ?_, ?_, ?_⟩
  · have := Real.log_nonpos v.2.1 v.2.2
    linarith
  · rw [image_rawPrefix he' s' hv0] at himg'
    exact OnePoint.coe_injective.image_injective himg'
  · have hPu : N22_1.rawPrefix (s, e) ⟨Real.exp (r - s), ⟨hu0.le, hu1⟩⟩ = pt (e.η r) := by
      rw [rawPrefix_apply he]
      show N22_1.prefixFun e s (Real.exp (r - s)) = _
      rw [prefixFun_pos e s hu0, hlogu]
    have hPv : N22_1.rawPrefix (s', e') v = pt (e'.η (s' + Real.log v)) := by
      rw [rawPrefix_apply he', prefixFun_pos e' s' hv0]
    rw [hPu, hPv] at hv
    exact OnePoint.coe_injective hv

/-- **The prefix curve determines the stop time and the path up to it.** -/
theorem eq_of_prefixTo {e e' : PlaneRay} (hg : e.generated) (hg' : e'.generated)
    (he : e ∈ N22_1.PrefixRegular) (he' : e' ∈ N22_1.PrefixRegular) {s s' : ℝ}
    (h : e.prefixTo s = e'.prefixTo s') : s = s' ∧ EqOn e.η e'.η (Iic s) := by
  have key : ∀ r ≤ s, r ≤ s' ∧ e'.η r = e.η r := by
    intro r hr
    obtain ⟨r', hr', htr, hη⟩ := match_time hg he he' h hr
    have hrr := time_eq_of_trace_eq hg hg' htr
    rw [← hrr] at hr' hη
    exact ⟨hr', hη⟩
  have key' : ∀ r ≤ s', r ≤ s ∧ e.η r = e'.η r := by
    intro r hr
    obtain ⟨r', hr', htr, hη⟩ := match_time hg' he' he h.symm hr
    have hrr := time_eq_of_trace_eq hg' hg htr
    rw [← hrr] at hr' hη
    exact ⟨hr', hη⟩
  have hss : s = s' := le_antisymm (key s le_rfl).1 (key' s' le_rfl).1
  exact ⟨hss, fun r hr => ((key r hr).2).symm⟩

/-- **The lifted tip angle at a stop `s ≥ 0` is a function of the prefix curve.** -/
theorem lifted_w_eq_of_prefixTo {e e' : PlaneRay} (hg : e.generated) (hg' : e'.generated)
    (he : e ∈ N22_1.PrefixRegular) (he' : e' ∈ N22_1.PrefixRegular)
    (hn : e.normalized) (hn' : e'.normalized) {s s' : ℝ} (hs : 0 ≤ s)
    (h : e.prefixTo s = e'.prefixTo s') (ρ : ℝ) :
    s = s' ∧ (e.lifted ρ s).w = (e'.lifted ρ s').w := by
  obtain ⟨hss, hη⟩ := eq_of_prefixTo hg hg' he he' h
  subst hss
  exact ⟨rfl, TipRead.lifted_w_eq hg hg' hn hn' hs hη ρ⟩

/-- **`cis` of the lifted tip angle is a function of the prefix curve**, at every stop. -/
theorem cis_lifted_w_eq_of_prefixTo {e e' : PlaneRay} (hg : e.generated) (hg' : e'.generated)
    (he : e ∈ N22_1.PrefixRegular) (he' : e' ∈ N22_1.PrefixRegular) {s s' : ℝ}
    (h : e.prefixTo s = e'.prefixTo s') (ρ : ℝ) :
    s = s' ∧ cis (e.lifted ρ s).w = cis (e'.lifted ρ s').w := by
  obtain ⟨hss, hη⟩ := eq_of_prefixTo hg hg' he he' h
  subst hss
  exact ⟨rfl, TipRead.cis_lifted_w_eq hg hg' hη ρ⟩

end PrefixPath

end IGBlueprint.Lib.N27_1
