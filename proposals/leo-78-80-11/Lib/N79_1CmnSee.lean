import IGBlueprint.Lib.N79_1CmnTst

/-!
# Node 79.1, `CutMean`: reading a field at the circle of a chart
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.QMarkov
open scoped Real Classical

namespace IGBlueprint.Lib.N79_1Cmn

variable {U V W : Window} {d : ℂ → ℂ}

theorem shell_img (hc : Chart W d) : ∀ᶠ k in atTop, shell k ⊆ d '' points W := by
  obtain ⟨r, -, h1, h2⟩ := hc.ring
  exact (shell_eventually h1).mono fun k hk => hk.trans h2

/-- From some `k` on, the pulled ring tests are tests of the window. -/
theorem good_tests (hc : Chart W d) (n : ℕ) (b : Bool) : ∀ᶠ k in atTop,
    ContDiff ℝ (⊤ : ℕ∞) (pull W d (ringTest k n b)) ∧ HasCompactSupport (pull W d (ringTest k n b)) ∧
      tsupport (pull W d (ringTest k n b)) ⊆ points W := by
  filter_upwards [shell_img hc] with k hk
  obtain ⟨h1, h2, h3⟩ := pull_test hc.diff hc.inj (ringTest_smooth k n b) (isCompact_shell k)
    (fun z hz => ringTest_zero hz) hk
  exact ⟨h1, h2, h3.trans (back_sub hk)⟩

theorem sees_restrict (hc : Chart W d) (hWU : W ≤ U) {h : Fld U} {c : ℂ → ℝ} (hs : Sees h W d c) :
    Sees (restrictField W h) W d c := by
  intro n b
  refine (hs n b).congr' ?_
  filter_upwards [good_tests hc n b] with k hk
  have e : ⇑(asTest W (pull W d (ringTest k n b))) = pull W d (ringTest k n b) := asTest_coe hk.1 hk.2.1 hk.2.2
  rw [IGBlueprint.Lib.N2_3R.restrictField_apply hWU, e]

/-- The tests of a larger window with the same chart are the same from some `k` on. -/
theorem pull_window (hc : Chart W d) (hV : Chart V d) (hWV : W ≤ V) (n : ℕ) (b : Bool) :
    ∀ᶠ k in atTop, pull V d (ringTest k n b) = pull W d (ringTest k n b) := by
  filter_upwards [shell_img hc] with k hk
  funext z
  unfold pull
  by_cases hz : z ∈ points W
  · have hzV : z ∈ points V := hWV hz
    simp only [indicator_of_mem hz, indicator_of_mem hzV]
  · rw [indicator_of_notMem hz]
    by_cases hzV : z ∈ points V
    · rw [indicator_of_mem hzV, ringTest_zero, zero_mul]
      intro hs
      obtain ⟨w, hw, e⟩ := hk hs
      exact hz (hV.inj (hWV hw : w ∈ points V) hzV e ▸ hw)
    · exact indicator_of_notMem hzV _

theorem sees_window (hc : Chart W d) (hV : Chart V d) (hWV : W ≤ V) {h : Fld U} {c : ℂ → ℝ} (hs : Sees h V d c) :
    Sees h W d c := by
  intro n b
  refine (hs n b).congr' ?_
  filter_upwards [pull_window hc hV hWV n b] with k hk
  rw [hk]

theorem harmonic_continuousOn {c : ℂ → ℝ} (h : Harmonic (points W) c) : ContinuousOn c (points W) :=
  fun z hz => (h z hz).1.continuousAt.continuousWithinAt

theorem integrable_pair {c g : ℂ → ℝ} (h : ContinuousOn c (points W)) (hg : Continuous g) (hgc : HasCompactSupport g)
    (hgW : tsupport g ⊆ points W) : Integrable fun z => c z * g z := by
  have h1 : IntegrableOn (fun z => c z * g z) (tsupport g) :=
    ((h.mono hgW).mul hg.continuousOn).integrableOn_compact hgc.isCompact
  refine (integrableOn_iff_integrable_of_support_subset fun z hz => ?_).1 h1
  exact subset_tsupport g fun h0 : g z = 0 => hz (by simp only [h0, mul_zero])

/-- **One field which has the weak boundary values of two harmonic functions makes them equal at the circle.** -/
theorem edge_of_sees (hR : RingZero) (hc : Chart W d) {u c : ℂ → ℝ} (hu : Harmonic (points W) u)
    (hcc : Harmonic (points W) c) {h : Fld U} (h1 : Sees h W d u) (h2 : Sees h W d c) :
    EdgeZero W d fun z => u z - c z := by
  obtain ⟨r, hr0, hr1, hr⟩ := hc.ring
  set w : ℂ → ℝ := fun x => u (back W d x) - c (back W d x) with hw
  have hI : IsOpen (d '' points W) := isOpen_img hc.diff hc.inj
  have hwh : Harmonic {z : ℂ | r < ‖z‖ ∧ ‖z‖ < 1} w := by
    intro x hx
    have ha : AnalyticAt ℂ (back W d) x := (back_diff hc.diff hc.inj).analyticAt (hI.mem_nhds (hr hx))
    have hm := back_mem (hr hx)
    exact (QLines.harmonicAt_comp_of_analyticAt W.isOpen hu ha hm).sub
      (QLines.harmonicAt_comp_of_analyticAt W.isOpen hcc ha hm)
  have hlim : ∀ (n : ℕ) (b : Bool), Tendsto (fun k : ℕ => ∫ z, w z * ringTest k n b z) atTop (𝓝 0) := by
    intro n b
    have h3 := (h2 n b).sub (h1 n b)
    rw [sub_zero] at h3
    refine h3.congr' ?_
    filter_upwards [good_tests hc n b, shell_img hc] with k hk hs
    have e := integral_pull hc.diff hc.inj (fun z => u z - c z) (ringTest k n b)
      fun z hz => ringTest_zero fun h => hz (hs h)
    have i1 := integrable_pair (harmonic_continuousOn hu) hk.1.continuous hk.2.1 hk.2.2
    have i2 := integrable_pair (harmonic_continuousOn hcc) hk.1.continuous hk.2.1 hk.2.2
    have e2 := integral_sub i1 i2
    simp only [hw]
    rw [← e]
    simp only [sub_mul]
    rw [e2]
    ring
  intro ε hε
  obtain ⟨ρ, hρ, h⟩ := hR r w hr0 hr1 hwh hlim ε hε
  refine ⟨ρ, hρ, fun z hz hzρ => ?_⟩
  have h3 := h (d z) hzρ (mem_ball_zero_iff.1 (hc.maps hz))
  simpa only [hw, back_chart hc.inj hz] using h3

theorem EdgeZero.add {v v' : ℂ → ℝ} (h : EdgeZero W d v) (h' : EdgeZero W d v') :
    EdgeZero W d fun z => v z + v' z := by
  intro ε hε
  obtain ⟨ρ, h1, h2⟩ := h (ε / 2) (by positivity)
  obtain ⟨ρ', h3, h4⟩ := h' (ε / 2) (by positivity)
  refine ⟨max ρ ρ', max_lt h1 h3, fun z hz hr => ?_⟩
  have h5 := h2 z hz ((le_max_left _ _).trans_lt hr)
  have h6 := h4 z hz ((le_max_right _ _).trans_lt hr)
  have h7 := abs_add_le (v z) (v' z)
  linarith

end IGBlueprint.Lib.N79_1Cmn
