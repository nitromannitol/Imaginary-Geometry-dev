import IGBlueprint.Lib.N79_1RulRayPts
import IGBlueprint.Lib.N79_1RulRaiRun
import IGBlueprint.Lib.N79_1RulMetStr

/-!
# `RayStep`, assembly: the geometry near a time of the line

`near`: near a point of the line over `(u',v')` the lifts of the ray are only the piece of the line itself.
`rim_of`: so a small chart on one side of the line is a chart on that side of the ray.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Rul.Ray

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Rul IGBlueprint.Lib.N79_1Rul.Law IGBlueprint.Lib.N79_1Rul.Rai
open IGBlueprint.Lib.N79_1PosSta (E map_facts maps_window)

variable {I : AnnularCut} {A R : Curve} {u v u' v' : ℝ} {τ : ℝ → ℝ}

theorem look_eq (I : AnnularCut) : look I = E I := rfl

theorem isOpen_strip (I : AnnularCut) : IsOpen I.openStrip := isOpen_Ioo.preimage Complex.continuous_re

theorem look_cont (hI : I.marked) : ContinuousOn (look I) I.openStrip := (map_facts hI).1.continuousOn

theorem pt_look (hI : I.marked) {w : ℂ} (hw : w ∈ I.openStrip) : pt (look I w) = I.logPoint w := (I.logPoint_read hI).1 w hw

theorem of_strip {x : Sph} (h : x ∈ I.strip) : value x ∈ I.openStrip ∧ pt (value x) = x := by
  obtain ⟨w, hw, rfl⟩ := h; exact ⟨hw, rfl⟩

/-- A point of the curve is not in the window off the curve. -/
theorem notMem_off (hI : I.marked) {C : Curve} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (h : value (C.run t) ∈ I.openStrip) :
    look I (value (C.run t)) ∉ points (off I C) := fun h1 => by
  have h2 : pt (look I (value (C.run t))) ∈ I.region \ (I.logPoint ∘ value) '' C.trace :=
    interior_subset (s := pt ⁻¹' (I.region \ (I.logPoint ∘ value) '' C.trace)) h1
  exact h2.2 ⟨_, ⟨t, ht, rfl⟩, (pt_look hI h).symm⟩

theorem val_cont {C : Curve} (hC : C.trace ⊆ I.strip) : ContinuousOn (fun t => value (C.run t)) (Icc 0 1) := fun t ht => by
  have h1 : ContinuousAt value (C.run t) := by rw [← (of_strip (hC ⟨t, ht, rfl⟩)).2]; exact SphereRiemann.continuousAt_value _
  exact ContinuousAt.comp_continuousWithinAt (g := value) (f := C.run) h1 (N1_2.continuousOn_run C t ht)

/-- The converse for a curve in the open strip. -/
theorem mem_off (hI : I.marked) {C : Curve} (hC : C.trace ⊆ I.strip) {w : ℂ} (hw : w ∈ I.openStrip)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, look I w ≠ look I (value (C.run t))) : look I w ∈ points (off I C) := by
  set K := (fun t => look I (value (C.run t))) '' Icc (0 : ℝ) 1 with hK
  have hKc : IsCompact K := isCompact_Icc.image_of_continuousOn
    ((look_cont hI).comp (val_cont hC) fun t ht => (of_strip (hC ⟨t, ht, rfl⟩)).1)
  have h1 : IsOpen (points I.window \ K) := I.window.isOpen.sdiff hKc.isClosed
  have h2 : points I.window \ K ⊆ pt ⁻¹' (I.region \ (I.logPoint ∘ value) '' C.trace) := fun z hz => by
    refine ⟨interior_subset (s := pt ⁻¹' I.region) hz.1, ?_⟩
    rintro ⟨_, ⟨t, ht, rfl⟩, e⟩
    refine hz.2 ⟨t, ht, ?_⟩
    have e1 : I.logPoint (value (C.run t)) = pt z := e
    show value (I.logPoint (value (C.run t))) = z
    rw [e1]; rfl
  refine interior_maximal h2 h1 ⟨maps_window hI hw, ?_⟩
  rintro ⟨t, ht, e⟩
  exact h t ht e.symm

/-- The clock takes every value between two of its values. -/
theorem clock_surj (hA : Along I A R u v τ) (h1 : u < u') (h2 : u' < v') (h3 : v' < v) :
    Ioo (τ u') (τ v') ⊆ τ '' Ioo u' v' :=
  intermediate_value_Ioo h2.le (hA.2.1.mono fun _ hx => ⟨h1.trans_le hx.1, hx.2.trans_lt h3⟩)

/-- **The ray near a point of the line.** -/
theorem near (hI : I.marked) (hA : Along I A R u v τ) (h1 : u < u') (h3 : v' < v) {s₀ : ℝ} (hs : s₀ ∈ Ioo u' v') :
    ∃ ε > 0, Metric.ball (value (A.run s₀)) ε ⊆ I.openStrip ∧ InjOn (look I) (Metric.ball (value (A.run s₀)) ε) ∧
      ∀ w ∈ Metric.ball (value (A.run s₀)) ε, ∀ t ∈ Icc (0 : ℝ) 1, look I w = look I (value (R.run t)) →
        ∃ s ∈ Ioo u' v', t = τ s := by
  have hs' : s₀ ∈ Ioo u v := ⟨h1.trans hs.1, hs.2.trans h3⟩
  have hu' : u' ∈ Ioo u v := ⟨h1, (hs.1.trans hs.2).trans h3⟩
  have hv' : v' ∈ Ioo u v := ⟨h1.trans (hs.1.trans hs.2), h3⟩
  obtain ⟨hR, hτc, hτm, hrun, honly⟩ := id hA
  have hτ₀ := (hrun s₀ hs').1
  have hst : ∀ t ∈ Icc (0 : ℝ) 1, value (R.run t) ∈ I.openStrip := fun t ht => (of_strip (hR ⟨t, ht, rfl⟩)).1
  have hA0 : value (A.run s₀) ∈ I.openStrip := by rw [(hrun s₀ hs').2]; exact hst _ ⟨hτ₀.1.le, hτ₀.2.le⟩
  set K := (fun t => look I (value (R.run t))) '' (Icc (0 : ℝ) 1 \ Ioo (τ u') (τ v')) with hK
  have hKc : IsCompact K := (isCompact_Icc.diff isOpen_Ioo).image_of_continuousOn
    (((look_cont hI).comp (val_cont hR) hst).mono sdiff_subset)
  have hK0 : look I (value (A.run s₀)) ∉ K := by
    rintro ⟨t, ht, e⟩
    obtain ⟨j, hj⟩ := (map_facts hI).2.1 _ hA0 _ (hst t ht.1) e.symm
    have h4 := honly s₀ hs' t ht.1 j (by rw [hj]; unfold deck fullTurn; push_cast; ring)
    exact ht.2 (by rw [h4]; exact ⟨hτm hu' hs' hs.1, hτm hs' hv' hs.2⟩)
  have h5 : ∀ᶠ w in 𝓝 (value (A.run s₀)), look I w ∉ K :=
    ((look_cont hI).continuousAt ((isOpen_strip I).mem_nhds hA0)).eventually (hKc.isClosed.isOpen_compl.mem_nhds hK0)
  obtain ⟨ε₁, hε₁, h6⟩ := Metric.eventually_nhds_iff_ball.1 (h5.and ((isOpen_strip I).mem_nhds hA0))
  refine ⟨min ε₁ 1, lt_min hε₁ one_pos, fun w hw => (h6 w (Metric.ball_subset_ball (min_le_left _ _) hw)).2, ?_, ?_⟩
  · exact N79_1RulMet.inj_disc hI (by linarith [min_le_right ε₁ 1, Real.pi_gt_three])
      fun w hw => (h6 w (Metric.ball_subset_ball (min_le_left _ _) hw)).2
  · intro w hw t ht e
    have h7 := (h6 w (Metric.ball_subset_ball (min_le_left _ _) hw)).1
    have h8 : t ∈ Ioo (τ u') (τ v') := by
      by_contra h9
      exact h7 ⟨t, ⟨ht, h9⟩, e.symm⟩
    obtain ⟨s, hs1, hs2⟩ := clock_surj hA h1 (hs.1.trans hs.2) h3 h8
    exact ⟨s, hs1, hs2.symm⟩

end IGBlueprint.Lib.N79_1Rul.Ray
