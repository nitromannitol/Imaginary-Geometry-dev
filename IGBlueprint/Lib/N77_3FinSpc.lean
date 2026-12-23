import IGBlueprint.Lib.N77_3FinSpb
import IGBlueprint.Lib.N77_3FinMul
import IGBlueprint.Lib.N77_3FinNul
import IGBlueprint.Lib.N77_3FinGwd
import IGBlueprint.Lib.N77_3FinFirstTub
import IGBlueprint.Lib.N5_1Full

/-!
# Node 77.3: the rest of a chord stays near infinity

`rest_far`: let `f` be a chart whose image of a middle path lies in the open set `O`, and let the sums of `v` at the real points
which `f` maps into `O` be above the critical weight, and above `-2` or the point is in `V`. Then with positive probability the
chord of `v` stays in the preimage of `O` up to its first visit of the preimage of `V`, and it makes this visit.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical Real NNReal ENNReal

namespace IGBlueprint.Lib.N77_3Fin.Sup

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N7_3Fin (Emb realPt_not_half realPt_mem realPt_inj finish_mem)
open IGBlueprint.Lib.N17_2Chart (pt_zero_mem pole_mem)
open IGBlueprint.Lib.N6_4Fin (trace_map_on cpt_half rl)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

variable {k : ℝ}

/-- An interval on one side whose sums are at least the avoidance weight is not hit. -/
theorem ae_gap (hk : ordinary k) {u : Word} (hu : u.ready) {s : Side} {a b r : ℝ} (ha : 0 < a) (hab : a < b)
    (hr : avoid k ≤ r) (h : ∀ x ∈ Ioo a b, u.cum s x = r) (h1 : crit k < u.cum s a) (h2 : crit k < u.cum s b) :
    ∀ᵐ X ∂chordal k u, ∀ x ∈ Icc a b, realPt (s.sign * x) ∉ X.trace := by
  have hR : OpenReading u s ((fun x => s.sign * x) '' Ioo a b) r := by
    refine ⟨(Homeomorph.mulLeft₀ _ (N7_3Fin.sign_ne s)).isOpenMap _ isOpen_Ioo, ?_, ?_, ?_⟩
    · exact (isConnected_Ioo hab).image _ (continuous_const.mul continuous_id).continuousOn
    · rintro _ ⟨x, hx, rfl⟩
      show 0 < s.sign * (s.sign * x)
      rw [← mul_assoc, N7_3Fin.sign_sq, one_mul]; exact ha.trans hx.1
    · rintro _ ⟨x, hx, rfl⟩
      have e : |s.sign * x| = x := by
        have h3 : 0 ≤ x := (ha.trans hx.1).le
        cases s <;> simp [Side.sign, abs_of_nonneg h3]
      beta_reduce
      rw [e]; exact h x hx
  filter_upwards [N5_1Full.n5_1_full k u s _ r hk hu hR hr, ae_miss hk hu ha h1, ae_miss hk hu (ha.trans hab) h2]
    with X a1 a2 a3 x hx hX
  rcases hx.1.eq_or_lt with e | e
  · exact a2 (e ▸ hX)
  rcases hx.2.eq_or_lt with e' | e'
  · exact a3 (e' ▸ hX)
  exact disjoint_left.1 a1 (show s.sign * x ∈ X.realTrace from hX) ⟨x, ⟨e, e'⟩, rfl⟩

/-- **The rest stays near infinity with positive probability.** -/
theorem rest_far (hk : ordinary k) {v : Word} (hv : v.ready) {f : SphereMap} (hf : ContinuousOn f (closure half))
    (hfp : f pole = pole) {a : Curve} (ha : Middle a) {O V : Set Sph} (hO : IsOpen O) (haO : ∀ p ∈ a.trace, f p ∈ O)
    (hV : IsClosed V) (hVp : pole ∈ V) (h0V : f (pt 0) ∉ V)
    (hfar : ∀ (s : Side) (r : ℝ), 0 < r → f (realPt (s.sign * r)) ∈ O →
      crit k < v.cum s r ∧ (f (realPt (s.sign * r)) ∈ V ∨ -2 < v.cum s r)) :
    ¬ ∀ᵐ Z ∂chordal k v, ¬ ((∀ p ∈ (Z.through (closure half ∩ f ⁻¹' V)).trace, p ∈ closure half ∧ f p ∈ O) ∧
      (Z.through (closure half ∩ f ⁻¹' V)).finish ∈ closure half ∩ f ⁻¹' V) := by
  intro hall
  obtain ⟨hP1, hP2⟩ := N13_2Fin.pull_spec hf hO
  obtain ⟨h, α, β, hh, h0, hα, hαβ, hreal, hdeep, hsub, -⟩ := exists_tube ha hP1 fun p hp =>
    (hP2 p (ha.1.2.2 hp)).2 (haO p hp)
  have hsO : ∀ p ∈ closure half, h p ∈ closure half ∧ f (h p) ∈ O := fun p hp =>
    ⟨hh.maps hp, (hP2 _ (hh.maps hp)).1 (hsub ⟨p, hp, rfl⟩)⟩
  set β' : Side → ℝ := fun s => β s + 1 with hβ'
  have hββ : ∀ s, β s < β' s := fun s => lt_add_one _
  have hαβ' : ∀ s, α s < β' s := fun s => (hαβ s).trans (hββ s)
  -- the real points off the gaps
  have hre : ∀ (e : Side) (r : ℝ), 0 ≤ r → r ∉ Ico (α e) (β' e) → ∃ t, h (realPt (e.sign * r)) = realPt t := fun e r hr hn => by
    rcases hr.eq_or_lt with h1 | h1
    · exact ⟨0, by rw [← h1, mul_zero, N7_3Fin.realPt_zero, h0]⟩
    · refine hreal e r h1 fun h2 => hn ⟨h2.1, h2.2.trans_lt (hββ e)⟩
  obtain ⟨u, hu, hu1, hu2⟩ := gap_word hh h0 hv α β' (fun e => (hα e).le) (fun e => .inl (hα e)) 0 hre
  -- the sums of the new word beyond a gap
  have hbey : ∀ (e : Side) (r : ℝ), 0 < r → r ∉ Ico (α e) (β' e) →
      ∃ t, 0 < t ∧ h (realPt (e.sign * r)) = realPt (e.sign * t) ∧ u.cum e r = v.cum e t := fun e r hr hn => by
    obtain ⟨t, ht⟩ := hre e r hr.le hn
    have h1 := Emb.side hh h0 hr.le ht
    refine ⟨|t|, ?_, by rw [ht, ← h1], by rw [hu1 e r hr.le hn, rl_of ht]⟩
    refine lt_of_le_of_ne (abs_nonneg t) fun h2 => ?_
    have h3 : t = 0 := abs_eq_zero.1 h2.symm
    rw [h3, N7_3Fin.realPt_zero, ← h0] at ht
    have h4 := hh.inj (realPt_mem _) pt_zero_mem ht
    rw [← N7_3Fin.realPt_zero] at h4
    have h5 := realPt_inj h4
    cases e <;> simp only [Side.sign] at h5 <;> linarith
  have hcr : crit k < 0 := by have := hk.2; unfold crit; linarith
  have hav : avoid k ≤ 0 := by have := hk.2; unfold avoid; linarith
  have hgap : ∀ e : Side, ∀ᵐ X ∂chordal k u, ∀ x ∈ Icc (α e) (β' e), realPt (e.sign * x) ∉ X.trace := fun e => by
    refine ae_gap hk hu (hα e) (hαβ' e) hav (fun x hx => hu2 e x ⟨hx.1.le, hx.2⟩) (by rw [hu2 e _ ⟨le_rfl, hαβ' e⟩]; exact hcr) ?_
    have hb0 : 0 < β' e := (hα e).trans (hαβ' e)
    obtain ⟨t, ht, h1, h2⟩ := hbey e (β' e) hb0 fun h3 => lt_irrefl _ h3.2
    rw [h2]
    exact (hfar e t ht (by rw [← h1]; exact (hsO _ (realPt_mem _)).2)).1
  -- the comparison
  set G : Set ℝ := {x | ∃ e : Side, ∃ r ∈ Icc (α e) (β' e), x = e.sign * r} with hG
  have hGr : ∀ x, 0 < x → (x ∈ G ↔ x ∈ Icc (α .right) (β' .right)) := fun x hx => by
    constructor
    · rintro ⟨e, r, hr, h1⟩
      cases e
      · have := hα .left; simp only [Side.sign] at h1; linarith [hr.1]
      · simp only [Side.sign, one_mul] at h1; rw [h1]; exact hr
    · intro h1; exact ⟨.right, x, h1, by simp [Side.sign]⟩
  have hGl : ∀ x, 0 < x → (x ∈ ng G ↔ x ∈ Icc (α .left) (β' .left)) := fun x hx => by
    constructor
    · rintro ⟨e, r, hr, h1⟩
      cases e
      · simp only [Side.sign, neg_mul, one_mul, neg_inj] at h1; rw [h1]; exact hr
      · have := hα .right; simp only [Side.sign] at h1; linarith [hr.1]
    · intro h1; exact ⟨.left, x, h1, by simp [Side.sign]⟩
  have hG0 : (0 : ℝ) ∉ G := by
    rintro ⟨e, r, hr, h1⟩
    have := hα e
    cases e <;> simp only [Side.sign] at h1 <;> linarith [hr.1]
  set D : Set ℝ := {z | h (realPt z) ∈ half} with hD
  have H1 : Rgn 1 D G := ⟨0, α .right, β' .right, le_rfl, hG0, hα _, hαβ' _, hGr, by
    obtain ⟨x, hx, h1⟩ := hdeep .right
    exact ⟨x, by simpa [hD, Side.sign] using h1, hx⟩, fun x hx => hx.2⟩
  have H2 : Rgn 1 (ng D) (ng G) := ⟨0, α .left, β' .left, le_rfl, by simpa [ng] using hG0, hα _, hαβ' _, hGl, by
    obtain ⟨x, hx, h1⟩ := hdeep .left
    exact ⟨x, by simpa [hD, Side.sign, ng] using h1, hx⟩, fun x hx => hx.2⟩
  have hoffG : ∀ (e : Side) (r : ℝ), 0 ≤ r → e.sign * r ∉ G → r ∉ Ico (α e) (β' e) := fun e r _ h1 h2 =>
    h1 ⟨e, r, ⟨h2.1, h2.2.le⟩, rfl⟩
  have M : Md h D G u v := ⟨hh, h0, fun x hx => by
      obtain ⟨e, h1⟩ := sgn_abs x
      rw [h1] at hx ⊢
      exact hre e _ (abs_nonneg _) (hoffG e _ (abs_nonneg _) hx), fun z hz => hz, hu, hv, fun e r hr hx =>
      (hu1 e r hr (hoffG e r hr hx)).symm⟩
  have hGc : IsCompact G := Rgn.compact' H1 H2
  set V' := closure half ∩ f ⁻¹' V with hV'
  have hV'c : IsClosed V' := pre_closed hf hV
  have hM : MeasurableSet {Y : Curve | Y.trace ⊆ h '' OffS G ∧ Y.finish ∈ V'} :=
    (meas_offS hh hGc).inter (hV'c.preimage N17_2Ends.continuous_finish).measurableSet
  have key := (multi hk H1 H2 M V' hV'c (fun h1 => h0V h1.2) _ hM fun Y hY => hY.1).2 (hall.mono fun Z hZ hZ' => hZ ⟨fun p hp => by
    obtain ⟨z, hz, rfl⟩ := hZ'.1 hp
    exact hsO z hz.1, hZ'.2⟩)
  have : IsProbabilityMeasure (chordal k u) := StageLaw.isProbabilityMeasure_chordal hk.1 hu.1
  obtain ⟨X, x1, x2, x3, x4, x5⟩ := (key.and ((N3_2.ae_trace hk.1 hu.1).and ((ae_finish hk hu).and
    ((hgap .left).and (hgap .right))))).exists
  have hXG : X.trace ⊆ OffS G := fun p hp => ⟨x2 hp, by
    rintro ⟨_, ⟨e, r, hr, rfl⟩, rfl⟩
    cases e
    · exact x4 r hr hp
    · exact x5 r hr hp⟩
  have hXm : (X.map h).trace = h '' X.trace := trace_map_on cpt_half x2 hh.cont
  refine x1 ⟨(thr_sub _ _).trans (by rw [hXm]; exact image_mono hXG), ?_⟩
  rw [through_fin]
  refine N4_6ClosedHit.first_hits hV'c (not_disjoint_iff.2 ⟨(X.map h).finish, finish_mem _, ?_⟩)
  rw [N6_4Fin.finish_map_on x2 hh.cont]
  rcases x3 with h1 | ⟨s, x, hx, h1, h2⟩
  · rw [h1, hh.inf]; exact ⟨pole_mem, by rw [mem_preimage, hfp]; exact hVp⟩
  · have hx0 : 0 < |x| := abs_pos.2 fun h3 => by rw [h3] at hx; simp [Side.ray] at hx
    have hx' : x = s.sign * |x| := by rw [abs_side (le_of_lt hx), ← mul_assoc, N7_3Fin.sign_sq, one_mul]
    have hn : |x| ∉ Ico (α s) (β' s) := fun h3 => by rw [hu2 s _ h3] at h2; linarith
    obtain ⟨t, ht, h4, h5⟩ := hbey s |x| hx0 hn
    rw [← hx'] at h4
    rw [h1, h4]
    refine ⟨realPt_mem _, ?_⟩
    have h6 := hfar s t ht (by rw [← h4]; exact (hsO _ (realPt_mem _)).2)
    exact h6.2.resolve_right (not_lt.2 (by rw [← h5]; exact h2))

end IGBlueprint.Lib.N77_3Fin.Sup
