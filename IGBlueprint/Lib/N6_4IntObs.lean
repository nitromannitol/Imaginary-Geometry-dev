import IGBlueprint.Lib.N6_4IntMatch
import IGBlueprint.Lib.N4_6PhysicalRun
import IGBlueprint.Lib.N4_6LandingDensity

/-! Node 6.4, interior tips. Observation intervals and the matched track. A
stage that stays in the image of an open physical set between a cut and an
interior stop is observed in that set by its bank view from the cut until
some time after the stop. If two stage segments correspond through a
locally injective map at two matched cuts, every point of the second trace
between its cuts is the image of a point of the first trace between its
cuts. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N6_4

open IGBlueprint InteractingSLE
open IGBlueprint.Lib.N4_6PrefixGeom IGBlueprint.Lib.N4_6ClockAlive IGBlueprint.Lib.StrongMarkov
open IGBlueprint.Lib.N4_6LandingDensity IGBlueprint.Lib.N4_6ClearArc IGBlueprint.Lib.N4_6PhysicalRun
open IGBlueprint.Lib.N2_8

/-- The trace of a mapped curve is the image of its trace. -/
theorem trace_map_of_injOn {c : Curve} {F : SphereMap} {K : Set Sph} (hK : IsCompact K)
    (hc : c.trace ⊆ K) (hF : ContinuousOn F K) (hFi : InjOn F K) (hne : ¬ c.trace.Subsingleton) :
    (c.map F).trace = F '' c.trace := by
  obtain ⟨-,-,hsurj,-,-,hrun,-⟩ := N5_4.mapped_prefix_clock hK hc hF hFi hne
  ext y
  constructor
  · rintro ⟨τ,hτ,rfl⟩
    obtain ⟨u,hu⟩ := hsurj ⟨τ,hτ⟩
    refine ⟨c.run u,⟨u,u.2,rfl⟩,?_⟩
    rw [← hrun u,hu]
  · rintro ⟨_,⟨u,hu,rfl⟩,rfl⟩
    refine ⟨_,?_,hrun ⟨u,hu⟩⟩
    exact Subtype.coe_prop _

/-- **Observation interval.** -/
theorem exists_int_observation {C : Cap} {A : BankView} {v : ℝ} {s : Side}
    (hA : A.good C v s) {a : Stage} (hg : a.generated) (hW : Continuous a.W) (h0 : a.W 0 = 0)
    (hs : SimpleStage a) {T t : ℝ≥0} (hTt : T ≤ t) (htL : (t : ℝ≥0∞) < a.life)
    {O : Set ℂ} (hO : IsOpen O) (hOC : O ⊆ points C.inside)
    (hobs : ∀ u ∈ Icc T t, ∃ p' ∈ O, pt (a.η u) = A.f (pt p')) :
    ∃ d, cl a t < d ∧ d < 1 ∧ ∀ τ ∈ Icc (cl a T) d,
      a.path.run τ ∈ A.neighborhood C ∧ bankRun C A a.path τ ∈ O := by
  have hl : 0 < a.life := lt_of_le_of_lt bot_le htL
  have hL := clock_raw_pos_alive hg hW h0 hl
  have htcl := cl_lt_one hg hs hL htL
  have hK (w : ℂ) (hw : w ∈ points C.inside) : pt w ∈ closure (onSphere C.inside) :=
    subset_closure ⟨w,hw,rfl⟩
  have hgood (τ : ℝ) (p' : ℂ) (hp' : p' ∈ O) (he : a.path.run τ = A.f (pt p')) :
      a.path.run τ ∈ A.neighborhood C ∧ bankRun C A a.path τ ∈ O := by
    refine ⟨he ▸ ⟨pt p',hK p' (hOC hp'),rfl⟩,?_⟩
    unfold bankRun
    rw [he,inverse_left hA (hK p' (hOC hp'))]
    exact hp'
  obtain ⟨p,hpO,hpt⟩ := hobs t ⟨hTt,le_rfl⟩
  have hne (w : ℂ) (hw : w ∈ points C.inside) : A.f (pt w) ≠ pole :=
    fun he => hA.2.2.2.2.1 ⟨pt w,hK w hw,he⟩
  have hgpt (w : ℂ) (hw : w ∈ points C.inside) : pt (localCoord A.f w) = A.f (pt w) :=
    N4_5.pt_value' (hne w hw)
  obtain ⟨ρ₁,hρ₁,hρ₁O⟩ := Metric.isOpen_iff.1 hO p hpO
  have hball : ball p ρ₁ ⊆ points C.inside := hρ₁O.trans hOC
  have hgd : DifferentiableOn ℂ (localCoord A.f) (ball p ρ₁) := hA.2.2.2.2.2.1.mono hball
  have hp₁ : p + ((ρ₁/2 : ℝ) : ℂ) ∈ ball p ρ₁ := by
    rw [Metric.mem_ball,Complex.dist_eq,add_sub_cancel_left,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (by positivity : (0 : ℝ) < ρ₁/2)]
    linarith
  have hnc : ∃ x ∈ ball p ρ₁, ∃ y ∈ ball p ρ₁, localCoord A.f x ≠ localCoord A.f y := by
    refine ⟨p,mem_ball_self hρ₁,p + ((ρ₁/2 : ℝ) : ℂ),hp₁,fun he => ?_⟩
    have h1 : A.f (pt p) = A.f (pt (p + ((ρ₁/2 : ℝ) : ℂ))) := by
      rw [← hgpt _ (hball (mem_ball_self hρ₁)),← hgpt _ (hball hp₁),he]
    have h2 := OnePoint.coe_injective (hA.2.2.1 (hK _ (hball (mem_ball_self hρ₁))) (hK _ (hball hp₁)) h1)
    have h3 := congrArg Complex.re h2
    simp only [Complex.add_re,Complex.ofReal_re] at h3
    linarith
  have hWo : IsOpen (localCoord A.f '' ball p ρ₁) :=
    IGBlueprint.Lib.N29_3L.isOpen_image_ball hgd hnc le_rfl
  have hU : IsOpen ((fun w : ℂ => pt w) '' (localCoord A.f '' ball p ρ₁)) :=
    OnePoint.isOpenMap_coe _ hWo
  have htU : a.path.run (cl a t) ∈ (fun w : ℂ => pt w) '' (localCoord A.f '' ball p ρ₁) := by
    rw [run_cl_eq hg hL,hpt,← hgpt p (hOC hpO)]
    exact ⟨_,⟨p,mem_ball_self hρ₁,rfl⟩,rfl⟩
  have hcw : ContinuousWithinAt a.path.run unitInterval (cl a t) :=
    N1_2.continuousOn_run a.path _ (cl_mem a t)
  obtain ⟨ε,hε,hεU⟩ := Metric.mem_nhdsWithin_iff.1 (hcw.preimage_mem_nhdsWithin (hU.mem_nhds htU))
  refine ⟨min (cl a t + ε/2) ((cl a t + 1)/2),lt_min (by linarith) (by linarith),
    (min_le_right _ _).trans_lt (by linarith),?_⟩
  intro τ hτ
  rcases le_or_gt τ (cl a t) with hle | hgt
  · have hτI : τ ∈ Ico (0 : ℝ) 1 := ⟨(cl_mem a T).1.trans hτ.1,hle.trans_lt htcl⟩
    obtain ⟨u,huL,hcu,hru⟩ := exists_alive_time_of_run hg hW h0 hl hτI
    have hTL : (T : ℝ≥0∞) < a.life := lt_of_le_of_lt (by exact_mod_cast hTt) htL
    have hTu : T ≤ u := by
      by_contra hn
      push_neg at hn
      have := cl_strict hg hs hL huL hTL hn
      rw [hcu] at this
      exact absurd hτ.1 (not_le.2 this)
    have hut : u ≤ t := by
      by_contra hn
      push_neg at hn
      have := cl_strict hg hs hL htL huL hn
      rw [hcu] at this
      exact absurd hle (not_le.2 this)
    obtain ⟨p',hp',he⟩ := hobs u ⟨hTu,hut⟩
    exact hgood τ p' hp' (hru.trans he)
  · have hτb : τ ∈ ball (cl a t) ε ∩ unitInterval := by
      refine ⟨?_,⟨(cl_mem a t).1.trans hgt.le,?_⟩⟩
      · rw [Metric.mem_ball,Real.dist_eq,abs_of_pos (by linarith)]
        have := hτ.2.trans (min_le_left _ _)
        linarith
      · have := hτ.2.trans (min_le_right _ _)
        linarith
    obtain ⟨_,⟨w,hw,rfl⟩,he⟩ := hεU hτb
    exact hgood τ w (hρ₁O hw) (by rw [← hgpt w (hball hw)]; exact he.symm)

/-- **Matched track.** Between matched cuts every point of the second trace
is the image of a point of the first trace between its cuts. -/
theorem matched_track {Φ : SphereMap} {K₀ : Set Sph} (hK₀ : IsCompact K₀)
    (hΦc : ContinuousOn Φ K₀) (hΦi : InjOn Φ K₀)
    {a b : Stage} (hga : a.generated) (hgb : b.generated) (hsb : SimpleStage b)
    {T t Q q : ℝ≥0} (hTt : T ≤ t) (hQq : Q ≤ q) (hqL : (q : ℝ≥0∞) < b.life)
    (htK : (a.segment t).trace ⊆ K₀) (hTne : ¬ (a.segment T).trace.Subsingleton)
    (hsegT : (a.segment T).map Φ = b.segment Q) (hsegt : (a.segment t).map Φ = b.segment q)
    (htipQ : pt (b.η Q) = Φ (pt (a.η T))) :
    ∀ u ∈ Icc Q q, ∃ u' ∈ Icc T t, pt (b.η u) = Φ (pt (a.η u')) := by
  intro u hu
  have hTtr : (a.segment T).trace ⊆ (a.segment t).trace := by
    rw [trace_segment_generated hga,trace_segment_generated hga]
    exact image_mono (image_mono (Icc_subset_Icc_right hTt))
  have hne : ¬ (a.segment t).trace.Subsingleton := fun h => hTne (h.anti hTtr)
  have htrq : (b.segment q).trace = Φ '' (a.segment t).trace := by
    rw [← hsegt]
    exact trace_map_of_injOn hK₀ htK hΦc hΦi hne
  have htrQ : (b.segment Q).trace = Φ '' (a.segment T).trace := by
    rw [← hsegT]
    exact trace_map_of_injOn hK₀ (hTtr.trans htK) hΦc hΦi hTne
  have hbu : pt (b.η u) ∈ (b.segment q).trace := by
    rw [trace_segment_generated hgb]
    exact ⟨b.η u,⟨u,⟨bot_le,hu.2⟩,rfl⟩,rfl⟩
  rw [htrq,trace_segment_generated hga] at hbu
  obtain ⟨_,⟨_,⟨u',hu',rfl⟩,rfl⟩,he⟩ := hbu
  by_cases hlt : u' < T
  · have hin : pt (b.η u) ∈ (b.segment Q).trace := by
      rw [htrQ,trace_segment_generated hga,← he]
      exact mem_image_of_mem Φ ⟨a.η u',⟨u',⟨bot_le,hlt.le⟩,rfl⟩,rfl⟩
    rw [trace_segment_generated hgb] at hin
    obtain ⟨_,⟨u'',hu'',rfl⟩,he''⟩ := hin
    have huL : (u : ℝ≥0∞) < b.life := lt_of_le_of_lt (by exact_mod_cast hu.2) hqL
    have hu''L : (u'' : ℝ≥0∞) < b.life := lt_of_le_of_lt (by exact_mod_cast hu''.2.trans hQq) hqL
    have heq := hsb.1 hu''L huL (OnePoint.coe_injective he'')
    have huQ : u = Q := le_antisymm (heq ▸ hu''.2) hu.1
    exact ⟨T,⟨le_rfl,hTt⟩,by rw [huQ,htipQ]⟩
  · exact ⟨u',⟨not_lt.1 hlt,hu'.2⟩,he.symm⟩

end IGBlueprint.Lib.N6_4
