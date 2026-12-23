import IGBlueprint.Lib.N77_3FinRcm
import IGBlueprint.Lib.N77_3FinPull

/-!
# Node 77.3: the path up to a closed set, read through a map

`through_map`: the image of the path up to its first visit of `V` is the image path up to its first visit of `V'`, if on
the part in question `V` is the set of the points with image in `V'`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N77_3Fin.Sup

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N11_1FinFin (upTo upTo_one upTo_clock clock_exists prefix_iff map_path map_upTo)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

local notation "𝕀" => Icc (0 : ℝ) 1

/-- The clock of an image path. -/
theorem map_clock {c : Curve} {F : SphereMap} (hF : ContinuousOn F c.trace) : ∃ φ : ℝ → ℝ, MonotoneOn φ 𝕀 ∧
    MapsTo φ 𝕀 𝕀 ∧ φ 1 = 1 ∧ (∀ t ∈ 𝕀, ∃ s ∈ 𝕀, φ s = t) ∧ (∀ s ∈ 𝕀, (c.map F).run (φ s) = F (c.run s)) ∧
      ∀ x ∈ 𝕀, (c.part 0 x).map F = (c.map F).part 0 (φ x) := by
  have hc := N1_2.continuousOn_run c
  have hFc : ContinuousOn (F ∘ c.run) 𝕀 := hF.comp hc (mapsTo_image _ _)
  obtain ⟨φ, h1, h2, h3, h4, h5, h5', h6⟩ := clock_exists hFc
  rw [← map_run hF] at h6
  refine ⟨φ, h1, h3, h5, h5', h6, fun x hx => ?_⟩
  have hs : Icc 0 x ⊆ 𝕀 := Icc_subset_Icc_right hx.2
  have e1 : c.part 0 x = upTo c.run x := N5_2.ofFun_congr fun s _ => by simp
  have e2 : (c.map F).part 0 (φ x) = upTo (c.map F).run (φ x) := N5_2.ofFun_congr fun s _ => by simp
  rw [e1, e2, map_upTo hx.1 (hc.mono hs) (hF.mono (image_mono hs))]
  exact upTo_clock hx.1 h4 rfl (h1.mono hs) (h2.mono hs)
    ((N1_2.continuousOn_run _).mono (Icc_subset_Icc_right (h3 hx).2)) fun s hs' => (h6 s (hs hs')).symm

variable {K E V V' : Set Sph} {F : SphereMap} {c : Curve}

theorem not_before {c : Curve} {V : Set Sph} {u : ℝ} (hu : u ∈ 𝕀) (h : u < c.firstTime V) : c.run u ∉ V :=
  fun h1 => absurd (N15_3G1Cut.firstTime_le hu h1) (not_le.2 h)

/-- **The first visit read through a map.** -/
theorem through_map (hF : ContinuousOn F K) (hc : c.trace ⊆ K) (hV : IsClosed V) (hV' : IsClosed V')
    (hm : ∀ x ∈ E, x ∈ V ↔ F x ∈ V') (h : (c.through V).trace ⊆ E) :
    (c.map F).through V' = (c.through V).map F := by
  obtain ⟨φ, h1, h2, h3, h4, h5, h6⟩ := map_clock (hF.mono hc)
  have hT := N15_3G1Cut.firstTime_mem c V
  set T := c.firstTime V with hTd
  have hin : ∀ s ∈ Icc 0 T, c.run s ∈ E := fun s hs => h (by rw [N6_3Fin.trace_through]; exact ⟨s, hs, rfl⟩)
  have hb : ∀ u ∈ 𝕀, u < φ T → (c.map F).run u ∉ V' := fun u hu hut => by
    obtain ⟨s, hs, rfl⟩ := h4 u hu
    have hst : s < T := lt_of_not_ge fun h7 => absurd (h1 hT hs h7) (not_le.2 hut)
    rw [h5 s hs, ← hm _ (hin s ⟨hs.1, hst.le⟩)]
    exact not_before hs hst
  have key : (c.map F).firstTime V' = φ T := by
    by_cases hd : Disjoint c.trace V
    · have hT1 : T = 1 := N2_9.firstTime_eq_one fun u hu => disjoint_left.1 hd (N17_2Chart.rep_mem_trace c u) hu
      rw [hT1, h3]
      refine N2_9.firstTime_eq_one fun u hu => ?_
      obtain ⟨s, hs, e⟩ := h4 u u.2
      have e1 : (c.map F).rep u = F (c.run s) := by rw [← h5 s hs, e, ← N1_2.run_eq_rep]
      rw [e1, ← hm _ (hin s ⟨hs.1, by rw [hT1]; exact hs.2⟩)] at hu
      exact disjoint_left.1 hd ⟨s, hs, rfl⟩ hu
    · have h7 : c.run T ∈ V := N4_6ClosedHit.first_hits hV hd
      refine le_antisymm (N15_3G1Cut.firstTime_le (h2 hT) ?_) ?_
      · rw [h5 T hT]; exact (hm _ (hin T ⟨hT.1, le_rfl⟩)).1 h7
      · exact le_firstTime' hV' (h2 hT).2 hb
  show (c.map F).part 0 ((c.map F).firstTime V') = (c.part 0 T).map F
  rw [key, h6 T hT]
where
  le_firstTime' {c : Curve} {V' : Set Sph} {t : ℝ} (hV' : IsClosed V') (ht : t ≤ 1)
      (h : ∀ u ∈ 𝕀, u < t → c.run u ∉ V') : t ≤ c.firstTime V' := by
    by_contra h1
    have h2 := N15_3G1Cut.firstTime_mem c V'
    refine h _ h2 (not_le.1 h1) (N4_6ClosedHit.first_hits hV' fun hd => ?_)
    have h3 : c.firstTime V' = 1 := N2_9.firstTime_eq_one fun u hu => disjoint_left.1 hd (N17_2Chart.rep_mem_trace c u) hu
    exact h1 (by rw [h3]; exact ht)

/-- The part of the path stays in `E` if its image stays in the image of `E`. -/
theorem through_back (hF : ContinuousOn F K) (hc : c.trace ⊆ K) (hV' : IsClosed V')
    (hm : ∀ x ∈ E, x ∈ V ↔ F x ∈ V') (hE : ∀ z ∈ K, F z ∈ F '' E → z ∈ E) (h : ((c.map F).through V').trace ⊆ F '' E) :
    (c.through V).trace ⊆ E := by
  obtain ⟨φ, h1, h2, h3, h4, h5, h6⟩ := map_clock (hF.mono hc)
  have hT := N15_3G1Cut.firstTime_mem c V
  have hT' := N15_3G1Cut.firstTime_mem (c.map F) V'
  set T' := (c.map F).firstTime V' with hTd
  have hin : ∀ s ∈ 𝕀, φ s ≤ T' → c.run s ∈ E := fun s hs hst => by
    refine hE _ (hc ⟨s, hs, rfl⟩) ?_
    rw [← h5 s hs]
    exact h (by rw [N6_3Fin.trace_through]; exact ⟨φ s, ⟨(h2 hs).1, hst⟩, rfl⟩)
  rw [N6_3Fin.trace_through]
  rintro _ ⟨s, hs, rfl⟩
  have hsI : s ∈ 𝕀 := ⟨hs.1, hs.2.trans hT.2⟩
  refine hin s hsI (not_lt.1 fun hlt => ?_)
  obtain ⟨s₀, hs₀, e⟩ := h4 T' hT'
  have h7 : s₀ < s := lt_of_not_ge fun h8 => absurd (h1 hsI hs₀ h8) (not_le.2 (e ▸ hlt))
  have hd : ¬ Disjoint (c.map F).trace V' := fun hd => by
    have h8 : T' = 1 := N2_9.firstTime_eq_one fun u hu => disjoint_left.1 hd (N17_2Chart.rep_mem_trace _ u) hu
    exact absurd (h2 hsI).2 (not_le.2 (h8 ▸ hlt))
  have h8 : F (c.run s₀) ∈ V' := by rw [← h5 s₀ hs₀, e]; exact N4_6ClosedHit.first_hits hV' hd
  exact not_before hs₀ (h7.trans_le hs.2) ((hm _ (hin s₀ hs₀ e.le)).2 h8)

/-- The first visit of a larger set, when it is a visit of the smaller one. -/
theorem through_of_mem {D : Set Sph} (hVD : V ⊆ D) (h : c.run (c.firstTime D) ∈ V) : c.through V = c.through D := by
  have e : c.firstTime V = c.firstTime D := by
    refine le_antisymm (N15_3G1Cut.firstTime_le (N15_3G1Cut.firstTime_mem c D) h) ?_
    refine le_csInf ⟨1, mem_insert _ _⟩ fun s hs => ?_
    rcases hs with rfl | hs
    · exact (N15_3G1Cut.firstTime_mem c D).2
    · exact N15_3G1Cut.firstTime_le hs.1 (hVD hs.2)
  unfold Curve.through
  rw [e]

/-- A path which ends at its first visit of `D`. -/
theorem through_of_whole {D : Set Sph} (hVD : V ⊆ D) (hc : c.through D = c)
    (h : c.run (c.firstTime D) ∉ V) : c.through V = c := by
  refine N6_3Fin.through_miss (disjoint_left.2 ?_)
  intro p hp hpV
  have hp' := hp
  rw [← hc, N6_3Fin.trace_through] at hp'
  obtain ⟨u, hu, rfl⟩ := hp'
  rcases hu.2.lt_or_eq with h1 | h1
  · exact not_before ⟨hu.1, hu.2.trans (N15_3G1Cut.firstTime_mem c D).2⟩ h1 (hVD hpV)
  · rw [h1] at hpV; exact h hpV

theorem through_sub {D : Set Sph} (hVD : V ⊆ D) : (c.through D).trace ⊆ (c.through V).trace := by
  rw [N6_3Fin.trace_through, N6_3Fin.trace_through]
  refine image_mono (Icc_subset_Icc_right (le_csInf ⟨1, mem_insert _ _⟩ fun s hs => ?_))
  rcases hs with rfl | hs
  · exact (N15_3G1Cut.firstTime_mem c D).2
  · exact N15_3G1Cut.firstTime_le hs.1 (hVD hs.2)

end IGBlueprint.Lib.N77_3Fin.Sup
