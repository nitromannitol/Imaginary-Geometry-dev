import IGBlueprint.Lib.N7_4FinD
import IGBlueprint.Lib.N10_6Grow
import IGBlueprint.Lib.S2_N11_4GateMarkov
import IGBlueprint.Lib.N43_3FinRsl

/-!
# Node 78.1, the continuation: a boundary line is determined by its image in the slit

`ae_inn`: the line of a ready word without a threshold on one side is simple, and its points in the half-plane are dense in it. `inn_inj`: two such lines
with the same image under a map which is injective on the half-plane and sends the boundary outside the image of the half-plane are equal.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Moc

open IGBlueprint IGBlueprint.Lib

/-- A simple curve from the origin whose points in the half-plane are dense in it. -/
def Inn (c : Curve) : Prop := c.Simple ∧ c.start = pt 0 ∧ c.trace ⊆ closure (c.trace ∩ half)

theorem Inn.sub {c : Curve} (h : Inn c) : c.trace ⊆ closure half := h.2.2.trans (closure_mono inter_subset_right)

/-- The points of the path of a stage in the half-plane are dense. -/
theorem path_dense {w : Word} {a : Stage} (hF : N7_3Fin.Facts w a) (hl : 0 < a.life) : a.path.trace ⊆ closure (a.path.trace ∩ half) := by
  have hη : Continuous a.η := N2_5.continuous_eta_of_generated hF.gen
  have hc : Continuous fun s => (pt (a.η s) : Sph) := OnePoint.continuous_coe.comp hη
  obtain ⟨φ, hm, hsurj, hφ0, hφ1, hrun, hlife⟩ := N5_2Fin.path_clock hF.gen hF.simple hl
  -- the points at finite times lie on the path
  have hmem : ∀ s : ℝ≥0, (s : ℝ≥0∞) < a.life → pt (a.η s) ∈ a.path.trace := fun s hs => by
    have h0 : (0:ℝ) < 1 + s := by positivity
    have hu : (s : ℝ) / (1 + s) ∈ Icc (0:ℝ) 1 := ⟨by positivity, by rw [div_le_one h0]; linarith⟩
    have h1 := hrun ⟨_, hu⟩
    have h2 : (s : ℝ) / (1 + s) < 1 := by rw [div_lt_one h0]; linarith
    have h3 : ((s : ℝ) / (1 + s) / (1 - s / (1 + s))).toNNReal = s := by
      have : (s : ℝ) / (1 + s) / (1 - s / (1 + s)) = s := by field_simp; ring
      rw [this, Real.toNNReal_coe]
    refine ⟨φ ⟨_, hu⟩, (φ ⟨_, hu⟩).2, h1.trans ?_⟩
    unfold Stage.fromTime
    simp only [h2, h3, ite_true]
  have key : ∀ s : ℝ≥0, (s : ℝ≥0∞) < a.life → pt (a.η s) ∈ closure (a.path.trace ∩ half) := fun s hs => by
    obtain ⟨t, h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hs
    have h3 : s < t := ENNReal.coe_lt_coe.1 h1
    have h4 := N10_6.dense_interior hF.gen hF.frozen.1 hF.zero (pos_of_gt h3) h2 ⟨zero_le, h3.le⟩
    refine closure_mono ?_ (image_closure_subset_closure_image hc (mem_image_of_mem _ h4))
    rintro _ ⟨r, ⟨hr, hr'⟩, rfl⟩
    exact ⟨hmem r ((ENNReal.coe_lt_coe.2 hr).trans h2), a.η r, hr', rfl⟩
  have hlt : ∀ t ∈ Ico (0:ℝ) 1, a.path.run t ∈ closure (a.path.trace ∩ half) := fun t ht => by
    obtain ⟨u, hu⟩ := hsurj ⟨t, ht.1, ht.2.le⟩
    have hu' : (φ u : ℝ) = t := congrArg Subtype.val hu
    obtain ⟨h1, h2⟩ := hlife u (by rw [hu']; exact ht.2)
    rw [← hu', hrun u]
    unfold Stage.fromTime
    simp only [h1, ite_true]
    exact key _ h2
  rintro _ ⟨t, ht, rfl⟩
  rcases ht.2.lt_or_eq with h | h
  · exact hlt t ⟨ht.1, h⟩
  · have h1 : (1:ℝ) ∈ closure (Ico (0:ℝ) 1) := by rw [closure_Ico zero_ne_one]; exact ⟨zero_le_one, le_rfl⟩
    have h2 : ContinuousWithinAt a.path.run (Ico 0 1) 1 := ((N1_2.continuousOn_run a.path) 1 ⟨zero_le_one, le_rfl⟩).mono Ico_subset_Icc_self
    rw [h]
    exact isClosed_closure.closure_subset (h2.mem_closure h1 fun t ht => hlt t ht)

/-- **Almost every line is determined by its points in the half-plane.** -/
theorem ae_inn {k : ℝ} (hk : flowing k) {v : Word} (hv : v.ready) {s : Side} (hs : ∀ r, 0 ≤ r → -2 < v.cum s r) :
    ∀ᵐ h ∂v.field k, Inn (graphPath k v h) := by
  have ho : ordinary k := ⟨hk.1, hk.2.le⟩
  obtain ⟨h1, h2, h3, -⟩ := N8_1Fin.rdr_spec ho hv
  have h5 : ∀ᵐ c ∂chordal k v, 0 < (N8_1Fin.rdr k v c).life := by
    have h := N6_2Assembly.ae_life_pos ho hv
    rw [← h2] at h
    exact ae_of_ae_map h1.aemeasurable h
  have h6 : ∀ᵐ c ∂chordal k v, c.trace ⊆ closure (c.trace ∩ half) := by
    filter_upwards [h3, h5] with c hc hl
    have := path_dense hc.2 hl
    rwa [hc.1] at this
  rw [← N15_6.paired_fst hk.1 hv.1] at h6
  have h7 := N5_2Fin.ae_graph hk.1 hv.1 (Q := fun x => x.1.trace ⊆ closure (x.1.trace ∩ half)) (ae_of_ae_map measurable_fst.aemeasurable h6)
  filter_upwards [h7, N7_4Fin.ae_line ho hv, N7_4Fin.ae_simple_line ho hv (s := s.opp) (fun r hr => by
    have : s.opp.opp = s := by cases s <;> rfl
    rw [this]; exact hs r hr)] with h a b c
  exact ⟨c, b.zero, a⟩

/-- **The image determines the line.** -/
theorem inn_inj {F : SphereMap} (hF : ContinuousOn F (closure half)) (hi : InjOn F half) (hb : ∀ p ∈ closure half, p ∉ half → F p ∉ F '' half)
    {c c' : Curve} (hc : Inn c) (hc' : Inn c') (h : c.map F = c'.map F) : c = c' := by
  have key : ∀ {c c' : Curve}, Inn c → Inn c' → c.map F = c'.map F → c.trace ⊆ c'.trace := fun {c c'} hc hc' h => by
    have himg : F '' c.trace = F '' c'.trace := by
      rw [← N19_2.trace_map_eq hc.sub hF, ← N19_2.trace_map_eq hc'.sub hF, h]
    refine hc.2.2.trans (closure_minimal ?_ (N19_2.isCompact_trace c').isClosed)
    rintro p ⟨h1, h2⟩
    obtain ⟨p', h3, h4⟩ := himg ▸ mem_image_of_mem F h1
    by_cases h5 : p' ∈ half
    · rw [← hi h5 h2 h4]; exact h3
    · exact absurd ⟨p, h2, h4.symm⟩ (hb p' (hc'.sub h3) h5)
  exact N11_4Gate.eq_of_trace hc.1 hc'.1 (hc.2.1.trans hc'.2.1.symm) (Subset.antisymm (key hc hc' h) (key hc' hc h.symm))

end IGBlueprint.Lib.N78_Moc
