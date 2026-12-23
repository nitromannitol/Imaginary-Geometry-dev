import IGBlueprint.Lib.N14_1FinTstBad
import IGBlueprint.Lib.N14_1FinTstArc
import IGBlueprint.Lib.N13_4FinBan

/-!
# Node 14.1, uniqueness: a left curve without bad patterns has its window in a compact family of models

`exists_models`: the compact family of models that belongs to the moduli of the patterns.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N14_1FinTst

open IGBlueprint IGBlueprint.Lib.N10_9Fin IGBlueprint.Lib.N10_7Fin
open IGBlueprint.Lib.N10_8Fin (high_mono low_mono high_not_low not_high_low)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

local notation "I" => unitInterval

theorem band_wd {A : ℝ} {p : Sph} (h : p ∈ band 0 A) : p ∈ Wd (A + 1) := by
  simp only [band, mem_ofPred_eq, zero_add, zero_sub] at h
  exact ⟨N10_9Fin.Ts.not_low_high (by linarith) h.2, not_high_low (by linarith) h.1⟩

/-- The points where the arcs may be. -/
def Fr (A η : ℝ) (q : ℕ → ℝ) : Set Sph := (NrP A η (closure Side.right.physicalRay) ∪ DkP A .left q)ᶜ

/-- **The compact family of models.** -/
theorem exists_models {a η : ℝ} (ha : 0 < a) (hη : 0 < η) {ρ q : ℕ → ℝ} (hρ : ∀ n, 0 < ρ n) (hq : ∀ n, 0 < q n) :
    ∃ θ : ℝ, 0 < θ ∧ θ < π / 8 ∧ ∃ K : Set Curve, IsCompact K ∧ (∀ γ ∈ K, Model a θ γ) ∧
      ∀ {x : Curve} {h : ℝ}, halfChord x → ¬ Occ x.rep (sh h (Bd .left (4 * a + 1) ρ q)) →
        ¬ Occ x.rep (sh h (Nw .left (4 * a + 1) η)) → arc (4 * a) (moveHeight h x) ∈ K := by
  have hA : 0 < 4 * a := by linarith
  obtain ⟨δ, hδ, H⟩ := log_dist (4 * a + 1) (half_pos hη)
  have hF : IsClosed (Fr (4 * a + 1) η q) := ((isOpen_NrP _ _ _).union (isOpen_DkP _ _ _)).isClosed_compl
  have hpi := Real.pi_pos
  refine ⟨min (δ / 2) (π / 16), by positivity, (min_le_right _ _).trans_lt (by linarith),
    N10_9Fin.Ts.Ar (4 * a) ρ (Fr (4 * a + 1) η q), ?_, fun γ hγ => ?_, fun {x h} hx h1 h2 => ?_⟩
  · refine lps_compact hρ ?_ fun c hc => hc.1.2.2.2
    exact ((N17_2Chart.isClosed_traceIn (isClosed_closure.inter (N10_9Fin.isClosed_band 0 _))).inter
      (((N14_1.isClosed_atLevel _).preimage N4_3Start.continuous_start).inter
        (((N14_1.isClosed_atLevel _).preimage N17_2Ends.continuous_finish).inter (isClosed_lps ρ)))).inter
      (N17_2Chart.isClosed_traceIn hF)
  · obtain ⟨h1, h2⟩ := (N10_9Fin.Ts.ar_compact hA hρ hF).2 γ hγ
    refine ⟨h1, h2, hγ.1.2.1, hγ.1.2.2.1, N10_9Fin.Ts.no_interval fun n hn => ?_, fun ζ h3 h4 h5 => ?_⟩
    · exact hγ.2 hn (Or.inr ⟨band_wd (h2 hn).2, n, by rw [dist_self]; exact hq n⟩)
    · have h6 := band_wd (h2 h5).2
      have h7 := min_le_right (δ / 2) (π / 16)
      have h8 := min_le_left (δ / 2) (π / 16)
      have hζ : ζ ∈ win0 (4 * a + 1) := ⟨⟨h3, by linarith⟩, (Wd_log.1 h6).le⟩
      have h9 := H ζ hζ (foot .right ζ) (bank_closed .right _) (by
        rw [norm_foot, show bankCoord .right = 0 from rfl, sub_zero, abs_of_nonneg h3]; linarith)
      exact hγ.2 h5 (Or.inl ⟨h6, _, subset_closure (N9_3Fin.logPoint_bank rfl), by linarith⟩)
  · have hc := N13_4Fin.half_move h hx
    have ho : ∀ O : Set Tr, Occ (moveHeight h x).rep O ↔ Occ x.rep (sh h O) := fun O =>
      N10_9Fin.Ts.occ_image (show Continuous (dl h) from N17_2Rev.continuous_dilation (Real.exp_pos _)) x O
    rw [← ho] at h1 h2
    set c := moveHeight h x
    obtain ⟨u, t, hu, hut, ht, l1, l2, l3, -, -, e⟩ := arc_eq_part hc hA
    rw [e]
    have tr := N15_1.trace_part c hu hut.le ht
    have wd : ∀ i ∈ Icc u t, c.run i ∈ Wd (4 * a + 1) := fun i hi => band_wd (l3 i hi)
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [tr]
      rintro _ ⟨i, hi, rfl⟩
      exact ⟨hc.2.2 ⟨i, ⟨hu.trans hi.1, hi.2.trans ht⟩, rfl⟩, l3 i hi⟩
    · rw [N1_1J.part_start]; exact l1
    · rw [N1_1J.part_finish]; exact l2
    · intro n s w r hsw hwr hd
      by_contra hn
      have hw : ∀ x : I, (c.part u t).rep x ∈ Wd (4 * a + 1) := fun x => by
        have h3 := N17_2Chart.rep_mem_trace (c.part u t) x
        rw [tr] at h3
        obtain ⟨i, hi, e⟩ := h3
        rw [← e]; exact wd i hi
      exact h1 (N10_9Fin.Ts.occ_part hu hut.le ht
        ⟨s, w, r, hsw, hwr, Or.inl ⟨hw s, hw r, hw w, n, hd, Or.inl (not_le.1 hn)⟩⟩)
    · show (c.part u t).trace ⊆ _
      rw [tr]
      rintro _ ⟨i, hi, rfl⟩ hN
      have e2 : c.run i = c.rep ⟨i, hu.trans hi.1, hi.2.trans ht⟩ := by rw [← N17_2Chart.run_coe]
      rw [e2] at hN
      rcases hN with hN | hN
      · exact h2 ⟨_, _, _, le_rfl, le_rfl, hN, hN, hN⟩
      · exact h1 ⟨_, _, _, le_rfl, le_rfl, Or.inr ⟨hN, hN, hN⟩⟩

end IGBlueprint.Lib.N14_1FinTst
