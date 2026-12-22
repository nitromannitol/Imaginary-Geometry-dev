import IGBlueprint.Lib.N8_2FinCut

/-!
# Node 8.2: the law of an active piece cut at a fixed time

`cut_law`: the mean of the value after an active piece, on the event that the piece lives longer than
`t`, is the mean over the part up to `t` of the value of the state at `t`, with the same number of pieces.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N8_2Fin

open IGBlueprint InteractingSLE.MartChar.RealFlow
open IGBlueprint.Lib.N8_1Fin
open IGBlueprint.Lib.N7_3Fin (Fit Facts pushed Drv)
open IGBlueprint.Lib.StageMarkov (rpath stSh)
open IGBlueprint.Lib.N3_2 (fillChart)
open IGBlueprint.Lib.N6_3 (rker measurable_rpath)

variable {k : ℝ} {s : Side}

/-- The value after a piece, from the past driver and the later path. -/
def hP (Φ : Curve → ℝ≥0∞) (V : St → ℝ≥0∞) (x : St) (t : ℝ≥0) (p : (ℚ → ℝ) × Curve) : ℝ≥0∞ :=
  if h : ∃ b : Stage, Pre b ∧ (t : ℝ≥0∞) < b.life ∧ sP t b = p.1 then gP Φ V (cutS x t h.choose) p.2
  else 0

theorem hP_eq {Φ : Curve → ℝ≥0∞} {V : St → ℝ≥0∞} {x : St} {t : ℝ≥0} {a : Stage} (ha : Pre a)
    (hat : (t : ℝ≥0∞) < a.life) (c : Curve) : hP Φ V x t (sP t a, c) = gP Φ V (cutS x t a) c := by
  have h : ∃ b : Stage, Pre b ∧ (t : ℝ≥0∞) < b.life ∧ sP t b = sP t a := ⟨a, ha, hat, rfl⟩
  unfold hP
  rw [dite_eq_left h, cutS_congr x h.choose_spec.1 ha h.choose_spec.2.1 hat h.choose_spec.2.2]

theorem ae_stage (hk : ordinary k) {w : Word} (hw : w.ready) : ∀ᵐ a ∂stageLaw k w, Facts w a := by
  filter_upwards [N7_2Fin.ae_facts hk hw] with a h using ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

/-- **The law of an active piece cut at the time `t`.** -/
theorem cut_law (hk : ordinary k) {x : St} (hx : Tipped x) (hr : x.2.1.ready)
    (hc : ∀ r, 0 ≤ r → avoid k ≤ x.2.1.cum s.opp r) {t : ℝ≥0} (ht : 0 < t) {Φ : Curve → ℝ≥0∞} {n : ℕ}
    (hA : AEMeasurable (fun c => outS Φ (val k s Φ n) x (rdr k x.2.1 c)) (chordal k x.2.1)) :
    AEMeasurable (fun a => val k s Φ (n + 1) (cutS x t a))
        ((stageLaw k x.2.1).restrict {a | (t : ℝ≥0∞) < a.life}) ∧
      ∫⁻ c in {c | (t : ℝ≥0∞) < (rdr k x.2.1 c).life}, outS Φ (val k s Φ n) x (rdr k x.2.1 c)
          ∂chordal k x.2.1 =
        ∫⁻ a in {a | (t : ℝ≥0∞) < a.life}, val k s Φ (n + 1) (cutS x t a) ∂stageLaw k x.2.1 := by
  set w := x.2.1 with hw
  set V := val k s Φ n with hV
  obtain ⟨hR, hRl, -, -⟩ := rdr_spec hk hr
  have : IsProbabilityMeasure (chordal k w) := StageLaw.isProbabilityMeasure_chordal hk.1 hr.1
  have := N6_3.isFiniteKernel_rker hk.1 w t
  set L : Set Stage := {a | (t : ℝ≥0∞) < a.life} with hL
  have hLm : MeasurableSet L := measurableSet_late t
  set P := (chordal k w).restrict (rdr k w ⁻¹' L) with hP'
  have hPm : P.map (rdr k w) = (stageLaw k w).restrict L := by
    rw [hP', ← hRl, Measure.restrict_map hR hLm]
  let S : Stage → (ℚ → ℝ) × Curve := fun a => (sP t a, rpath w t a)
  have hS : Measurable S := (measurable_sP' t).prodMk (measurable_rpath w t)
  -- the value read off the past and the later path
  have h1 : ∀ᵐ c ∂P, outS Φ V x (rdr k w c) = hP Φ V x t (S (rdr k w c)) := by
    rw [ae_restrict_iff' (hR hLm)]
    filter_upwards [ae_outP (s := s) hk hr hc Φ V] with c h2 hct
    obtain ⟨d, hd⟩ := (Pre.of_facts h2.2.1).exists_cuts ht hct
    show _ = hP Φ V x t (sP t _, rpath w t _)
    rw [h2.2.2, hP_eq (Pre.of_facts h2.2.1) hct, rpath_cuts h2.2.1 hd, gP_eq hd.pre,
      cut_out hx (Pre.of_facts h2.2.1) hct hd]
  have hA' : AEMeasurable (fun c => outS Φ V x (rdr k w c)) P := hA.restrict
  have h2 : AEMeasurable (hP Φ V x t) (P.map fun c => S (rdr k w c)) := by
    refine AeFactor.aemeasurable_of_factor (hS.comp hR) hA'.measurable_mk ?_
    filter_upwards [h1, hA'.ae_eq_mk] with c h3 h4
    exact h4.symm.trans h3
  have e1 : (P.map fun c => S (rdr k w c)) = ((stageLaw k w).restrict L).map S := by
    rw [← hPm, Measure.map_map hS hR]
    rfl
  rw [e1] at h2
  obtain ⟨h3, h3m⟩ := markov_lint hk.1 hr.1 ht (past_sP w t) (measurable_sP' t) h2
  -- the sections
  have h4 : ∀ᵐ a ∂(stageLaw k w).restrict L, ∫⁻ c, hP Φ V x t (sP t a, c) ∂rker hk.1 w t a =
      val k s Φ (n + 1) (cutS x t a) := by
    rw [ae_restrict_iff' hLm]
    filter_upwards [N6_3.ae_rker hk.1 hr.1 ht, N15_1M.ae_ready_reword hk.1 hr.1 t, ae_stage hk hr]
      with a h5 h6 h7 hat
    have h8 := reword_lt h7 hat
    have h9 : (cutS x t a).2.1 = a.reword w t := h8.symm
    have hrd : (cutS x t a).2.1.ready := h9 ▸ h6 hat
    rw [← h5 hat]
    show _ = if (cutS x t a).2.1.ready then ∫⁻ c, outS Φ V (cutS x t a) (rdr k (cutS x t a).2.1 c)
      ∂chordal k (cutS x t a).2.1 else _
    rw [ite_eq_left hrd, h9.symm]
    refine lintegral_congr_ae ?_
    have hd : Drv a.toDrive.realDriver t := ⟨h7.frozen.1.comp continuous_real_toNNReal, by
      show a.W (0 : ℝ).toNNReal = 0
      rw [Real.toNNReal_zero, h7.zero], NNReal.coe_pos.2 ht⟩
    filter_upwards [ae_outP (s := s) hk hrd (fun r _ => pushed_opp hr.1 hk hd hc) Φ V] with c h10
    rw [hP_eq (Pre.of_facts h7) hat, h10.2.2]
    conv_lhs => rw [← h10.1]
    exact gP_eq (Pre.of_facts h10.2.1)
  refine ⟨?_, ?_⟩
  · exact h3m.congr h4
  · have h5 : ∫⁻ c in {c | (t : ℝ≥0∞) < (rdr k w c).life}, outS Φ V x (rdr k w c) ∂chordal k w =
        ∫⁻ a in L, hP Φ V x t (S a) ∂stageLaw k w := by
      show ∫⁻ c, outS Φ V x (rdr k w c) ∂P = _
      rw [lintegral_congr_ae h1, ← hPm, lintegral_map' _ hR.aemeasurable]
      rw [hPm]
      exact h2.comp_measurable hS
    rw [h5, h3]
    exact lintegral_congr_ae h4

end IGBlueprint.Lib.N8_2Fin
