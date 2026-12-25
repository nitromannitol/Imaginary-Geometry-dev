import MoT.Sk11Def
import MoT.S07N4
import MoT.S12GC

/-!
# 11.S2, part C: almost sure facts of the forced chord

`ae_lastVisit`: the last visit is a positive time at which the gap is one (from 7.4). `ae_simpleChord`: the whole chord is a simple chord which
does not touch the real line after its start.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open QuantumZipper (IsSimpleChord IsForwardSol fwdMap fwdHull revHull zeroMinus IsSimpleCurveHull)
open scoped NNReal ENNReal

namespace MoT.S11S2

open Anc Sk11

/-! ## The last visit -/

variable {γ w : ℝ}

theorem ae_lastVisit (hγ : γ ∈ Ioo 0 2) (hw : γ ^ 2 / 2 < w) :
    ∀ᵐ a ∂stageLaw (γ ^ 2) (.adjacent (w - 2) 0), 0 < Sk07.lastAt .left 1 a := by
  obtain ⟨Ω, mΩ, P, 𝓕, B, U, V, T, y, hP, hD, -, -⟩ :=
    S07N4.exists_killed hγ hw one_pos .left (Measure.dirac ())
  have hid := (S07N4.reversed_driver hγ hw one_pos (Sk07.OneForce.adjacent (s := .left) (ρ := w - 2)) hD).comp measurable_fst
  have hpos : ∀ᵐ ω ∂P, T ω ∈ Ioi (0 : ℝ≥0) := by
    filter_upwards [hD.startU, hD.startV, hD.hit] with ω h1 h2 h3
    show (0 : ℝ≥0) < T ω
    refine pos_iff_ne_zero.2 fun h => ?_
    have h4 := h3.1
    rw [h, h1, h2] at h4
    simp [Side.sign] at h4
  exact hid.ae_snd measurableSet_Ioi hpos

/-- At a positive last visit the gap is one. -/
theorem lastVisit_spec {a : Stage} (hW : Continuous a.W) (hV : Continuous (a.V .left 0)) (hle : ∀ t, a.V .left 0 t ≤ a.W t)
    (h : 0 < Sk07.lastAt .left 1 a) : 0 < lastVisit a ∧ a.W (lastVisit a) - a.V .left 0 (lastVisit a) = 1 := by
  have e : Sk07.lastAt .left 1 a = lastVisit a := by
    unfold Sk07.lastAt lastVisit
    congr 1; ext t
    show |a.V .left 0 t - a.W t| = 1 ↔ a.W t - a.V .left 0 t = 1
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (hle t))]
  rw [e] at h
  refine ⟨h, ?_⟩
  have hcl : IsClosed {t : ℝ≥0 | a.W t - a.V .left 0 t = 1} := isClosed_eq (hW.sub hV) continuous_const
  refine hcl.csSup_mem ?_ ?_
  · by_contra hn
    rw [not_nonempty_iff_eq_empty] at hn
    unfold lastVisit at h
    rw [hn, csSup_empty] at h
    exact lt_irrefl _ h
  · by_contra hn
    exact h.ne' (NNReal.sSup_of_not_bddAbove hn)

/-! ## The chord -/

/-- A real point other than `0` is never swallowed by a chord which stays off the real line. -/
theorem exposed_of {a : Stage} (hW : Continuous a.W) (hW0 : a.W 0 = 0) (hl : a.life = ⊤) (hs : SimpleStage a)
    (hH : ∀ t : ℝ≥0, 0 < t → 0 < (a.η t).im) (T : ℝ≥0) {x : ℝ} (hx : x ≠ 0) : a.toDrive.exposed x T := by
  by_contra hn
  have hT : (T : ℝ≥0∞) ≤ a.life := by rw [hl]; exact le_top
  obtain ⟨s, hxs, t, ht⟩ : ∃ s : Side, x ∈ s.ray ∧ ∃ t, a.toDrive.swallows x t := by
    rcases lt_or_gt_of_ne hx with h | h
    · refine ⟨.left, by show 0 < Side.sign .left * x; simp only [Side.sign]; linarith, ?_⟩
      obtain ⟨r, h4, h5, h6, h7⟩ := Lib.N2_6.exists_swallows_of_not_exposed (Lib.N15_2.negDrive a.toDrive)
        hW.neg (x := -x) (by show -a.W 0 < -x; rw [hW0]; linarith) (T := T)
        (fun h4 => hn ((Lib.N15_2.exposed_negDrive _ _ _).1 h4)) hT
      exact ⟨r, h4, h5, fun h8 => h6 ((Lib.N15_2.exposed_negDrive _ _ _).2 h8), fun q hq => (Lib.N15_2.exposed_negDrive _ _ _).1 (h7 q hq)⟩
    · exact ⟨.right, by show 0 < Side.sign .right * x; simp only [Side.sign]; linarith,
        Lib.N2_6.exists_swallows_of_not_exposed a.toDrive hW (by rw [hW0]; exact h) hn hT⟩
  exact (hH t (pos_iff_ne_zero.2 ht.1)).ne' (hs.2.2 s x hxs t ht).1.1

/-- **The whole chord is a simple chord off the real line.** -/
theorem ae_simpleChord (hγ : γ ∈ Ioo 0 2) (hw : γ ^ 2 / 2 < w) :
    ∀ᵐ a ∂stageLaw (γ ^ 2) (.adjacent (w - 2) 0), a.toDrive.frozen (.adjacent (w - 2) 0) ∧ a.generated ∧ SimpleStage a ∧ a.W 0 = 0 ∧
      a.toDrive.transports (.adjacent (w - 2) 0) ∧ a.life = ⊤ ∧ IsSimpleChord (etaLine a) := by
  have hk : flowing (γ ^ 2) := ⟨by have := hγ.1; positivity, by nlinarith [hγ.1, hγ.2]⟩
  have hl : -2 < w - 2 := by linarith [hk.1]
  have hr : (-2 : ℝ) < 0 := by norm_num
  have hleg := Lib.N7_1.legal_adj hl hr
  have hready := Lib.N5_2.ready_of_legal hleg
  have hm : AEMeasurable Stage.path (stageLaw (γ ^ 2) (.adjacent (w - 2) 0)) := Lib.PathMeasurable.aemeasurable_path hk.1 hleg.1
  filter_upwards [Lib.N7_2Fin.ae_facts ⟨hk.1, hk.2.le⟩ hready,
    ae_of_ae_map hm (S12G.ae_miss hk hl hr .left (by show γ ^ 2 / 2 - 2 ≤ w - 2; linarith)),
    ae_of_ae_map hm (S12G.ae_miss hk hl hr .right (by show γ ^ 2 / 2 - 2 ≤ 0; linarith [hk.2]))] with a ha hL hR
  obtain ⟨hf, hg, hs, h0, htr, hlife⟩ := ha
  have hlt := hlife hleg
  have hc : Continuous a.η := continuousOn_univ.1 <| hg.1.2.1.mono fun u _ => by
    show (u : ℝ≥0∞) ≤ a.life
    rw [hlt]; exact le_top
  have hinj : Function.Injective a.η := fun u v huv =>
    hs.1 (show (u : ℝ≥0∞) < a.life by rw [hlt]; exact ENNReal.coe_lt_top)
      (show (v : ℝ≥0∞) < a.life by rw [hlt]; exact ENNReal.coe_lt_top) huv
  have hH : ∀ t : ℝ≥0, 0 < t → 0 < (a.η t).im := fun t ht => by
    refine lt_of_le_of_ne (hg.2.1 t (by rw [hlt]; exact le_top)) fun e => ?_
    obtain ⟨s, hrec⟩ := hs.2.1 t ht (by rw [hlt]; exact ENNReal.coe_lt_top) e.symm
    have hmem : realPt (a.η t).re ∈ a.path.trace := by
      rw [Lib.PathMeasurable.path_eq_raw (Lib.PathMeasurable.good_of_generated hg)]
      have h := Lib.N15_2Fill.mem_trace_of_eta hg (t0 := t) rfl
      have e' : a.η t = ((a.η t).re : ℂ) := Complex.ext (by simp) (by simp [← e])
      show pt (((a.η t).re : ℝ) : ℂ) ∈ _
      rw [← e']; exact h
    have hray : realPt (a.η t).re ∈ s.physicalRay := ⟨_, hrec.2.1, rfl⟩
    cases s
    · exact disjoint_left.1 hL hmem hray
    · exact disjoint_left.1 hR hmem hray
  refine ⟨hf, hg, hs, h0, htr, hlt, ?_⟩
  refine ⟨?_, ?_, ?_, fun t ht => hH _ (Real.toNNReal_pos.2 ht), ?_⟩
  · show a.η (0 : ℝ).toNNReal = 0
    rw [Real.toNNReal_zero]; exact hg.1.1
  · exact (hc.comp continuous_real_toNNReal).continuousOn
  · intro u hu v hv e
    exact (Real.toNNReal_eq_toNNReal_iff hu hv).1 (hinj e)
  · have hn : Tendsto (fun u : ℝ≥0 => ‖a.η u‖) atTop atTop := by
      refine tendsto_norm_cobounded_atTop.comp ?_
      rw [Metric.cobounded_eq_cocompact, ← Filter.coclosedCompact_eq_cocompact, ← OnePoint.comap_coe_nhds_infty]
      exact tendsto_comap_iff.2 (hg.2.2.2 hlt)
    exact hn.comp tendsto_real_toNNReal_atTop

end MoT.S11S2
