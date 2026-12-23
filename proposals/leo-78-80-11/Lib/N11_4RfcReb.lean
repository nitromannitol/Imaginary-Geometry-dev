import IGBlueprint.Lib.N11_4RfcMen
import IGBlueprint.Lib.N8_4FarPieces
import IGBlueprint.Lib.N11_1WidRTop
import IGBlueprint.Lib.N11_4Rdm2Defs

/-! # Node 11.4, `FacFull`: almost every record is the record of a nice code

Almost every chordal path is the path of a fine stage in the Borel set `G8` (`ae_nice_path`), so almost every record of a valid partition is the path
of the stage of a nice code up to some time (`ae_nice_rec`). The law of the field given the record is read on every such code
(`Law.on_code`), since the record determines the time, the mean and the variances. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Rfc
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N78_Kme
open IGBlueprint.Lib.N11_1FinDefs (Fine)
open IGBlueprint.Lib.N11_1FinCur (cutE)
open IGBlueprint.Lib.N11_1Rep (Mean off Qe same_cut cov_eq rd_fib rd_fine rd_stage pth pth_meas pth_eq pth_law)
open IGBlueprint.Lib.Wid (Tall Hh)
open IGBlueprint.Lib.N2_8Transfer (G8)
open IGBlueprint.Lib.N4_1Parts (Good)

theorem ae_nice_path {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.ready) :
    ∀ᵐ c ∂chordal k w, ∃ a, Fine w a ∧ a ∈ G8 ∧ a.path = c := by
  obtain ⟨Ω, _, hs, Q, hQ, _, _, _, _, β, _, _, hcp⟩ := N11_1FinKer.exists_canon hk.1 hw.1
  obtain ⟨F, X, hG⟩ : ∃ F X, Good k w Q F X β := ⟨_, _, N11_1FinKer.good_of_coupling hk.1 hw.1 hcp⟩
  have h8 := N8_4.ae_G8 hk hw
  rw [← rd_stage hk hw hG] at h8
  rw [← pth_law hk hw hG]
  filter_upwards [rd_fib (pth_meas hG).aemeasurable ((ae_of_ae_map hG.meas.aemeasurable h8).and (hG.reg.and (rd_fine hk hw hG)))] with c hc
  obtain ⟨ω, ⟨h1, h2, h3⟩, rfl⟩ := hc
  exact ⟨_, h3, h1, (pth_eq h2.2).symm⟩

section
variable [Tall] {n N : ℕ} {k δ B : ℝ}

/-- The record `e` is the path of the stage of the nice code `c` up to the time `T`. -/
structure At (P : Wid.Partition n) (e : Curve) (c : Cod) (T : ℝ≥0∞) : Prop where
  nice : Nice P.d.w c
  le : T ≤ (dcd c).life
  eq : e.map P.core = cutE (dcd c) T

theorem ae_nice_rec (hk : ordinary k) (hδ : 0 < δ) {P : Wid.Partition n} {S : PrefixStop} (hP : P.valid N B δ) (hS : S.Valid) :
    ∀ᵐ e ∂P.records k S, ∃ c T, At P e c T := by
  have hw : P.d.w.ready := hP.1.1
  obtain ⟨-, h2, -⟩ := Wid.N11_1Rep.all.read Wid.N11_1Rep.all.conv k δ B n N hk hδ P S hP hS
  have : IsProbabilityMeasure (chordal k P.d.w) := StageLaw.isProbabilityMeasure_chordal hk.1 hw.1
  unfold Wid.Partition.records
  filter_upwards [rd_fib h2 (ae_restrict_of_ae (ae_nice_path hk hw))] with e he
  obtain ⟨p, ⟨a, h3, h4, rfl⟩, rfl⟩ := he
  obtain ⟨h5, h6⟩ := nice_cod hw.1 h3 h4
  refine ⟨cod a, N11_1FinHit.stop (Wid.N11_1Rep.Dec P S) a, h5, ?_, ?_⟩
  · rw [h6]; exact min_le_right _ _
  · rw [h6]; exact (Wid.N11_1Rep.read_cut hP hS h3.reg h3.simple.1).2.2.symm

/-- **Almost every record of a comparison is the record of nice codes, on both sides.** -/
theorem ae_nice_law (hk : ordinary k) (hδ : 0 < δ) {C : Wid.Comparison n} (hC : C.valid N B δ) {g : Curve → ℝ}
    (hg : logDensity (C.law k true) (C.law k false) g) : ∀ᵐ e ∂C.law k false, ∀ t, ∃ c T, At (C.A t) e c T := by
  have h : ∀ t, ∀ᵐ e ∂C.law k t, ∃ c T, At (C.A t) e c T := fun t => ae_restrict_of_ae (ae_nice_rec hk hδ (hC.2.2.2.1 t) hC.1)
  filter_upwards [h false, hg.2.1.2.ae_le (h true)] with e h1 h2 t
  cases t
  exacts [h1, h2]

/-- **The law of the field given the record is read on every nice code of the record.** -/
theorem law_on_code (hk : ordinary k) {P : Wid.Partition n} (hP : P.valid N B δ) {e : Curve} {K : Measure HField} {m : ℂ → ℝ}
    (h : Wid.N11_1Rep.Law k P e K m) {c : Cod} {T : ℝ≥0∞} (hc : At P e c T) :
    ∃ m', Mean k P.d.w (dcd c) T m' ∧ ∀ φ : HTest, tsupport φ ⊆ off (e.map P.core) →
      ∫ h : HField, Complex.exp (Complex.I * ((h φ : ℝ) : ℂ)) ∂K = charGaussian (∫ z, m' z * φ z) (Qe (dcd c) T φ) := by
  obtain ⟨a, S, h1, h2, h3, h4, h5⟩ := h.run
  have hf := hc.nice.fine
  obtain ⟨m', hm'⟩ := Wid.N11_1Rep.all.conv k P.d.w (dcd c) T hk hP.1.1 hf hc.le
  refine ⟨m', hm', fun φ hφ => ?_⟩
  have e1 := h3.symm.trans hc.eq
  obtain ⟨rfl, h6⟩ := same_cut h1 hf h2 hc.le e1
  have h7 := h4.unique hm' h1 hf h2 hc.le e1
  rw [(h5 φ hφ).2.2]
  congr 1
  · refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ tsupport φ
    · show m z * _ = m' z * _
      rw [h7 (h3 ▸ hφ hz)]
    · show m z * _ = m' z * _
      rw [image_eq_zero_of_notMem_tsupport hz, mul_zero, mul_zero]
  · exact cov_eq h6 φ

end

end IGBlueprint.Lib.N11_4Rfc
