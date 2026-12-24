import IGBlueprint.Lib.N79_1CmnMax
import IGBlueprint.Lib.N79_1CmnSee

/-!
# Node 79.1, `CutMean`: the assembly
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.AnnularCut
open IGBlueprint.QMarkov
open scoped Real Classical

namespace IGBlueprint.Lib.N79_1Cmn

variable {p : PairParameters}

/-- **`CutMean` from its five parts.** -/
theorem cutMean_of_parts (hU : HarmonicPart p) (hE : InnerEdge p) (hF : FieldEdge) (hR : RingZero) (hO : OuterEdge p)
    (hloc : CutLocal p) (hdm : DiscMarkov p) : CutMean p := by
  intro I s F hG f
  obtain ⟨u, hu, hlim, hcond⟩ := hU hloc hdm I s F hG
  have hI := hG.1
  have hcI : Chart I.window (outChart I.outer) := chart_out hI
  have hmI : Harmonic (points I.window) (I.physicalMean p) := QLines.physicalMean_harmonic p hI
  have hsee : ∀ᵐ h ∂I.gaussian p, Sees h I.window (outChart I.outer) (I.physicalMean p) := hF _ _ _ hcI hmI
  filter_upwards [hu, hlim f, hcond _ (hsee.and (hE I s F hG)), hG.2.2.2.2] with h hh hl ⟨μ, hμ, hμR, hμm⟩ hgr hsupp
  set J := F h with hJdef
  have hJ : J.marked := by
    obtain ⟨_, _, hc⟩ := hgr
    exact hc.2.1
  have hout : J.outer = I.outer := by
    obtain ⟨_, _, hc⟩ := hgr
    exact hc.1
  have hle : J.window ≤ I.window := window_le hgr
  have hmJ : Harmonic (points J.window) (J.physicalMean p) := QLines.physicalMean_harmonic p hJ
  have hmIJ : Harmonic (points J.window) (I.physicalMean p) := fun z hz => hmI z (hle hz)
  have hcin := chart_in hJ
  have hcout := chart_out hJ
  -- the field of the conditional law at the two circles
  have hmeas : Measurable (restrictField J.window : Fld I.window → Fld J.window) :=
    IGBlueprint.Lib.N25_2.measurable_restrictField hle
  have h1 : ∀ᵐ k ∂μ, Sees (restrictField J.window k) J.window (inChart J) (u h) := by
    have hq := hF _ _ _ hcin hh
    rw [← hμm] at hq
    exact ae_of_ae_map (p := fun k => Sees k J.window (inChart J) (u h)) hmeas.aemeasurable hq
  have h2 : ∀ᵐ k ∂μ, Sees (restrictField J.window k) J.window (outChart J.outer) (u h) := by
    have hq := hF _ _ _ hcout hh
    rw [← hμm] at hq
    exact ae_of_ae_map (p := fun k => Sees k J.window (outChart J.outer) (u h)) hmeas.aemeasurable hq
  obtain ⟨k, hk1, hk2, ⟨hkI, hkJ⟩, hkF⟩ := (h1.and (h2.and hμR)).exists
  rw [hkF] at hkJ
  have e1 : EdgeZero J.window (inChart J) fun z => u h z - J.physicalMean p z :=
    edge_of_sees hR hcin hh hmJ hk1 (sees_restrict hcin hle hkJ)
  have hkI' : Sees k J.window (outChart J.outer) (I.physicalMean p) := by
    rw [← hout] at hkI hcI
    exact sees_window hcout hcI hle hkI
  have e2 : EdgeZero J.window (outChart J.outer) fun z => u h z - I.physicalMean p z :=
    edge_of_sees hR hcout hh hmIJ hk2 (sees_restrict hcout hle hkI')
  have e3 : EdgeZero J.window (outChart J.outer) fun z => u h z - J.physicalMean p z := by
    intro ε hε
    obtain ⟨ρ, h3, h4⟩ := (e2.add (hO I J hI hJ hout hle)) ε hε
    exact ⟨ρ, h3, fun z hz hzρ => by simpa using h4 z hz hzρ⟩
  have h0 : ∀ z ∈ points J.window, u h z = J.physicalMean p z := fun z hz =>
    sub_eq_zero.1 (zero_of_edges hJ (fun z hz => (hh z hz).sub (hmJ z hz)) e1 e3 z hz)
  have h5 : ∫ z, u h z * f z = meanPair p J f := by
    unfold meanPair
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ points J.window
    · simp only [h0 z hz]
    · have : f z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz (hsupp h)
      simp only [this, mul_zero]
  rw [← h5]
  exact hl hsupp

end IGBlueprint.Lib.N79_1Cmn
