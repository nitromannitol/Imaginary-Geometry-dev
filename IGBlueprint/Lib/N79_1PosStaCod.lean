import IGBlueprint.Lib.N79_1PosStaCodE
import IGBlueprint.Lib.N79_1PosStaCodF
import IGBlueprint.Lib.N79_1PosIds
import IGBlueprint.Lib.N79_1PosLanWrd
import IGBlueprint.Lib.N37_4FinBnkFaiA
import IGBlueprint.Lib.N7_4FinC
import IGBlueprint.Lib.N77_3FinFac
import IGBlueprint.Lib.N6_4FinFollow
import IGBlueprint.Lib.N27_4_ArcRead

/-!
# Step 1a of 79.1: `CodeStep`

The path of the reference chord up to its exit from the narrow band is a function of the field in the window (`reader`), it is simple, and landing
is a Borel event of curves (`meas_lands`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical

namespace IGBlueprint.Lib.N79_1PosSta

open IGBlueprint
open IGBlueprint.Lib.N79_1Pos (mark goal mouth CodeStep Codes)
open IGBlueprint.Lib.N79_1PosLan (Cht cht_of start_eq hg cban closure_band)

variable {p : PairParameters} {I : AnnularCut} {m : Bool → ℝ} {η : ℝ} {j : Bool} {T : N79_1Pos.Tube}

/-- The open set in which the closed band is the band with its opening. -/
def opn (I : AnnularCut) (m : Bool → ℝ) (η : ℝ) (j : Bool) : Set Sph := pt '' slab I.modulus (mark I j) (m j) (η * I.modulus)

theorem isOpen_opn : IsOpen (opn I m η j) := OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_slab

theorem through_congr {c : Curve} {E E' : Set Sph} (h : ∀ x ∈ c.trace, x ∈ E ↔ x ∈ E') : c.through E = c.through E' := by
  have e : {t ∈ unitInterval | c.run t ∈ E} = {t ∈ unitInterval | c.run t ∈ E'} := by
    ext t; exact and_congr_right fun ht => h _ ⟨t, ht, rfl⟩
  unfold Curve.through Curve.firstTime
  rw [e]

/-- The exit from the narrow band is the first visit of a closed set. -/
theorem path_opn (h : Cht I m j (2 * η) T.chart) {c : Curve} (hc : c.trace ⊆ closure half) :
    T.path I m η j c = (c.map T.chart).through (opn I m η j)ᶜ := by
  refine through_congr fun x hx => ?_
  rw [(N7_4Fin.map_facts' (h.chart.1.2.mono hc)).2.2] at hx
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨w, hw, e⟩ := h.maps (hc hu)
  rw [e]
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨v, hv, e'⟩
    exact ⟨v, ⟨hv.1.2, hv.2⟩, e'⟩
  · rintro ⟨v, hv, e'⟩
    rw [OnePoint.coe_injective e'] at hv
    exact ⟨w, ⟨⟨hw.1.1, hv.1⟩, hv.2⟩, rfl⟩

theorem ae_chord' (hp : p.good) (hw : T.word.ready) : ∀ᵐ x ∂paired p.q T.word, x.1.Simple ∧ x.1.start = pt 0 ∧ x.1.trace ⊆ closure half := by
  have h1 : ∀ᵐ x ∂paired p.q T.word, x.1.start = pt 0 ∧ x.1.trace ⊆ closure half := by
    refine ae_of_ae_map (μ := paired p.q T.word) measurable_fst.aemeasurable (p := fun c : Curve => c.start = pt 0 ∧ c.trace ⊆ closure half) ?_
    rw [N15_6.paired_fst hp.1.1 hw.1]
    have hstart := N4_3Start.ae_start hp.1.1 hw.1 (PathMeasurable.aemeasurable_path hp.1.1 hw.1)
    simpa only [realPt, Complex.ofReal_zero] using hstart.and (N3_2.ae_trace hp.1.1 hw.1)
  filter_upwards [N37_4Fin.path_offl hp.1 hw, h1] with x h2 h3 using ⟨h2.1, h3⟩

theorem start_opn (hI : 0 < I.modulus) (hη : 0 < η) : pt (mark I j * Complex.I) ∈ opn I m η j := by
  refine ⟨_, ⟨by simpa using hI, ?_⟩, rfl⟩
  have : N79_1Pos.hgt (mark I j) (m j) (mark I j * Complex.I) = 0 := by simp [N79_1Pos.hgt]
  rw [this, abs_zero]; exact mul_pos hη hI

/-- **The path is simple.** -/
theorem path_simple (h : Cht I m j (2 * η) T.chart) (hη : 0 < η) {c : Curve} (hs : c.Simple) (h0 : c.start = pt 0) (hc : c.trace ⊆ closure half) :
    (T.path I m η j c).Simple := by
  rw [path_opn h hc]
  refine N4_5B.simple_part (N6_4Fin.simple_map_on hs hc h.chart.1.2 h.inj) le_rfl (N27_4.firstTime_pos isOpen_opn.isClosed_compl ?_)
    (N2_9.firstTime_le_one _ _)
  rw [(N7_4Fin.map_facts' (h.chart.1.2.mono hc)).1, show c.run 0 = pt 0 from h0, h.chart.2.1]
  exact fun hn => hn (start_opn h.mod hη)

/-- **The path is read in the window.** -/
theorem path_code (hp : p.good) (hI : 0 < I.modulus) (hη : 0 < η) (hT : T.fits p I m η j) : ∃ F, Codes p I m η j T F := by
  have h := cht_of hI hη hT
  have hM := mul_pos hη hI
  obtain ⟨F, a1, a2, a3, a4, a5⟩ := narrow hI hM (mark I j) (m j)
  have hB : ∀ δ, N79_1Pos.par I.modulus (mark I j) (m j) (δ * I.modulus) = N79_1Pos.band I m j δ := fun δ => rfl
  rw [hB] at a1
  have hpts : points (N79_1Pos.bandWin I m η j) = N79_1Pos.band I m j (3 / 2 * η) := N79_1PosLan.band_open.interior_eq
  have hreal : ∀ {z : ℂ}, z.im = 0 → pt z = realPt z.re := fun {z} hz => congrArg pt (Complex.ext rfl (by simpa using hz))
  have ha0 : F (pt 0) = pt (mark I j * Complex.I) := by
    rw [a3]; exact congrArg pt (by simp [N79_1Pos.mid])
  have r1 : ∀ t : ℝ, |t| < 4 → ∃ w, F (realPt t) = pt w ∧ w ∉ N79_1Pos.band I m j (2 * η) ∧ pt ((I.modulus : ℂ) + goal I m j * Complex.I) ≠ pt w := by
    intro t ht
    obtain ⟨w, hw, e⟩ := (a5 t).2 ht
    refine ⟨w, e.symm, fun hn => ?_, fun hn => ?_⟩
    · exact N77_3Fin.Sup.ext_out a1 (N7_3Fin.realPt_mem t) (N7_3Fin.realPt_not_half t) (e ▸ ⟨w, ⟨hn.1, hw.2⟩, rfl⟩)
    · rw [← OnePoint.coe_injective hn] at hw
      have := hw.1
      simp at this
  have r2 : ∀ z, (0 < z.im ∨ z.im = 0 ∧ z ∈ ball (0 : ℂ) 4) → F (pt z) ∈ opn I m η j := by
    intro z hz
    by_cases hz' : 0 < z.im
    · obtain ⟨w, hw, e⟩ := a1.1.2.2.1.mapsTo ⟨z, hz', rfl⟩
      exact e ▸ ⟨w, ⟨hw.1.2, hw.2⟩, rfl⟩
    · obtain ⟨h1, h2⟩ := hz.resolve_left hz'
      rw [hreal h1]
      exact (a5 _).2 ((Complex.abs_re_le_norm z).trans_lt (mem_ball_zero_iff.1 h2))
  have r3 : ∀ u ∈ closure half, T.chart u ∈ opn I m η j → ∃ z, (0 < z.im ∨ z.im = 0 ∧ z ∈ ball (0 : ℂ) 4) ∧ F (pt z) = T.chart u := by
    intro u hu hO
    obtain ⟨w, hw, e⟩ := h.maps hu
    have hO' := hO
    rw [e] at hO
    obtain ⟨v, hv, e'⟩ := hO
    rw [OnePoint.coe_injective e'] at hv
    have h1 : pt w ∈ closure (pt '' N79_1Pos.band I m j η) := by
      rw [closure_band hI hη]; exact ⟨w, ⟨hw.1, le_of_lt hv.2⟩, rfl⟩
    have h2 : pt w ∈ F '' closure half := by
      rw [← a1.1.2.2.1.image_eq] at h1
      exact closure_minimal (image_mono subset_closure) (isClosed_closure.isCompact.image_of_continuousOn a1.2).isClosed h1
    obtain ⟨u', h3, h4⟩ := a4 ⟨h2, e ▸ hO'⟩
    rcases h3 with ⟨z, hz, rfl⟩ | ⟨t, ht, rfl⟩
    · exact ⟨z, Or.inl hz, h4.trans e.symm⟩
    · exact ⟨t, Or.inr ⟨Complex.ofReal_im t, by rw [mem_ball_zero_iff, Complex.norm_real]; exact abs_lt.2 ht⟩, h4.trans e.symm⟩
  obtain ⟨Φ, hΦ, hΦe⟩ := reader (κ := p.q) (w := T.word) (arg := T.arg) (V := N79_1Pos.bandWin I m η j) (O := opn I m η j) hp.1.1
    hT.2.2.2.1 h.chart h.inj hT.2.1 a1 ha0 r1 (by rw [hpts]; exact N79_1PosLan.band_mono hI (by linarith))
    (by rw [hpts]; exact N79_1PosLan.band_mono hI (by linarith)) isOpen_opn r2 r3 (chi p.q)
  refine ⟨Φ, hΦ, ?_⟩
  filter_upwards [hΦe, ae_chord' hp hT.2.2.2.1] with x h1 h2
  rw [path_opn h h2.2.2]
  exact h1

/-- **`CodeStep`.** -/
theorem codeStep : CodeStep := by
  intro p I m η hp hI _ _ hη _ j T hT
  have hM : 0 < I.modulus := hI.2.2.2.1
  have h := cht_of hM hη hT
  exact ⟨path_code hp hM hη hT, (ae_chord' hp hT.2.2.2.1).mono fun x hx => path_simple h hη hx.1 hx.2.1 hx.2.2, meas_lands I m η j⟩

end IGBlueprint.Lib.N79_1PosSta
