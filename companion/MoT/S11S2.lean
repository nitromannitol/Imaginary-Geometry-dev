import MoT.S11S2B
import MoT.S11S2C
import MoT.S11S2A

/-! # 11.S, second part: geometry of the forced slit (`S11S2.slit_geometry`)

Part A: boundary map of a simple slit; part B: the force point is `0₋`; part C: almost sure
facts of the chord. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open QuantumZipper (IsSimpleChord IsForwardSol fwdMap fwdHull revHull zeroMinus IsSimpleCurveHull)
open scoped NNReal ENNReal

namespace MoT.S11S2

open Anc Sk11

open scoped Real Classical in
/-- **11.S, second part** (text `13-roots.tex` 128 to 146 and 163 to 177): for almost every forward chord with weight `w - 2` on the left, the slit
`η[0,T]`, `T` the last visit of the gap to one, and its map `f` have the geometry `SlitGeom`. -/
theorem slit_geometry : ∀ {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : γ ^ 2 / 2 < w),
    ∀ᵐ a ∂stageLaw (γ ^ 2) (.adjacent (w - 2) 0), ∃ y, SlitGeom a y := by
  intro γ w hγ hw
  filter_upwards [ae_simpleChord hγ hw, ae_lastVisit hγ hw] with a ⟨hf, hg, hs, h0, htr, hl, hch⟩ hlast
  have hW : Continuous a.W := hf.1
  have hV : Continuous (a.V .left 0) := hf.2.1 _ _
  have hH : ∀ t : ℝ≥0, 0 < t → 0 < (a.η t).im := fun t ht => by
    have h : 0 < (a.η (t : ℝ).toNNReal).im := hch.2.2.2.1 t ht
    rwa [Real.toNNReal_coe] at h
  have hforce : ∀ t : ℝ≥0, ∃ v, InteractingSLE.IsLeftForceImage (a.stopW t) 0 v ∧ a.V .left 0 t = v t := fun t => by
    obtain ⟨v, h1, h2⟩ := (htr t (by rw [hl]; exact ENNReal.coe_lt_top)).1 ⟨0, by simp [Word.adjacent]⟩
    exact ⟨v, h1, h2 ⟨zero_le, le_rfl⟩⟩
  have hexp := fun T {x : ℝ} (hx : x ≠ 0) => exposed_of hW h0 hl hs hH T hx
  have hd : Continuous a.realDriver := hW.comp continuous_real_toNNReal
  have hd0 : a.realDriver 0 = 0 := by show a.W (0 : ℝ).toNNReal = 0; rw [Real.toNNReal_zero, h0]
  have htrace : InteractingSLE.IsLoewnerTrace a.realDriver (etaLine a) := by
    have h := hg.1
    rw [hl] at h
    exact InteractingSLE.isLoewnerTrace_of_isGeneratingTrace h
  have harc : InteractingSLE.WangWu.IsProperArc (etaLine a) := ⟨hch.2.1, hch.2.2.1, hch.1, hch.2.2.2.1, hch.2.2.2.2⟩
  have hgeo := fun (T : ℝ≥0) (hT : 0 < T) => slit_boundary hd hd0 hch (T := T) hT
    (InteractingSLE.WangWu.fwdHull_eq_image_Ioc htrace harc T.coe_nonneg)
  have hle0 : ∀ t : ℝ≥0, 0 < t → a.V .left 0 t ≤ a.W t := fun t ht => by
    obtain ⟨hK, -, -, -, F, c, b, hc, hc0, -⟩ := hgeo t ht
    obtain ⟨v, h1, h2⟩ := hforce t
    have := force_eq hW h0 ht h1 hK fun x hx => hexp t hx
    rw [← hc, ← h2] at this
    linarith
  have hle : ∀ t, a.V .left 0 t ≤ a.W t := fun t => by
    have h : closure (Ioi (0 : ℝ≥0)) ⊆ {t | a.V .left 0 t ≤ a.W t} := closure_minimal hle0 (isClosed_le hV hW)
    refine h ?_
    rw [closure_Ioi' ⟨1, one_pos⟩]
    exact mem_Ici.2 zero_le
  obtain ⟨hT, hgap⟩ := lastVisit_spec hW hV hle hlast
  obtain ⟨hK, hdiff, hbij, hinf, F, c, b, hc, hc0, hb0, hlim, hleft, hright, houtL, houtR⟩ := hgeo _ hT
  obtain ⟨v, h1, h2⟩ := hforce (lastVisit a)
  have hc1 : c = -1 := by
    rw [hc, ← force_eq hW h0 hT h1 hK fun x hx => hexp _ hx, ← h2]
    linarith
  subst hc1
  have hbd : ∀ x, bdry (slitMap a) x = F x := fun x =>
    haveI : (𝓝[QuantumZipper.H] (x : ℂ)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.1 (by rw [QuantumZipper.CA.Car.closure_H_eq_Hbar]; show (0 : ℝ) ≤ (x : ℂ).im; simp)
    (hlim x).limUnder_eq
  refine ⟨b, hch, hT, hdiff, hbij, hinf, fun x => by rw [hbd]; exact hlim x, hb0, ?_, ?_, ?_, ?_⟩
  all_goals simp only [hbd]; assumption

end MoT.S11S2
