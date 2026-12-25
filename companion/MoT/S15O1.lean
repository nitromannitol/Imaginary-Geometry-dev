import MoT.S15O1A
import MoT.S15O1B
import MoT.S15O1C

/-! # Piece 15.O1: which interfaces `S` determine the field in `H^{-1/8}_loc`

A field of the class `NegSobolev (1/8)` on `U` is determined by its restriction off a thin set `S` (`field_unique`). The interfaces are thin:
* `ae_thin_chord`: a chord `adjLaw k l r`, `l, r > -2`;
* `ae_thin_next`: a thin set with one more chord, drawn in a component of its complement ("in a bead or after the first"). The exceptional
  null set of chords is the same for all windows, thin sets and charts, so the chart may depend on the earlier chords, and by
  repetition every finite union of such chords is thin;
* `ae_thin_chords`: finitely many chords in the half-plane, with any joint law;
* `ae_thin_trace`: the whole-plane trace `wpTrace k ρ μ`, `ρ > -2`, the point `0` included.
`cutWedge_field` and `coneSlit_field` are the clauses of `anc_15_4` (`item1_4`) and `anc_16_text_field` (`item1_5`). That the sampled field
itself lies in the class is piece 15.O3, so it is a premise here. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S15O1

/-- **The field is determined off a thin set.** -/
theorem field_unique {U : Window} {S : Set ℂ} (hS : IsThin U S) {h h' : Fld U} (hh : NegSobolev (1 / 8) h)
    (hh' : NegSobolev (1 / 8) h') (he : restrictField (win (points U \ S)) h' = restrictField (win (points U \ S)) h) : h' = h := by
  exact unique_of_thin hS hh hh' he

/-- Thin sets are closed under finite unions. -/
theorem thin_iUnion {ι : Type*} [Finite ι] {U : Window} {S : ι → Set ℂ} (hS : ∀ i, IsThin U (S i)) : IsThin U (⋃ i, S i) := by
  exact iUnion_of_thin hS

/-- A chord is thin. -/
theorem ae_thin_chord {k l r : ℝ} (hk : ordinary k) (hl : -2 < l) (hr : -2 < r) :
    ∀ᵐ c ∂adjLaw k l r, IsThin hWin c.finiteTrace := by
  filter_upwards [ae_dim_chord hk hl hr] with c hc
  exact thin_of_dim hk.2 hc

/-- One more chord, in any chart of any component of the complement of a thin set, gives a thin set. -/
theorem ae_thin_next {k l r : ℝ} (hk : ordinary k) (hl : -2 < l) (hr : -2 < r) :
    ∀ᵐ c ∂adjLaw k l r, ∀ (U : Window) (S : Set ℂ) (V : Region) (F : SphereMap), IsThin U S →
      IsComp (pt '' (points U \ S)) V → Extended F half V → IsThin U (S ∪ (c.map F).finiteTrace) := by
  filter_upwards [ae_dim_chord hk hl hr, Lib.N3_2.ae_trace hk.1 (Lib.N37_3.adjacent_ready hl hr).1] with c hc ht U S V F hS hV hF
  exact next_of_thin hk.2 hS hV hF ht hc

/-- Finitely many chords in the half-plane, with any joint law and any weights above `-2`. -/
theorem ae_thin_chords {Ω ι : Type} [MeasurableSpace Ω] [Finite ι] {P : Measure Ω} {k : ℝ} (hk : ordinary k) {l r : ι → ℝ}
    (hl : ∀ i, -2 < l i) (hr : ∀ i, -2 < r i) {c : ι → Ω → Curve} (hc : ∀ i, HasLawOn P (c i) (adjLaw k (l i) (r i))) :
    ∀ᵐ ω ∂P, IsThin hWin (⋃ i, (c i ω).finiteTrace) := by
  have h : ∀ i, ∀ᵐ ω ∂P, IsThin hWin (c i ω).finiteTrace := fun i => by
    have h1 := ae_thin_chord hk (hl i) (hr i)
    rw [← (hc i).2] at h1
    exact ae_of_ae_map (hc i).1 h1
  filter_upwards [ae_all_iff.2 h] with ω hω
  exact iUnion_of_thin hω

/-- The trace of a whole-plane curve is thin in the plane, the start `0` included. -/
theorem ae_thin_trace {k ρ : ℝ} (μ : ℝ) (hk : flowing k) (hρ : -2 < ρ) :
    ∀ᵐ c ∂wpTrace k ρ μ, IsThin ⊤ c.finiteTrace := by
  filter_upwards [ae_dim_plane μ hk hρ] with c hc
  exact thin_of_dim hk.2.le ((dimH_mono inter_subset_right).trans hc)

/-- **The clause of Theorem 15.4 and of DMS 1.4.** -/
theorem cutWedge_field (γ W₁ W₂ : ℝ) (hγ : γ ∈ Ioo 0 2) (h₁ : 0 < W₁) (h₂ : 0 < W₂) :
    ∀ᵐ r ∂cutWedge γ W₁ W₂, ∀ i l h c, r i = some (l, h, c) → NegSobolev (1 / 8) h →
      ∀ h' : HField, NegSobolev (1 / 8) h' →
        restrictField (win (H \ (c 0).finiteTrace)) h' = restrictField (win (H \ (c 0).finiteTrace)) h → h' = h := by
  have hk : ordinary (γ ^ 2) := ⟨by have := hγ.1; positivity, by nlinarith [hγ.1, hγ.2]⟩
  have hl : -2 < W₁ - 2 := by linarith
  have hr : -2 < W₂ - 2 := by linarith
  have : IsProbabilityMeasure (adjLaw (γ ^ 2) (W₁ - 2) (W₂ - 2)) :=
    Lib.StageLaw.isProbabilityMeasure_chordal hk.1 (Lib.N37_3.adjacent_ready hl hr).1
  have : IsProbabilityMeasure (oneCurve (adjLaw (γ ^ 2) (W₁ - 2) (W₂ - 2))) := by
    unfold oneCurve; infer_instance
  have hG := Lib.N4_7Meas.measurableSet_dimH_le (1 + γ ^ 2 / 8)
  have h : ∀ᵐ c ∂asProb (oneCurve (adjLaw (γ ^ 2) (W₁ - 2) (W₂ - 2))), c ∈ (fun c : Fin 1 → Curve => c 0) ⁻¹'
      {c : Curve | dimH (H ∩ c.finiteTrace) ≤ ENNReal.ofReal (1 + γ ^ 2 / 8)} := by
    rw [asProb_eq]
    exact ae_oneCurve hG (ae_dim_chord hk hl hr)
  filter_upwards [ae_beads (γ := γ) (W := W₁ + W₂) (hG.preimage (measurable_pi_apply 0)) h] with r hr i l h c hi hh h' hh' he
  exact unique_of_thin (U := hWin) (thin_of_dim hk.2 (hr i l h c hi)) hh hh' he

/-- **The clause of Section 16 and of DMS 1.5.** -/
theorem coneSlit_field (γ W : ℝ) (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) :
    ∀ᵐ q ∂coneSlit γ W, NegSobolev (1 / 8) q.1 → ∀ h' : PlaneField, NegSobolev (1 / 8) h' →
      restrictField (win ((q.2 0).finiteTrace)ᶜ) h' = restrictField (win ((q.2 0).finiteTrace)ᶜ) q.1 → h' = q.1 := by
  have hk : flowing (γ ^ 2) := ⟨by have := hγ.1; positivity, by nlinarith [hγ.1, hγ.2]⟩
  have : IsProbabilityMeasure (wpTrace (γ ^ 2) (W - 2) 0) := Lib.N73_1Fin.wpTrace_prob hk (by linarith)
  have : IsProbabilityMeasure (oneCurve (wpTrace (γ ^ 2) (W - 2) 0)) := by unfold oneCurve; infer_instance
  have h : ∀ᵐ q ∂coneSlit γ W, dimH (q.2 0).finiteTrace ≤ ENNReal.ofReal (1 + γ ^ 2 / 8) :=
    Measure.quasiMeasurePreserving_snd.ae
      (ae_oneCurve (measurableSet_dim_plane _) (ae_dim_plane (ρ := W - 2) 0 hk (by linarith)))
  filter_upwards [h] with q hq hh h' hh' he
  rw [compl_eq_univ_sdiff] at he
  exact unique_of_thin (U := ⊤) (thin_of_dim hk.2.le ((dimH_mono inter_subset_right).trans hq)) hh hh' he

end MoT.S15O1
