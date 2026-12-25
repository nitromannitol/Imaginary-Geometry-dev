import MoT.S13VE
import MoT.S13S2B
import MoT.S12R3
import MoT.S12NC

/-!
# 13.V, part J: what almost every cut chain has, and 13.V3
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint MoT.Anc MoT.S13C0 MoT.S12E1
open IGBlueprint.Lib.N5_3Fin (Good shore)
open scoped ENNReal Classical

namespace MoT.S13V

variable {γ a b : ℝ} {ρ : Measure (RawChain HField)}

instance prob_aux (γ w : ℝ) : IsProbabilityMeasure (auxLaw γ w) := by unfold auxLaw cutWedge; infer_instance

theorem prob_rep {w : ℝ} (h : Represents γ w ρ) : IsProbabilityMeasure ρ := by
  constructor
  have h1 : ρ.map (plainBeads γ) univ = 1 := by rw [h.2]; exact measure_univ
  rwa [Measure.map_apply_of_aemeasurable h.1 MeasurableSet.univ, preimage_univ] at h1

/-- What almost every chord has, the chords in all beads have. -/
theorem ae_chords (hγ : γ ∈ Ioo 0 2) (ha : 0 < a) (hb : 0 < b) [IsProbabilityMeasure ρ] {p : Curve → Prop}
    (hp : ∀ᵐ c ∂adjLaw (γ ^ 2) (a - 2) (b - 2), p c) : ∀ᵐ r ∂cutAux γ a b ρ, ∀ i, (r i).isSome → p (crv r i) := by
  have i1 := S12N.prob_adj (S13F.flowing_sq hγ) (l := a - 2) (r := b - 2) (by linarith) (by linarith)
  have i2 : IsProbabilityMeasure (oneCurve (adjLaw (γ ^ 2) (a - 2) (b - 2))) := S12N.prob_one
  have h1 : ∀ᵐ c ∂oneCurve (adjLaw (γ ^ 2) (a - 2) (b - 2)), p (c 0) := by
    obtain ⟨N, hN, hNm, h0⟩ := exists_measurable_superset_of_null hp
    have h2 := S15O1.ae_oneCurve hNm.compl (μ := adjLaw (γ ^ 2) (a - 2) (b - 2)) (by rw [ae_iff]; simpa using h0)
    exact h2.mono fun c hc => by_contra fun h => hc (hN h)
  filter_upwards [S13S2.ae_decorate (ρ := ρ) h1] with r hr i hi
  obtain ⟨⟨l, h, c⟩, e⟩ := Option.isSome_iff_exists.1 hi
  have h2 : crv r i = c 0 := congrFun (crv_eq e) 0
  rw [h2]; exact hr i l h c e

theorem ae_good (hγ : γ ∈ Ioo 0 2) (ha : 0 < a) (hb : 0 < b) [IsProbabilityMeasure ρ] :
    ∀ᵐ r ∂cutAux γ a b ρ, ∀ i, (r i).isSome → Good (crv r i) ∧ volume (crv r i).realTrace = 0 := by
  refine ae_chords (ρ := ρ) (p := fun c => Good c ∧ volume c.realTrace = 0) hγ ha hb ?_
  filter_upwards [(S12G.chord_geometry (S13F.flowing_sq hγ) (l := a - 2) (r := b - 2) (by linarith) (by linarith)).1] with c hc
  exact ⟨⟨hc.simple, hc.chord⟩, hc.null⟩

theorem ae_removable (hγ : γ ∈ Ioo 0 2) (ha : 0 < a) (hb : 0 < b) [IsProbabilityMeasure ρ] :
    ∀ᵐ r ∂cutAux γ a b ρ, ∀ i, (r i).isSome → LocRemHomeo H (crv r i).finiteTrace := by
  refine ae_chords (ρ := ρ) (p := fun c => LocRemHomeo H c.finiteTrace) hγ ha hb ?_
  filter_upwards [S12R3.chord_removable (S13F.flowing_sq hγ) (l := a - 2) (r := b - 2) (by linarith) (by linarith)] with c hc
  exact hc.2.homeo

/-- **13.V3** (`18-cyclic.tex` 222 to 234). -/
theorem ae_comps (hγ : γ ∈ Ioo 0 2) (ha : 0 < a) (hb : 0 < b) (hT : Sk13.Cut γ a b) (hρ : Represents γ (a + b) ρ) :
    ∀ᵐ r ∂cutAux γ a b ρ, ∀ d, IsCut γ r d → Sk13.BeadsAreComps γ r d := by
  have := prob_rep hρ
  filter_upwards [ae_good (ρ := ρ) hγ ha hb, (hT ρ hρ).2] with r hr hm d hd
  exact comps (seamed hr hd (Sk13.Matches.seamOK (hm.2 d hd)))

end MoT.S13V
