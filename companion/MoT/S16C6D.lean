import MoT.S16C6A
import MoT.Sk16C1
import MoT.S12R4
import MoT.S15O1
import MoT.Sk16c

/-!
# 16.C6a, part C: the almost sure facts

`ae_scales`: the beads of the cut cone have bank lengths which follow all dilations at once. `ae_ray`: a property of almost every ray holds for almost every
sample.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT.Anc
open scoped NNReal ENNReal Real Classical

namespace MoT.S16C6

theorem ae_scales {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) :
    ∀ᵐ q ∂coneSlit γ W, ∀ d : CutData, coneCut γ q = plainBeads γ d.out → ∀ m, (d.out m).isSome → Scales γ (fieldAt d.out m) := by
  have h1 : ∀ᵐ r ∂rawWedge γ W, ∀ i, (r i).isSome → Scales γ (fieldAt r i) := by
    filter_upwards [MoT.GEN.ae_wedge_area_length hγ hW] with r hr i hi
    obtain ⟨⟨l, k⟩, hk⟩ := Option.isSome_iff_exists.1 hi
    have e : fieldAt r i = k := by simp [fieldAt, hk]
    rw [e]
    exact scales_of_readings (hr i l k hk).2.1
  obtain ⟨hm, hl⟩ := Sk16.n16_C1 hγ hW
  have h2 := S16C3B.ae_wedge_rep hγ hW h1
  rw [← hl] at h2
  filter_upwards [ae_of_ae_map hm h2] with q ⟨r, hr, hrq⟩ d hd m hmo
  obtain ⟨e, he, -⟩ := S16C3B.sameBeads (hrq.trans hd)
  obtain ⟨i, hi⟩ := e.surjective ⟨m, hmo⟩
  obtain ⟨a, ha, h3⟩ := he i
  rw [hi] at h3
  rw [h3]
  exact (hr i i.2).dil ha

/-- What holds for almost every ray holds for almost every sample. No measurability is asked. -/
theorem ae_ray {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) {p : Curve → Prop} (h : ∀ᵐ c ∂wpTrace (γ ^ 2) (W - 2) 0, p c) :
    ∀ᵐ q ∂coneSlit γ W, p (q.2 0) := by
  have : IsProbabilityMeasure (wpTrace (γ ^ 2) (W - 2) 0) := Sk16.outLaw_prob hγ hW
  have : IsProbabilityMeasure (oneCurve (wpTrace (γ ^ 2) (W - 2) 0)) := by unfold oneCurve; infer_instance
  obtain ⟨G, hG, hGm, hG0⟩ := ae_iff_exists_measurableSet_conull h
  have h1 : ∀ᵐ q ∂coneSlit γ W, q.2 0 ∈ G := Measure.quasiMeasurePreserving_snd.ae (S15O1.ae_oneCurve hGm hG0)
  exact h1.mono fun q hq => hG _ hq

theorem ae_field {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) : ∀ᵐ q ∂coneSlit γ W, NegSobolev (1 / 8) q.1 := by
  have : IsProbabilityMeasure (wpTrace (γ ^ 2) (W - 2) 0) := Sk16.outLaw_prob hγ hW
  have : IsProbabilityMeasure (oneCurve (wpTrace (γ ^ 2) (W - 2) 0)) := by unfold oneCurve; infer_instance
  exact Measure.quasiMeasurePreserving_fst.ae (Sk16.s15_O3 hγ hW).1

theorem ae_trace {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) :
    ∀ᵐ q ∂coneSlit γ W, LocRem {0}ᶜ (q.2 0).finiteTrace ∧ S15O1.IsThin ⊤ (q.2 0).finiteTrace := by
  have hk : flowing (γ ^ 2) := ⟨by have := hγ.1; positivity, by nlinarith [hγ.1, hγ.2]⟩
  have hρ : -2 < W - 2 := by linarith
  filter_upwards [ae_ray hγ hW (S12R4.ray_removable hk hρ), ae_ray hγ hW (S15O1.ae_thin_trace 0 hk hρ)] with q h1 h2 using ⟨h1.2, h2⟩

end MoT.S16C6
