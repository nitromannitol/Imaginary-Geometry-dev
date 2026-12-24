import IGBlueprint.Lib.N78_MyrTrf
import IGBlueprint.Lib.N78_MysTop
import IGBlueprint.Lib.N78_MyrHed

/-!
# Node 78.1, `VanishStep`, 6: boundary values off the lines

`vanishStep_of : RepStep → VanishStep`. In the chart of the head the density of the head is exactly the mean of the word of the head, turned back by the chart
(`frame_of`). Where the chart stays off the record next to a real point it is a chart at a bank of the head, and there the density of the record and
that of the head have the same limits (`head_to_rec`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Myr

open IGBlueprint IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Mxw IGBlueprint.Lib.N78_Mxf
open IGBlueprint.Lib.N78_Mxu (headOf ruleOf)

attribute [-instance] IGBlueprint.curveTopology

theorem shift_half (x : ℝ) : Tendsto (fun u : ℂ => u - x) (𝓝[H] (x : ℂ)) (𝓝[H] (0 : ℂ)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have h : Tendsto (fun u : ℂ => u - x) (𝓝 (x : ℂ)) (𝓝 ((x : ℂ) - x)) := (continuous_id.sub continuous_const).tendsto _
    rw [sub_self] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with u hu
    show 0 < (u - (x : ℂ)).im
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero]
    exact hu

theorem vanishStep_of (hRep : RepStep) : VanishStep := by
  intro p hp j σ zm zh hm hh Cn hCn S hS g hg
  have hl := N78_Mpk.moving_legal hp j
  obtain ⟨g₀, R₀⟩ := N78_Mxu.rec_head (w := movingWord p j) hp.1 hl (rule_valid hS)
  filter_upwards [head_to_rec hRep hp hm hh hCn hS hg R₀, ae_good hp.1 hl, head_mean hp.1 hl (rule_valid hS) R₀, text_rec (S := S) (Cn := Cn) (j := j) (σ := σ) hp hm hh]
    with h h1 ⟨a, hpath, hF, hR, hlife, hrat, hG, hrun⟩ h3 h4 hal
  obtain ⟨hy, hlim⟩ := h1 hal
  obtain ⟨⟨V, hV, hconf⟩, hval⟩ := frame_of hS h4.2.2.2 (goes_alive hal) hpath hF hR hlife hrat hG (g := g₀ (S.head (graphPath p.q (movingWord p j) h)))
    fun T hT hs => by
      rw [head_rule h4.2.2.2]
      exact h3 a T hF hrun hT hs
  show ∀ x r : ℝ, 0 < r → (∀ u ∈ H, ‖u - x‖ < r → localCoord (headChart S (record p j σ zm zh Cn S h).2) u ∉ recSet zm zh (record p j σ zm zh Cn S h)) →
    Tendsto (fun u => g (record p j σ zm zh Cn S h) (localCoord (headChart S (record p j σ zm zh Cn S h).2) u)
      - chi p.q * headArg S (record p j σ zm zh Cn S h).2 u - (headWord S (movingWord p j) (record p j σ zm zh Cn S h).2).mean p.q u) (𝓝[H] (x : ℂ)) (𝓝 0)
  intro x r hr hoff
  rw [hy] at hoff ⊢
  set y := S.head (graphPath p.q (movingWord p j) h) with hyd
  have hopen : IsOpen (H \ y.finiteTrace) := QuantumZipper.isOpen_H.sdiff (ChartChoice.isClosed_finiteTrace _)
  have hsh := N43_5Fin.conf_shift hconf x
  have hbank := N43_5Fin.bank_conf hopen hV hsh hr
  have hmaps : MapsTo (fun u => localCoord (headChart S y) (u + x)) (halfDisk r) (H \ recSet zm zh (record p j σ zm zh Cn S h)) := by
    intro u hu
    have hu1 : u + (x : ℂ) ∈ H := by
      show 0 < (u + (x : ℂ)).im
      rw [Complex.add_im, Complex.ofReal_im, add_zero]
      exact hu.1
    refine ⟨(hbank.2.2.2.1 hu).1, hoff _ hu1 ?_⟩
    rw [add_sub_cancel_right]
    simpa using hu.2
  refine Tendsto.congr' ?_ ((hlim r _ hbank hmaps).comp (shift_half x))
  filter_upwards [self_mem_nhdsWithin] with u hu
  have e := hval u hu
  simp only [Function.comp_apply, sub_add_cancel]
  rw [e]
  ring

/-- **Boundary values off the lines.** -/
theorem vanishStep : VanishStep := vanishStep_of N78_Mys.repStep

end IGBlueprint.Lib.N78_Myr
