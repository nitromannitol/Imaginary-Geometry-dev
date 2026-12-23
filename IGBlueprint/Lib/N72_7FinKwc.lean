import IGBlueprint.Lib.N72_7FinKwcLaw
import IGBlueprint.Lib.N72_7FinFkrDefs
import IGBlueprint.Lib.N72_7FinFlkTrn
import IGBlueprint.Lib.N72_4FinRun
import IGBlueprint.Lib.N72_3FinRooFoo
import IGBlueprint.Lib.N72_3FinRooInp

/-!
# Node 72.7, `WallCopy`

`wallCopy_of : StripLaw → WallCopy`. The path after the collision has a band with the copy (`hasC_ae`, `Flk.fut_ae`), and the walls of each record are the walls of this band
(`Run.root_uniq`). `StripLaw` (the law of the path in the strip: 46.3 for `8 ≤ K`, 53.4 for `K < 8`) is the input of `RootStep` of 72.3; `wallCopy_of_nodes` has the same open nodes
as `Roo.rootStep_of`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Kwc

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N72_3Fin
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N72_3Fin.Roo (StripLaw)
open IGBlueprint.Lib.N72_3Fin.Cfg (Cpd)
open IGBlueprint.Lib.N72_4Fin (fut Fut root_u)

/-- **`WallCopy`** from the law of the path in the strip. -/
theorem wallCopy_of (h : StripLaw) : Fkr.WallCopy := by
  intro p hp hc
  have h00 : (0 : ℝ) ∈ Icc 0 (2 * π) := ⟨le_rfl, Real.two_pi_pos.le⟩
  have hK0 : 0 < p.K := hK0 hp
  have h1 : ∀ᵐ r ∂radial p.K (-p.b / √p.K) (.one 0 0 p.c), HasC p.K p.c r ∧ Tendsto r.tip atTop (𝓝 0) := by
    have h2 := Roo.ae_whole (K := p.K) (c := p.c) (μ := -p.b / √p.K) (w := 0) hK0 (N72_3Fin.low hp) h00
    unfold OneRadial at h2
    rw [add_zero] at h2
    filter_upwards [hasC_ae h (μ := -p.b / √p.K) hp.1.1 (crit_le hp) hp.2.2, h2] with r h3 h4 using ⟨h3, h4.1.lim⟩
  have h2 : ∀ᵐ r ∂rad p, r.fullFusion (markedWord p) (T p r) → ∀ u : DiskPair, u.1 = r.rest (T p r) → ∀ d, Fut p u d → Fkr.Copied d := by
    have hlife : ∀ᵐ r ∂rad p, r.life = ⊤ := (sound' p hp).mono fun r h => h.life
    filter_upwards [Flk.fut_ae hp h1, sound' p hp, ae_sol hp hlife] with r a1 a2 a3 hf u hu d hd
    obtain ⟨b1, b2⟩ := a1 hf
    have hA : AllGen (r.rest (T p r)).W := N28_1Fin.allGen_shift a2.gen _
    have hW := nor_W (c := p.c) (f := r.rest (T p r))
      ⟨a3.contW.comp (continuous_const.add continuous_id), fun i => (a3.contV i).comp (continuous_const.add continuous_id)⟩
    have hl : Tendsto (r.rest (T p r)).tip atTop (𝓝 0) := by
      have h3 := b2.const_mul (cis (-(r.rest (T p r)).W 0))⁻¹
      rw [mul_zero] at h3
      exact h3.congr fun t => by rw [Roo.tip_add hA hW, inv_mul_cancel_left₀ (N56_1Fin.cis_ne _)]
    have hr : (r.rest (T p r)).life = ⊤ := by
      show r.life - _ = ⊤
      rw [a2.life]; exact ENNReal.top_sub_coe
    obtain ⟨Y, Z, V, q, h4, h5⟩ := b1.turn hA hl hW
    have h6 := root_u hd
    rw [hu] at h6
    have h7 := (N72_4Fin.Run.root_uniq h6 (Roo.whole_of hA hl hr) hA h4).2
    show Cpd d.walls
    rw [h7]; exact h5 hc
  filter_upwards [pairStep p hp _ h2] with x hx hf d hd
  exact hx hf (fut p x) rfl d hd

/-- **`WallCopy`** from the open nodes behind the law of the path in the strip: the same as in `Roo.rootStep_of`. -/
theorem wallCopy_of_nodes (hs : N46_2Fin.Split) (h2 : N34_5Fin.Open34_2) (h3 : N34_5Fin.Open34_3) (h4 : N34_5Fin.Open34_4) (h25 : N43_2Fin.R25.Repaired25_6)
    (h35 : N36_2Fin.Open35_3) (h42 : N47_2Fin.Open42_2) (h46 : N46_3Fin.Open46_1) : Fkr.WallCopy :=
  wallCopy_of (Roo.stripLaw_of (Roo.highLaw_of hs h2 h25 h35 h42 h46) (Roo.lowLaw_of hs h2 h3 h4 h35))

end IGBlueprint.Lib.N72_7Fin.Kwc
