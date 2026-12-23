import IGBlueprint.Lib.N72_7FinKfbLat
import IGBlueprint.Lib.N72_7FinKfbRet
import IGBlueprint.Lib.N72_7FinFlkAsm
import IGBlueprint.Lib.N72_7FinFld

/-!
# Node 72.7, `FlankB`: the assembly

`fla_bfo`: `Flk.Fla` for one path with `Bfo`. `flankB_of`: `FlankB` from the two
parts `CutC`, `LeftC` and 42.2.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Kfb

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N72_3Fin IGBlueprint.Lib.N21_1Pair
open IGBlueprint.Lib.N47_2Fin (Whole run_mem)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N72_3Fin.Roo (cv)
open IGBlueprint.Lib.N72_4Fin (fut Fut)
open IGBlueprint.Lib.N72_7Fin.Flk (Free New Fla Dense)
open IGBlueprint.Lib.N72_7Fin.Kfl (Later FlankB)
open IGBlueprint.Lib.N72_7Fin.Fnr (Lan Flank)
open _root_.IGBlueprint.Lib.N21_3 (Cset)

variable {r : Radial} {q : ℝ}

/-- `Nib` from the regular path and `Bfo`. -/
theorem nib_of (hw : Whole r) (hA : AllGen r.W) (hC : r ∈ Cset) (h1 : ∀ t, r.oneGap t ∈ Icc 0 (2 * π))
    (h2 : ∀ t, noCollisionTime r.oneGap t ∧ r.V 0 t = r.W 0 + cotInt r.oneGap t) (hB : Bfo r q) : Nib r :=
  ⟨hw, hA, hC, h1, h2, fun _ _ hy => hB.foot.1.trans_le (hB.low hy), fun t y hN t' ht n e => apart_of hB t y hN t' ht n e⟩

/-- **The conclusion for one path** (ADAPTED COPY of `Flk.fla_of`). -/
theorem fla_bfo (h : Nib r) (hD : Dense r) (hB : Bfo r q) (hC : CutL r) (hL : LeftL r) (hR : RetL r) : Fla r := by
  have hft : (fullTurn : ℂ) ≠ 0 := by unfold fullTurn; push_cast; simp [Real.pi_ne_zero]
  refine ⟨(h.cset.2 0).sub h.cset.1, fun s hs t ⟨⟨y, hy, ht⟩, hb⟩ => ?_⟩
  have hN : New r t y := ⟨hy.trans_lt hs.2, ht, fun t' h1 y' h2 => hy.trans_lt (hb t' h1 y' h2)⟩
  have hI := inj h hD hN
  obtain ⟨hx, ν, hν, hl⟩ := mark_line h hN hI
  have hE : ∀ ζ : ℂ, Fnr.Et r t (pt ζ) = pt ((Lap.em r.W t ζ - r.W 0) / fullTurn) := fun ζ => by
    unfold Fnr.Et; rw [ite_eq_right (show pt ζ ≠ pole from OnePoint.coe_ne_infty _), N59_2Fin.value_pt]
  have hEi : ∀ ζ ξ : ℂ, 0 ≤ ζ.im → 0 ≤ ξ.im → Fnr.Et r t (pt ζ) = Fnr.Et r t (pt ξ) → ζ = ξ := fun ζ ξ h1 h2 h3 => by
    rw [hE, hE] at h3
    exact hI h1 h2 (sub_left_inj.1 ((div_left_inj' hft).1 (OnePoint.coe_injective h3)))
  refine ⟨hx, ?_, fun ζ hζ h1 => hEi ζ 0 hζ (by simp) h1, fun h1 t' ht' h2 => ?_, ν, hν, fun θ hθ => ⟨?_, (hl θ hθ).2⟩⟩
  · rintro _ ⟨ζ, rfl, h1, -⟩ _ ⟨ξ, rfl, h2, -⟩ h3
    rw [hEi ζ ξ h1 h2 h3]
  · rw [ht] at h2 h1
    -- the least real value is the foot
    obtain ⟨t₀, h3, -⟩ := hB.first
    have h4 : y = q := le_antisymm (by simpa using h1 t₀ q h3) (hB.low ht)
    rw [h4] at hN h2
    exact once_all h hB hC hL hR hN hI (by have := hx.2; unfold fullTurn at this; rwa [div_lt_one (by positivity)] at this) ht' h2
  · show Fnr.Et r t (pt (θ : ℂ)) = pt ((ν θ : ℝ) : ℂ)
    rw [hE, (hl θ hθ).1]
    congr 1
    rw [div_eq_iff hft]; unfold fullTurn; push_cast; ring

/-- `Bfo` does not see the turn. -/
theorem bfo_nor {c : ℝ} {u : Radial} (hA : AllGen u.W) (hC : u ∈ Cset) (h : Bfo u q) : Bfo (nor c u) q := by
  have hW := nor_W (c := c) hC
  have hW0 : (nor c u).W 0 = 0 := by rw [hW]; ring
  have hA' : AllGen (nor c u).W := by rw [hW]; exact N68_3Fin.allGen_turn hA _
  have hcv : cv (nor c u) = cv u := by
    funext t; unfold cv
    rw [N57_2Fin.coverTip_turn hA hA' (c := -u.W 0) (fun t => congrFun hW t) t, hW0]; push_cast; ring
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨h1, by rwa [hcv], by rwa [hcv], by rwa [hcv]⟩

/-- **`FlankB` from its parts.** -/
theorem flankB_of (h42 : N72_2Fin.Open42_2L) (s1 : CutC) (s2 : LeftC) : FlankB := by
  intro p hp hc
  have hK : 4 < p.K := hp.1.1
  have hlow : -2 < p.c := N72_3Fin.low hp
  have hr : p.r = p.a₀ := by rw [← crit_iff hp]; exact hc
  have h0 : ∀ᵐ r ∂radial p.K (-p.b / √p.K) (.one 0 0 p.c), ∀ q, Bfo r q → Fla r := by
    have h1 := s1 h42 p.K (-p.b / √p.K) hK
    have h2 := s2 p.K (-p.b / √p.K) hK
    have h3 := retC p.K (-p.b / √p.K) hK
    rw [← hc] at h1 h2 h3
    filter_upwards [pre_ae (μ := -p.b / √p.K) (hK0 hp) hlow, Fld.denseStep h42 h42 p.K p.c (-p.b / √p.K) hK (crit_le hp) hp.2.2, h1, h2, h3]
      with r ⟨a1, a2, a3, a4, a5⟩ a6 a7 a8 a9 q hB
    exact fla_bfo (nib_of a1 a2 a3 a4 a5 hB) a6 hB a7 a8 a9
  have hlife : ∀ᵐ r ∂rad p, r.life = ⊤ := (sound' p hp).mono fun r h => h.life
  have h4 : ∀ᵐ r ∂rad p, r.fullFusion (markedWord p) (T p r) → Whole (r.rest (T p r)) ∧ AllGen (r.rest (T p r)).W ∧
      ∀ q, Bfo (r.rest (T p r)) q → Fla (r.rest (T p r)) := by
    filter_upwards [Flk.fut_ae hp h0, sound' p hp, ae_sol hp hlife] with r h1 h2 h3 hf
    have hA : AllGen (r.rest (T p r)).W := N28_1Fin.allGen_shift h2.gen _
    have hC : r.rest (T p r) ∈ Cset :=
      ⟨h3.contW.comp (continuous_const.add continuous_id), fun i => (h3.contV i).comp (continuous_const.add continuous_id)⟩
    exact ⟨N61_2Fin.whole_rest ⟨h2.life, h2.valid, h2.zero, h2.cont⟩ h2.gen _, hA, fun q hB => Flk.fla_nor hA hC (h1 hf q (bfo_nor hA hC hB))⟩
  filter_upwards [pairStep p hp _ h4] with x h5 hf d hd hL
  obtain ⟨hw, hA, h6⟩ := h5 hf
  exact h6 d.foot (bfo_of_root hw hA (N72_4Fin.root_u hd) hr hL)

end IGBlueprint.Lib.N72_7Fin.Kfb
