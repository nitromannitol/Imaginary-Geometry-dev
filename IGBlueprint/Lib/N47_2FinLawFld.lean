import IGBlueprint.Lib.N47_2FinLawSta
import IGBlueprint.Lib.N47_2FinLawInh
import IGBlueprint.Lib.N47_2FinLawAct

/-!
# Node 47.2, step `LawStep`: the field of a cell in the disc

`far_unique`: the lift of a chart near the identity which vanishes at infinity is unique. `cell_field`: the field of a code, read from the
field of the slit, is the field of the cell in the disc, up to a dilation.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Bornology
open scoped Real

namespace IGBlueprint.Lib.N47_2FinLaw

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N47_2Fin IGBlueprint.Lib.N47_2Fin.Pie
open InteractingSLE
open InteractingSLE.Sec7.Lemma725RefFull (dilField measurable_dilField)

variable {d : Candidate} {u : ℂ} {f : SphereMap} {q : Curve} {Z : BankPair} {Y : Curve} {l : ℂ → ℝ} {L : ℂ → ℂ → ℝ}
  {K : ℝ} {p : Word × ℝ} {n : ℕ} {c : Cod} {ρ : ℝ} {b : Steps} {D : Chamber} {w : Word} {G G' : ℂ → ℂ} {l' : ℂ → ℝ}

theorem Far.congr (h : Far G l) (e : EqOn G' G H) : Far G' l :=
  ⟨h.hol.congr e, h.inj.congr e.symm, fun z hz => by rw [e hz]; exact h.up hz, N43_4Fin.lift_congr h.lift e,
    h.near.imp fun C hC z hz => by rw [e hz]; exact hC z hz, h.top⟩

/-- **The lift which vanishes at infinity is unique.** -/
theorem far_unique (h : Far G l) (h' : Far G' l') (e : EqOn G' G H) : EqOn l' l H := by
  have h1 := (h.congr e).lift
  have key : ∀ z ∈ H, ∀ z' ∈ H, l' z - l z = l' z' - l z' := fun z hz z' hz' =>
    N29_1.connected_turn_constant convex_H.isPreconnected (h'.lift.1.sub h1.1)
      (fun y hy => N27_1Fin.argOf_diff (h'.lift.2 y hy) (h1.2 y hy)) hz hz'
  intro z hz
  have h2 : Tendsto (fun R : ℝ => l' (R * Complex.I) - l (R * Complex.I)) atTop (𝓝 0) := by
    have := h'.top.sub h.top
    rwa [sub_zero] at this
  have h3 : Tendsto (fun R : ℝ => l' (R * Complex.I) - l (R * Complex.I)) atTop (𝓝 (l' z - l z)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with R hR
    exact key z hz _ (mem_mulI hR)
  linarith [tendsto_nhds_unique h2 h3]

/-- **The first field of the slit is a translate of the outward field.** -/
theorem slit_pull (hK : 0 < K) (h1 : d.e ∈ frontier half) (h2 : d.e ≠ pt 0) (g : HField) :
    slitField d K g = pullAdd hWin (fun z => z + (root d : ℂ)) (fun _ => 0) (centeredOut (dual K) g) := by
  unfold slitField root
  by_cases he : d.e = pole
  · rw [ite_eq_left he, ite_eq_left he]; rfl
  · rw [ite_eq_right he, ite_eq_right he, out_target hK (target_ne h1 h2 he), ← moveField_eq]
    unfold moveField
    rw [(conf_shift _).pullAdd_comp (conf_shift _) continuousOn_const continuousOn_const]
    refine pullAdd_congr (fun z _ => ?_) (fun z _ => add_zero _) _
    show z + (d.x : ℂ) + ((-(value d.e).re⁻¹ : ℝ) : ℂ) = z + ((d.x - (value d.e).re⁻¹ : ℝ) : ℂ)
    push_cast; ring

namespace Stp

variable (h : Stp d u f q Z Y l) (hc : Rel K p (Z .left) (Z .right) n c)
include h hc

/-- **The field of the cell.** -/
theorem cell_field (hK : 4 < K) (hL : Wide (Gx d f) l L) (hρ : 0 < ρ) {g h' : HField} {f' : ℂ → ℂ} (hl : Far f' l')
    (e : EqOn f' (localCoord f) H) (hg : h' = coordField hWin f' (l') (chi (dual K)) (slitField d K g)) :
    c.act K h' = dilField (inv_pos.2 hρ) ((cellAt d u f L c ρ b).field K u g) := by
  set k := dual K with hk
  have hle : EqOn l' l H := far_unique h.far hl e
  have c1 : Conf (Gx d f) := ⟨h.farx.hol, h.farx.inj, h.farx.up⟩
  have c2 : Conf c.f := ⟨hc.hol, hc.geom.ginj.mono subset_closure, hc.up⟩
  have c0 : Conf (localCoord f) := ⟨h.hol, h.far.inj, h.far.up⟩
  have a1 : ContinuousOn (fun z => -chi k * l z) H := continuousOn_const.mul h.far.lift.1
  have a2 : ContinuousOn (fun z => -chi k * c.ar z) H := continuousOn_const.mul hc.diag.1.1
  have e1 : h' = coordField hWin (Gx d f) l (chi k) (centeredOut k g) := by
    rw [hg, slit_pull (by linarith) h.e h.e0]
    have h3 : coordField hWin f' l' (chi k) (pullAdd hWin (fun z => z + (root d : ℂ)) (fun _ => 0) (centeredOut k g)) =
        pullAdd hWin (localCoord f) (fun z => -chi k * l z) (pullAdd hWin (fun z => z + (root d : ℂ)) (fun _ => 0) (centeredOut k g)) :=
      pullAdd_congr e (fun z hz => by show -chi k * l' z = -chi k * l z; rw [hle hz]) _
    rw [h3, (conf_shift _).pullAdd_comp c0 continuousOn_const a1]
    exact pullAdd_congr (fun z _ => rfl) (fun z _ => zero_add _) _
  have e2 : coordField hWin c.f c.ar (chi k) h' = coordField hWin (Gx d f ∘ c.f) (fun z => l (c.f z) + c.ar z) (chi k) (centeredOut k g) := by
    rw [e1]
    unfold coordField
    rw [c1.pullAdd_comp c2 a1 a2]
    exact pullAdd_congr (fun z _ => rfl) (fun z _ => by show _ = -chi k * _; ring) _
  have c3 : Conf (Gx d f ∘ c.f) := ⟨c1.hol.comp c2.hol c2.maps, c1.inj.comp c2.inj c2.maps, c1.maps.comp c2.maps⟩
  have a3 : ContinuousOn (fun z => l (c.f z) + c.ar z) H := (h.far.lift.1.comp c2.hol.continuousOn c2.maps).add hc.diag.1.1
  show signedIn k (coordField hWin c.f c.ar (chi k) h') = _
  rw [e2, act_dil c3 a3 hρ]
  congr 2
  refine pullAdd_congr (fun z hz => ?_) (fun z hz => ?_) _
  · exact (h.cell_loc hc hρ (subset_closure hz)).symm
  · show -chi k * _ = -chi k * _
    rw [cell_arg hc hL hρ hz]

end Stp

end IGBlueprint.Lib.N47_2FinLaw
