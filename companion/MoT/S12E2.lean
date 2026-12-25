import MoT.S12E2C
import MoT.S12E2D
import MoT.S12E1

/-!
# 12-E2: rigidity of a welding (clause 2 of `anc_12_2`, `S12E2.rigid`)

Text Lemma 12.2 `l:compare`, `paper/parts/16-inverse.tex` lines 175 to 240. Deterministic. Two configurations with the same two ordered
chains of marked fields are the same up to one positive dilation, if the *first* chord is locally removable: the field, the
chord and the measures on the three arcs are carried by the dilation.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set IGBlueprint MoT.Anc MoT.S12E1

namespace MoT.S12E2

/-- **The comparison map.** The length preserving map of the three arcs and the changes of charts of the components are
one dilation. For every `γ`; the two rules which recover the fields may differ. (Used for the embeddings in 15.B2.) -/
theorem compare {γ : ℝ} {R R' : Measure ℂ → HField} {x y : Weld} (hx : Weldable γ R x) (hy : Weldable γ R' y)
    (hr : LocRemHomeo H x.c.finiteTrace) (h : x.sides γ = y.sides γ) :
    ∃ (φ : SphereMap) (τ ρ : ℝ → ℝ) (ι : Type) (_ : Countable ι) (P Q : ι → Piece) (b : ℝ), 0 < b ∧
      ArcMatch x y φ τ ρ ∧ Paired γ x y φ P Q ∧ (∀ z ∈ arcs x, φ z = dilation b z) ∧
      ∀ i, ∀ w ∈ closure half, (Q i).F w = dilation b ((P i).F w) := by
  obtain ⟨φ, τ, ρ, hφ, hm⟩ := arcs_match hx hy h
  obtain ⟨ι, hι, P, Q, hP⟩ := exists_paired hx hy hm
  obtain ⟨b, hb, hd⟩ := paste_dilation hx hy hφ hP hr
  refine ⟨φ, τ, ρ, ι, hι, P, Q, b, hb, hφ, hP, fun z hz => ?_, fun i w hw => ?_⟩
  · rw [← hd z (arcs_sub hx hz), paste_arcs hz]
  · obtain ⟨s, hs⟩ := hP.left i
    obtain ⟨_, _, c⟩ := piece_chart hs
    have h1 : (P i).F w ∈ closure half :=
      closure_mono (fun z hz => (piece_sub hs hz).1) (chart_closure c ▸ mem_image_of_mem _ hw)
    rw [← hd _ h1, paste_piece hφ hP i hw]

/-- **12.E2, rigidity. Two configurations with the same two ordered chains are the same up
to one positive dilation, if the *first* chord is locally removable. -/
theorem rigid {γ : ℝ} (_ : γ ∈ Ioo 0 2) (R : Measure ℂ → HField) (x y : Weld) (hx : Weldable γ R x)
    (hy : Weldable γ R y) (hr : LocRemHomeo H x.c.finiteTrace) (h : x.sides γ = y.sides γ) :
    ∃! a : ℝ, 0 < a ∧ y = x.dilate γ a := by
  obtain ⟨φ, τ, ρ, ι, hι, P, Q, b, hb, hφ, hP, hd, hc⟩ := compare hx hy hr h
  have hb' : 0 < b⁻¹ := inv_pos.2 hb
  have harea := area_eq hx hy hφ hb hd hP fun i w hw => hc i w (subset_closure hw)
  have hone : chg γ hWin (mulChart ((1 : ℝ) : ℂ)) y.h = y.h := by
    rw [show mulChart ((1 : ℝ) : ℂ) = id from funext fun z => by simp [mulChart], chg_id]
  have hfield : y.h = chg γ hWin (mulChart ((b⁻¹ : ℝ) : ℂ)) x.h := by
    have h1 := hy.recover 1 one_pos
    rw [hone] at h1
    rw [← h1, harea, hx.recover _ hb']
  have hinv : ((b⁻¹ : ℝ) : ℂ)⁻¹ = (b : ℂ) := by rw [Complex.ofReal_inv, inv_inv]
  have hy' : y = x.dilate γ b⁻¹ := by
    have h2 : y.c = x.c.map (atInfinity (mulChart ((b⁻¹ : ℝ) : ℂ)⁻¹)) := by
      rw [hinv]; exact curve_eq hx hy hφ hb hd
    have h3 : y.ray = x.ray.map fun v => (b⁻¹)⁻¹ * v := by rw [inv_inv]; exact ray_eq' hφ hd
    have h4 : y.seam = x.seam.map fun z => ((b⁻¹ : ℝ) : ℂ)⁻¹ * z := by rw [hinv]; exact seam_eq hx hφ hd
    obtain ⟨yh, yc, yr, ys⟩ := y
    simp only at hfield h2 h3 h4
    rw [Weld.dilate, hfield, h2, h3, h4]
  exact ⟨b⁻¹, ⟨hb', hy'⟩, fun a ⟨ha, e⟩ => dilate_inj hx ha hb' (e.symm.trans hy')⟩

end MoT.S12E2
