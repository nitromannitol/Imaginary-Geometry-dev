import IGBlueprint.Lib.N11_4RgaZp
import IGBlueprint.Lib.N11_4RgaGat
import IGBlueprint.Lib.N11_4RgaCls
import IGBlueprint.Lib.N11_4RgaKoe
import IGBlueprint.Lib.N11_4RgaMod
import IGBlueprint.Lib.S2_N11_4FreDefs

/-!
# Node 11.4, the uniform gate: the constants

`Facts`: what is used of a chart. `T` is the component of `0` over `S`, `W` the component of `∞` over `O5`. After a dilation
they are at a distance `κ` which depends on the target only. One of finitely many disc charts serves for the pair;
the derivative and the level at its centre are bounded by Koebe distortion from the point `z`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric
open scoped Real

namespace IGBlueprint.Lib.N11_4Rga

open Lib.N11_4 Lib.N11_4FrG
open IGBlueprint.Lib.N11_4Fre (seg)
open IGBlueprint.Lib.N9_3Fin (ext)
open IGBlueprint.Lib.N14_1FinTrcFwd (Tfn)

/-- What the gate uses of a chart. -/
structure Facts (S O5 B : Set Sph) (O : Set Sph) (P : ℂ) (σ : ℝ) (d : ChordData) (ℓ : Side → ℝ) (z : ℂ) : Prop where
  good : d.good
  im : 0 < z.im
  val : d.f (pt z) = pt P
  ball : pt '' ball P σ ⊆ d.f '' half
  joinS : ∃ Y : Set Sph, IsPreconnected Y ∧ Y ⊆ closure half ∧ pt 0 ∈ Y ∧ pt z ∈ Y ∧ d.f '' Y ⊆ S
  joinB : ∃ Y : Set Sph, IsPreconnected Y ∧ Y ⊆ closure half ∧ pole ∈ Y ∧ pt z ∈ Y ∧ d.f '' Y ⊆ B
  rest : ∀ u ∈ closure half, u ∉ half → u ∉ seg ℓ → d.f u ∈ O5
  line : ∀ u ∈ seg ℓ, d.f u ∉ O
  marks : ∀ x : ℝ, x ≠ 0 → realPt x ∈ seg ℓ → x ∉ d.w.marks

theorem pole_notMem_seg (ℓ : Side → ℝ) : pole ∉ seg ℓ := by
  rintro ⟨x, -, e⟩
  exact OnePoint.coe_ne_infty _ e

theorem realPt_not_half (x : ℝ) : realPt x ∉ half := fun h => (mem_half.1 h).ne' (ofReal_im x)

theorem realPt_cl (x : ℝ) : realPt x ∈ closure half := mem_cl (by simp)

/-- A ray with the point `∞` is connected. -/
theorem ray_conn {A : Set ℝ} (hA : IsPreconnected A) (hne : (𝓟 A ⊓ cocompact ℝ).NeBot) : IsPreconnected (insert pole (realPt '' A)) := by
  have hc : Continuous realPt := OnePoint.continuous_coe.comp continuous_ofReal
  refine (hA.image _ hc.continuousOn).subset_closure (subset_insert _ _) (insert_subset ?_ subset_closure)
  refine mem_closure_of_tendsto (b := 𝓟 A ⊓ cocompact ℝ) (f := realPt) ?_ ?_
  · refine OnePoint.tendsto_coe_infty.comp ?_
    rw [coclosedCompact_eq_cocompact]
    have h0 : Tendsto (fun x : ℝ => ‖x‖) (𝓟 A ⊓ cocompact ℝ) atTop := (tendsto_norm_cocompact_atTop (E := ℝ)).mono_left inf_le_right
    have hn : Tendsto (fun x : ℝ => ‖(x : ℂ)‖) (𝓟 A ⊓ cocompact ℝ) atTop := h0.congr fun x => (norm_real x).symm
    have h2 := tendsto_norm_atTop_iff_cobounded.1 hn
    rwa [cobounded_eq_cocompact (α := ℂ)] at h2
  · have h1 : A ∈ 𝓟 A ⊓ cocompact ℝ := mem_inf_of_left (mem_principal_self A)
    filter_upwards [h1] with x hx using mem_image_of_mem _ hx

/-- The line beyond `ℓ`, with `∞`, belongs to one component. -/
theorem rest_sub {F : Set Sph} {ℓ : Side → ℝ} (h : ∀ u ∈ closure half, u ∉ half → u ∉ seg ℓ → u ∈ F) {u : Sph}
    (hu : u ∈ closure half) (h1 : u ∉ half) (h2 : u ∉ seg ℓ) : u ∈ connectedComponentIn F pole := by
  have hp : pole ∈ F := h _ N17_2Chart.pole_mem N17_2Comp.pole_not_mem_half (pole_notMem_seg ℓ)
  rcases closure_half_cases hu with rfl | ⟨w, hw, rfl⟩
  · exact mem_connectedComponentIn hp
  have hw0 : w.im = 0 := le_antisymm (not_lt.1 fun k => h1 (mem_half.2 k)) hw
  obtain ⟨x, rfl⟩ : ∃ x : ℝ, (x : ℂ) = w := ⟨w.re, Complex.ext (ofReal_re _) (by rw [ofReal_im, hw0])⟩
  have hx : x ∉ Ioo (-ℓ .left) (ℓ .right) := fun k => h2 ⟨x, k, rfl⟩
  have main : ∀ A : Set ℝ, IsPreconnected A → x ∈ A → (∀ y ∈ A, y ∉ Ioo (-ℓ .left) (ℓ .right)) →
      (𝓟 A ⊓ cocompact ℝ).NeBot → realPt x ∈ connectedComponentIn F pole := by
    intro A hA hxA hAo hne
    refine (ray_conn hA hne).subset_connectedComponentIn (mem_insert _ _) (insert_subset hp ?_) (Or.inr ⟨x, hxA, rfl⟩)
    rintro _ ⟨y, hy, rfl⟩
    refine h _ (realPt_cl y) (realPt_not_half y) ?_
    rintro ⟨y', hy', e⟩
    exact hAo y hy (ofReal_injective (OnePoint.coe_injective e) ▸ hy')
  rcases le_or_gt (ℓ .right) x with hx1 | hx1
  · refine main (Ici x) isPreconnected_Ici self_mem_Ici (fun y hy k => ?_) ?_
    · exact not_lt.2 (hx1.trans hy) k.2
    · refine NeBot.mono (f := atTop) inferInstance (le_inf (le_principal_iff.2 (Ici_mem_atTop x)) atTop_le_cocompact)
  · have hx2 : x ≤ -ℓ .left := not_lt.1 fun k => hx ⟨k, hx1⟩
    refine main (Iic x) isPreconnected_Iic self_mem_Iic (fun y hy k => ?_) ?_
    · exact not_lt.2 (le_trans hy hx2) k.1
    · refine NeBot.mono (f := atBot) inferInstance (le_inf (le_principal_iff.2 (Iic_mem_atBot x)) atBot_le_cocompact)

/-- A positive lower bound for finitely many positive numbers. -/
theorem fin_lower {ι : Type} [Finite ι] (g : ι → ℝ) (h : ∀ i, 0 < g i) : ∃ c : ℝ, 0 < c ∧ ∀ i, c ≤ g i := by
  cases isEmpty_or_nonempty ι
  · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
  · obtain ⟨i, hi⟩ := Finite.exists_min g
    exact ⟨g i, h i, hi⟩

theorem fin_upper {ι : Type} [Finite ι] (g : ι → ℝ) : ∃ c : ℝ, 1 ≤ c ∧ ∀ i, g i ≤ c := by
  cases isEmpty_or_nonempty ι
  · exact ⟨1, le_rfl, fun i => isEmptyElim i⟩
  · obtain ⟨i, hi⟩ := Finite.exists_max g
    exact ⟨max 1 (g i), le_max_left _ _, fun j => (hi j).trans (le_max_right _ _)⟩

end IGBlueprint.Lib.N11_4Rga
