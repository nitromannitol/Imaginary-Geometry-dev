import IGBlueprint.Lib.N62_6FinQEAft
import IGBlueprint.Lib.N62_6FinQETrc

/-!
# Node 62.6, east: the line from the corner and the line after its landing

`Fam`: lines `X v'` from genuine points `ξ v' > 0` near the corner, whose images run along the lines `D v'` from the rational points `v'` right behind the landing point.
`join_lines`: then the image of the line `Y` from the corner runs along `V` after its landing.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N62_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N5_3Fin (Good contacts contact_order height_abs)
open IGBlueprint.Lib.N3_2 (heightOf)

/-- One line from a genuine point near the corner. -/
structure Mate (Y : Curve) (f : SphereMap) (ρ ξ : ℝ) (X L : Curve) : Prop where
  pos : 0 < ξ
  simple : X.Simple
  start : X.run 0 = realPt ξ
  last : X.run 1 = pole
  upper : X.trace ⊆ closure half
  off : realPt ξ ∉ Y.trace
  late : Late Y X
  under : Under f ρ X L
  base : f (realPt ξ) = L.run 0

/-- The lines from the points right behind `y`. -/
structure Fam (Y : Curve) (f : SphereMap) (ρ v y : ℝ) (D : ℚ → Curve) (ξ : ℚ → ℝ) (X : ℚ → Curve) : Prop where
  mate : ∃ δ > 0, ∀ v' : ℚ, (v':ℝ) - v ∈ Ioo y (y+δ) → Mate Y f ρ (ξ v') (X v') (D v')
  small : ∀ η > 0, ∃ δ > 0, ∀ v' : ℚ, (v':ℝ) - v ∈ Ioo y (y+δ) → ξ v' < η

variable {Y V : Curve} {f : SphereMap} {ρ v s y : ℝ} {D : ℚ → Curve} {ξ : ℚ → ℝ} {X : ℚ → Curve}

/-- **The line from the corner is the line after its landing.** -/
theorem join_lines (hY : Good Y) (ret : ∀ ε > 0, ∃ t ∈ Ioo (0:ℝ) (min 1 ε), Y.run t ∈ Side.right.physicalRay) (hV : Good V) (hs : s ∈ Ioo (0:ℝ) 1) (hy : 0 < y)
    (hsy : V.run s = realPt y) (far : ∀ R : ℝ, ∃ x > R, realPt x ∈ V.trace) (pr : ∀ v' : ℚ, Pair v v' V (D v')) (co : CornerAt V v D) (hρ : 0 < ρ)
    (cf : ContinuousOn f (pt '' hdat 0 ρ)) (jf : InjOn f (pt '' hdat 0 ρ)) (h0 : f (pt 0) = realPt y) (hp : pole ∉ f '' (pt '' hdat 0 ρ)) (F : Fam Y f ρ v y D ξ X) :
    ∃ e ∈ Ioo (0:ℝ) 1, ∃ w < 1, Lk (f ∘ Y.run) V.run 0 s e w := by
  have hY0 : Y.run 0 = pt 0 := hY.2.1
  have hc0 : (0:ℝ) ∈ contacts .right Y := (N5_3Fin.end_contacts hY.2).1
  have acc : ∀ ε > 0, ∃ r ∈ Ioo (0:ℝ) (0+ε), r ∈ contacts .right Y := fun ε hε => by
    obtain ⟨t, ht, h1⟩ := ret ε hε
    exact ⟨t, ⟨ht.1, by rw [zero_add]; exact ht.2.trans_le (min_le_right _ _)⟩, ⟨ht.1.le, (ht.2.trans_le (min_le_left _ _)).le⟩, subset_closure h1⟩
  have hV1 : V.run 1 = pole := hV.2.2.1
  have hZ : pt '' hdat 0 ρ ∈ 𝓝[closure half] (Y.run 0) := by
    rw [hY0]; have := hdat_nhds (y := 0) hρ; rwa [show realPt 0 = pt 0 from rfl] at this
  refine merge hY.1 hV.1 (fun r hr => run_ne_pole hY hr) ⟨le_rfl, one_pos⟩ ⟨hs.1.le, hs.2⟩ (fun r hr => run_upper hY hr) (by rw [hY0, h0, hsy]) hZ cf jf
    (by rw [hV1]; exact hp) fun ε hε U hU U' hU' => ?_
  obtain ⟨s₂, hs₂, hs₂c, H⟩ := caught hY one_pos hc0 acc hU hε
  have h1 : heightOf (Y.run 0) < heightOf (Y.run s₂) := contact_order hY hc0 hs₂c hs₂.1
  obtain ⟨η, hη, h2⟩ : ∃ η > 0, ∀ x ∈ Ioo 0 η, heightOf (realPt x) < heightOf (Y.run s₂) := by
    rw [hY0] at h1
    obtain ⟨l, u, hlu, h4⟩ := mem_nhds_iff_exists_Ioo_subset.1 ((height_near (f := id) (y := 0) continuousAt_id).1 h1)
    exact ⟨u, hlu.2, fun x hx => h4 ⟨hlu.1.trans hx.1, hx.2⟩⟩
  obtain ⟨δ₁, hδ₁, m⟩ := F.mate
  obtain ⟨δ₂, hδ₂, sm⟩ := F.small η hη
  obtain ⟨v', hv1, hv2, hc⟩ := after_landing hV hs hy hsy far pr co hε (lt_min hδ₁ hδ₂) hU'
  have M := m v' ⟨hv1, hv2.trans_le (by linarith [min_le_left δ₁ δ₂])⟩
  have hsm := sm v' ⟨hv1, hv2.trans_le (by linarith [min_le_right δ₁ δ₂])⟩
  have P := pr v'
  refine ⟨X v', D v', M.simple, P.simple, M.last, ?_, hc, M.under.keeps cf jf M.simple P.simple (by rw [M.start]; exact M.base) (by rw [P.last]; exact hp)⟩
  refine H (ξ v') (X v') (show 0 < (1:ℝ) * _ by linarith [M.pos]) M.off ?_ (h2 _ ⟨M.pos, hsm⟩) M.start M.upper M.simple (meets_of_good hY M.upper M.start M.last)
    (M.late.agrees hY M.simple M.last)
  rw [hY0]
  exact height_abs (x := 0) (by rw [abs_zero]; exact abs_pos.2 M.pos.ne')

end IGBlueprint.Lib.N62_6Fin
