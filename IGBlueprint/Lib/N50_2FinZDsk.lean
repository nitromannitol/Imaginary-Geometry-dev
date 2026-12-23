import IGBlueprint.Lib.N50_2FinZRys
import IGBlueprint.Lib.N50_2FinZBlk

/-!
# Node 50.2, step `LastStep`: the disks at `p`

`Hub`: the contour, the world with the point `p` and the disks of the other points. `Hub.pick`: a disk of `p` is a disk of a close point.
`Hub.onDisks`: the disks at `p` have all properties of the disks of the marks.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N50_2Fin.LastZ

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_4Fin (Mat pos Nice)
open IGBlueprint.Lib.N29_11Fin (line Alt properLine)
open IGBlueprint.Lib.N32_1Fin
open IGBlueprint.Lib.N32_2Fin (Full)
open IGBlueprint.Lib.N32_3Fin (closed_contour)

variable {k : ℝ} {p : ℂ} {S : Set ℂ} {e e' : ℂ → PlaneRay} {x y : PlaneRay} {c : Contour} {T : ℂ → ℝ} {𝒱 : Ultrafilter ℂ} {D : ℤ} {U : Set ℂ}
  {s : Side}

theorem comp_up {K K' : Set ℂ} (h : K ⊆ K') (hU : IsComp Kᶜ U) (hd : ∀ z ∈ K', z ∉ U) : IsComp K'ᶜ U := by
  have h1 : U ⊆ K'ᶜ := fun z hz h => hd z h hz
  obtain ⟨z, hz, rfl⟩ := hU
  have hz' := mem_connectedComponentIn hz
  exact ⟨z, h1 hz', Subset.antisymm (isPreconnected_connectedComponentIn.subset_connectedComponentIn hz' h1)
    (connectedComponentIn_mono z (compl_subset_compl.2 h))⟩

/-- **A disk of `p` is a disk of all close times**, and it is away from `p`. -/
theorem Sm.near (hc : c.proper) {t : ℝ} (h1 : ∀ r, c.η r = p → r = t) (hp : c.η t = p) (h : Sm c t p) (hU : IsComp (sd c t s) U) :
    ∃ ε > 0, (∀ z ∈ closure U, ε ≤ dist z p) ∧ ∃ δ > 0, ∀ r, |r - t| < δ → IsComp (sd c r s) U := by
  have h2 : p ∉ closure U := by
    cases s
    · exact h.off_left hc h1 hp hU
    · exact h.off_right hc h1 hp hU
  obtain ⟨ε, hε, h3⟩ := Metric.isOpen_iff.1 isClosed_closure.isOpen_compl p h2
  have h4 : ∀ᶠ r in 𝓝 t, c.η r ∉ closure U :=
    hc.1.continuousAt.eventually (isClosed_closure.isOpen_compl.mem_nhds (by rw [hp]; exact h2))
  obtain ⟨δ, hδ, h5⟩ := Metric.eventually_nhds_iff.1 h4
  refine ⟨ε, hε, fun z hz => not_lt.1 fun h => h3 h hz, δ, hδ, fun r hr => ?_⟩
  have h6 : ∀ q, |q - t| < δ → c.η q ∉ closure U := fun q hq => h5 (by rwa [Real.dist_eq])
  obtain ⟨r1, r2⟩ := abs_lt.1 hr
  cases s
  · change IsComp (c.η '' Ici t)ᶜ U at hU
    change IsComp (c.η '' Ici r)ᶜ U
    rcases le_total t r with h | h
    · refine comp_of (closed_contour hc _ isClosed_Ici) (image_mono (Ici_subset_Ici.2 h)) hU ?_
      rintro _ ⟨q, hq, rfl⟩ hn
      have h7 : q < r := not_le.1 fun h => hn ⟨q, h, rfl⟩
      exact h6 q (abs_lt.2 ⟨by linarith [mem_Ici.1 hq], by linarith⟩)
    · refine comp_up (image_mono (Ici_subset_Ici.2 h)) hU ?_
      rintro _ ⟨q, hq, rfl⟩ hn
      rcases le_or_gt t q with h7 | h7
      · exact comp_sub hU hn ⟨q, h7, rfl⟩
      · exact h6 q (abs_lt.2 ⟨by linarith [mem_Ici.1 hq], by linarith⟩) (subset_closure hn)
  · change IsComp (c.η '' Iic t)ᶜ U at hU
    change IsComp (c.η '' Iic r)ᶜ U
    rcases le_total r t with h | h
    · refine comp_of (closed_contour hc _ isClosed_Iic) (image_mono (Iic_subset_Iic.2 h)) hU ?_
      rintro _ ⟨q, hq, rfl⟩ hn
      have h7 : r < q := not_le.1 fun h => hn ⟨q, h, rfl⟩
      exact h6 q (abs_lt.2 ⟨by linarith, by linarith [mem_Iic.1 hq]⟩)
    · refine comp_up (image_mono (Iic_subset_Iic.2 h)) hU ?_
      rintro _ ⟨q, hq, rfl⟩ hn
      rcases le_or_gt q t with h7 | h7
      · exact comp_sub hU hn ⟨q, h7, rfl⟩
      · exact h6 q (abs_lt.2 ⟨by linarith, by linarith [mem_Iic.1 hq]⟩) (subset_closure hn)

/-- The contour, the world with the point `p`, and the disks at the other points. -/
structure Hub (k : ℝ) (e e' : ℂ → PlaneRay) (S : Set ℂ) (c : Contour) (T : ℂ → ℝ) (p : ℂ) (x y : PlaneRay) (D : ℤ) (𝒱 : Ultrafilter ℂ) : Prop where
  W : World k e e' S
  hD : dyadicSeeds ⊤ ⊆ S
  F : Full e e' S c T
  P : Pin S c T p
  M : Sm c (T p) p
  W' : World k (Function.update e p x) (Function.update e' p y) (insert p S)
  F' : Full (Function.update e p x) (Function.update e' p y) (insert p S) c T
  lim : (𝒱 : Filter ℂ) ≤ 𝓝 p
  mem : ∀ᶠ w in (𝒱 : Filter ℂ), w ∈ S
  alt : Alt x y D
  rys : ∀ R : ℝ, ∀ᶠ w in (𝒱 : Filter ℂ), ∃ d', Alt (e w) (e' w) d' ∧ Rys x y (e w) (e' w) D d' (p - w) R ∧ Rys (e w) (e' w) x y d' D (w - p) R
  dsk : ∀ w ∈ S, ∀ s d, Alt (e w) (e' w) d → c.onDisks k (wl (e w) (e' w) d) w s

variable (H : Hub k e e' S c T p x y D 𝒱)
include H

/-- **A close point with the same disk.** -/
theorem Hub.pick (hU : IsComp (sd c (T p) s) U) : ∃ w ∈ S, ∃ d' R, Alt (e w) (e' w) d' ∧ Rys x y (e w) (e' w) D d' (p - w) R ∧
    Rys (e w) (e' w) x y d' D (w - p) R ∧ IsComp (sd c (T w) s) U ∧
    ∀ z ∈ ({p, w} : Set ℂ), ∀ A : Set ℂ, (∀ a ∈ A, Complex.exp a + z ∈ U) → ∀ a ∈ closure A, R + 1 / 2 ≤ a.re ∧ a ∈ Far (p - w) ∧ a ∈ Far (w - p) := by
  obtain ⟨ε, hε, h1, δ, hδ, h2⟩ := H.M.near H.F.area.1 H.P.once H.P.val hU
  obtain ⟨ρ, hρ, h3⟩ := H.P.times H.F.area.1 (isOpen_ball (x := T p) (ε := δ)) (mem_ball_self hδ)
  have h4 : ∀ᶠ w in (𝒱 : Filter ℂ), w ∈ ball p (min ρ (ε / 16)) := H.lim (ball_mem_nhds p (lt_min hρ (by positivity)))
  obtain ⟨w, ⟨⟨d', a1, a2, a3⟩, hw⟩, hS⟩ := (((H.rys (Real.log (ε / 2) - 1 / 2)).and h4).and H.mem).exists
  have hd : dist w p < ε / 16 := (mem_ball.1 hw).trans_le (min_le_right _ _)
  refine ⟨w, hS, d', _, a1, a2, a3, h2 _ ?_, fun z hz A hA a ha => ?_⟩
  · have := h3 (T w) (by rw [H.F.thru.val w hS]; exact (mem_ball.1 hw).trans_le (min_le_left _ _))
    rwa [mem_ball, Real.dist_eq] at this
  · have h5 : Complex.exp a + z ∈ closure U := by
      have h8 : IsClosed ((fun a => Complex.exp a + z) ⁻¹' closure U) := isClosed_closure.preimage (expc z)
      have h9 : A ⊆ (fun a => Complex.exp a + z) ⁻¹' closure U := fun b hb => subset_closure (s := U) (hA b hb)
      exact closure_minimal h9 h8 ha
    have h6 := h1 _ h5
    have h7 : dist z p < ε / 16 := by
      rcases hz with rfl | rfl
      · rw [dist_self]; positivity
      · exact hd
    have h8 : ε / 2 ≤ Real.exp a.re := by
      rw [← Complex.norm_exp]
      have : dist (Complex.exp a + z) p ≤ ‖Complex.exp a‖ + dist z p := by
        rw [dist_eq_norm, dist_eq_norm, add_sub_assoc]; exact norm_add_le _ _
      linarith
    have h9 : ‖w - p‖ < ε / 16 := by rw [← dist_eq_norm]; exact hd
    refine ⟨?_, ?_, ?_⟩
    · rw [sub_add_cancel]
      exact (Real.log_le_iff_le_exp (by positivity)).2 h8
    · show 4 * ‖p - w‖ < _
      rw [norm_sub_rev]; linarith
    · show 4 * ‖w - p‖ < _
      linarith

end IGBlueprint.Lib.N50_2Fin.LastZ
