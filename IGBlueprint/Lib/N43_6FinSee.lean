import IGBlueprint.Lib.N43_6FinDefs
import IGBlueprint.Lib.N27_1Q13Hit
import IGBlueprint.Lib.N43_2FinLate

/-!
# Node 43.6: a landing carried to the scale of a seed

`seeStep`: if the ray `g` from `z` is the image of the landing ray `g'` under an affine map of the half-plane, as long as `g'`
stays in the half disc of radius 2, then it lands at the image of the landing point. The change of time cannot stop at a live
time of `g`: the ray `g` would be at a real point there.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N43_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_1Fin (Lands LandsP lands_iff LogArc Sees)
open IGBlueprint.Lib.N28_2Fin (Fine low_alive)
open IGBlueprint.Lib.N25_6Fin (Alive posAt endTime_alive)
open IGBlueprint.Lib.N27_1Q13 (seat seat_real seat_cont seat_norm)

local notation "V₀" => around hWin Complex.I

/-- **A ray which sees a landing ray lands near its seed.** -/
theorem seeStep : SeeStep := by
  intro k θ d x₀ w₀ z g γ' hk hw₀ hz hg hland hγ' hsee
  have hw₀ : 0 < w₀.im := hw₀
  obtain ⟨hball, -, x, -, hx2, j, ⟨hpos, -⟩, -⟩ := (lands_iff hg).1 hland
  set m := Passage.ray hWin Complex.I g k 0 with hm
  set b := Passage.ray hWin z γ' k θ with hb
  set J := Alive V₀ g with hJ
  have hvA : LogArc J (deck 0 ∘ Ray.logPath V₀ g) := hg.logArc 0
  have hn : J.Nonempty := ⟨_, endTime_alive 0⟩
  have hn' : (Alive (around hWin z) γ').Nonempty := ⟨_, endTime_alive 0⟩
  have hNB := N27_1Q13.late_neBot hvA.op hn
  -- the model ray stays in the half disc
  have hmH : ∀ t ∈ J, m.pos t ∈ halfDisk 2 := fun t ht => by
    refine ⟨?_, mem_ball_zero_iff.2 (hball t ht)⟩
    rw [show m.pos t = _ from hg.pos_eq ht]
    exact N25_6Fin.mem_around_hWin.1 (hg.walks.pos_mem ht)
  have hcap : points (hCap 2) = halfDisk 2 := N27_1Q3.points_hCap _
  have hJe : {t | t ∈ m.I ∧ ∀ s ≤ t, m.pos s ∈ points (hCap 2)} = J := by
    ext t
    exact ⟨fun h => h.1, fun h => ⟨h, fun s hs => by rw [hcap]; exact hmH s (low_alive h hs)⟩⟩
  obtain ⟨ω, o1, o2, o3, o4, o5, -⟩ := hsee
  change StrictMonoOn ω {t | t ∈ m.I ∧ ∀ s ≤ t, m.pos s ∈ points (hCap 2)} at o1
  change ContinuousOn ω {t | t ∈ m.I ∧ ∀ s ≤ t, m.pos s ∈ points (hCap 2)} at o2
  change ∀ t ∈ {t | t ∈ m.I ∧ ∀ s ≤ t, m.pos s ∈ points (hCap 2)}, ω t ∈ Alive (around hWin z) γ' at o4
  change ∀ t ∈ {t | t ∈ m.I ∧ ∀ s ≤ t, m.pos s ∈ points (hCap 2)}, b.pos (ω t) = seat w₀ (m.pos t) + x₀ at o5
  rw [hJe] at o1 o2 o4 o5
  -- the landing point
  set x' : ℝ := w₀.im * x + w₀.re with hx'
  have hsx : seat w₀ x = (x' : ℂ) := seat_real w₀ x
  have hxR : |x'| ≤ |w₀.re| + 2 * w₀.im := by
    have h1 := seat_norm hw₀ (u := (x : ℂ)) (by rwa [Complex.norm_real, Real.norm_eq_abs])
    rw [hsx, Complex.norm_real, Real.norm_eq_abs] at h1
    exact h1.le
  refine ⟨x' + x₀, by rwa [add_sub_cancel_right], N25_6Fin.lands_of_tendsto ?_⟩
  have hlateJ : ∀ᶠ t in late J, t ∈ J := by
    obtain ⟨t, ht⟩ := hn
    exact mem_of_superset (N25_6Fin.late_mem ht) inter_subset_left
  have hblim : Tendsto (fun t => b.pos (ω t)) (late J) (𝓝 ((x' + x₀ : ℝ) : ℂ)) := by
    have h1 : Tendsto (fun t => seat w₀ (m.pos t) + (x₀ : ℂ)) (late J) (𝓝 ((x' + x₀ : ℝ) : ℂ)) := by
      push_cast
      rw [← hsx]; exact (((seat_cont w₀).tendsto _).comp hpos).add_const _
    refine h1.congr' ?_
    filter_upwards [hlateJ] with t ht using (o5 t ht).symm
  have hbp : ∀ t ∈ Alive (around hWin z) γ', b.pos t = posAt (around hWin z) γ' t + z := fun t ht => hγ'.pos_eq ht
  -- the change of time reaches the end
  have hcof : ∀ T ∈ Alive (around hWin z) γ', ∃ t ∈ J, T < ω t := by
    intro T hT
    by_contra hcon
    push Not at hcon
    obtain ⟨τ, hτT, him, hωτ⟩ := N27_1Q13.exists_end hvA.op hvA.low hn o1 o2 o3 hcon
    have hτ : τ ∈ Alive (around hWin z) γ' := low_alive hT hτT
    have h1 : Tendsto (fun t => posAt (around hWin z) γ' (ω t) + z) (late J) (𝓝 (posAt (around hWin z) γ' τ + z)) :=
      ((hγ'.walks.continuousAt_pos hτ).tendsto.comp (hωτ.mono_right nhdsWithin_le_nhds)).add_const z
    have h2 := tendsto_nhds_unique (hblim.congr' (by
      filter_upwards [hlateJ] with t ht using hbp _ (o4 t ht))) h1
    have h3 : 0 < (posAt (around hWin z) γ' τ + z).im := N25_6Fin.mem_around_hWin.1 (hγ'.walks.pos_mem hτ)
    rw [← h2, Complex.ofReal_im] at h3
    exact lt_irrefl _ h3
  -- late times of the ray are images of late times of the model ray
  have hJo : J.OrdConnected := N25_6Fin.ordConnected_alive
  have hpt : Continuous (pt : ℂ → Sph) := OnePoint.continuous_coe
  refine (hpt.tendsto _).comp ?_
  intro O hO
  obtain ⟨a, ha, h1⟩ := (N43_2Fin.mem_late hn).1 (hblim hO)
  refine (N43_2Fin.mem_late hn').2 ⟨ω a, o4 a ha, fun s hs => ?_⟩
  obtain ⟨c, hc, hsc⟩ := hcof s hs.1
  have hac : a < c := (o1.lt_iff_lt ha hc).1 (hs.2.trans hsc)
  obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc hac.le (o2.mono (hJo.out ha hc)) ⟨le_of_lt hs.2, hsc.le⟩
  have htJ : t ∈ J := hJo.out ha hc ht
  have hat : a < t := (o1.lt_iff_lt ha htJ).1 hs.2
  have h2 : b.pos (ω t) ∈ O := h1 ⟨htJ, hat⟩
  rw [hbp _ (o4 t htJ)] at h2
  exact h2

end IGBlueprint.Lib.N43_6Fin
