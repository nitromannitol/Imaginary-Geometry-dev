import IGBlueprint.Lib.N56_1FinDefs
import IGBlueprint.Lib.N38_6FinBack
import IGBlueprint.Lib.N38_6FinIn
import IGBlueprint.Lib.N38_6FinDC
import IGBlueprint.Lib.N45_1FinDisk

/-!
# Node 56.1: the two deterministic transfers

`backStep`: a point of the circle other than the start is missed up to some time; for an early restart its visits are visits of one circle
point in the chart, and the points visited twice are covered by the images for a sequence of restarts. `inStep`: a circle point visited twice
after the cut `0` was visited before, so it is a point with three visits of the ray; two such points give different points of the ray, since
otherwise there were five visits.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N56_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N38_6Fin (Vis VisP tip_zero tip_split pull vis_pull exists_miss vis_plane step_eq le_visits_plane)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.RadSew (shiftW)

/-! ### Back from early restarts -/

/-- A circle point visited twice, in the chart at an earlier time. -/
theorem pull_two {r : Radial} (hA : AllGen r.W) {τ : ℝ≥0} {z : ℂ} (hz : z ∈ circle) (hm : ∀ s ≤ τ, radialTip r.W s ≠ z) (h : Vis r.W 2 z) :
    ∃ z' ∈ {z ∈ circle | z ≠ cis ((r.rest τ).W 0) ∧ Vis (r.rest τ).W 2 z}, radialInv r.W τ z' = z := by
  obtain ⟨z', h1, -, h2, h3⟩ := vis_pull hA hm h
  refine ⟨z', ⟨h2 hz, fun h0 => hm τ le_rfl ?_, h3⟩, h1⟩
  rw [← h1, h0]
  simp [radialTip, Radial.rest]

/-- **Step 7.** -/
theorem backStep : BackStep := by
  intro r hA h
  refine ⟨fun t hc hz hz0 hv => ?_, ?_⟩
  · obtain ⟨ε, hε, hm⟩ := exists_miss hA hz0
    obtain ⟨τ, hτ, hD⟩ := h ε hε
    have hm' : ∀ s ≤ τ, radialTip r.W s ≠ r.tip t := fun s hs => hm s (hs.trans_lt hτ)
    have hlt : τ ≤ t := by
      by_contra hc
      exact hm' t (not_le.1 hc).le rfl
    obtain ⟨z', ⟨h1, h2, h3⟩, h4⟩ := pull_two hA hz hm' hv
    have h5 : (r.rest τ).tip (t - τ) = z' := by
      obtain ⟨u, -, hu⟩ := h3
      have h6 : radialTip r.W (τ + u 0) = r.tip t := by
        rw [tip_split hA le_self_add, add_tsub_cancel_left]
        exact (congrArg _ (hu 0)).trans h4
      have h7 := (pull hA hm' (t := t) (t' := τ + u 0) rfl h6).1
      rw [add_tsub_cancel_left] at h7
      exact h7.trans (hu 0)
    refine hD.col (t - τ) ?_ (h5 ▸ h1) (h5 ▸ h2) (h5 ▸ h3)
    show cis (r.V 0 (τ + (t - τ))) = cis (r.W (τ + (t - τ)))
    rw [add_tsub_cancel_of_le hlt]; exact hc
  · have h1 : ∀ n : ℕ, ∃ τ < 1 / ((n : ℝ≥0) + 1), Dk (r.rest τ) := fun n => h _ (by positivity)
    choose τ hτ hD using h1
    refine (countable_iUnion fun n => (hD n).cnt.image (radialInv r.W (τ n))).mono ?_
    rintro z ⟨hz, hz0, hv⟩
    obtain ⟨ε, hε, hm⟩ := exists_miss hA hz0
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (NNReal.coe_pos.2 hε)
    have hn' : 1 / ((n : ℝ≥0) + 1) < ε := by rw [← NNReal.coe_lt_coe]; push_cast; exact hn
    obtain ⟨z', h1, h2⟩ := pull_two hA hz (fun s hs => hm s (hs.trans_lt ((hτ n).trans hn'))) hv
    exact mem_iUnion.2 ⟨n, z', h1, h2⟩

/-! ### From the ray to its reciprocal path -/

/-- Four different times at one point, and a fifth before them. -/
theorem visP_of {e : PlaneRay} {z : ℂ} (F : Finset ℝ) (h : ∀ t ∈ F, e.η t = z) : VisP e F.card z :=
  ⟨F.orderEmbOfFin rfl, (F.orderEmbOfFin rfl).strictMono, fun i => h _ (F.orderEmbOfFin_mem rfl i)⟩

theorem visP_mono {e : PlaneRay} {z : ℂ} {k m : ℕ} (h : k ≤ m) (hv : VisP e m z) : VisP e k z := by
  obtain ⟨t, ht, h1⟩ := hv
  exact ⟨fun i => t (Fin.castLE h i), fun i j hij => ht (by exact hij), fun i => h1 _⟩

/-- **Step 4.** -/
theorem inStep : InStep := by
  intro e hg hl hne hP
  have hA := N28_1Fin.inward_allGen hg 0
  have hV : ∀ {z : ℂ}, z ≠ 0 → ∀ k : ℕ, (k : ℕ∞) ≤ e.path.visits (pt z) ↔ VisP e k z := fun hz k => le_visits_plane hg hl hz k
  -- the times of the ray at a double point of the circle
  have key : ∀ {z : ℂ}, z ∈ circle → ∀ t : Fin 2 → ℝ≥0, StrictMono t → (∀ i, radialTip (e.inward 0).W (t i) = z) →
      z ≠ cis ((e.inward 0).W 0) → ∃ u ≤ (0:ℝ), e.η u = e.η (t 0) ∧ e.η (t 1) = e.η (t 0) ∧ (0:ℝ) < t 0 ∧ (t 0 : ℝ) < t 1 := by
    intro z hz t htm ht hz0
    have hpos : ∀ i, 0 < t i := fun i => pos_iff_ne_zero.2 fun h0 => hz0 (by rw [← ht i, h0, tip_zero hA])
    have hmem := N28_1Fin.trace_of_tip_circle hg (s := 0) (v := t 0) (by rw [ht 0]; exact hz)
    obtain ⟨u, hu, hue⟩ := hmem.resolve_left (hne _)
    have h1 := vis_plane (k := 1) hg ht 1
    simp only [zero_add] at hue h1
    exact ⟨u, hu, hue, h1, hpos 0, htm (by decide)⟩
  have three : ∀ {z : ℂ}, z ∈ circle → ∀ t : Fin 2 → ℝ≥0, StrictMono t → (∀ i, radialTip (e.inward 0).W (t i) = z) →
      z ≠ cis ((e.inward 0).W 0) → 3 ≤ e.path.visits (pt (e.η (t 0))) := by
    intro z hz t htm ht hz0
    obtain ⟨u, h1, h2, h3, h4, h5⟩ := key hz t htm ht hz0
    refine (hV (hne _) 3).2 ?_
    have hc : ({u, (t 0 : ℝ), (t 1 : ℝ)} : Finset ℝ).card = 3 :=
      Finset.card_eq_three.2 ⟨_, _, _, by linarith, by linarith, by linarith, rfl⟩
    rw [← hc]
    refine visP_of _ fun s hs => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    exacts [h2, rfl, h3]
  refine ⟨fun t hc hz hz0 hv => ?_, ?_⟩
  · obtain ⟨u, hum, hu⟩ := hv
    have h1 := three hz u hum hu hz0
    have h2 : e.η (u 0) = e.η t := OnePoint.coe_injective (by
      have a1 := step_eq hg 0 (u 0)
      have a2 := step_eq hg 0 t
      rw [zero_add] at a1 a2
      show pt (e.η (u 0)) = pt (e.η t)
      rw [← a1, ← a2, hu 0]; rfl)
    have h3 : e.X t = 0 ∨ e.X t = fullTurn := by
      have hI := N73_1Fin.mem_Icc_of_generated hg t
      have h4 : cis (e.X t) = 1 := by
        have h5 : cis ((e.inward 0).V 0 t) = cis ((e.inward 0).W t) := hc
        have h6 : (e.inward 0).V 0 t = (e.inward 0).W t - e.X t := by simp [PlaneRay.inward]
        have h7 : (e.inward 0).W t = (e.inward 0).V 0 t + e.X t := by rw [h6]; ring
        rw [h7, N38_6Fin.cis_mul] at h5
        exact (mul_left_cancel₀ (norm_pos_iff.1 (by rw [norm_cis]; exact one_pos)) (h5.symm.trans (by rw [mul_one]) : cis ((e.inward 0).V 0 t) * cis (e.X t) = cis ((e.inward 0).V 0 t) * 1))
      have h5 : Real.sin (e.X t / 2) = 0 := by
        have h6 := N45_1Fin.cis_re (e.X t)
        rw [h4, Complex.one_re] at h6
        have h7 := Real.cos_sq' (e.X t / 2)
        have h8 := Real.cos_sq (e.X t / 2)
        rw [mul_div_cancel₀ _ (two_ne_zero' ℝ), ← h6] at h8
        nlinarith
      by_contra hn
      push Not at hn
      have : 0 < Real.sin (e.X t / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith [hI.1.lt_of_ne hn.1.symm]) (by
        have := hI.2.lt_of_ne hn.2
        exact (div_lt_iff₀ two_pos).2 (this.trans_eq (by ring)))
      exact this.ne' h5
    have h4 := hP.col t h3
    rw [← h2] at h4
    exact absurd (h1.trans h4) (by norm_num)
  · have hex : ∀ z ∈ {z ∈ circle | z ≠ cis ((e.inward 0).W 0) ∧ Vis (e.inward 0).W 2 z}, ∃ t : Fin 2 → ℝ≥0, StrictMono t ∧
        ∀ i, radialTip (e.inward 0).W (t i) = z := fun z hz => hz.2.2
    choose! T hTm hT using hex
    refine MapsTo.countable_of_injOn (f := fun z => e.η (T z 0)) (fun z hz => ?_) (fun z hz z' hz' he => ?_) hP.cnt
    · exact ⟨hne _, three hz.1 _ (hTm z hz) (hT z hz) hz.2.1⟩
    · by_contra hzz
      obtain ⟨u, h1, h2, h3, h4, h5⟩ := key hz.1 _ (hTm z hz) (hT z hz) hz.2.1
      obtain ⟨-, -, -, h3', h4', h5'⟩ := key hz'.1 _ (hTm z' hz') (hT z' hz') hz'.2.1
      have he : e.η (T z 0) = e.η (T z' 0) := he
      have hd : ∀ i k, (T z i : ℝ) ≠ T z' k := fun i k h => hzz (by
        rw [← hT z hz i, ← hT z' hz' k, NNReal.coe_injective h])
      have hc : ({u, (T z 0 : ℝ), (T z 1 : ℝ), (T z' 0 : ℝ)} : Finset ℝ).card = 4 :=
        Finset.card_eq_of_equiv_fin (by
          exact (Finset.equivFinOfCardEq (by
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair]
            · exact hd 1 0
            · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h5.ne, hd 0 0⟩
            · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨by linarith, by linarith, by linarith⟩)))
      have h6 : VisP e 4 (e.η (T z 0)) := by
        rw [← hc]
        refine visP_of _ fun s hs => ?_
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl | rfl | rfl
        exacts [h2, rfl, h3, he.symm]
      have h7 := ((hV (hne _) 4).2 h6).trans (hP.max.1 (pt (e.η (T z 0))) fun h => h.elim
        (fun h => hne _ (OnePoint.coe_injective h)) fun h => OnePoint.coe_ne_infty _ h)
      exact absurd h7 (by norm_num)

end IGBlueprint.Lib.N56_1Fin
