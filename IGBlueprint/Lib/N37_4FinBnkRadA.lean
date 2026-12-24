import IGBlueprint.Lib.N37_4FinBnkStp
import IGBlueprint.Lib.N23_1FinOde
import IGBlueprint.Lib.N28_1FinRadGood
import IGBlueprint.Lib.N74_1Access
import IGBlueprint.Lib.N38_6FinBack

/-!
# Node 37.4, parts of `BankPath`: a new interior tip has one preimage

`tipOnce : TipOnce`. A point `u` of the circle which is not the driver point stays on the circle for a short time when the flow runs backward from
`S`. The chart of the earlier time maps the circle off its domain, but a new interior tip lies in this domain.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped NNReal Real

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1Fin (AllGen coverStep coverStep_back coverStep_exp)
open IGBlueprint.Lib.RadSew (shiftW)

variable {W : Angle}

theorem rad_norm_cis (a : ℝ) : ‖cis a‖ = 1 := by unfold cis; exact Complex.norm_exp_ofReal_mul_I a

theorem rad_mem_cl {z : ℂ} : z ∈ closure D ↔ ‖z‖ ≤ 1 := by
  rw [D, closure_ball (0 : ℂ) one_ne_zero, Metric.mem_closedBall, dist_zero_right]

theorem rad_mem_D {z : ℂ} : z ∈ D ↔ ‖z‖ < 1 := by rw [D, Metric.mem_ball, dist_zero_right]

/-- The chart maps the boundary off the domain. -/
theorem rad_off (hA : AllGen W) (s : ℝ≥0) {v : ℂ} (hv : v ∈ closure D) (hvD : v ∉ D) : radialInv W s v ∉ radialDomain W s := by
  have hc := RadSew.contW hA.cont s
  rw [← (RadGen.bijOn_radialInv hc).image_eq]
  exact RadSew.not_mem_image_of_frontier (hA.gen0 s).1 (RadGen.injOn_radialInv hc) (fun s hs ho => RadGen.isOpen_image_radialInv hc ho hs) hv hvD

/-- The value of the chart at a point of the closed disk is in the closure of the domain. -/
theorem rad_cl (hA : AllGen W) (s : ℝ≥0) {v : ℂ} (hv : v ∈ closure D) : radialInv W s v ∈ closure (radialDomain W s) := by
  have hc := RadSew.contW hA.cont s
  rw [← (RadGen.bijOn_radialInv hc).image_eq]
  exact ((hA.gen0 s).1 v hv).mono subset_closure |>.mem_closure_image hv

/-- The restart of the chart on the closed disk. -/
theorem rad_add (hA : AllGen W) {s t : ℝ≥0} (hst : s ≤ t) {v : ℂ} (hv : v ∈ closure D) :
    radialInv (shiftW W s) (t - s) v ∈ closure D ∧ radialInv W t v = radialInv W s (radialInv (shiftW W s) (t - s) v) := by
  have h1 := (hA.gen s (t - s)).1
  have h2 := RadSew.radialInv_add_closure hA.cont (s := s) (r := t - s) (hA.gen0 s).1 h1 hv
  rw [add_tsub_cancel_of_le hst] at h2
  exact ⟨RadSew.radialInv_mem_closure (RadSew.continuous_shiftW hA.cont s) h1 hv, h2⟩

/-- A new interior tip is in the domain of each earlier time. -/
theorem tip_early (hA : AllGen W) {S : ℝ≥0} (hD : radialTip W S ∈ D) (hnew : ∀ t < S, radialTip W t ≠ radialTip W S) {s : ℝ≥0} (hs : s < S) :
    radialTip W S ∈ radialDomain W s := by
  have hc := RadSew.contW hA.cont s
  have es := (hA.gen0 s).2.2.2.2.2
  obtain ⟨h1, h2⟩ := rad_add hA hs.le (RadSew.mem_closure_D_cis (W S))
  have hcl : radialTip W S ∈ closure (radialDomain W s) := by
    rw [radialTip, h2]; exact rad_cl hA s h1
  have hoff : radialTip W S ∉ radialTip W '' Icc 0 s := by
    rintro ⟨t, ht, he⟩
    exact hnew t (ht.2.trans_lt hs) he
  have h0 : (0 : ℂ) ∈ radialDomain W s := RadGen.zero_mem_radialDomain hc
  have hp : IsPreconnected (radialDomain W s) := by rw [es]; exact isPreconnected_connectedComponentIn
  have h3 : IsPreconnected (insert (radialTip W S) (radialDomain W s)) :=
    hp.subset_closure (subset_insert _ _) (insert_subset hcl subset_closure)
  have h4 : insert (radialTip W S) (radialDomain W s) ⊆ connectedComponentIn (D \ radialTip W '' Icc 0 s) 0 :=
    h3.subset_connectedComponentIn (mem_insert_of_mem _ h0) (insert_subset ⟨hD, hoff⟩ (by
      conv_lhs => rw [es]
      exact connectedComponentIn_subset _ _))
  rw [es]
  exact h4 (mem_insert _ _)

/-- **A new interior tip has one preimage on the circle.** -/
theorem tipOnce : TipOnce := by
  intro W hA S hD hnew u hu he
  by_contra hne
  have hu1 : ‖u‖ = 1 := by simpa [circle] using hu
  have hS : 0 < S := by
    refine pos_iff_ne_zero.2 fun h => ?_
    subst h
    rw [N38_6Fin.tip_zero hA] at hD
    exact absurd (rad_mem_D.1 hD) (by rw [rad_norm_cis]; exact lt_irrefl _)
  obtain ⟨c, hc, rfl⟩ := N74_1Access.exists_cis_Ioo' (W S) hu1 hne
  obtain ⟨Θ, -, -, h1⟩ := coverStep_back hA hS (c := c)
    (Real.sin_pos_of_pos_of_lt_pi (by linarith [hc.1]) (by linarith [hc.2])).ne'
  have hS' : (0 : ℝ) < S := hS
  obtain ⟨s, hs1, hs2, hs3⟩ : ∃ s : ℝ, 0 < s ∧ s < S ∧ coverStep W s.toNNReal S c = (Θ s : ℂ) := by
    have h2 : ∀ᶠ s in 𝓝[<] (S : ℝ), coverStep W s.toNNReal S c = (Θ s : ℂ) := h1.filter_mono (nhdsWithin_mono _ Iio_subset_Iic_self)
    obtain ⟨s, h3, h4⟩ := (h2.and (Ioo_mem_nhdsLT hS')).exists
    exact ⟨s, h4.1, h4.2, h3⟩
  set a := s.toNNReal
  have ha : a < S := (Real.toNNReal_lt_iff_lt_coe hs1.le).2 hs2
  have h2 := coverStep_exp hA (u := a) (v := S) (z := (c : ℂ)) (by simp)
  rw [hs3, ← N23_1Fin.cis_eq_exp, ← N23_1Fin.cis_eq_exp] at h2
  obtain ⟨-, h3⟩ := rad_add hA ha.le (RadSew.mem_closure_D_cis c)
  rw [← h2, he] at h3
  have h4 := tip_early hA hD hnew ha
  rw [h3] at h4
  exact rad_off hA a (RadSew.mem_closure_D_cis _) (fun h => absurd (rad_mem_D.1 h) (by rw [rad_norm_cis]; exact lt_irrefl _)) h4

end IGBlueprint.Lib.N37_4Fin
