import IGBlueprint.Lib.N57_1FinSpl
import IGBlueprint.Lib.N47_2FinOff

/-!
# Node 57.1: the radial branch has the early cuts of the chord

`tail`: after a time the radial path stays in the closure of the component of its target in the half plane less its past: the tip at a later time is a
boundary value of the later component, which is smaller. `branchStep`: so by `EndScreen` of the chord the path stays off a neighborhood of zero.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N57_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N4_3Rep
open IGBlueprint.Lib.N5_2 (rawOf run_Phi)
open IGBlueprint.Lib.N47_2Fin (Whole pathF dom0)

local notation "I" => unitInterval

variable {r : Radial} {v : ℂ}

/-- Later boundary values are limits of an earlier component. -/
theorem later (h : Whole r) {s t : ℝ≥0} (hst : t ≤ s) : r.tip s ∈ closure (dom0 r t) := by
  have h1 : r.tip s ∈ closure (dom0 r s) := h.inv_mem_closure s (N47_2Fin.cis_mem (r.W s))
  refine closure_mono (connectedComponentIn_mono _ ?_) h1
  exact sdiff_subset_sdiff_right (image_mono (Icc_subset_Icc_right hst))

theorem ratio_mono {a b : ℝ} (hab : a ≤ b) (hb : b < 1) : (a / (1 - a)).toNNReal ≤ (b / (1 - b)).toNNReal := by
  refine Real.toNNReal_le_toNNReal ?_
  rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith

/-- The path on the clock of the compactified time. -/
theorem path_G (h : Whole r) (hv : v ∈ H) : ContinuousOn (diskToHalf v ∘ pathF r) I ∧
    r.path.map (diskToHalf v) = Curve.ofFun (diskToHalf v ∘ pathF r) := by
  have hd := N59_2Fin.continuous_diskToHalf v hv
  exact ⟨hd.comp_continuousOn h.cont_path, by rw [N47_2Fin.path_def, N5_2.map_ofFun h.cont_path hd]⟩

theorem inner_half (hv : v ∈ H) {z : ℂ} (hz : z ∈ D) : diskToHalf v (pt z) ∈ half := by
  have hz' : ‖z‖ < 1 := N33_1Fin.mem_D.1 hz
  have h1 : z ≠ 1 := fun h => by rw [h] at hz'; simp at hz'
  rw [N33_1Fin.diskToHalf_pt h1]
  refine ⟨_, ?_, rfl⟩
  show 0 < (N33_1Fin.dh v z).im
  rw [N33_1Fin.dh_im]
  have h2 : 0 < Complex.normSq (1 - z) := Complex.normSq_pos.2 (sub_ne_zero.2 h1.symm)
  have h3 : Complex.normSq z < 1 := by rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg z]
  exact div_pos (mul_pos hv (by linarith)) h2

/-- **The tail of the radial path.** -/
theorem tail (h : Whole r) (hv : v ∈ H) {X : Curve} (hX : X = r.path.map (diskToHalf v)) (h0 : X.run 0 = pt 0) {b : ℝ} (hb : b ∈ I)
    (hoff : pt v ∉ (X.part 0 b).trace) : ∀ s ∈ Icc b 1, X.run s ∈ closure (cmp v (X.part 0 b).trace) := by
  have hd := N59_2Fin.continuous_diskToHalf v hv
  obtain ⟨hG, eX⟩ := path_G h hv
  set G := diskToHalf v ∘ pathF r with hGdef
  rw [eX] at hX
  have hd0 : diskToHalf v (pt 0) = pt v := by simp [diskToHalf, pt]
  have hG1 : G 1 = pt v := by
    show diskToHalf v (pathF r 1) = _
    rw [show pathF r 1 = pt 0 from ite_eq_right (lt_irrefl _), hd0]
  have hG0 : G 0 = pt 0 := by rw [← start_ofFun hG, ← hX]; exact h0
  have hL : 0 < Curve.clock (rawOf G) 1 := by
    refine N16_1Fin.clock_of_ne hG N16_1Fin.mem_I0 N16_1Fin.mem_I1 fun e => ?_
    rw [hG0, hG1] at e
    have him : (0 : ℝ) < v.im := hv
    rw [← OnePoint.coe_injective e] at him; simp at him
  have hrun : ∀ U : I, X.run (Phi (rawOf G) U) = G U := fun U => by rw [hX]; exact run_Phi hG hL U
  have hB : (X.part 0 b).trace = X.run '' Icc 0 b := N15_1.trace_part X le_rfl hb.1 hb.2
  rw [hB] at hoff ⊢
  obtain ⟨U, hU⟩ := Phi_surj (rawOf G) hL ⟨b, hb⟩
  have hU' : (Phi (rawOf G) U : ℝ) = b := by rw [hU]
  have hU1 : (U : ℝ) < 1 := by
    refine lt_of_le_of_ne U.2.2 fun e => hoff ⟨b, ⟨hb.1, le_rfl⟩, ?_⟩
    rw [← hU', hrun, e, hG1]
  set t : ℝ≥0 := ((U : ℝ) / (1 - U)).toNNReal
  have hval : ∀ Q : ℝ, Q < 1 → G Q = diskToHalf v (pt (r.tip (Q / (1 - Q)).toNNReal)) := fun Q hQ => by
    show diskToHalf v (pathF r Q) = _
    rw [show pathF r Q = _ from ite_eq_left hQ]
  -- the component of the disc lies in the component of the half plane
  have c1 : ∀ z ∈ dom0 r t, diskToHalf v (pt z) ∈ half \ X.run '' Icc 0 b := fun z hz => by
    have hz' := connectedComponentIn_subset _ _ hz
    refine ⟨inner_half hv hz'.1, ?_⟩
    rintro ⟨p, hp, e⟩
    obtain ⟨Q, hQU, hQ⟩ : ∃ Q : I, Q ≤ U ∧ (Phi (rawOf G) Q : ℝ) = p := by
      obtain ⟨Q, h2⟩ := Phi_surj (rawOf G) hL ⟨p, hp.1, hp.2.trans hb.2⟩
      rcases le_total Q U with h3 | h3
      · exact ⟨Q, h3, by rw [h2]⟩
      · refine ⟨U, le_rfl, le_antisymm ?_ (hU'.symm ▸ hp.2)⟩
        have h4 : (Phi (rawOf G) U : ℝ) ≤ Phi (rawOf G) Q := Phi_mono _ h3
        rwa [h2] at h4
    have hQ1 : (Q : ℝ) < 1 := (show (Q : ℝ) ≤ U from hQU).trans_lt hU1
    rw [← hQ, hrun, hval _ hQ1] at e
    have e' := N47_2Fin.injOn_dth hv (N47_2Fin.mem_cdisc.2 (h.tip_mem _)) (N47_2Fin.mem_cdisc.2 (N33_1Fin.mem_D.1 hz'.1).le) e
    exact hz'.2 ⟨_, ⟨zero_le, ratio_mono hQU hU1⟩, OnePoint.coe_injective e'⟩
  have hcont : Continuous fun z : ℂ => diskToHalf v (pt z) := hd.comp OnePoint.continuous_coe
  have c2 : (fun z : ℂ => diskToHalf v (pt z)) '' dom0 r t ⊆ cmp v (X.run '' Icc 0 b) := by
    refine (isPreconnected_connectedComponentIn.image _ hcont.continuousOn).subset_connectedComponentIn
      ⟨0, mem_connectedComponentIn (h.zero_mem t), hd0⟩ ?_
    rintro _ ⟨z, hz, rfl⟩; exact c1 z hz
  have c3 : ∀ z ∈ closure (dom0 r t), diskToHalf v (pt z) ∈ closure (cmp v (X.run '' Icc 0 b)) := fun z hz =>
    closure_mono c2 (image_closure_subset_closure_image hcont (mem_image_of_mem _ hz))
  intro s hs
  obtain ⟨Q, hQU, hQ⟩ : ∃ Q : I, U ≤ Q ∧ (Phi (rawOf G) Q : ℝ) = s := by
    obtain ⟨Q, h2⟩ := Phi_surj (rawOf G) hL ⟨s, hb.1.trans hs.1, hs.2⟩
    rcases le_total U Q with h3 | h3
    · exact ⟨Q, h3, by rw [h2]⟩
    · refine ⟨U, le_rfl, le_antisymm (hU'.symm ▸ hs.1) ?_⟩
      have h4 : (Phi (rawOf G) Q : ℝ) ≤ Phi (rawOf G) U := Phi_mono _ h3
      rwa [h2] at h4
  rw [← hQ, hrun]
  rcases Q.2.2.lt_or_eq with hQ1 | hQ1
  · rw [hval _ hQ1]; exact c3 _ (later h (ratio_mono hQU hQ1))
  · rw [hQ1, hG1, ← hd0]
    exact c3 0 (subset_closure (mem_connectedComponentIn (h.zero_mem t)))

/-- **`BranchStep`.** -/
theorem branchStep : BranchStep := by
  intro c r v hv hc hE hearly h1 h2 h3 h4 hag
  have hr : Whole r := ⟨h1, h2, h3, h4⟩
  have hc0 : c.run 0 = pt 0 := hc.1
  obtain ⟨hX0, σ, hσ, τ, hτ, he, t, ht, ha, hp⟩ := split_pos hv hc0 hag
  set X := r.path.map (diskToHalf v) with hX
  have ht1 : t ∈ Ioc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hσ.2⟩
  have hts : t / σ ∈ Icc (0 : ℝ) 1 := ⟨(div_pos ht.1 hσ.1).le, (div_le_one hσ.1).2 ht.2⟩
  have hb : τ * (t / σ) ∈ I := unitInterval.mul_mem ⟨hτ.1.le, hτ.2⟩ hts
  have hB : (c.part 0 t).trace = (X.part 0 (τ * (t / σ))).trace := by
    rw [N15_1.trace_part c le_rfl ht.1.le ht1.2, N15_1.trace_part X le_rfl hb.1 hb.2]
    apply Subset.antisymm
    · rintro _ ⟨s, hs, rfl⟩
      have hs1 : s / σ ∈ I := ⟨div_nonneg hs.1 hσ.1.le, (div_le_one hσ.1).2 (hs.2.trans ht.2)⟩
      refine ⟨τ * (s / σ), ⟨mul_nonneg hτ.1.le hs1.1, mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hs.2 hσ.1.le) hτ.1.le⟩, ?_⟩
      rw [← he _ hs1, mul_div_cancel₀ _ hσ.1.ne']
    · rintro _ ⟨s, hs, rfl⟩
      have h5 : s / τ ≤ t / σ := (div_le_iff₀' hτ.1).2 hs.2
      have hs1 : s / τ ∈ I := ⟨div_nonneg hs.1 hτ.1.le, h5.trans hts.2⟩
      refine ⟨σ * (s / τ), ⟨mul_nonneg hσ.1.le hs1.1, (le_div_iff₀' hσ.1).1 h5⟩, ?_⟩
      rw [he _ hs1, mul_div_cancel₀ _ hτ.1.ne']
  obtain ⟨ε, hε, -, h6⟩ := hE t ht1
  have h7 := (h6 _ ⟨_, ha, rfl⟩ hp).closure_left (isOpen_sBall ε)
  refine branch_abs hc0 hX0 hσ hτ he ht hε (fun s hs e => ?_) (fun s hs hin => ?_) hearly
  · obtain ⟨ε', hε', h8, -⟩ := hE s hs
    exact disjoint_left.1 h8 ⟨s, ⟨le_rfl, hs.2⟩, rfl⟩ (e ▸ zero_sBall hε')
  · refine disjoint_left.1 h7 ?_ hin
    have h8 := tail hr hv hX hX0 hb (by rw [← hB]; exact ha.2) s hs
    rwa [← hB] at h8

end IGBlueprint.Lib.N57_1Fin
