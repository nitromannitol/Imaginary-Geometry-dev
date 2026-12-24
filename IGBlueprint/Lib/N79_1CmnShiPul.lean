import IGBlueprint.Lib.N79_1CmnInnEdg
import IGBlueprint.Lib.N79_1CmnInnLaw
import IGBlueprint.Lib.N4_6FieldCompose

/-!
# Node 79.1, `PullStep`: the change of the disk coordinate for the ring tests

One field `φ` of the disk is read in the disk by `F` and on a window `O` by `f`; `d` is a chart with `f = F ∘ d`. Then the ring tests
of `d` see the field on `O` as the ring tests of the disk see the field read by `F`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.QMarkov
open scoped Real Classical ENNReal

namespace IGBlueprint.Lib.N79_1CmnShi

open N79_1Cmn N79_1CmnInn

theorem pull_disk (k n : ℕ) (b : Bool) : pull dWin id (ringTest k n b) = ringTest k n b := by
  funext z
  unfold pull
  by_cases hz : z ∈ points dWin
  · rw [indicator_of_mem hz]; simp
  · rw [indicator_of_notMem hz, ringTest_zero]
    intro h
    exact hz (by rw [N21_1Pair.points_diskWin]; exact mem_ball_zero_iff.2 (shell_lt h))

theorem deriv_ne {W : Window} {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f (points W)) (hi : InjOn f (points W)) {z : ℂ}
    (hz : z ∈ points W) : ‖deriv f z‖ ^ 2 ≠ 0 :=
  pow_ne_zero _ (norm_ne_zero_iff.2 (QuantumZipper.CA.deriv_ne_zero_of_injOn W.isOpen hd hi hz))

variable {U O W : Window} {f F d : ℂ → ℂ} {β b₁ c : ℂ → ℝ}

theorem sees_transfer (hOU : O ≤ U) (hWU : W ≤ U) (hc : Chart W d)
    (hf : DifferentiableOn ℂ f (points O)) (hfi : InjOn f (points O)) (hfm : MapsTo f (points O) (points dWin))
    (hβ : ContinuousOn β (points O))
    (hF : DifferentiableOn ℂ F D) (hFi : InjOn F D) (hFm : MapsTo F D D) (hb : ContinuousOn b₁ D) (hcc : ContinuousOn c D)
    (hrel : ∀ z ∈ points W, z ∈ points O → f z = F (d z))
    (hedge : ∃ ρ : ℝ, ρ < 1 ∧ ∀ z ∈ points W, ρ < ‖d z‖ → z ∈ points O) {φ : DiskField} {h : Fld U}
    (hh : restrictField O h = pullAdd O f β φ) (hs : Sees (pullAdd dWin F b₁ φ) dWin id c) :
    Sees h W d fun z => c (d z) - b₁ (d z) + β z := by
  have hpD := N21_1Pair.points_diskWin
  obtain ⟨P, hP1, hP2, -, hP4⟩ := N4_6FieldCompose.pullAdd_rule hf hfi hfm hβ
  obtain ⟨Q, hQ1, hQ2, -, hQ4⟩ := N4_6FieldCompose.pullAdd_rule (U := dWin) (V := dWin) (f := F) (b := b₁) (by rwa [hpD]) (by rwa [hpD])
    (by rwa [hpD]) (by rwa [hpD])
  obtain ⟨ρ, hρ, hO⟩ := hedge
  intro n b
  refine (hs n b).congr' ?_
  filter_upwards [shell_eventually hρ, shell_img hc, good_tests hc n b, good_tests chart_disk n b] with k k1 k2 k3 k4
  set ψ := ringTest k n b with hψ
  set g := pull W d ψ with hg
  have hpre : ∀ w ∈ shell k, ∃ z, z ∈ points W ∧ z ∈ points O ∧ d z = w := fun w hw => by
    obtain ⟨z, hz, hzw⟩ := k2 hw
    exact ⟨z, hz, hO z hz (by rw [hzw]; exact (k1 hw).1), hzw⟩
  have hgO : tsupport g ⊆ points O := by
    obtain ⟨-, -, h3⟩ := pull_test hc.diff hc.inj (ringTest_smooth k n b) (isCompact_shell k) (fun z hz => ringTest_zero hz) k2
    refine h3.trans ?_
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨z, hz, hzO, rfl⟩ := hpre w hw
    rwa [back_chart hc.inj hz]
  have eO : ⇑(asTest O g) = g := asTest_coe k3.1 k3.2.1 hgO
  have eU : ⇑(asTest U g) = g := asTest_coe k3.1 k3.2.1 (k3.2.2.trans hWU)
  have eD : ⇑(asTest dWin ψ) = ψ := by
    have := asTest_coe k4.1 k4.2.1 k4.2.2
    rwa [pull_disk] at this
  -- the two pushed tests agree
  have hPQ : P (asTest O g) = Q (asTest dWin ψ) := by
    refine TestFunction.ext fun y => ?_
    have hoff : ∀ w ∈ points dWin, y = F w → (∀ z ∈ points W, z ∈ points O → d z = w → False) → Q (asTest dWin ψ) y = 0 := by
      intro w hw hy hno
      have h1 := hQ4 (asTest dWin ψ) w hw
      have h2 : ψ w = 0 := ringTest_zero fun h => by
        obtain ⟨z, a1, a2, a3⟩ := hpre w h
        exact hno z a1 a2 a3
      rw [eD, h2, ← hy] at h1
      exact (mul_eq_zero.1 h1).resolve_right (deriv_ne (by rwa [hpD]) (by rwa [hpD]) hw)
    have hQ0 : (∀ w ∈ points dWin, y = F w → ∀ z ∈ points W, z ∈ points O → d z = w → False) → Q (asTest dWin ψ) y = 0 := by
      intro h
      by_cases hy : y ∈ F '' points dWin
      · obtain ⟨w, hw, rfl⟩ := hy
        exact hoff w hw rfl (h w hw rfl)
      · exact image_eq_zero_of_notMem_tsupport fun h' => hy (hQ1 _ h')
    by_cases hy : y ∈ f '' points O
    · obtain ⟨z, hz, rfl⟩ := hy
      have h1 := hP4 (asTest O g) z hz
      rw [eO] at h1
      by_cases hzW : z ∈ points W
      · have hdz : d z ∈ points dWin := by rw [hpD]; exact hc.maps hzW
        have h2 := hQ4 (asTest dWin ψ) (d z) hdz
        rw [eD, ← hrel z hzW hz] at h2
        have hder : deriv f z = deriv F (d z) * deriv d z := by
          have e1 : f =ᶠ[𝓝 z] F ∘ d := by
            filter_upwards [W.isOpen.mem_nhds hzW, O.isOpen.mem_nhds hz] with x hx hx'
            exact hrel x hx hx'
          rw [e1.deriv_eq]
          exact deriv_comp z (hF.differentiableAt (RadGen.isOpen_D.mem_nhds (hpD ▸ hdz)))
            (hc.diff.differentiableAt (W.isOpen.mem_nhds hzW))
        have h3 : g z = ψ (d z) * ‖deriv d z‖ ^ 2 := indicator_of_mem (s := points W) hzW _
        have h4 := deriv_ne hf hfi hz
        refine mul_right_cancel₀ h4 ?_
        rw [h1, h3, ← h2, hder, norm_mul]; ring
      · have h3 : g z = 0 := indicator_of_notMem hzW _
        rw [h3] at h1
        rw [(mul_eq_zero.1 h1).resolve_right (deriv_ne hf hfi hz)]
        refine (hQ0 fun w _ hy z' h1' h2' h3' => hzW ?_).symm
        have : f z = f z' := by rw [hy, hrel z' h1' h2', h3']
        rwa [hfi hz h2' this]
    · rw [image_eq_zero_of_notMem_tsupport fun h' => hy (hP1 _ h')]
      refine (hQ0 fun w _ hy' z' h1' h2' h3' => hy ⟨z', h2', ?_⟩).symm
      rw [hy', hrel z' h1' h2', h3']
  -- the readings
  have r1 : h (asTest U g) = φ (P (asTest O g)) + ∫ z, β z * g z := by
    have h1 := N2_3R.restrictField_apply hOU h (asTest O g)
    rw [hh, hP2, eO] at h1
    exact h1.symm
  have r2 : pullAdd dWin F b₁ φ (asTest dWin (pull dWin id ψ)) = φ (Q (asTest dWin ψ)) + ∫ z, b₁ z * ψ z := by
    rw [pull_disk, hQ2, eD]
  have hψi : ∀ {v : ℂ → ℝ}, ContinuousOn v D → Integrable fun z => v z * ψ z := fun {v} hv => by
    have h1 := k4.1.continuous
    have h2 := k4.2.1
    have h3 := k4.2.2
    rw [pull_disk] at h1 h2 h3
    exact integrable_pair (W := dWin) (by rwa [hpD]) h1 h2 h3
  have r3 : ∫ z, (c (d z) - b₁ (d z) + β z) * g z = (∫ z, c z * ψ z) - (∫ z, b₁ z * ψ z) + ∫ z, β z * g z := by
    have i1 : Integrable fun z => (c (d z) - b₁ (d z)) * g z :=
      integrable_pair (W := W) ((hcc.sub hb).comp hc.diff.continuousOn hc.maps) k3.1.continuous k3.2.1 k3.2.2
    have i2 : Integrable fun z => β z * g z := integrable_pair (W := O) hβ k3.1.continuous k3.2.1 hgO
    have h0 : ∀ z ∉ d '' points W, ψ z = 0 := fun z hz => ringTest_zero fun h => hz (k2 h)
    have e1 : ∫ z, (c (d z) - b₁ (d z)) * g z = ∫ z, (c z - b₁ z) * ψ z := by
      rw [hg, integral_pull hc.diff hc.inj (fun z => c (d z) - b₁ (d z)) ψ h0]
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      show (c (d (back W d w)) - b₁ (d (back W d w))) * ψ w = (c w - b₁ w) * ψ w
      by_cases hw : w ∈ d '' points W
      · rw [chart_back hw]
      · rw [h0 w hw, mul_zero, mul_zero]
    simp only [add_mul]
    rw [integral_add i1 i2, e1]
    simp only [sub_mul]
    rw [integral_sub (hψi hcc) (hψi hb)]
  rw [r2, r1, r3, hPQ, pull_disk]
  ring

end IGBlueprint.Lib.N79_1CmnShi
