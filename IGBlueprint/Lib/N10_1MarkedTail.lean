import IGBlueprint.Lib.N10_1Transfer

/-! The localization argument for the marked word. The good-set and
filtration construction follows the run argument in N2_6Moment. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N10_1


open ProbabilityTheory IGBlueprint.Lib.N2_6 QuantumZipper.CA.Koebe
open scoped Classical

theorem marked_estimate {q x r m u : ℝ} (hq : 0 < q) {w : Word} (hw : w.ordered)
    {e : Experiment} {X : e.space → Stage} (hR : Runs q w e.law X)
    (hu : 0 < u) (K : CapObs w.left.length w.right.length)
    (hD : ∀ B : ℝ≥0 → e.space → ℝ, CapData K (procOf q w X B) x r m) :
    e.law {ω | QExceeds x (koebeCovConst / (1 / (4 * u) * x)) (X ω)} ≤
      ENNReal.ofReal (tailFactor K.B K.α K.b K.a * u ^ (-K.a)) := by
  obtain ⟨-,⟨F,B,hEv⟩,hfg⟩ := hR
  have htr := N2_1.ae_reciprocal_transports hEv
  obtain ⟨hPm,hE⟩ := hEv
  haveI := hPm
  by_cases hready : w.ready
  swap
  · refine le_trans (le_of_eq ?_) zero_le
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hE.2.2.2.2] with ω hp hQ
    exact false_of_threshold (a := X ω) (β := fun t => B t ω) (q := q) hready hw hp hQ
  have D := hD B
  have hx := D.hx
  let M := koebeCovConst / (1 / (4 * u) * x)
  have hM : 0 < M := div_pos koebeCovConst_pos (by positivity)
  have hX := InteractingSLE.Coupling.isMeasurableKilledDriving_of_adaptedBefore hE.2.1 hE.2.2.1
    hE.2.2.2.1
  obtain ⟨T, ⟨hTs, hTm, hTlt, hTex⟩, -⟩ :=
    hE.exists_isAnnouncingSeq_drivingFiltration hq hready.2 hX
  have hTG : ∀ m, IsStoppingTime (InteractingSLE.usualAugmentation F e.law)
      fun ω => (T m ω : WithTop ℝ≥0) := fun m =>
    InteractingSLE.Ito.isStoppingTime_usualAugmentation_of_drivingFiltration hE hX (hTs m)
  have hgood : ∀ᵐ ω ∂e.law, (procOf q w X B).Good T ω ∧
      ∀ t : ℝ≥0, (t : ℝ≥0∞) < (X ω).life → ∃ k, t ≤ T k ω := by
    filter_upwards [hE.2.2.2.2, hE.1.1.cont, ae_all_iff.2 hTlt, hTex] with ω h1 h2 h3 h4
    exact ⟨⟨h1, h2, h3⟩, h4⟩
  obtain ⟨G, hGmeas, hGae, hGgood⟩ := OnGood.exists_good hgood
  have hG : ∀ ω ∈ G, (procOf q w X B).Good T ω := fun ω hω => (hGgood ω hω).1
  have hGc : e.law Gᶜ = 0 := ae_iff.1 hGae
  have hGm0 : MeasurableSet[InteractingSLE.usualAugmentation F e.law 0] G := by
    have h := InteractingSLE.Ito.measurableSet_usualAugmentation_of_null (𝓕 := F) hGmeas.compl
      hGc 0
    simpa only [compl_compl] using h.compl
  have hBA := InteractingSLE.Ito.isFilteredBrownianReal_usualAugmentation hE.1
  have hBg : InteractingSLE.IsFilteredBrownianReal (InteractingSLE.usualAugmentation F e.law)
      ((procOf q w X B).Bg G) e.law := by
    have h := (InteractingSLE.Ito.isFilteredBrownianReal_modify hBA hGmeas hGc
      (fun ω hω => (hG ω hω).2.1)).1
    rw [InteractingSLE.Ito.nullAugmented_usualAugmentation] at h
    exact h
  have hle := InteractingSLE.Ito.le_usualAugmentation F e.law
  have hWA : InteractingSLE.AdaptedBefore (InteractingSLE.usualAugmentation F e.law)
      (procOf q w X B).ζ (procOf q w X B).W :=
    InteractingSLE.Ito.adaptedBefore_mono hle hE.2.1
  have hVLA : ∀ j, InteractingSLE.AdaptedBefore (InteractingSLE.usualAugmentation F e.law)
      (procOf q w X B).ζ ((procOf q w X B).VL j) := fun j =>
    InteractingSLE.Ito.adaptedBefore_mono hle (hE.2.2.1 j)
  have hVRA : ∀ i, InteractingSLE.AdaptedBefore (InteractingSLE.usualAugmentation F e.law)
      (procOf q w X B).ζ ((procOf q w X B).VR i) := fun i =>
    InteractingSLE.Ito.adaptedBefore_mono hle (hE.2.2.2.1 i)
  have hBm : ∀ t, Measurable[InteractingSLE.usualAugmentation F e.law t]
      ((procOf q w X B).B t) := fun t => hBA.2.1 t
  let S := procOf q w X B
  have hpack (n : ℕ) (t : ℝ≥0) :
      Measurable[InteractingSLE.usualAugmentation F e.law t] (pack K S G T M n t) :=
    measurable_augment K (floorAt_spec K M n).1 (Proc.continuous_Lam hG n)
      (Proc.continuous_Bg hG) (Proc.measurable_Lam hWA hVLA hVRA hBm hGm0 hG (hTG n))
      hBg.2.1 t
  have hmoment (n : ℕ) := D.moment hG (hpack n) hBg hGm0 (hTG n)
  refine tail_of_stopped D.hB D.hα hx hu (terminalValue K S G T M)
    (fun n ω => (livePhi_pos (D.terminal_live hG ω) D.hα D.hB
      (zero_le_one.trans D.hb)).le) (fun n => (hmoment n).1) (fun n => (hmoment n).2) ?_
  filter_upwards [hGae,hfg,htr] with ω hω hf htr' hQ
  exact D.cap_hits hG hω (hGgood ω hω).2 (hTm ω) hf.1.1 (hG ω hω).1.1 htr'.2 hM hQ

/-- Choose the exponent before imposing the bound on the opposite shore. -/
theorem uniform_cap_estimate (k r m : ℝ) (hk : ordinary k) (hr : -2 < r) :
    ∃ a : ℝ, 0 < a ∧ ∀ B : ℝ, 0 ≤ B → ∃ C : ℝ, 0 < C ∧
      N9_2.CapPower k B r m a C := by
  obtain ⟨α,a,b,d,hα,hα1,ha,hb,hd,hd0,hαd,hCb,hJ⟩ :=
    IGBlueprint.Lib.N10_1.params hk.1 hk.2 hr (le_max_right (r - m) 0)
  subst d
  refine ⟨a,ha,?_⟩
  intro B hB
  have hC := tailFactor_pos (a := a) hB hα (zero_le_one.trans hb)
  refine ⟨tailFactor B α b a * 4 ^ a,by positivity,capPower_of_marked_tail hk ha hC ?_⟩
  rintro w hw ⟨iR,hR⟩ ⟨jL,hL⟩ hleft x hx ⟨i1,h1⟩ ⟨i2,h2⟩ hnear hfar u hu e X hrun
  let K : CapObs w.left.length w.right.length :=
    ⟨k,a,α,B,b,w.ρL,w.ρR,iR,i1,i2,jL⟩
  refine marked_estimate (r := r) (m := m) hk.1 hw (e := e) hrun (by linarith : 0 < u) K ?_
  intro β
  refine ⟨hx,rfl,rfl,rfl,hw,hR,hL,h1,h2,hk.1,hk.2,ha,hα,hα1,hB,hb,hαd,hd0,hCb,hJ,
    ?_,?_,?_⟩
  · intro z hz
    have h := hleft z hz
    rw [cum_left_eq w hw] at h
    exact h
  · intro z hz hz'
    have h := hnear z ⟨hz,hz'⟩
    rw [cum_right_eq w hw] at h
    exact h
  · intro z hz
    have h := hfar z hz
    rw [cum_right_eq w hw] at h
    exact h

theorem cap_estimate (k B r m : ℝ) (hk : ordinary k) (hB : 0 ≤ B) (hr : -2 < r) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ N9_2.CapPower k B r m a C := by
  obtain ⟨a,ha,h⟩ := uniform_cap_estimate k r m hk hr
  obtain ⟨C,hC,hcap⟩ := h B hB
  exact ⟨a,C,ha,hC,hcap⟩

end IGBlueprint.Lib.N10_1
