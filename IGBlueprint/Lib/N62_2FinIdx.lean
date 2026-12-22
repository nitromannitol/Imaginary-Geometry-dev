import IGBlueprint.Lib.N62_2FinMea
import IGBlueprint.Lib.N62_2FinRea
import IGBlueprint.Lib.N62_2FinBan
import IGBlueprint.Lib.N62_2FinRnd
import IGBlueprint.Lib.N26_1FinPlate
import IGBlueprint.Lib.N21_2PullRestrict
import IGBlueprint.Lib.N28_4Fin

/-!
# Node 62.2: a mark is the terminal index

`ae_res`: the residual of the field given the ray has averages at the real points of the hydrodynamic chart which tend to zero.
`indexStep : IndexStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N62_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N43_1Fin IGBlueprint.Lib.N43_2Fin IGBlueprint.Lib.N43_3Fin.Rsm
open InteractingSLE (fillH)
open IGBlueprint.Lib.N59_2Fin (hf ext Kf_eq)
open SupercriticalConformalCovariance (IsConformalBijection)
local notation "QH" => QuantumZipper.H

variable {k θ : ℝ} {b : Steps} {z : ℂ}

/-- **The residual of a field with a known mean.** -/
theorem green_residual {Ω : Type} {G mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {U : Window}
    (hG : G ≤ mΩ) {h M : Ω → Fld U} (hh : AEMeasurable h P) {A : Ω → Set ℂ} (hg : GreenGiven P G h M A) :
    AEMeasurable (fun x => h x - M x) P ∧ GreenGiven P G (fun x => h x - M x) (fun _ => 0) A := by
  obtain ⟨M', h1, h2⟩ := N30_2RecordedMean.exists_measurable_of_recorded (M := M) ⟨hg.1, hg.2.1⟩
  have h3 := N27_3K1.green_shift hG hh h1 h2 h1 h2 hg
  simp only [sub_self] at h3
  exact ⟨(N27_3K1.measurable_sub_fld2 measurable_fst measurable_snd).comp_aemeasurable (hh.prodMk hg.1), h3⟩

/-- A hydrodynamic chart is a chart at the bank. -/
theorem bank_fill {T : Set ℂ} (hT : IsCompact T) {F : ℂ → ℂ} (hF : IsConformalBijection F QH (QH \ fillH T)) (p : ℝ) {r : ℝ} (hr : 0 < r) :
    bankChart (H \ T) r fun w => F (p + w) := by
  have h1 := N43_3Fin.Rst.bank_add hF p hr
  have hsub : QH \ fillH T ⊆ H \ T := InteractingSLE.HalfPlaneSep.H_diff_fillH_subset_H_diff hT.isClosed
  refine ⟨hr, h1.2.1, h1.2.2.1, fun w hw => hsub (h1.2.2.2.1 hw), fun x hx L hL hLc => ?_⟩
  have h2 : L ∩ closure (QH \ fillH T) = L ∩ (QH \ fillH T) := by
    refine subset_antisymm (fun w hw => ⟨hw.1, (hL hw.1).1, fun h3 => ?_⟩) (inter_subset_inter_right _ subset_closure)
    have h4 := InteractingSLE.mem_closure_of_mem_fillH_of_mem_closure h3 hw.2
    rw [hT.isClosed.closure_eq] at h4
    exact (hL hw.1).2 h4
  have h3 : IsCompact (L ∩ (QH \ fillH T)) := by rw [← h2]; exact hLc.inter_right isClosed_closure
  filter_upwards [h1.2.2.2.2 x hx _ inter_subset_right h3, self_mem_nhdsWithin] with w hw hw' hwL
  exact hw ⟨hwL, h1.2.2.2.1 hw'⟩

/-- **The residual at the real points of the chart.** -/
theorem ae_res (hk : flowing k) (hb : b.valid) (hz : z ∈ H) {M : HField → HField}
    (hg : GreenGiven b.law (readSigma b.law (halfRay k θ b z)) id M (points ∘ (run k θ b z).complement)) :
    ∀ᵐ h ∂b.law, ∀ x l r : ℝ, Hyd z (halfRay k θ b z h) (halfPath k θ b z h) x l r → ∀ (p : ℚ) (n : ℕ),
      Tendsto (fun i => pullAdd (hCap (1 / ((n : ℝ) + 1))) (fun w => hf (halfPath k θ b z h) (((p : ℝ) : ℂ) + w)) (fun _ => 0) (h - M h)
        (bankTest (hCap (1 / ((n : ℝ) + 1))) (bumpIn (Ioo (-(1 / ((n : ℝ) + 1) / 2)) (1 / ((n : ℝ) + 1) / 2))) i)) atTop (𝓝 0) := by
  classical
  have hP : IsProbabilityMeasure b.law := isProb_law hk hb
  obtain ⟨Ψ, hΨm, hΨ⟩ := exists_hyd
  have hFm : Measurable (halfRay k θ b z) := (version (θ := θ) hk hb hz).1
  have hid : AEMeasurable (id : HField → HField) b.law := aemeasurable_id
  obtain ⟨hD, hG⟩ := green_residual (N21_3.readSigma_le b.law (halfRay k θ b z)) hid hg
  have hco := ae_complement (θ := θ) hk hb hz
  have hAU : ∀ h, (run k θ b z).complement h ≤ hWin := fun h => N25_1Fin.outside_le _ _ _ _
  -- the family of charts
  let f : ℝ → Ray → ℂ → ℂ := fun p g w => if curveOf z g ∈ Nice then Ψ (curveOf z g) (p + w) else w
  have hch : ∀ (p r : ℝ), N30_4Fin.Charts (b.law.map (halfRay k θ b z)) (hCap r) (f p) := fun p r => by
    have hN : MeasurableSet {g : Ray | curveOf z g ∈ Nice} := (measurable_curveOf z) measurableSet_nice
    refine ⟨fun w _ => Measurable.ite hN ((hΨm _).comp (measurable_curveOf z)) measurable_const, ae_of_all _ fun g => ?_⟩
    have hV : points (hCap r) = halfDisk r := N25_5Fin.coe_hCap r
    rw [hV]
    by_cases hg : curveOf z g ∈ Nice
    · have e : f p g = fun w => Ψ (curveOf z g) (p + w) := funext fun w => ite_eq_left hg
      have hm : MapsTo (fun w : ℂ => (p : ℂ) + w) (halfDisk r) QH := fun w hw => by
        show 0 < ((p : ℂ) + w).im
        have : 0 < w.im := hw.1
        simpa using this
      rw [e]
      exact ⟨(hΨ _ hg).1.1.comp (by fun_prop) hm, fun u hu v hv h => add_left_cancel ((hΨ _ hg).1.2.injOn (hm hu) (hm hv) h)⟩
    · have e : f p g = id := funext fun w => ite_eq_right hg
      rw [e]; exact ⟨differentiableOn_id, injOn_id _⟩
  have key : ∀ (p : ℚ) (n : ℕ), ∀ᵐ h ∂b.law,
      bankChart (points ((run k θ b z).complement h)) (1 / ((n : ℝ) + 1)) (f p (halfRay k θ b z h)) →
      Tendsto (fun i => pullAdd (hCap (1 / ((n : ℝ) + 1))) (f p (halfRay k θ b z h)) (fun _ => 0) (h - M h)
        (bankTest (hCap (1 / ((n : ℝ) + 1))) (bumpIn (Ioo (-(1 / ((n : ℝ) + 1) / 2)) (1 / ((n : ℝ) + 1) / 2))) i)) atTop (𝓝 0) := fun p n => by
    have hr : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨s1, -, s3, -, -⟩ := bump_spec0 (half_pos hr)
    exact randBank' b.law hWin (halfRay k θ b z) (fun h => h - M h) (run k θ b z).complement N7_1F.hWin_adm ⟨z, hz⟩
      hFm.aemeasurable hD (ae_of_all _ fun h => ⟨hAU h, N26_1Fin.adm_mono N7_1F.hWin_adm (hAU h)⟩) hG
      (1 / ((n : ℝ) + 1)) (f p) (hch p _) _ (1 / ((n : ℝ) + 1) / 2) s1 (half_pos hr).le (half_lt_self hr) s3
  filter_upwards [ae_all_iff.2 fun p => ae_all_iff.2 fun n => key p n, hco, ae_rg (θ := θ) hk hb hz] with h h1 h2 h3 x l r hH p n
  have hr : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have hc : curveOf z (halfRay k θ b z h) = halfPath k θ b z h := curveOf_eq h3
  have hN : curveOf z (halfRay k θ b z h) ∈ Nice := by rw [hc]; exact hH.nice
  have e1 : f p (halfRay k θ b z h) = fun w => Ψ (halfPath k θ b z h) (((p : ℝ) : ℂ) + w) := funext fun w => by
    rw [← hc]; exact ite_eq_left hN
  rw [hc] at hN
  have h4 := h1 p n
  rw [e1, h2] at h4
  have h5 := h4 (bank_fill (N59_2Fin.isCompact_slit hH.sub) (hΨ _ hN).1 p hr)
  refine h5.congr fun i => ?_
  rw [N21_2Fin.pullAdd_congr_window (h - M h) (V := hCap (1 / ((n : ℝ) + 1))) (fun w hw => ?_) fun _ _ => rfl]
  refine hH.eq_psi (hΨ _ hN).1.2.mapsTo (hΨ _ hN).2 ?_
  have hw : w ∈ halfDisk (1 / ((n : ℝ) + 1)) := (N27_1Q3.points_hCap _) ▸ hw
  show 0 < (((p : ℝ) : ℂ) + w).im
  have : 0 < w.im := hw.1
  simpa using this

/-- **A mark is the terminal index.** -/
theorem indexStep : IndexStep := by
  intro k θ b z hk hb hz
  obtain ⟨M, hg, hMh, -, hC⟩ := exists_mean (θ := θ) hk hb hz
  filter_upwards [ae_res hk hb hz hg, hMh, ae_complement (θ := θ) hk hb hz, ae_bnk hk hb hz hMh hC, ae_wlk (θ := θ) hk hb hz]
    with h h1 h2 h3 h4 ⟨q, h5⟩ m j a hm hj
  obtain ⟨hreg, hcor, ε, hε, -, hbv⟩ := hm
  have hq : q = realPt a.x := by rw [← h5.finish]; exact hreg.1.2.2
  subst hq
  have hH : Hyd z (halfRay k θ b z h) (halfPath k θ b z h) a.x a.corners.1 a.corners.2 := ⟨hz, h5, hcor.2.1, hcor.1, hcor.2.2.1⟩
  set c := halfPath k θ b z h with hcd
  obtain ⟨c', d', e1, e2, e3, e4, e5⟩ := hH.value hk h4 hj (a₀ := a.corners.2 - ε) (by linarith)
  -- a rational interval
  obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn e3
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min (sub_pos.2 hp1) (sub_pos.2 hp2))
  have hr : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have hin : Ioo ((p : ℝ) - 1 / ((n : ℝ) + 1)) (p + 1 / ((n : ℝ) + 1)) ⊆ Ioo c' d' := fun t ht => by
    have := hn.trans_le (min_le_left _ _); have := hn.trans_le (min_le_right _ _)
    constructor <;> linarith [ht.1, ht.2]
  have hF : IsConformalBijection (hf c) QH (ext c) := ⟨hH.near.diff, hH.bij⟩
  have hsub := N59_2Fin.ext_sub hH.sub
  have hb1 := (hbv .right).2
  have hac : ContinuousOn c.hydroArg H := hH.lift.1.1
  have key := read_const (F := hf c) (g := fun w => θ * chi k - chi k * c.hydroArg w) (h := h) (M := M h)
    (A := (run k θ b z).complement h) (p := p) (r := 1 / ((n : ℝ) + 1)) (v := arriveHeight k j .right) (b := arriveHeight k m .right)
    (I := {t | Side.right.sign * (a.port .right - t) ∈ Ioo 0 ε}) (N25_1Fin.outside_le _ _ _ _) hF.1 hF.2.injOn
    (fun w hw => by rw [h3]; exact hsub (hF.2.mapsTo hw)) (continuousOn_const.sub (continuousOn_const.mul hac)) h2 hr
    (fun t ht => by
      have h6 := hin ht
      show (1 : ℝ) * (a.corners.2 - t) ∈ Ioo 0 ε
      constructor <;> linarith [h6.1, h6.2]) (fun t ht => by
      refine (e5 t (hin ht)).congr fun w => ?_
      ring) (h1 _ _ _ hH p n) (by
      have h7 : pullAdd hWin (hf c) (fun w => θ * chi k - chi k * c.hydroArg w) h = a.unzipped := by
        have h8 := IGBlueprint.Lib.N21_2.pullAdd_shift_window (U := hWin) (V := hWin) (f := hf c) (b := fun w => -chi k * c.hydroArg w) hF.1 hF.2.injOn
          (fun w hw => (hF.2.mapsTo hw).1) (continuousOn_const.mul hac) h (θ * chi k)
        have h9 := N21_2Fin.pullAdd_shift (U := hWin) (V := hWin) (f := hf c) (g := fun w => -chi k * c.hydroArg w)
          (g' := fun w => θ * chi k - chi k * c.hydroArg w) hF.1 hF.2.injOn
          (fun w hw => (hF.2.mapsTo hw).1) (continuousOn_const.mul hac) 0 (-(θ * chi k)) (fun w _ => by ring) h
        rw [N25_2Pin.shift_zero, zero_sub, neg_neg] at h9
        rw [h9, ← h8]
        rfl
      rw [h7]; exact hb1)
  have h8 : (m : ℝ) * period k = j * period k := add_left_cancel (show -lam k + (m : ℝ) * period k = -lam k + j * period k from key)
  have h9 : period k ≠ 0 := by
    have := N43_1Fin.chi_pos hk
    show 2 * π * chi k ≠ 0
    positivity
  exact_mod_cast mul_right_cancel₀ h9 h8

end IGBlueprint.Lib.N62_2Fin
