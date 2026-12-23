import IGBlueprint.Lib.N72_8FinRidTrn

/-!
# Node 72.8, `Goi.TwinStep`: common good times

`Link.hull_image`: after a time `r` with a rest, the coordinate change sends the hulls of the rest of `X` to the hulls of the rest of `Y`. Hence the clock `μ` of the link is Lipschitz
after `r` (`Link.clock_lip`), and there are times arbitrarily close to `s₁` which are good for both strands (`Link.common`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real ComplexConjugate ComplexOrder

namespace IGBlueprint.Lib.N72_8Fin.Rid

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N43_1Fin (Rst tr)
open IGBlueprint.Lib.N62_8Fin (Sample later)
open IGBlueprint.Lib.N27_4Fin (zipMap zipArg zip_plate zip_eq drv_cont drv_zero Plate)
open IGBlueprint.Lib.N59_1Fin (Over trans)
open QuantumZipper (Hbar fwdHull fwdMapInv)
open QuantumZipper.RS (shiftDrive)
open InteractingSLE.ConformalImage (hcapSet)
open InteractingSLE.ZhanGT4.A1Ref (hcapSet_fwdHull)

/-- `cap_lip` for a map which moves the root. -/
theorem cap_lip' {w : Word} (hw : w.ready) {P : ℂ → ℂ} {β : ℂ → ℝ} {ρ : ℝ} (hρ : 0 < ρ) (hd : DifferentiableOn ℂ P (ball 0 ρ)) (hi : InjOn P (ball 0 ρ))
    (hH : MapsTo P (halfDisk ρ) H) (hr : ∀ x : ℝ, (x : ℂ) ∈ ball (0 : ℂ) ρ → (P x).im = 0 ∧ 0 < deriv P x) (hl : Lift (halfDisk ρ) P β) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∀ (a : Stage) (S : ℝ≥0), Continuous a.W → a.W 0 = 0 → Continuous a.η → a.generated → (S : ℝ≥0∞) ≤ a.life →
      (∀ t ≤ S, 0 ≤ (a.η t).im ∧ ‖a.η t‖ ≤ ρ / 4) → ∀ t ≤ S, ∀ t' ≤ S, t ≤ t' →
        hcapSet (P '' a.toDrive.hull t') - hcapSet (P '' a.toDrive.hull t) ≤ Q * ((t' : ℝ) - t) := by
  set c := (P 0).re with hc
  have h0 : ((0 : ℝ) : ℂ) ∈ ball (0 : ℂ) ρ := by rw [Complex.ofReal_zero]; exact mem_ball_self hρ
  have hPc : P 0 = c := by
    have := (hr 0 h0).1
    rw [Complex.ofReal_zero] at this
    exact Complex.ext rfl (by rw [this, Complex.ofReal_im])
  have hder : ∀ z, deriv (fun z => P z - (c : ℂ)) z = deriv P z := fun z => deriv_sub_const _
  obtain ⟨Q, hQ, h1⟩ := cap_lip (P := fun z => P z - (c : ℂ)) (β := β) hw hρ (hd.sub_const _) (fun z hz z' hz' e => hi hz hz' (sub_left_injective e)) (by simp [hPc])
    (fun z hz => by
      have h2 : 0 < (P z).im := hH hz
      show 0 < (P z - (c : ℂ)).im
      rwa [Complex.sub_im, Complex.ofReal_im, sub_zero])
    (fun x hx => ⟨by rw [Complex.sub_im, Complex.ofReal_im, sub_zero]; exact (hr x hx).1, by rw [hder]; exact (hr x hx).2⟩)
    ⟨hl.1, fun z hz => by rw [hder]; exact hl.2 z hz⟩
  have h2 : ∀ B : Set ℂ, hcapSet ((fun z => P z - (c : ℂ)) '' B) = hcapSet (P '' B) := fun B => by
    rw [← InteractingSLE.ZhanGT4.A1Marg.hcapSet_image_sub (P '' B) c, image_image]
  refine ⟨Q, hQ, fun a S a1 a2 a3 a4 a5 a6 t ht t' ht' htt => ?_⟩
  have := h1 a S a1 a2 a3 a4 a5 a6 t ht t' ht' htt
  rwa [h2, h2] at this

variable {C : Set Sample} {k : ℝ} {v w : Word} {X Y Z : Stage} {h₁ h₂ : HField} {Ψ : ℂ → ℂ} {α : ℂ → ℝ} {s₀ s₁ δ r ρ : ℝ} {μ : ℝ → ℝ}

namespace Link

variable (h : Link C k v w X Y h₁ h₂ Ψ α s₀ s₁ δ μ)
include h

/-- **The coordinate change sends the hulls of the rest to the hulls of the rest.** -/
theorem hull_image (hr : r ∈ Icc s₀ s₁) (R : Rst X Z r.toNNReal) (hf : Fits X s₁ δ r ρ) {t : ℝ≥0} (ht : r + t ≤ s₁) (hs : ∀ q ≤ t, ‖Z.η q‖ < ρ) :
    lchg Ψ X Y μ r '' hul Z t = fwdHull (shiftDrive Y.toDrive.realDriver (μ r)) (μ (r + t) - μ r) := by
  have hU := h.link_over hr hf
  have hL := h.link_loc hr hf
  have hB := h.plY hr
  have r0 : 0 < r := h.lowX.trans_le hr.1
  have hrt : r + t ∈ Icc s₀ s₁ := ⟨by linarith [hr.1, t.coe_nonneg], ht⟩
  have hμ : μ r ≤ μ (r + t) := h.mono.monotoneOn hr hrt (by linarith [t.coe_nonneg])
  have hY0 : 0 < μ r := h.posY hr
  have hcY : ((μ r).toNNReal : ℝ) = μ r := Real.coe_toNNReal _ hY0.le
  have hcY' : ((μ (r + t)).toNNReal : ℝ) = μ (r + t) := Real.coe_toNNReal _ (h.posY hrt).le
  have hadd : ∀ q : ℝ≥0, r.toNNReal + q = (r + q).toNNReal := fun q => by rw [Real.toNNReal_add r0.le q.coe_nonneg, Real.toNNReal_coe]
  have hlt : ((r.toNNReal + t : ℝ≥0) : ℝ≥0∞) < X.life := by rw [hadd]; exact h.ltX hrt
  have hslit := hul_slit (u := t) R (rst_inj h.rX R) hlt fun q hq => by
    rw [hadd]
    exact h.up (h.run (r + q) ⟨by linarith [hr.1, q.coe_nonneg], by linarith [NNReal.coe_le_coe.2 hq.2]⟩).1
  have key : ∀ z ∈ H, (Y.unzip (μ r).toNNReal z ∈ hul Y (μ (r + t)).toNNReal ↔ z ∈ fwdHull (shiftDrive Y.toDrive.realDriver (μ r)) (μ (r + t) - μ r)) := fun z hz => by
    have h1 := InteractingSLE.ZhanGT4.A2ImgEnd.mem_fwdHull_add_iff (drv_cont h.rY) (drv_zero h.rY) hY0.le (show 0 ≤ μ (r + t) - μ r by linarith) hz
    rw [add_sub_cancel] at h1
    unfold hul Stage.unzip
    rw [hcY, hcY']; exact h1
  have pt1 : ∀ q ∈ Ioc 0 t, Z.η q ∈ H ∧ lchg Ψ X Y μ r (Z.η q) ∈ H ∧ zipMap Y (μ r).toNNReal (lchg Ψ X Y μ r (Z.η q)) = tr Y (μ (r + q)) := fun q hq => by
    have h1 : Z.η q ∈ H := hul_H ((hslit _).2 ⟨q, hq, rfl⟩)
    have h2 : Z.η q ∈ ball (0 : ℂ) ρ := mem_ball_zero_iff.2 (hs q hq.2)
    refine ⟨h1, N59_1Fin.trans_mem hU h2 h1, ?_⟩
    rw [loc_trans_eq hL hB hU h2 (N59_1Fin.H_sub h1)]
    have h3 := h.fst_run hr R (q := r + q) ⟨by linarith [q.coe_nonneg], by linarith [NNReal.coe_le_coe.2 hq.2]⟩
    rwa [add_sub_cancel_left, Real.toNNReal_coe] at h3
  ext z
  constructor
  · rintro ⟨_, hz, rfl⟩
    obtain ⟨q, hq, rfl⟩ := (hslit _).1 hz
    obtain ⟨h1, h2, h3⟩ := pt1 q hq
    refine (key _ h2).1 ?_
    rw [← zip_eq h.rY (h.ltY hr).le h2, h3]
    have hq' : r + q ∈ Icc s₀ s₁ := ⟨by linarith [hr.1, q.coe_nonneg], by linarith [NNReal.coe_le_coe.2 hq.2]⟩
    refine trace_hul h.rY.gen (h.ltY hrt) (Real.toNNReal_le_toNNReal (h.mono.monotoneOn hq' hrt (by linarith [NNReal.coe_le_coe.2 hq.2]))) ?_
    show tr Y (μ (r + q)) ∈ H
    rw [(h.run _ hq').2]; exact h.maps (h.run _ hq').1
  · intro hz
    have hzH : z ∈ H := (QuantumZipper.fwdHull_mono (W := shiftDrive Y.toDrive.realDriver (μ r))).2 _ hz
    have h1 := (key z hzH).2 hz
    have h2 : Y.unzip (μ r).toNNReal z ∉ hul Y (μ r).toNNReal := (QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull (drv_cont h.rY) (drv_zero h.rY) (NNReal.coe_nonneg _) hzH).2
    obtain ⟨q, hq, h3⟩ := h.grow r hr (r + t) hrt (by linarith [t.coe_nonneg]) _ h1 h2
    have hq' : (q - r).toNNReal ∈ Ioc 0 t := ⟨Real.toNNReal_pos.2 (by linarith [hq.1]), Real.toNNReal_le_iff_le_coe.2 (by linarith [hq.2])⟩
    obtain ⟨g1, g2, g3⟩ := pt1 _ hq'
    refine ⟨_, (hslit _).2 ⟨_, hq', rfl⟩, ?_⟩
    refine hB.inj g2 hzH ?_
    rw [g3, zip_eq h.rY (h.ltY hr).le hzH, h3, Real.coe_toNNReal _ (by linarith [hq.1])]
    congr 2; ring

/-- **The clock is Lipschitz after a time with a rest.** -/
theorem clock_lip (hw : w.ready) (hρ : 0 < ρ) (hr : r ∈ Ico s₀ s₁) (R : Rst X Z r.toNNReal) (hf : Fits X s₁ δ r ρ) :
    ∃ b ∈ Ioc r s₁, ∃ Q : ℝ, 0 ≤ Q ∧ ∀ q ∈ Icc r b, ∀ q' ∈ Icc r b, q ≤ q' → μ q' - μ q ≤ Q * (q' - q) := by
  have hr' : r ∈ Icc s₀ s₁ := Ico_subset_Icc_self hr
  have hU := h.link_over hr' hf
  have hL := h.link_loc hr' hf
  have hB := h.plY hr'
  have r0 : 0 < r := h.lowX.trans_le hr.1
  have hd : halfDisk ρ ⊆ ball (0 : ℂ) ρ ∩ H := fun z hz => ⟨hz.2, hz.1⟩
  have hl := loc_trans_lift hL hB hU
  obtain ⟨Q, hQ, h1⟩ := cap_lip' hw hρ (loc_trans_diff hL hB hU) (loc_trans_inj hL hB hU) (fun z hz => N59_1Fin.trans_mem hU hz.2 hz.1)
    (fun x hx => ⟨loc_trans_real hL hB hU hx, loc_trans_deriv hL hB hU hx⟩) ⟨hl.1.mono hd, fun z hz => hl.2 z (hd hz)⟩
  have hηc : Continuous Z.η := N2_5.continuous_eta_of_generated R.gb
  have h2 : ∀ᶠ t in 𝓝 (0 : ℝ≥0), ‖Z.η t‖ < ρ / 4 := by
    have h3 : Tendsto (fun t => ‖Z.η t‖) (𝓝 0) (𝓝 0) := by
      have := hηc.norm.tendsto 0
      rwa [show Z.η 0 = 0 from R.gb.1.1, norm_zero] at this
    exact h3.eventually (gt_mem_nhds (by positivity))
  obtain ⟨d, hd0, h3⟩ := Metric.eventually_nhds_iff_ball.1 h2
  set S : ℝ := min (d / 2) (s₁ - r) with hS
  have hS0 : 0 < S := lt_min (by positivity) (by linarith [hr.2])
  have hcS : (S.toNNReal : ℝ) = S := Real.coe_toNNReal S hS0.le
  have hsm : ∀ t ≤ S.toNNReal, ‖Z.η t‖ < ρ / 4 := fun t ht => h3 t (by
    rw [mem_ball, NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg t.coe_nonneg]
    have := NNReal.coe_le_coe.2 ht
    rw [hcS] at this
    linarith [min_le_left (d / 2) (s₁ - r)])
  have hSl : ((S.toNNReal : ℝ≥0) : ℝ≥0∞) ≤ Z.life := by
    rw [R.life]
    have h4 := h.ltX (s := r + S) ⟨by linarith [hr.1], by linarith [min_le_right (d / 2) (s₁ - r)]⟩
    rw [Real.toNNReal_add r0.le hS0.le, ENNReal.coe_add, add_comm] at h4
    exact (lt_tsub_iff_right.2 h4).le
  have h4 := h1 Z S.toNNReal R.Wb R.b0 hηc R.gb hSl fun t ht => ⟨R.gb.2.1 t ((ENNReal.coe_le_coe.2 ht).trans hSl), (hsm t ht).le⟩
  have hcap : ∀ q ∈ Icc r (r + S), hcapSet (lchg Ψ X Y μ r '' hul Z (q - r).toNNReal) = 2 * (μ q - μ r) := fun q hq => by
    have h5 : ((q - r).toNNReal : ℝ) = q - r := Real.coe_toNNReal _ (by linarith [hq.1])
    have h6 : r + ((q - r).toNNReal : ℝ) = q := by rw [h5]; ring
    have h7 : q ≤ s₁ := by linarith [hq.2, min_le_right (d / 2) (s₁ - r)]
    have h8 := h.hull_image hr' R hf (t := (q - r).toNNReal) (by rw [h6]; exact h7) fun u hu =>
      (hsm u (hu.trans (Real.toNNReal_le_toNNReal (by linarith [hq.2])))).trans (by linarith)
    rw [h6] at h8
    rw [h8]
    exact hcapSet_fwdHull (QuantumZipper.RS.continuous_shiftDrive (drv_cont h.rY) _)
      (sub_nonneg.2 (h.mono.monotoneOn hr' ⟨hr.1.trans hq.1, h7⟩ hq.1))
  refine ⟨r + S, ⟨by linarith, by linarith [min_le_right (d / 2) (s₁ - r)]⟩, Q, hQ, fun q hq q' hq' hqq => ?_⟩
  have h5 := h4 (q - r).toNNReal (Real.toNNReal_le_toNNReal (by linarith [hq.2])) (q' - r).toNNReal (Real.toNNReal_le_toNNReal (by linarith [hq'.2]))
    (Real.toNNReal_le_toNNReal (by linarith))
  have h6 := hcap q hq
  have h7 := hcap q' hq'
  rw [Real.coe_toNNReal _ (show 0 ≤ q - r by linarith [hq.1]), Real.coe_toNNReal _ (show 0 ≤ q' - r by linarith [hq'.1])] at h5
  have h8 : hcapSet (lchg Ψ X Y μ r '' hul Z (q' - r).toNNReal) - hcapSet (lchg Ψ X Y μ r '' hul Z (q - r).toNNReal) ≤ Q * (q' - r - (q - r)) := h5
  rw [h6, h7] at h8
  have h9 : 0 ≤ μ q' - μ q := sub_nonneg.2 (h.mono.monotoneOn ⟨hr.1.trans hq.1, by linarith [hq.2, min_le_right (d / 2) (s₁ - r)]⟩
    ⟨hr.1.trans hq'.1, by linarith [hq'.2, min_le_right (d / 2) (s₁ - r)]⟩ hqq)
  nlinarith

/-- The charts of the past fit, for all times just before `s₁`. -/
theorem near_fits : ∃ ρ > 0, ∃ d > 0, ∀ s ∈ Ioo (s₁ - d) s₁, Fits X s₁ δ s ρ := by
  obtain ⟨r, hr, R⟩ := exists_ae h.goodX h.lt le_rfl le_rfl
  have r0 : 0 < r := h.lowX.trans hr.1
  have hcr : ((r.toNNReal : ℝ≥0) : ℝ) = r := Real.coe_toNNReal r r0.le
  exact zip_near h.rX R.1 (by rw [hcr]; exact hr.2) h.highX (fun s hs => h.up (h.run s ⟨by rw [hcr] at hs; linarith [hs.1, hr.1], hs.2⟩).1) h.pos

/-- **Common good times arbitrarily close to the tip.** -/
theorem common (hw : w.ready) {ε : ℝ} (hε : 0 < ε) : ∃ s ∈ Ioo s₀ s₁, s₁ - ε < s ∧ Good C k v X h₁ s.toNNReal ∧ Good C k w Y h₂ (μ s).toNNReal := by
  obtain ⟨ρ, hρ, d, hd, hf⟩ := h.near_fits
  set a := max s₀ (max (s₁ - d) (s₁ - ε)) with ha
  have has : a < s₁ := max_lt h.lt (max_lt (by linarith) (by linarith))
  have a0 : s₀ ≤ a := le_max_left _ _
  have a1 : s₁ - d ≤ a := (le_max_left _ _).trans (le_max_right _ _)
  have a2 : s₁ - ε ≤ a := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨r, hr, R⟩ := exists_ae h.goodX has a0 le_rfl
  obtain ⟨b, hb, Q, hQ, hL⟩ := h.clock_lip hw hρ ⟨a0.trans hr.1.le, hr.2⟩ R.1 (hf r ⟨a1.trans_lt hr.1, hr.2⟩)
  have hsub : Icc r b ⊆ Icc s₀ s₁ := Icc_subset_Icc (a0.trans hr.1.le) hb.2
  by_contra hn
  push Not at hn
  set N₁ : Set ℝ := {s | ¬ (s ∈ Ioo s₀ s₁ → Good C k v X h₁ s.toNNReal)} with hN₁
  set N₂ : Set ℝ := {s | ¬ (s ∈ Ioo (μ s₀) (μ s₁) → Good C k w Y h₂ s.toNNReal)} with hN₂
  have z1 : volume N₁ = 0 := ae_iff.1 h.goodX
  have z2 : volume N₂ = 0 := ae_iff.1 h.goodY
  have hLip : LipschitzOnWith Q.toNNReal μ (N₁ ∩ Icc r b) := LipschitzOnWith.of_dist_le_mul fun q hq q' hq' => by
    rw [Real.coe_toNNReal Q hQ, Real.dist_eq, Real.dist_eq]
    rcases le_total q q' with h1 | h1
    · rw [abs_sub_comm, abs_sub_comm q, abs_of_nonneg (sub_nonneg.2 (h.mono.monotoneOn (hsub hq.2) (hsub hq'.2) h1)), abs_of_nonneg (sub_nonneg.2 h1)]
      exact hL q hq.2 q' hq'.2 h1
    · rw [abs_of_nonneg (sub_nonneg.2 (h.mono.monotoneOn (hsub hq'.2) (hsub hq.2) h1)), abs_of_nonneg (sub_nonneg.2 h1)]
      exact hL q' hq'.2 q hq.2 h1
  have z3 : volume (μ '' (N₁ ∩ Icc r b)) = 0 := by
    have h1 := hLip.hausdorffMeasure_image_le (d := 1) zero_le_one
    simp only [hausdorffMeasure_real, measure_mono_null inter_subset_left z1, mul_zero] at h1
    exact nonpos_iff_eq_zero.1 h1
  have hm : μ r < μ b := h.mono (hsub ⟨le_rfl, hb.1.le⟩) (hsub ⟨hb.1.le, le_rfl⟩) hb.1
  have hcov : Ioo (μ r) (μ b) ⊆ μ '' (N₁ ∩ Icc r b) ∪ N₂ := by
    intro e he
    obtain ⟨s, hs, rfl⟩ := intermediate_value_Ioo hb.1.le (h.cont.mono hsub) he
    have hs' : s ∈ Ioo s₀ s₁ := ⟨(a0.trans hr.1.le).trans_lt hs.1, hs.2.trans_le hb.2⟩
    by_cases h1 : Good C k v X h₁ s.toNNReal
    · right
      intro h2
      exact hn s hs' (a2.trans_lt (hr.1.trans hs.1)) h1 (h2 ⟨h.mono ⟨le_rfl, h.lt.le⟩ (Ioo_subset_Icc_self hs') hs'.1, h.mono (Ioo_subset_Icc_self hs') ⟨h.lt.le, le_rfl⟩ hs'.2⟩)
    · exact Or.inl ⟨s, ⟨fun h2 => h1 (h2 hs'), Ioo_subset_Icc_self hs⟩, rfl⟩
  have z4 : volume (Ioo (μ r) (μ b)) = 0 := measure_mono_null hcov (measure_union_null z3 z2)
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at z4
  linarith

end Link

end IGBlueprint.Lib.N72_8Fin.Rid
