import IGBlueprint.Lib.N65_3FinOld
import IGBlueprint.Lib.N65_3FinStm
import IGBlueprint.Lib.N65_2FinInc
import IGBlueprint.Lib.N65_2FinRea
import IGBlueprint.Lib.N64_3FinDefs
import IGBlueprint.Lib.N9_4FinMob

/-!
# Node 65.3: the wall at the joint

In the intrinsic half-plane the old matching bank near the joint is the image of the reals near the landing point `x₁` of the stem. `wall_joint`: a ray
which runs along the old bank through the joint runs along these reals, with the cell on its side `σ`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N65_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N57_2Fin (wp wp_ne wp_up)
open IGBlueprint.Lib.N60_4Fin (run_cont)
open IGBlueprint.Lib.N62_7Fin (exists_clocked)
open IGBlueprint.Lib.N47_2Fin (mem0 mem1)

/-! ### The coordinate of the lap -/

theorem sel_left {α : Type} (a b : α) : Side.left.select a b = a := rfl
theorem sel_right {α : Type} (a b : α) : Side.right.select a b = b := rfl

/-- The lap coordinate of the real point `y`, on the side `σ`. -/
def lapCo (σ : Side) (y : ℝ) : ℝ :=
  σ.sign * (2 * Real.arctan ((y - (-Complex.I⁻¹).re) * 2 / N59_2Fin.kap Complex.I) + π - σ.select 0 (2 * π)) / (2 * π)

theorem lapCo_cont (σ : Side) : Continuous (lapCo σ) := by unfold lapCo; fun_prop

theorem lapCo_mono (σ : Side) : StrictMono fun y => σ.sign * lapCo σ y := fun y z h => by
  have h2 := N59_2Fin.kap_pos N65_2Fin.I_mem
  have h1 : Real.arctan ((y - (-Complex.I⁻¹).re) * 2 / N59_2Fin.kap Complex.I) < Real.arctan ((z - (-Complex.I⁻¹).re) * 2 / N59_2Fin.kap Complex.I) :=
    Real.arctan_strictMono (div_lt_div_of_pos_right (by linarith) h2)
  have hp := Real.two_pi_pos
  have e : ∀ q : ℝ, σ.sign * (σ.sign * q / (2 * π)) = q / (2 * π) := fun q => by rw [← mul_div_assoc, sign_sq']
  simp only [lapCo, e]
  exact div_lt_div_of_pos_right (by linarith) hp

theorem out_period {η : ℝ} : coverOut Complex.I (wp ((η - 2 * π : ℝ) : ℂ)) = coverOut Complex.I (wp (η : ℂ)) := by
  refine (N59_2Fin.coverOut_eq_iff N65_2Fin.I_mem (wp_ne _) (wp_ne _)).2 ?_
  rw [wp_up, wp_up, N62_7Fin.ex_up, N62_7Fin.ex_up]
  rw [show Complex.I * ((η - 2 * π : ℝ) : ℂ) = Complex.I * η - 2 * π * Complex.I by push_cast; ring, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]

theorem lapCo_mem (σ : Side) (y : ℝ) : lapCo σ y ∈ Ioo (-1) 0 ∧ coverOut Complex.I (σ.toRight (lapAt (lapCo σ y))) = realPt y := by
  have hp := Real.two_pi_pos
  have hk := N59_2Fin.kap_pos N65_2Fin.I_mem
  set a := Real.arctan ((y - (-Complex.I⁻¹).re) * 2 / N59_2Fin.kap Complex.I) with ha
  have a1 := Real.neg_pi_div_two_lt_arctan ((y - (-Complex.I⁻¹).re) * 2 / N59_2Fin.kap Complex.I)
  have a2 := Real.arctan_lt_pi_div_two ((y - (-Complex.I⁻¹).re) * 2 / N59_2Fin.kap Complex.I)
  rw [← ha] at a1 a2
  have hη : 2 * a + π ∈ Ioo 0 (2 * π) := ⟨by linarith, by linarith⟩
  have hz : N65_2Fin.zz Complex.I (2 * a + π) = y := by
    unfold N65_2Fin.zz
    rw [show (2 * a + π - π) / 2 = a by ring, ha, Real.tan_arctan]
    field_simp; ring
  have h1 := N65_2Fin.real_turn N65_2Fin.I_mem hη
  rw [hz] at h1
  have h2 : σ.sign * (2 * π * lapCo σ y) = 2 * a + π - σ.select 0 (2 * π) := by
    unfold lapCo
    rw [← ha, mul_div_cancel₀ _ hp.ne', sign_sq']
  constructor
  · have h3 : 2 * π * lapCo σ y = σ.sign * (2 * a + π - σ.select 0 (2 * π)) := by rw [← h2, sign_sq']
    cases σ <;> simp only [Side.sign, sel_left, sel_right] at h3 <;> constructor <;> nlinarith [hη.1, hη.2]
  · rw [N65_2Fin.right_lap, h2]
    cases σ with
    | left => rw [sel_left, sub_zero]; exact h1
    | right => rw [sel_right, out_period]; exact h1

theorem lapCo_unique {σ : Side} {w x₁ : ℝ} (hw : w ∈ Ioo (-1) 0) (h : coverOut Complex.I (σ.toRight (lapAt w)) = realPt x₁) : lapCo σ x₁ = w := by
  obtain ⟨h1, h2⟩ := lapCo_mem σ x₁
  have hp := Real.two_pi_pos
  have key : ∀ w ∈ Ioo (-1 : ℝ) 0, (σ.sign * (2 * π * w) + σ.select 0 (2 * π)) ∈ Ioo 0 (2 * π) ∧
      coverOut Complex.I (σ.toRight (lapAt w)) = realPt (N65_2Fin.zz Complex.I (σ.sign * (2 * π * w) + σ.select 0 (2 * π))) := fun w hw => by
    have h3 : (σ.sign * (2 * π * w) + σ.select 0 (2 * π)) ∈ Ioo 0 (2 * π) := by
      cases σ <;> simp only [Side.sign, sel_left, sel_right] <;> constructor <;> nlinarith [hw.1, hw.2]
    refine ⟨h3, ?_⟩
    rw [← N65_2Fin.real_turn N65_2Fin.I_mem h3, N65_2Fin.right_lap]
    cases σ with
    | left => rw [sel_left, add_zero]
    | right => rw [sel_right, ← out_period (η := Side.right.sign * (2 * π * w) + 2 * π), add_sub_cancel_right]
  obtain ⟨k1, k2⟩ := key _ h1
  obtain ⟨k3, k4⟩ := key _ hw
  have h4 := (N65_2Fin.zz_mono N65_2Fin.I_mem).injOn k1 k3 (N43_3Fin.realPt_injective (by rw [← k2, ← k4, h2, h]))
  have h5 : σ.sign * (2 * π * lapCo σ x₁) = σ.sign * (2 * π * w) := by linarith
  have h6 := congrArg (fun q => σ.sign * q) h5
  simp only [sign_sq'] at h6
  exact mul_left_cancel₀ hp.ne' h6

/-! ### The old bank along the lap -/

theorem lap_trace {d : Fusion} (h : glue d) {w : ℝ} (hw : w ∈ Icc (-1 : ℝ) 0) : upp d (lapAt w) ∈ (oldBanks d (Fusion.side d)).trace := by
  have e : oldBanks d (Fusion.side d) = (lap d).join (tl d) := h.2.2.1.2.2.2.2.2.2.2.1
  have e' : (lap d).finish = (tl d).start := h.2.2.1.2.2.2.1.trans (tl_start h).symm
  rw [e, N7_3Fin.trace_join e']
  refine Or.inl ?_
  have h2 := N7_4Fin.map_facts' ((upp_cont h).mono (lapArc_cl 0 (-1)))
  show _ ∈ ((lapArc 0 (-1)).map (upp d)).trace
  rw [h2.2.2]
  refine ⟨_, ?_, rfl⟩
  obtain ⟨κ, hκ⟩ := exists_clocked (F := fun t : ℝ => lapAt (0+(-1-0)*t)) (lapAt_cont.comp (by fun_prop)).continuousOn
  rw [show (lapArc 0 (-1)).trace = (fun t : ℝ => lapAt (0+(-1-0)*t)) '' Icc 0 1 from hκ.trace]
  exact ⟨-w, ⟨by linarith [hw.2], by linarith [hw.1]⟩, by simp⟩

/-- **The clock of the old bank along the lap.** It runs against the lap coordinate. -/
theorem lap_clock {d : Fusion} (h : glue d) : ∃ ξ : ℝ → ℝ, ContinuousOn ξ (Icc (-1) 0) ∧ StrictAntiOn ξ (Icc (-1) 0) ∧
    ∀ w ∈ Icc (-1 : ℝ) 0, ξ w ∈ Icc (0 : ℝ) 1 ∧ (oldBanks d (Fusion.side d)).run (ξ w) = upp d (lapAt w) := by
  set O := oldBanks d (Fusion.side d) with hO
  have hOs : O.Simple := (h.2.2.1.1.2.1.1.1 _).1
  have hex : ∀ w ∈ Icc (-1 : ℝ) 0, ∃ s ∈ Icc (0 : ℝ) 1, O.run s = upp d (lapAt w) := fun w hw => lap_trace h hw
  choose! ξ ξm ξr using hex
  have hG : ContinuousOn (fun w => upp d (lapAt w)) (Icc (-1) 0) := (upp_cont h).comp lapAt_cont.continuousOn fun w _ => lapAt_cl w
  have hinj : InjOn ξ (Icc (-1) 0) := fun w hw w' hw' e => by
    have h1 : upp d (lapAt w) = upp d (lapAt w') := by rw [← ξr w hw, ← ξr w' hw', e]
    have h2 := upp_inj h (lapAt_cl w) (lapAt_cl w') h1
    have h3 : lapOf (lapAt w) = lapOf (lapAt w') := congrArg _ h2
    have hl : ∀ w : ℝ, lapOf (lapAt w) = w := fun w => by
      by_cases h0 : w = 0
      · rw [h0, lapAt_zero]; show coverLap (0 : ℂ).re = 0; simp [coverLap]
      · rw [lapAt_ne h0]
        show coverLap ((-(fullTurn * w)⁻¹ : ℝ) : ℂ).re = w
        have hf : fullTurn ≠ 0 := by unfold fullTurn; positivity
        rw [Complex.ofReal_re]; unfold coverLap; field_simp
    rwa [hl, hl] at h3
  have hcont : ContinuousOn ξ (Icc (-1) 0) := by
    refine continuousOn_iff_isClosed.2 fun C hC => ?_
    have h1 : IsClosed (O.run '' (Icc 0 1 ∩ C)) := ((isCompact_Icc.inter_right hC).image (run_cont O)).isClosed
    obtain ⟨Z, hZ, hZ'⟩ := continuousOn_iff_isClosed.1 hG _ h1
    refine ⟨Z, hZ, ?_⟩
    rw [← hZ']
    ext w; constructor
    · rintro ⟨h2, h3⟩; exact ⟨⟨ξ w, ⟨ξm w h3, h2⟩, ξr w h3⟩, h3⟩
    · rintro ⟨⟨s, hs, e⟩, h3⟩
      have : s = ξ w := hOs hs.1 (ξm w h3) (e.trans (ξr w h3).symm)
      exact ⟨by rw [mem_preimage, ← this]; exact hs.2, h3⟩
  refine ⟨ξ, hcont, ?_, fun w hw => ⟨ξm w hw, ξr w hw⟩⟩
  rcases hcont.strictMonoOn_of_injOn_Icc' (by norm_num) hinj with h1 | h1
  · exfalso
    have m0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 0 := ⟨by norm_num, le_rfl⟩
    have m1 : (-1 : ℝ) ∈ Icc (-1 : ℝ) 0 := ⟨le_rfl, by norm_num⟩
    have h2 := h1 m1 m0 (by norm_num)
    have h3 : ξ 0 = 0 := hOs (ξm 0 m0) mem0 (by
      rw [ξr 0 m0, lapAt_zero, upp_pole h]; exact ((h.2.2.1.1.2.2.1 _).1).symm)
    linarith [(ξm _ m1).1]
  · exact h1

/-- **The wall at the joint.** -/
theorem wall_joint {d : Fusion} (h : glue d) {R : Passage} {x τ x₁ : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hxj : (oldBanks d (Fusion.side d)).run x = joint d)
    (hR : Runs R (coverOut d.u ∘ (oldBanks d (Fusion.side d)).run) x τ) (h1 : coverOut Complex.I ((Fusion.side d).toRight (foot d)) = realPt x₁) :
    ∃ δ > 0, ∃ b : ℝ → ℝ, b x₁ = τ ∧ ContinuousOn b (Ioo (x₁ - δ) (x₁ + δ)) ∧
      StrictMonoOn (fun y => (Fusion.side d).opp.sign * b y) (Ioo (x₁ - δ) (x₁ + δ)) ∧
      ∀ y ∈ Ioo (x₁ - δ) (x₁ + δ), pt (R.pos (b y)) = N64_3Fin.outChart d (realPt y) := by
  set σ := Fusion.side d with hσ
  obtain ⟨ξ, c1, c2, c3⟩ := lap_clock h
  obtain ⟨ε, hε, μ, m1, m2, m3, m4⟩ := hR
  have hw0 : lapOf (foot d) ∈ Ioo (-1 : ℝ) 0 := h.1.2.1
  have e0 : lapCo σ x₁ = lapOf (foot d) := lapCo_unique hw0 (by rw [foot_lap h]; exact h1)
  have hcl : ∀ y, lapCo σ y ∈ Icc (-1 : ℝ) 0 := fun y => Ioo_subset_Icc_self (lapCo_mem σ y).1
  have hξ0 : ξ (lapCo σ x₁) = x := (h.2.2.1.1.2.1.1.1 σ).1 (c3 _ (hcl _)).1 ⟨hx.1.le, hx.2.le⟩ (by
    rw [(c3 _ (hcl _)).2, e0, foot_lap h, hxj]; rfl)
  have hc : Continuous fun y => ξ (lapCo σ y) := c1.comp_continuous (lapCo_cont σ) hcl
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 (hc.continuousAt.eventually (Icc_mem_nhds
    (show ξ (lapCo σ x₁) - ε < ξ (lapCo σ x₁) by linarith) (show ξ (lapCo σ x₁) < ξ (lapCo σ x₁) + ε by linarith)))
  rw [hξ0] at h2
  have h3 : ∀ y ∈ Ioo (x₁ - δ) (x₁ + δ), ξ (lapCo σ y) ∈ Icc (x - ε) (x + ε) := fun y hy => h2 (by
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩)
  refine ⟨δ, hδ, fun y => μ (ξ (lapCo σ y)), by simp only [hξ0, m3], m1.comp hc.continuousOn h3, fun y hy z hz hyz => ?_, fun y hy => ?_⟩
  · have h4 := lapCo_mono σ hyz
    simp only at h4 ⊢
    cases hs : σ <;> rw [hs] at h4 h3 <;> simp only [Side.opp, Side.sign] at h4 ⊢
    · have := m2 (h3 y hy) (h3 z hz) (c2 (hs ▸ hcl z) (hs ▸ hcl y) (by linarith)); linarith
    · have := m2 (h3 z hz) (h3 y hy) (c2 (hs ▸ hcl y) (hs ▸ hcl z) (by linarith)); linarith
  · rw [m4 _ (h3 y hy)]
    show coverOut d.u ((oldBanks d σ).run (ξ (lapCo σ y))) = _
    rw [(c3 _ (hcl y)).2]
    have h5 := (emb h).2.2.2.2.2.2.2.2 (N63_6Fin.toRight_cl σ (lapAt_cl (lapCo σ y)))
    have h6 : coverIn d.u (inclusion d (σ.toRight (lapAt (lapCo σ y)))) = Fusion.chart d (coverOut Complex.I (σ.toRight (lapAt (lapCo σ y)))) := h5
    show exchange (coverIn d.u (inclusion d (σ.toRight (lapAt (lapCo σ y))))) = exchange (Fusion.chart d (realPt y))
    rw [h6, (lapCo_mem σ y).2]

end IGBlueprint.Lib.N65_3Fin
