import IGBlueprint.Lib.N72_7FinAbtCov
import IGBlueprint.Lib.N72_7FinFnrBnk
import IGBlueprint.Lib.N72_8FinWid

/-!
# Node 72.7, `AbvTurn`: the access path

`way`: up to the start of the lap the left bank is `-1/F (ω u)`, where `F` is the lifted chart at a time `v` before the collision and `ω` is a path in the closed half-plane:
the left wall of the new band, moved back from the collision to the time `v`. It comes from `i ∞` and ends at the access of the tip.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_7Fin.Abt

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1 (radialCoverInv radialCoverInv_spec radialCoverInv_bijOn)
open IGBlueprint.Lib.N23_1Fin (AllGen coverStep coverStep_im coverInv_step)
open IGBlueprint.Lib.RadSew (continuous_shiftW)
open IGBlueprint.Lib.N72_3Fin (Fit T Good)
open IGBlueprint.Lib.N72_3Fin.Lap (dn em cl_im half_im)
open QuantumZipper (Hbar)

variable {W : Angle} {v u : ℝ≥0}

/-! ### The step map -/

theorem step_H (hA : AllGen W) {z : ℂ} (hz : z ∈ H) : coverStep W v u z ∈ H :=
  (radialCoverInv_spec (continuous_shiftW hA.cont v) (hA.gen v (u - v))).2.2.2.1 hz

theorem step_cont (hA : AllGen W) : ContinuousOn (coverStep W v u) Hbar :=
  (radialCoverInv_spec (continuous_shiftW hA.cont v) (hA.gen v (u - v))).1

theorem step_disp (hA : AllGen W) : ∃ C : ℝ, ∀ z : ℂ, 0 ≤ z.im → ‖coverStep W v u z - z‖ ≤ C :=
  N23_1Fin.exists_displacement (continuous_shiftW hA.cont v) (hA.gen v (u - v))

theorem dn_pt {w : ℂ} (h : w ≠ 0) : dn w = pt (-w⁻¹) := by
  unfold N72_3Fin.Lap.dn; rw [N33_1Fin.exchange_pt h]

variable {p : ConeProfile} {S : WalkTests} {x : DiskPair} {d : ConeCollision}

/-- The wall near its start is high. -/
theorem wall_high (hr : N72_3Fin.Rec4.Rt p d) (R : ℝ) : ∃ N ∈ 𝓝 pole, ∀ z : ℂ, pt z ∈ (d.walls .left).trace → pt z ∈ N → R < z.im := by
  have hm : pole ∈ (N72_3Fin.filled d.walls d.foot).closed := by
    refine Or.inr (N57_2Fin.rim_of (s := .left) ?_)
    show pole ∈ (d.walls .left).trace
    exact ⟨0, ⟨le_rfl, zero_le_one⟩, (hr.walls .left).1⟩
  have hc := hr.cont pole hm
  rw [ContinuousWithinAt, N72_3Fin.raw_pole] at hc
  have hO : (fun z : ℂ => pt z) '' Metric.ball 0 (Real.exp (-(fullTurn * R))) ∈ 𝓝 (pt 0) :=
    (OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball).mem_nhds ⟨0, Metric.mem_ball_self (Real.exp_pos _), rfl⟩
  obtain ⟨N, hN, hN2⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (hc hO)
  refine ⟨N, hN, fun z hz hzN => ?_⟩
  obtain ⟨w, hw, e⟩ := hN2 ⟨hzN, Or.inr (N57_2Fin.rim_of (s := .left) hz)⟩
  rw [N72_3Fin.raw_pt] at e
  rw [OnePoint.coe_injective e, mem_ball_zero_iff, N72_3Fin.norm_raw, Real.exp_lt_exp] at hw
  have : 0 < fullTurn := by unfold fullTurn; positivity
  nlinarith

/-- **The access path.** -/
theorem way (hg : Good p x.1) (hp : Fit p) (hs : shape p x (banks p x)) (hd : Cur p S x d) (hv : v ≤ T p x.1)
    (hN : realPt 0 ∈ closure ((d.walls .left).trace ∩ half)) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hte : (banks p x .left).run t = d.lap.start) :
    ∃ ω : ℝ → ℂ, ContinuousOn ω (Ioc 0 t) ∧ (∀ u ∈ Ioc 0 t, ω u ∈ Hbar) ∧
      (∀ u ∈ Ioc 0 t, radialCoverInv x.1.W v (ω u) ≠ 0 ∧ (banks p x .left).run u = pt (-(radialCoverInv x.1.W v (ω u))⁻¹)) ∧
      (∀ R : ℝ, ∃ δ > 0, ∀ u ∈ Ioo 0 δ, R < (ω u).im) ∧ ω t = coverStep x.1.W v (T p x.1) (x.1.W (T p x.1)) ∧
      ∀ u ∈ Ioo 0 t, ∃ u' ∈ Ioo u t, ω u' ∈ H := by
  have hA := hg.sound.gen
  set θ := x.1.W with hθ
  set τ := T p x.1 with hτ
  set B := banks p x .left with hB
  have hBs : B.Simple := (N72_8Fin.bank_half hs .left).1
  obtain ⟨e0, e1⟩ := bank_ends hs .left
  have hpart : (B.part 0 t) = (d.walls .left).map d.embed := by
    obtain ⟨t', ht', a, b⟩ := start_time hg hp hs hd
    rwa [← hBs ⟨ht.1.le, ht.2.le⟩ ⟨ht'.1.le, ht'.2.le⟩ (hte.trans a.symm)] at b
  have hwc : (d.walls .left).trace ⊆ closure half := (hd.root.walls .left).2.2.1.trans hd.root.sub
  have hEc : ContinuousOn d.embed (closure half) := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h1, -⟩ := hd.rcd.1; exact h1.2
  have hEi : InjOn d.embed (closure half) := fun a ha b hb => N72_6Fin.emb_inj hg hd.rcd ha hb
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have htr : B.run '' Icc 0 t = d.embed '' (d.walls .left).trace := by
    have h1 : (B.part 0 t).trace = B.run '' Icc 0 t := N15_1.trace_part B le_rfl ht.1.le ht.2.le
    rw [← h1, hpart, map_tr (hEc.mono hwc)]
  set P : Sph → Sph := Function.invFunOn d.embed (closure half) with hP
  have hPc : ContinuousOn P (d.embed '' closure half) := LiftedFuture.continuousOn_invFunOn hK hEc hEi
  have hPe : ∀ a ∈ closure half, P (d.embed a) = a := fun a ha => hEi.leftInvOn_invFunOn ha
  have hBm : ∀ u ∈ Icc 0 t, ∃ a ∈ (d.walls .left).trace, d.embed a = B.run u := fun u hu => by
    have : B.run u ∈ d.embed '' (d.walls .left).trace := htr ▸ mem_image_of_mem _ hu
    exact this
  have hpole : d.embed pole = pt 0 := by
    rw [Fnr.emb_em hg hd.rcd (frontier_subset_closure N17_2Far.pole_mem_frontier)]; exact N72_3Fin.Lap.Em_pole
  have h01 : ∀ u ∈ Icc 0 t, u ∈ Icc (0:ℝ) 1 := fun u hu => ⟨hu.1, hu.2.trans ht.2.le⟩
  -- the point of the wall
  have hZ : ∀ u ∈ Ioc 0 t, ∃ z : ℂ, 0 ≤ z.im ∧ pt z ∈ (d.walls .left).trace ∧ P (B.run u) = pt z ∧ B.run u = d.embed (pt z) := fun u hu => by
    obtain ⟨a, ha, e⟩ := hBm u ⟨hu.1.le, hu.2⟩
    have hap : a ≠ pole := fun h => by
      rw [h, hpole, ← e0] at e
      exact hu.1.ne (hBs ⟨le_rfl, zero_le_one⟩ (h01 u ⟨hu.1.le, hu.2⟩) e)
    obtain ⟨z, hz, rfl⟩ := cl_im (hwc ha) hap
    exact ⟨z, hz, ha, by rw [← e, hPe _ (hwc ha)], e.symm⟩
  have hBc : Continuous B.run := N60_4Fin.run_cont B
  have hPB : ContinuousOn (fun u => P (B.run u)) (Icc 0 t) := hPc.comp hBc.continuousOn fun u hu => by
    obtain ⟨a, ha, e⟩ := hBm u hu; exact ⟨a, hwc ha, e⟩
  set z : ℝ → ℂ := fun u => value (P (B.run u)) with hz
  have z1 : ∀ u ∈ Ioc 0 t, 0 ≤ (z u).im ∧ pt (z u) ∈ (d.walls .left).trace ∧ B.run u = d.embed (pt (z u)) ∧ P (B.run u) = pt (z u) := fun u hu => by
    obtain ⟨w, a, b, c, e⟩ := hZ u hu
    have : z u = w := congrArg value c
    rw [this]; exact ⟨a, b, e, c⟩
  have hzc : ContinuousOn z (Ioc 0 t) := fun u hu => by
    have h1 := (hPB u ⟨hu.1.le, hu.2⟩).mono Ioc_subset_Icc_self
    have h2 : ContinuousAt value (P (B.run u)) := by rw [(z1 u hu).2.2.2]; exact N59_2Fin.continuousAt_value
    exact ContinuousAt.comp_continuousWithinAt (g := value) (f := fun u => P (B.run u)) h2 h1
  have ha0 : ∀ {w : ℂ}, 0 ≤ w.im → (θ τ : ℂ) + 2 * π * w ∈ Hbar := fun {w} hw => by
    show 0 ≤ ((θ τ : ℂ) + 2 * π * w).im
    rw [N72_3Fin.Lap.em_arg]; positivity
  have hF : ∀ {w : ℂ}, 0 ≤ w.im → radialCoverInv θ v (coverStep θ v τ (θ τ + 2 * π * w)) = em θ τ w := fun {w} hw =>
    (coverInv_step hA hv (ha0 hw)).symm
  have zt : z t = 0 := by
    have h1 : B.run t = d.embed (realPt 0) := hte.trans (lap_start hd.rcd).1
    show value (P (B.run t)) = 0
    rw [h1, hPe _ (N72_3Fin.real_cl 0)]; simp [realPt, N59_2Fin.value_pt]
  refine ⟨fun u => coverStep θ v τ (θ τ + 2 * π * z u), ?_, fun u hu => coverStep_im hA (ha0 (z1 u hu).1), fun u hu => ?_, fun R => ?_, ?_, fun u hu => ?_⟩
  · exact (step_cont hA).comp (continuousOn_const.add (continuousOn_const.mul hzc)) fun u hu => ha0 (z1 u hu).1
  · obtain ⟨a, -, b, -⟩ := z1 u hu
    rw [hF a]
    have h1 : em θ τ (z u) ≠ 0 := Fnr.em_nz_of hg hd.rcd a (by
      rw [← b, ← e1]
      exact fun h => (hu.2.trans_lt ht.2).ne (hBs (h01 u ⟨hu.1.le, hu.2⟩) ⟨zero_le_one, le_rfl⟩ h))
    exact ⟨h1, by rw [b, Fnr.emb_pt hg hd.rcd a, dn_pt h1]⟩
  · obtain ⟨C, hC⟩ := step_disp (v := v) (u := τ) hA
    obtain ⟨N, hN1, hN2⟩ := wall_high hd.root ((R + C) / (2 * π))
    have h2 : P (B.run 0) = pole := by
      rw [show B.run 0 = pt 0 from e0, ← hpole, hPe _ (frontier_subset_closure N17_2Far.pole_mem_frontier)]
    have h3 := (hPB 0 ⟨le_rfl, ht.1.le⟩).tendsto
    rw [h2] at h3
    obtain ⟨δ, hδ, h4⟩ := Metric.mem_nhdsWithin_iff.1 (h3 hN1)
    refine ⟨min δ t, lt_min hδ ht.1, fun u hu => ?_⟩
    have hu' : u ∈ Ioc 0 t := ⟨hu.1, hu.2.le.trans (min_le_right _ _)⟩
    obtain ⟨a, b, -, c⟩ := z1 u hu'
    have h5 : P (B.run u) ∈ N := h4 ⟨by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hu.1]; exact hu.2.trans_le (min_le_left _ _), ⟨hu.1.le, hu'.2⟩⟩
    have h6 := hN2 (z u) b (c ▸ h5)
    rw [div_lt_iff₀ Real.two_pi_pos] at h6
    have h7 := (abs_le.1 ((Complex.abs_im_le_norm _).trans (hC _ (ha0 a)))).1
    rw [Complex.sub_im, N72_3Fin.Lap.em_arg] at h7
    show R < (coverStep θ v τ (θ τ + 2 * π * z u)).im
    linarith
  · show coverStep θ v τ (θ τ + 2 * π * z t) = _
    rw [zt, mul_zero, add_zero]
  · -- interior points of the wall near its end
    have hC : IsCompact (d.embed ⁻¹' (B.run '' Icc 0 u) ∩ closure half) := by
      have h1 : IsClosed (B.run '' Icc 0 u) := (isCompact_Icc.image hBc).isClosed
      rw [inter_comm]
      exact (hEc.preimage_isClosed_of_isClosed isClosed_closure h1).isCompact
    have h2 : realPt 0 ∉ d.embed ⁻¹' (B.run '' Icc 0 u) ∩ closure half := fun ⟨⟨u', hu', e⟩, _⟩ => by
      rw [← (lap_start hd.rcd).1, ← hte] at e
      exact (hu'.2.trans_lt hu.2).ne (hBs ⟨hu'.1, hu'.2.trans (hu.2.le.trans ht.2.le)⟩ ⟨ht.1.le, ht.2.le⟩ e)
    obtain ⟨a, h3, ha, hah⟩ := mem_closure_iff_nhds.1 hN _ (hC.isClosed.isOpen_compl.mem_nhds h2)
    have h4 : d.embed a ∈ B.run '' Icc 0 t := htr ▸ mem_image_of_mem _ ha
    obtain ⟨u', hu', e⟩ := h4
    obtain ⟨w, hw, rfl⟩ := hah
    have hPu : P (B.run u') = pt w := by rw [e, hPe _ (hwc ha)]
    have hzu : z u' = w := congrArg value hPu
    have hwi : 0 < w.im := hw
    have h5 : u < u' := by
      by_contra! h
      exact h3 ⟨⟨u', ⟨hu'.1, h⟩, e⟩, hwc ha⟩
    refine ⟨u', ⟨h5, lt_of_le_of_ne hu'.2 fun h => ?_⟩, ?_⟩
    · rw [h, zt] at hzu; rw [← hzu] at hwi; simp at hwi
    · refine step_H hA ?_
      show 0 < ((θ τ : ℂ) + 2 * π * z u').im
      rw [N72_3Fin.Lap.em_arg, hzu]; positivity

end IGBlueprint.Lib.N72_7Fin.Abt
