import IGBlueprint.Lib.N79_1CmnShiMap
import IGBlueprint.Lib.N79_1CmnInnEdv
import IGBlueprint.Lib.N79_1CmnInnMea
import IGBlueprint.Lib.N80_3FinGrwTop
import IGBlueprint.Lib.N79_1FedBas

/-!
# Node 79.1: `ShiftStep`

`charts`: over the map `Φ` of the strips the readings of the two cuts differ by the readings of the inverse radial map and by one constant,
which is also the difference of the two words. `shiftStep`: the part.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.AnnularCut
open IGBlueprint.QMarkov IGBlueprint.QLines
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1CmnShi

open N79_1Cmn N79_1CmnInn
open N23_1 (radialCoverInv radialCoverInv_spec radialCoverLog radialCoverLog_spec)
open N80_3Fin.Grw (StripC)

variable {p : PairParameters} {I J : AnnularCut} {x : ℝ} {r : Radial}

/-- The force point read by the lift. -/
theorem theta_force {e : PlaneRay} {Θ : ℂ → ℂ} {θ : ℝ → ℝ} (hI : I.marked) (he : e.generated) (hst : I.stub = e.prefixTo I.time)
    (S : StripC I e Θ θ) : θ I.force = refForce I + (θ I.driver - (refRay I).w I.time) := by
  have hm := hI.2.2.2.1
  obtain ⟨α, -, -, -, -, hαf, -, ⟨-, -, -, -, hal⟩, -⟩ := ref_data hI (tipRead hI)
  have hne : (𝓝[I.openStrip] ((I.force : ℂ) * Complex.I)).NeBot := N80_3Fin.Clk.near_edge' hm _
  have b2 : ((I.force : ℂ) * Complex.I).re ∈ Ico 0 I.modulus := by simpa using hm
  have b3 := ((S.cont _ b2).mono (fun w (hw : w ∈ I.openStrip) => Ioo_subset_Ico_self hw)).tendsto
  rw [S.edge] at b3
  have b4 := (Complex.continuous_re.tendsto _).comp b3
  rw [Complex.ofReal_re] at b4
  rw [hαf]
  refine tendsto_nhds_unique b4 (((hal I.force).add_const _).congr' ?_)
  exact eventually_nhdsWithin_of_forall fun w hw => (theta_re hI he hst S w hw).symm

/-- On the disk the two logarithms of the quotient are the same. -/
theorem ratio_eq {W : Angle} {t : ℝ≥0} (hA : N23_1Fin.AllGen W) : ∀ z ∈ D, logRatio D (radialInv W t) (-(t : ℝ)) z = radialCoverLog W t z := by
  obtain ⟨d1, d2, d3⟩ := IGBlueprint.Lib.logRatio_radialInv (RadSew.contW hA.cont t)
  obtain ⟨l1, l2, l3⟩ := radialCoverLog_spec hA.cont (hA.gen0 t)
  exact IGBlueprint.Lib.eq_of_exp_eq_on_D d1.continuousOn (l1.mono subset_closure) (fun z hz => by rw [d3 z hz, l3 z (subset_closure hz)])
    (by rw [d2, l2]; push_cast; ring)

/-- What `ShiftStep` needs of the two charts. -/
theorem charts (hI : I.marked) (hs : I.separated) (hR : N79_1Fed.Rn p I r) (h : OnRay I x r J) :
    ∃ (Φ : ℂ → ℂ) (c : ℝ), (∀ w ∈ N79_2.strip J.modulus, Φ w ∈ N79_2.strip I.modulus ∧ phys I (Φ w) = phys J w ∧
        J.diskLift w = I.diskLift (Φ w) ∧
        refArg I (Φ w) - (logRatio D (r.inv (lag I J)) (-(lag I J : ℝ)) (stubMap J w)).im = refArg J w + c ∧
        refTurn I (Φ w) - (logDeriv D (r.inv (lag I J)) (-(lag I J : ℝ)) (stubMap J w)).im + (J.diskTurn w - I.diskTurn (Φ w)) =
          refTurn J w + c) ∧
      r.W (lag I J) = (refRay J).w J.time + c ∧ r.V 0 (lag I J) = refForce J + c ∧ cis (r.W (lag I J)) = cis ((refRay J).w J.time) := by
  have hrun := hR.run
  have h0 := hrun.zero
  have hA := hrun.gen
  have ht := lag_time h
  obtain ⟨A, hA1, hA2, -, hA4, -, hgr, he, hsI, hsJ⟩ := h
  have hW : ((gluedRay I r).inward I.time).W = r.W := inward_eq h0
  set e := gluedRay I r with hedef
  set t := lag I J with htdef
  obtain ⟨ho, hJ, -, htJ, -, T, hT, hstJ, hgrow⟩ := hgr
  obtain ⟨i1, i2, i3⟩ := N80_3Fin.Grw.same_end (ray_spec hI).1 he ((ray_spec hI).2.symm.trans hsI)
  obtain ⟨j1, j2, j3⟩ := N80_3Fin.Grw.same_end (ray_spec hJ).1 he ((ray_spec hJ).2.symm.trans hsJ)
  have htipI : I.readsTip e := by
    obtain ⟨e', he', hs', ht'⟩ := hI.2.2.2.2.2.2.2.1
    obtain ⟨-, k2, k3⟩ := N80_3Fin.Grw.same_end he' he (hs'.symm.trans hsI)
    unfold AnnularCut.readsTip at ht' ⊢; rw [← k2, ← k3]; exact ht'
  have htipJ : J.readsTip e := by
    obtain ⟨e', he', hs', ht'⟩ := hJ.2.2.2.2.2.2.2.1
    obtain ⟨-, k2, k3⟩ := N80_3Fin.Grw.same_end he' he (hs'.symm.trans hsJ)
    unfold AnnularCut.readsTip at ht' ⊢; rw [← k2, ← k3]; exact ht'
  have hcis : cis ((e.inward I.time).W t) = cis (e.w J.time) := by
    rw [N28_1Fin.cis_inward, N80_3Fin.Grw.cis_w, ht]
  obtain ⟨Θ, θ, S, hθ⟩ := N80_3Fin.Grw.strip_chart_at hI he hsI htipI (c := e.w I.time) rfl
  obtain ⟨Θ', θ', S', hθ'⟩ := N80_3Fin.Grw.strip_chart_at hJ he hsJ htipJ hcis
  obtain ⟨σ, hC, hσ⟩ := N80_3Fin.Grw.piece_of hI he hsI hsJ htJ hA1 hA2 hA4 hT hstJ
  have hσ' : σ 1 = t := by rw [hσ, ht]; ring
  have hfθ : θ I.force = (refRay I).w I.time - ((refRay I).w I.time - refForce I) := by
    rw [theta_force hI he hsI S, hθ, i3]; ring
  -- the marks
  have hX := hrun.force.mem t
  have aL := N80_3Fin.Loc.arc_left hA hrun.force t
  have aR := N80_3Fin.Loc.arc_right hA hrun.force t
  have h2π : fullTurn = 2 * π := rfl
  change r.V 0 t + 2 * π - r.W t ∈ Icc 0 (2 * π) at hX
  rw [show r.W t + (r.V 0 t + 2 * π - r.W t) = r.V 0 t + fullTurn by rw [h2π]; ring,
    show r.W 0 + (r.V 0 0 + 2 * π - r.W 0) = (refRay I).w I.time - ((refRay I).w I.time - refForce I) + fullTurn by
      rw [hrun.mark, h2π]; ring, h0] at aL
  rw [show r.W t + (r.V 0 t + 2 * π - r.W t) - 2 * π = r.V 0 t by ring,
    show r.W 0 + (r.V 0 0 + 2 * π - r.W 0) - 2 * π = (refRay I).w I.time - ((refRay I).w I.time - refForce I) by
      rw [hrun.mark]; ring, h0] at aR
  have key := N80_3Fin.Grw.force_mark hI he hsI S hJ S' ht hs hθ i3.symm hfθ hC hσ' hθ' hgrow (V := r.V 0 t)
    (by rw [hW]; exact ⟨by linarith [hX.1], by linarith [hX.2]⟩) (by rw [hW]; exact aR) (by rw [hW]; exact aL)
  obtain ⟨Φ, hΦc, hΦ, hΦm, hΦd, -, -⟩ := hgrow
  have hg := N80_3Fin.Grw.glue hI he hsI S hJ S' ht hθ hC hσ' hθ' hΦc hΦ hΦd
  rw [hW] at hg hθ' hcis
  have hre := theta_re hI he hsI S
  have hre' := theta_re hJ he hsJ S'
  have hexp' := theta_exp hJ he hsJ S'
  have hle := lift_eq hI hJ ho hΦc hΦ hΦm
  have hspec := radialCoverInv_spec hA.cont (hA.gen0 t)
  have hmO : ∀ w ∈ N79_2.strip J.modulus, 0 < (Θ' w).im := fun w hw => by
    have hw' : w.re ∈ Ico 0 J.modulus := Ioo_subset_Ico_self hw
    refine lt_of_le_of_ne (S'.im w hw') fun h => ?_
    have h1 := S'.im0 w hw' h.symm
    have h2 : 0 < w.re := hw.1
    linarith
  set c : ℝ := r.W t - (refRay J).w J.time with hc
  have hsq := turn_square (Ω₁ := N79_2.strip I.modulus) (Ω₂ := H) (phi_turn hI hJ ho hΦc hΦ hΦm)
    ((theta_turn hI he hsI S).sub_const (r.W 0 : ℂ)) ((theta_turn hJ he hsJ S').sub_const (r.W t : ℂ)) (cover_turn (t := t) hA)
    (fun w hw => (hΦ w hw).1) (fun w hw => by show 0 < (Θ' w - (r.W t : ℂ)).im; simpa using hmO w hw)
    (fun w hw => by show Θ (Φ w) - _ = _; rw [← hg w hw]; unfold N57_2Fin.ph; rw [sub_add_cancel]) (by ring)
  refine ⟨Φ, c, fun w hw => ?_, by rw [hc]; ring, ?_, by rw [hcis, j3]⟩
  · have hζD : stubMap J w ∈ D := by
      rw [← hexp' w hw]; show _ ∈ Metric.ball (0 : ℂ) 1
      rw [mem_ball_zero_iff, N23_1Fin.norm_exp_I_mul, Real.exp_lt_one_iff]; linarith [hmO w hw]
    have hL : (radialCoverInv r.W t (Θ' w)).re = (Θ' w).re + (radialCoverLog r.W t (stubMap J w)).im := by
      unfold radialCoverInv; rw [hexp' w hw]; simp
    have e1 : refArg I (Φ w) = (Θ' w).re + (radialCoverLog r.W t (stubMap J w)).im := by
      rw [← hL, hg w hw, hre _ (hΦ w hw).1, hθ, i3]; ring
    have e2 : (Θ' w).re = refArg J w + c := by rw [hre' w hw, hθ', hc]
    refine ⟨(hΦ w hw).1, ?_, hle w hw, ?_, ?_⟩
    · have h1 := (phys_props hI).2.1 _ (hΦ w hw).1
      have h2 := (phys_props hJ).2.1 _ hw
      exact OnePoint.coe_injective (h1.trans ((hΦ w hw).2.trans h2.symm))
    · show _ - (logRatio D (radialInv r.W t) (-(t : ℝ)) (stubMap J w)).im = _
      rw [ratio_eq hA _ hζD, e1, e2]; ring
    · have h1 := hsq w hw
      have e3 : N57_2Fin.dp r.W t (Θ' w - r.W t) = (logDeriv D (radialInv r.W t) (-(t : ℝ)) (stubMap J w)).im -
          (radialCoverLog r.W t (stubMap J w)).im := by
        unfold N57_2Fin.dp N57_2Fin.ph
        rw [sub_add_cancel, hexp' w hw]
        simp only [Complex.sub_re, Complex.ofReal_re, hL]
        ring
      rw [e3] at h1
      show _ - (logDeriv D (radialInv r.W t) (-(t : ℝ)) (stubMap J w)).im + _ = _
      linarith
  · have h1 := theta_force hJ he hsJ S'
    rw [key, hθ'] at h1
    exact h1

/-- The mean of a reciprocal word. -/
theorem recip_mean (q C w v ρ : ℝ) (z : ℂ) : (CircleWord.reciprocal w v ρ).harmonic q C z =
    C - (w + ρ * v / 2) / Real.sqrt q - 2 / Real.sqrt q * (1 - z * cis (-w)).arg - ρ / Real.sqrt q * (1 - z * cis (-v)).arg := by
  have h1 : ∑ i : (CircleWord.reciprocal w v ρ).Idx, (CircleWord.reciprocal w v ρ).ρ i * (CircleWord.reciprocal w v ρ).v i = ρ * v :=
    Fin.sum_univ_one _
  have h2 : ∑ i : (CircleWord.reciprocal w v ρ).Idx, (CircleWord.reciprocal w v ρ).ρ i / Real.sqrt q *
      (1 - z * cis (-(CircleWord.reciprocal w v ρ).v i)).arg = ρ / Real.sqrt q * (1 - z * cis (-v)).arg := Fin.sum_univ_one _
  unfold CircleWord.harmonic
  rw [h1, h2]
  rfl

theorem gamma_eq (I : AnnularCut) (hp : p.good) : AnnularCut.γ p = (2 + p.ρ) / (2 * Real.sqrt p.q) := by
  have h := ref_strength p I hp
  have htot : (refWord p I).total = p.ρ := by
    change ∑ _i : Fin 1, p.ρ = p.ρ
    exact Fin.sum_univ_one _
  unfold CircleWord.strength at h
  rw [htot] at h
  linarith

/-- **`ShiftStep`.** -/
theorem shiftStep : ShiftStep := by
  intro p I x hp hI hs hx
  have hae := N79_1Fed.ae_path hp hI hs (tipRead hI)
  rw [zero_div] at hae
  filter_upwards [hae] with r hR J hJr z hz
  have hJ : J.marked := by obtain ⟨A, -, -, -, -, -, hgr, -⟩ := hJr; exact hgr.2.1
  obtain ⟨Φ, c, hΦ, hw, hv, hcis⟩ := charts hI hs hR hJr
  rw [← (phys_props hJ).2.2] at hz
  obtain ⟨w, hw0, rfl⟩ := hz
  obtain ⟨m1, m2, m3, m4, m5⟩ := hΦ w hw0
  have e1 : diskShift p I (phys J w) = shiftFun p I (Φ w) := by rw [← m2]; exact (shift_strip hp hI).2 _ m1
  have e2 : diskShift p J (phys J w) = shiftFun p J w := (shift_strip hp hJ).2 _ hw0
  rw [e1, e2, in_phys hJ hw0]
  have e3 : r.atCut (refWord p I) (lag I J) = CircleWord.reciprocal (r.W (lag I J)) (r.V 0 (lag I J)) p.ρ := rfl
  have e4 : refWord p J = CircleWord.reciprocal ((refRay J).w J.time) (refForce J) p.ρ := rfl
  have hneg : ∀ a b : ℝ, cis a = cis b → cis (-a) = cis (-b) := fun a b h => by
    have he : ∀ x : ℝ, cis (-x) = (cis x)⁻¹ := fun x => by simp [cis, Complex.exp_neg]
    rw [he, he, h]
  have c1 := hneg _ _ hcis
  have c2 : cis (-(r.V 0 (lag I J))) = cis (-(refForce J)) := by
    obtain ⟨n, hn⟩ := N79_Arms.cis_eq_turns hcis
    refine hneg _ _ ?_
    rw [hv, show c = n * (2 * π) by linarith, N79_Arms.cis_turns]
  have hsq : 0 < Real.sqrt p.q := Real.sqrt_pos.2 hp.1.1
  have hγ := gamma_eq I hp
  have hharm : (r.atCut (refWord p I) (lag I J)).harmonic p.q (refC p) (stubMap J w) =
      (refWord p J).harmonic p.q (refC p) (stubMap J w) - AnnularCut.γ p * c := by
    rw [e3, e4, recip_mean, recip_mean, c1, c2, hw, hv, hγ]
    field_simp
    ring
  rw [hharm]
  unfold turnTerm shiftFun
  rw [m3, ref_strength p I hp, ref_strength p J hp]
  linear_combination (chi p.q + AnnularCut.γ p) * m4 - chi p.q * m5

end IGBlueprint.Lib.N79_1CmnShi
