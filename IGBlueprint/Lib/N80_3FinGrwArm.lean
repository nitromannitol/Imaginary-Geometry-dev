import IGBlueprint.Lib.N80_3FinGrwPce
import IGBlueprint.Lib.N79_1RulMat

/-!
# Node 80.3, `GrowStep`: the strip of the new cut in the coordinates of the radial path

`arm_left`, `arm_right`: the points of the two arms of the old cut with the piece of the line.
`glue`: the map `Φ` of the new strip into the old strip is the lifted inverse chart of the radial path.
`read_left`, `read_right`: the readings of the new inner edge.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real Classical NNReal

namespace IGBlueprint.Lib.N80_3Fin.Grw

open IGBlueprint IGBlueprint.Lib
open Clk Edg

variable {I J : AnnularCut} {e : PlaneRay} {Θ Θ' : ℂ → ℂ} {θ θ' : ℝ → ℝ} {C : Curve} {σ : ℝ → ℝ}

theorem seg_facts (x y : ℝ) : let S := (linePiece x y).map (atInfinity fun z => z * Complex.I)
    S.finish = pt (y * Complex.I) ∧ ∀ p ∈ S.trace, ∃ s ∈ uIcc x y, p = pt (s * Complex.I) := by
  have hg := N79_1Rul.cont_timesI
  refine ⟨?_, ?_⟩
  · exact (N79_1Rul.line_spec x y).2.1
  · rw [N61_3Fin.map_trace hg.continuousOn, N62_7Fin.Slit.line_trace]
    rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    exact ⟨s, hs, rfl⟩

theorem arm_left (hC : C.start = I.start false) {z : ℂ} (hz : pt z ∈ (I.pieces C true).1.trace) :
    (∃ s ∈ uIcc I.force I.driver, z = s * Complex.I) ∨ ∃ u ∈ Icc (0 : ℝ) 1, z = value (C.run u) := by
  obtain ⟨h1, h2⟩ := seg_facts I.force I.driver
  have h3 : (I.pieces C true).1 = ((linePiece I.force I.driver).map (atInfinity fun z => z * Complex.I)).join C := by
    unfold AnnularCut.pieces; rfl
  rw [h3, N53_2Fin.trace_join_on (h1.trans hC.symm)] at hz
  rcases hz with h | ⟨u, hu, h⟩
  · obtain ⟨s, hs, h⟩ := h2 _ h
    exact Or.inl ⟨s, hs, OnePoint.coe_injective h⟩
  · exact Or.inr ⟨u, hu, (congrArg value h).symm⟩

theorem arm_right (hC : C.start = I.start false) (hfin : ∀ u ∈ Icc (0 : ℝ) 1, pt (value (C.run u)) = C.run u) {z : ℂ}
    (hz : pt z ∈ (I.pieces C true).2.trace) :
    (∃ s ∈ uIcc I.force (I.driver + fullTurn), z = s * Complex.I) ∨ ∃ u ∈ Icc (0 : ℝ) 1, z = value (C.run u) + 2 * π * Complex.I := by
  obtain ⟨h1, h2⟩ := seg_facts I.force (I.driver + fullTurn)
  have h3 : (I.pieces C true).2 = ((linePiece I.force (I.driver + fullTurn)).map (atInfinity fun z => z * Complex.I)).join
      (AnnularCut.liftShift C 1) := by
    unfold AnnularCut.pieces; rfl
  have h4 : (AnnularCut.liftShift C 1).start = pt (((I.driver + fullTurn : ℝ) : ℂ) * Complex.I) := by
    show (C.map _).start = _
    rw [N53_2Fin.start_map_on (N79_1Rul.cont_deck 1).continuousOn, hC]
    show pt (deck 1 (I.driver * Complex.I)) = _
    unfold deck; congr 1; push_cast; ring
  rw [h3, N53_2Fin.trace_join_on (h1.trans h4.symm), N79_1Rul.shift_trace] at hz
  rcases hz with h | ⟨_, ⟨u, hu, rfl⟩, h⟩
  · obtain ⟨s, hs, h⟩ := h2 _ h
    exact Or.inl ⟨s, hs, OnePoint.coe_injective h⟩
  · refine Or.inr ⟨u, hu, ?_⟩
    rw [← hfin u hu] at h
    have h5 : deck 1 (value (C.run u)) = z := OnePoint.coe_injective h
    rw [← h5]; unfold deck fullTurn; push_cast; ring

theorem strip_near (hm : 0 < J.modulus) (y : ℝ) : (𝓝[J.openStrip] ((y : ℂ) * Complex.I)).NeBot := by
  refine mem_closure_iff_nhdsWithin_neBot.1 ?_
  have h : J.openStrip = Complex.re ⁻¹' Ioo 0 J.modulus := rfl
  rw [h, Complex.closure_preimage_re, closure_Ioo hm.ne]
  show ((y : ℂ) * Complex.I).re ∈ Icc 0 J.modulus
  simpa using hm.le

section
variable (hI : I.marked) (he : e.generated) (hst : I.stub = e.prefixTo I.time) (S : StripC I e Θ θ)
  (hJ : J.marked) (S' : StripC J e Θ' θ') {t : ℝ≥0} (ht : J.time = I.time + t)
include hI he hst S hJ S' ht

/-- **The map of the new strip into the old one.** -/
theorem glue (hθ : θ I.driver = e.w I.time) (hC : Piece I e C σ) (h1 : σ 1 = t) (hθ' : θ' J.driver = (e.inward I.time).W t)
    {Φ : ℂ → ℂ} (hc : ContinuousOn Φ J.openStrip) (hΦ : ∀ w ∈ J.openStrip, Φ w ∈ I.openStrip ∧ I.logPoint (Φ w) = J.logPoint w)
    (hd : Tendsto Φ (𝓝[J.openStrip] (J.driver * Complex.I)) (𝓝 (value C.finish))) :
    ∀ w ∈ J.openStrip, N23_1.radialCoverInv (e.inward I.time).W t (Θ' w) = Θ (Φ w) := by
  have hm := hI.2.2.2.1
  have hm' := hJ.2.2.2.1
  have hA := N28_1Fin.inward_allGen he I.time
  obtain ⟨k1, -, -, -, -, k6, -⟩ := N23_1.radialCoverInv_spec hA.cont (hA.gen0 t)
  have hO : J.openStrip ⊆ {w | w.re ∈ Ico 0 J.modulus} := fun w hw => Ioo_subset_Ico_self hw
  have hO' : I.openStrip ⊆ {w | w.re ∈ Ico 0 I.modulus} := fun w hw => Ioo_subset_Ico_self hw
  have hstep := ((he (I.time + t)).2.2.2 I.time (by simp)).2.2.2 t le_rfl
  set f : ℂ → ℂ := fun w => N23_1.radialCoverInv (e.inward I.time).W t (Θ' w) - Θ (Φ w) with hf
  have hcf : ContinuousOn f J.openStrip :=
    (k1.comp (S'.cont.mono hO) fun w hw => S'.im w (hO hw)).sub (S.cont.comp hc fun w hw => hO' (hΦ w hw).1)
  have hn : ∀ w ∈ J.openStrip, ∃ n : ℤ, f w = ((n * (2 * π) : ℝ) : ℂ) := fun w hw => by
    have a1 : E Θ' w ∈ D := (E_mem S' (hO hw)).2 hw.1
    have a2 : Same I e (radialInv (e.inward I.time).W t (E Θ' w)) (Φ w) := by
      refine ⟨RadSew.radialInv_mem_closure hA.cont (hA.gen0 t).1 (subset_closure a1), hO' (hΦ w hw).1, ?_⟩
      have a3 := hstep.2.2 _ (subset_closure a1)
      rw [← ht] at a3
      exact a3.symm.trans ((S'.read w (hO hw)).trans (hΦ w hw).2.symm)
    have a4 := (key hI he hst S a2).2 ((key hI he hst S a2).1.2 (hΦ w hw).1.1)
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 ((k6 _ (S'.im w (hO hw))).trans a4)
    refine ⟨n, mul_left_cancel₀ Complex.I_ne_zero ?_⟩
    rw [hf, mul_sub, hn]; push_cast; ring
  have : (𝓝[J.openStrip] ((J.driver : ℂ) * Complex.I)).NeBot := strip_near hm' _
  have h01 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hlim : Tendsto f (𝓝[J.openStrip] ((J.driver : ℂ) * Complex.I)) (𝓝 0) := by
    have b1 : Tendsto (fun w => N23_1.radialCoverInv (e.inward I.time).W t (Θ' w)) (𝓝[J.openStrip] ((J.driver : ℂ) * Complex.I))
        (𝓝 (N23_1.radialCoverTip (e.inward I.time).W t)) := by
      have b2 : ((J.driver : ℂ) * Complex.I).re ∈ Ico 0 J.modulus := by simpa using hm'
      have b3 := ((k1.comp S'.cont fun w hw => S'.im w hw) _ b2).mono hO
      have b4 := b3.tendsto
      simp only [Function.comp_apply, S'.edge, hθ'] at b4
      exact b4
    have b5 : Tendsto (fun w => Θ (Φ w)) (𝓝[J.openStrip] ((J.driver : ℂ) * Complex.I)) (𝓝 (Θ (value C.finish))) := by
      have b6 : (value C.finish).re ∈ Ico 0 I.modulus := (hC.mem hm h01).1
      exact (S.cont _ b6).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hd, eventually_nhdsWithin_of_forall fun w hw => hO' (hΦ w hw).1⟩)
    have b7 := hC.lift_eq hI he hst S hθ h01
    rw [h1, Real.toNNReal_coe] at b7
    have b8 := b1.sub b5
    rwa [b7, show C.run 1 = C.finish from rfl, sub_self] at b8
  intro w hw
  have hre : Tendsto (fun w => (f w).re) (𝓝[J.openStrip] ((J.driver : ℂ) * Complex.I)) (𝓝 0) := by
    have := (Complex.continuous_re.tendsto 0).comp hlim
    rwa [Complex.zero_re] at this
  have hconst : ∀ w' ∈ J.openStrip, (f w').re = (f w).re := fun w' hw' =>
    N79_Arms.const_turns (f := fun w => (f w).re) (N79_2.convex_strip J.modulus).isPreconnected (Complex.continuous_re.comp_continuousOn hcf)
      (fun x hx => by obtain ⟨n, h⟩ := hn x hx; exact ⟨n, by rw [h, Complex.ofReal_re]⟩) hw' hw
  have h0 : (f w).re = 0 := tendsto_nhds_unique (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun w' hw' => (hconst w' hw').symm)) hre
  obtain ⟨n, h⟩ := hn w hw
  rw [h, Complex.ofReal_re] at h0
  rw [h0, Complex.ofReal_zero] at h
  exact sub_eq_zero.1 h

omit hI hst ht in
/-- The reading of an edge point with a limit in the left side. -/
theorem read_edge {Φ : ℂ → ℂ} (hΦ : ∀ w ∈ J.openStrip, Φ w ∈ I.openStrip)
    (hg : ∀ w ∈ J.openStrip, N23_1.radialCoverInv (e.inward I.time).W t (Θ' w) = Θ (Φ w)) {y : ℝ} {z : ℂ} (hz : z.re ∈ Ico 0 I.modulus)
    (hl : Tendsto Φ (𝓝[J.openStrip] (y * Complex.I)) (𝓝 z)) : N23_1.radialCoverInv (e.inward I.time).W t (θ' y) = Θ z := by
  have hA := N28_1Fin.inward_allGen he I.time
  have k1 := (N23_1.radialCoverInv_spec hA.cont (hA.gen0 t)).1
  have hO : J.openStrip ⊆ {w | w.re ∈ Ico 0 J.modulus} := fun w hw => Ioo_subset_Ico_self hw
  have : (𝓝[J.openStrip] ((y : ℂ) * Complex.I)).NeBot := strip_near hJ.2.2.2.1 _
  have b2 : ((y : ℂ) * Complex.I).re ∈ Ico 0 J.modulus := by simpa using hJ.2.2.2.1
  have b4 := (((k1.comp S'.cont fun w hw => S'.im w hw) _ b2).mono hO).tendsto
  simp only [Function.comp_apply, S'.edge] at b4
  refine tendsto_nhds_unique b4 (Tendsto.congr' (eventually_nhdsWithin_of_forall fun w hw => (hg w hw).symm) ?_)
  exact (S.cont _ hz).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hl, eventually_nhdsWithin_of_forall fun w hw => Ioo_subset_Ico_self (hΦ w hw)⟩)

end

end IGBlueprint.Lib.N80_3Fin.Grw
