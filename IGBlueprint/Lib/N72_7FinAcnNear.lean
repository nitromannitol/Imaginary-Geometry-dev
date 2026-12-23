import IGBlueprint.Lib.N72_7FinAcnNea

/-!
# Node 72.7: `AbsNear`

`absNear`: near the end of the chord the walk from the target is the walk with constant data in each field with the same restriction. Both begin with the curve which node 4.1
reads from the field in the half disc.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Acn

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_2Fin IGBlueprint.Lib.N6_3Nest
open IGBlueprint.Lib.N72_3Fin (Fit T)

variable {ρ τ k : ℝ}

/-- The argument in `Reads` is `ea`. -/
theorem arg_unique (h0 : 0 < ρ) (h1 : ρ < 1) (hτ : Gt ρ τ) {b : ℂ → ℝ} (hb : Lift H (localCoord (kh ρ τ)) b)
    (h : Tendsto b (𝓝[H] ((0 : ℝ) : ℂ)) (𝓝 0)) : EqOn b (ea ρ τ) (H ∩ ball 0 (1/2)) := by
  set U : Set ℂ := H ∩ ball 0 (1/2) with hU
  have hH : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  have hUo : IsOpen U := hH.inter isOpen_ball
  have hUc : Convex ℝ U := (convex_halfSpace_im_gt 0).inter (convex_ball 0 (1/2))
  have l1 : Lift U (et ρ τ) b := lift_congr hUo (lift_mono hb inter_subset_left) fun z hz => kh_coord (le_of_lt hz.1) (mem_ball_zero_iff.1 hz.2)
  have l2 := lift_mono (ea_lift h0 h1 hτ) (inter_subset_right : U ⊆ _)
  have hc : ∀ z ∈ U, ∀ z' ∈ U, b z - ea ρ τ z = b z' - ea ρ τ z' := fun z hz z' hz' =>
    N4_1Gap.lifts_sub_const hUc.isPreconnected l1.1 l2.1 (v := deriv (et ρ τ)) (fun t ht => ⟨l1.2 t ht, l2.2 t ht⟩) hz hz'
  have h2 : Tendsto (ea ρ τ) (𝓝[U] (0 : ℂ)) (𝓝 0) := by
    have := ((ea_lift h0 h1 hτ).1.continuousAt (isOpen_ball.mem_nhds (mem_ball_self (by norm_num)))).tendsto
    have e : ea ρ τ 0 = 0 := by simpa using ea_real h0 h1 hτ (x := 0) (by norm_num)
    rw [e] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h3 : Tendsto b (𝓝[U] (0 : ℂ)) (𝓝 0) := by
    rw [Complex.ofReal_zero] at h
    exact h.mono_left (nhdsWithin_mono _ inter_subset_left)
  have hne : (𝓝[U] (0 : ℂ)).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 (Metric.mem_closure_iff.2 fun ε hε => ?_)
    have hp : 0 < min (ε / 2) (1/4) := lt_min (by linarith) (by norm_num)
    have hn : ‖((min (ε / 2) (1/4) : ℝ) : ℂ) * Complex.I‖ = min (ε / 2) (1/4) := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hp.le]
    refine ⟨((min (ε / 2) (1/4) : ℝ) : ℂ) * Complex.I, ⟨?_, ?_⟩, ?_⟩
    · show 0 < (((min (ε / 2) (1/4) : ℝ) : ℂ) * Complex.I).im
      rw [Complex.im_ofReal_mul, Complex.I_im, mul_one]; exact hp
    · rw [mem_ball_zero_iff, hn]; exact (min_le_right _ _).trans_lt (by norm_num)
    · rw [dist_zero_left, hn]; exact (min_le_left _ _).trans_lt (by linarith)
  intro z hz
  have h4 : Tendsto (fun z' => b z' - ea ρ τ z') (𝓝[U] (0 : ℂ)) (𝓝 (b z - ea ρ τ z)) :=
    tendsto_const_nhds.congr' (by filter_upwards [self_mem_nhdsWithin] with z' hz' using hc z hz z' hz')
  have h5 := tendsto_nhds_unique h4 (h3.sub h2)
  linarith

theorem reads_eq (h0 : 0 < ρ) (h1 : ρ < 1) (hτ : Gt ρ τ) {F : Fld cap} {g : HField} (h : Reads k ρ τ F g) : F = rd k ρ τ (centeredOut k g) := by
  obtain ⟨b, hb, hl, rfl⟩ := h
  have he := arg_unique h0 h1 hτ hb (hl 0 ⟨by norm_num, by norm_num⟩)
  unfold rd; rw [ct_eq hτ]
  exact N14_1.pullAdd_congrOn (fun z hz => kh_coord (cap_im hz).le (mem_ball_zero_iff.1 (cap_sub hz)))
    (fun z hz => congrArg (-chi k * ·) (he ⟨cap_im hz, cap_sub hz⟩)) _

/-- `kh` on the half disc. -/
theorem kh_inj (h0 : 0 < ρ) (h1 : ρ < 1) (hτ : Gt ρ τ) {r : ℝ} (hr : r < 1/2) : InjOn (kh ρ τ) (pt '' cdisk r) := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ e
  have ha' := ha.2.trans_lt hr
  have hb' := hb.2.trans_lt hr
  rw [kh_et ha.1 ha', kh_et hb.1 hb'] at e
  exact congrArg pt ((et_sym h0 h1 hτ).inj (mem_ball_zero_iff.2 ha') (mem_ball_zero_iff.2 hb') (OnePoint.coe_injective e))

theorem tr_map {c : Curve} {F : SphereMap} {S : Set Sph} (hc : c.trace ⊆ S) (hF : ContinuousOn F S) : (c.map F).trace = F '' c.trace := by
  unfold Curve.map
  rw [N5_2.trace_ofFun (hF.comp (N17_2Window.continuous_run c).continuousOn fun t ht => hc ⟨t, ht, rfl⟩)]
  exact image_comp F c.run _

/-- **Two curves which begin with the same curve in two coordinates.** -/
theorem follow (h0 : 0 < ρ) (h1 : ρ < 1) (hτ : Gt ρ τ) {Z W X : Curve} (hZ : Z.trace ⊆ pt '' cdisk (1/8)) (hZW : Z.Prefix W)
    (hn : ¬ Z.trace ⊆ pt '' ball 0 (1/8)) (hW0 : W.run 0 = pt 0) (hZX : (Z.map (kh ρ τ)).Prefix X) (hX : X.Simple) {c : ℝ} (hc : c ∈ Ioc (0:ℝ) 1)
    (hXc : (X.part 0 c).trace ⊆ kh ρ τ '' (pt '' ball 0 (1/8) ∩ closure half)) :
    ∃ σ ∈ Ioc (0 : ℝ) 1, (W.part 0 σ).trace ⊆ pt '' ball 0 (1/4) ∧ (W.part 0 σ).map (kh ρ τ) = X.part 0 c := by
  have hcl : pt '' cdisk (1/8) ⊆ closure half := by rintro _ ⟨z, hz, rfl⟩; exact N4_5.pt_mem_closure_half hz.1
  have hK : IsCompact (pt '' cdisk (1/8)) := (isCompact_cdisk _).image OnePoint.continuous_coe
  have hk : ContinuousOn (kh ρ τ) (pt '' cdisk (1/8)) := (kh_cont h0 h1 hτ).mono hcl
  have hi := kh_inj h0 h1 hτ (r := 1/8) (by norm_num)
  have hZ0 : pt 0 ∈ Z.trace := by
    obtain ⟨t, ht, rfl⟩ := hZW
    exact ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [N17_1Fin.part_run W ht ⟨le_rfl, zero_le_one⟩, mul_zero, hW0]⟩
  have hns : ¬ Z.trace.Subsingleton := fun hs => hn fun x hx => ⟨0, mem_ball_self (by norm_num), hs hZ0 hx⟩
  have hcI : c ∈ unitInterval := ⟨hc.1.le, hc.2⟩
  rcases N69_4Fin.pre_total ⟨c, hcI, rfl⟩ hZX with h2 | h2
  · obtain ⟨u, hu, e⟩ := h2
    obtain ⟨v, hv, e2, -⟩ := N63_6Fin.img_part hK hZ hk hi hk hi hns hu
    obtain ⟨t, ht, rfl⟩ := hZW
    rw [e] at e2
    have e3 := N1_1.part_part W ht hv
    rw [e3] at e2
    have hvt : t * v ∈ unitInterval := unitInterval.mul_mem ht hv
    refine ⟨t * v, ⟨lt_of_le_of_ne hvt.1 fun h3 => ?_, hvt.2⟩, ?_, e2⟩
    · have h4 := N69_4Fin.nontriv_part hX ⟨le_rfl, zero_le_one⟩ hcI hc.1
      have h5 : (X.part 0 c).trace.Subsingleton := by
        rw [← e2, ← h3]
        have h7 : (W.part 0 0).trace ⊆ {pt 0} := by
          rintro _ ⟨s, hs, rfl⟩
          rw [N17_1Fin.part_run W ⟨le_rfl, zero_le_one⟩ hs, zero_mul]; exact hW0
        rw [tr_map (S := pt '' cdisk (1/8)) (h7.trans (singleton_subset_iff.2 (hZ hZ0))) hk]
        exact (subsingleton_singleton.anti h7).image _
      exact (not_subsingleton_iff.2 h4) h5
    · rw [← e3]
      refine (N72_2Fin.Leg.trace_mono ⟨v, hv, rfl⟩).trans (hZ.trans (image_mono fun z hz => mem_ball_zero_iff.2 (hz.2.trans_lt (by norm_num))))
  · refine absurd (fun x hx => ?_) hn
    have h3 : kh ρ τ x ∈ (Z.map (kh ρ τ)).trace := by
      rw [tr_map hZ hk]; exact ⟨x, hx, rfl⟩
    obtain ⟨y, ⟨⟨z, hz, rfl⟩, hy⟩, e⟩ := hXc (N72_2Fin.Leg.trace_mono h2 h3)
    have hz2 : z ∈ cdisk (1/8) := ⟨by
      rcases N5_3Fin.closed_half_cases hy with h | ⟨w, hw, h⟩
      · exact absurd h (OnePoint.coe_ne_infty _)
      · rw [OnePoint.coe_injective h]; exact hw, (mem_ball_zero_iff.1 hz).le⟩
    rw [← hi ⟨z, hz2, rfl⟩ (hZ hx) e]
    exact ⟨z, hz, rfl⟩

/-- **`AbsNear`.** -/
theorem _root_.IGBlueprint.Lib.N72_7Fin.absNear : AbsNear := by
  intro p hp hc ρ h0 h1
  have h0' : (0:ℝ) < ρ := by exact_mod_cast h0
  have h1' : (ρ:ℝ) < 1 := by exact_mod_cast h1
  obtain ⟨G, hG, hA⟩ := exists_read hp hc
  refine ⟨_, flat_full hp hc hA, Beg p.K (c0 p) ρ G, wide_begin hp.1.1 _ h0' h1' hG, fun w τ hw hC => beg_full hp hc h0' h1' hw hC hG hA,
    fun w τ g hw hC hQ hT g' hg' hR => ?_⟩
  obtain ⟨g1, g2, g3, g4, g5⟩ := hg'
  refine ⟨g1, g2, fun c hc' hX => ?_⟩
  obtain ⟨-, q2⟩ := hQ hC.1
  have e : zc p.K (c0 p) ρ G ((w, τ), g) = G (shift (restrictField cap g') (c0 p)) := by
    rw [reads_eq h0' h1' hC.1 hR]; rfl
  rw [e] at q2
  exact follow h0' h1' hC.1 g3 g4 g5 g2.1 q2 hT.sL hc' hX

end IGBlueprint.Lib.N72_7Fin.Acn
