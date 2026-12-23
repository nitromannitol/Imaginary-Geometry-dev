import IGBlueprint.Lib.N72_3FinRooExt

/-!
# Node 72.3: the domain of the past in the logarithmic plane (existence)

`exists_ex`: the lift of an inward path gives the chart `Ec` of the domain of the past and the later path `cv r`. `ec_rim`: at a collision the piece `[j-1, j]` of the
boundary lies on the copy `j` of the past.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N72_3Fin.Roo

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1 (radialCoverTip radialCoverInv radialCoverTip_exp radialCoverTip_im_nonneg)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N45_1Fin (drv chart spast drives_pre)
open IGBlueprint.Lib.N56_4Fin (Dr)

variable {d : InwardLift} {w : ℝ → ℝ} (R : Dr d w) (hb : ∀ s, Bornology.IsBounded (d.regionAt s)) (τ : ℝ)
include R hb

/-- **One boundary value along a half disk.** -/
theorem ec_acc (φ : ℂ → ℂ) (ε : ℝ) (u : ℂ) (hε : 0 < ε) (hc : ContinuousOn φ (H ∩ ball 0 ε)) (hm : MapsTo φ (H ∩ ball 0 ε) (Ec d w τ '' H))
    (hu : Tendsto φ (𝓝[H] 0) (𝓝 u)) :
    ∃ v ∈ Hc, Ec d w τ v = u ∧ ∃ g : ℂ → ℂ, (∀ z ∈ H ∩ ball 0 ε, g z ∈ H ∧ Ec d w τ (g z) = φ z) ∧ Tendsto g (𝓝[H] 0) (𝓝 v) := by
  have C := chart R.drv.1 τ
  have hp : Continuous fun v : ℂ => pt (Complex.exp v) := OnePoint.continuous_coe.comp Complex.continuous_exp
  set U : Region := onSphere (win (d.regionAt τ))
  set ψ : ℂ → Sph := fun z => pt (Complex.exp (φ z)) with hψ
  have h1 : ContinuousOn ψ (H ∩ ball 0 ε) := hp.comp_continuousOn hc
  have hEU : ∀ z ∈ H, pt (Complex.exp (Ec d w τ z)) ∈ U := fun z hz => by
    rw [ec_exp R hb τ (H_sub hz)]
    exact C.ext.1.2.2.1.mapsTo ⟨_, an_D.2 hz, rfl⟩
  have h2 : MapsTo ψ (H ∩ ball 0 ε) U := fun z hz => by
    obtain ⟨z', hz', e⟩ := hm hz
    show pt (Complex.exp (φ z)) ∈ U
    rw [← e]; exact hEU z' hz'
  have h3 : Tendsto ψ (𝓝[H] 0) (𝓝 (pt (Complex.exp u))) := (hp.tendsto u).comp hu
  -- the preimages in the disk
  obtain ⟨v, hv, hfv, hlim⟩ : ∃ v ∈ closure D, d.f τ (pt v) = pt (Complex.exp u) ∧ Tendsto (InverseOn (d.f τ) disc ∘ ψ) (𝓝[H] 0) (𝓝 (pt v)) := by
    by_cases hU : pt (Complex.exp u) ∈ U
    · have h4 := N56_2Fin.inv_cont C.ext _ hU
      obtain ⟨⟨v, hv, e⟩, h5⟩ := N56_2Fin.inv_mem C.ext hU
      refine ⟨v, subset_closure hv, by rw [← h5, ← e], ?_⟩
      rw [show pt v = _ from e]
      refine h4.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h3, ?_⟩)
      filter_upwards [inter_mem_nhdsWithin H (ball_mem_nhds (0:ℂ) hε)] with z hz using h2 hz
    · obtain ⟨_, ⟨v, hv, rfl⟩, h4, h5⟩ := N56_2Fin.accessStep _ _ _ ψ ε hε C.ext h1 h2 h3 hU
      refine ⟨v, ?_, h4, h5⟩
      rw [N45_1Fin.mem_cl_D]
      have : v ∈ Metric.sphere (0:ℂ) 1 := hv
      rw [mem_sphere_zero_iff_norm] at this; exact this.le
  obtain ⟨z₀, hz₀, hAz, hEz⟩ := ec_over R hb τ hv hfv
  -- the points of the half-plane
  have h6 : ∀ z ∈ H ∩ ball 0 ε, ∃ z' ∈ H, Ec d w τ z' = φ z := fun z hz => hm hz
  choose! g hg1 hg2 using h6
  refine ⟨z₀, hz₀, hEz, g, fun z hz => ⟨hg1 z hz, hg2 z hz⟩, ?_⟩
  have h7 : Tendsto (fun z => An (w τ) (g z)) (𝓝[H] 0) (𝓝 (An (w τ) z₀)) := by
    rw [hAz]
    have h8 : Tendsto (fun z => value ((InverseOn (d.f τ) disc ∘ ψ) z)) (𝓝[H] 0) (𝓝 v) :=
      (N74_1Full.continuousAt_value' v).tendsto.comp hlim
    refine h8.congr' ?_
    filter_upwards [inter_mem_nhdsWithin H (ball_mem_nhds (0:ℂ) hε)] with z hz
    have h9 := ec_exp R hb τ (H_sub (hg1 z hz))
    rw [hg2 z hz] at h9
    obtain ⟨a1, a2⟩ := N56_2Fin.inv_mem C.ext (h2 hz)
    have a3 : InverseOn (d.f τ) disc (ψ z) = pt (An (w τ) (g z)) :=
      C.ext.1.2.2.1.injOn a1 ⟨_, an_D.2 (hg1 z hz), rfl⟩ (a2.trans h9)
    show value (InverseOn (d.f τ) disc (ψ z)) = _
    rw [a3]; rfl
  obtain ⟨z', h8, h9⟩ := an_back h7
  have h10 : ∀ᶠ z in 𝓝[H] (0:ℂ), z' z ∈ Hc := by
    filter_upwards [h9, inter_mem_nhdsWithin H (ball_mem_nhds (0:ℂ) hε)] with z a1 a2
    rw [← an_cl (θ := w τ), a1]; exact an_cl.2 (H_sub (hg1 z a2))
  have h11 : Tendsto (fun z => Ec d w τ (z' z)) (𝓝[H] 0) (𝓝 u) := by
    rw [← hEz]
    exact (ec_cont R hb τ z₀ hz₀).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h8, h10⟩)
  have h12 : Tendsto (fun z => Ec d w τ (z' z) - φ z) (𝓝[H] 0) (𝓝 0) := by simpa using h11.sub hu
  refine h8.congr' ?_
  filter_upwards [h9, inter_mem_nhdsWithin H (ball_mem_nhds (0:ℂ) hε), h12.eventually (ball_mem_nhds (0:ℂ) one_pos)] with z a1 a2 a3
  obtain ⟨n, hn⟩ := an_inj a1
  have a4 : Ec d w τ (z' z) = deck n (φ z) := by rw [hn, ec_per, hg2 z a2]
  rw [a4, dist_zero_right] at a3
  have a5 : ‖deck n (φ z) - φ z‖ = 2 * π * |(n : ℝ)| := by
    unfold deck fullTurn
    rw [add_sub_cancel_left, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_intCast, Real.norm_of_nonneg (by positivity)]
  rw [a5] at a3
  have a6 : n = 0 := by
    by_contra h
    have : (1:ℝ) ≤ |(n:ℝ)| := by exact_mod_cast Int.one_le_abs h
    nlinarith [Real.pi_gt_three]
  rw [hn, a6]; simp

/-- **The chart and the later path.** -/
theorem exists_ex {r : Radial} {n : ℤ} (hr : r.W = fun t => drv w τ t + fullTurn * n) (hl : Tendsto r.tip atTop (𝓝 0)) :
    Ex d τ (Ec d w τ) (cv r) := by
  have C := chart R.drv.1 τ
  have hP := drives_pre R.drv
  have hA := hP.allGen τ
  have hp := Real.two_pi_pos
  have hft : ((fullTurn : ℝ) : ℂ) = 2 * π := by unfold fullTurn; push_cast; ring
  have h3 : (2 * π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have hy : ∀ t, w τ + 2 * π * cv r t = radialCoverTip (drv w τ) t := fun t => by
    unfold cv
    rw [hr, tip_turn _ _ hA.cont _ (hA.gen0 t), hft]
    show (w τ : ℂ) + 2 * π * ((_ - ((w (τ + (0:ℝ≥0)) + fullTurn * n : ℝ) : ℂ)) / _) = _
    rw [NNReal.coe_zero, add_zero]
    push_cast; rw [hft]; field_simp; ring
  have hyc : ∀ t, cv r t = (radialCoverTip (drv w τ) t - w τ) / (2 * π) := fun t => by rw [← hy t]; field_simp; ring
  have hyi : ∀ t, (cv r t).im = (radialCoverTip (drv w τ) t).im / (2 * π) := fun t => by
    rw [hyc, show (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; ring, Complex.div_ofReal_im]; simp
  have hc : Continuous (radialCoverTip (drv w τ)) := N23_1Fin.continuous_coverTip hA
  refine ⟨ec_cont R hb τ, ec_diff R τ, fun z hz z' hz' h => ec_inj R hb τ hz hz' h, ec_per τ, ?_, ?_, fun t => ?_, fun t => ?_, ?_, ?_, ec_acc R hb τ, ?_, ?_⟩
  · have : cv r = fun t => (radialCoverTip (drv w τ) t - w τ) / (2 * π) := funext hyc
    rw [this]; fun_prop
  · rw [hyc, N23_1.radialCoverTip_zero hA.cont (hA.gen0 0)]
    show ((w (τ + (0:ℝ≥0)) : ℂ) - _) / _ = 0
    simp
  · show 0 ≤ (cv r t).im
    rw [hyi]; exact div_nonneg (radialCoverTip_im_nonneg hA.cont (hA.gen0 t)) hp.le
  · show N45_1Fin.lift _ _ _ = _
    rw [hy, ← hP.lift_tip R.drv.1 τ t]
    have h1 := (R.drv.2.2 (τ + t)).2.1
    rw [N45_1Fin.impression_eq] at h1
    rw [h1]; show d.L _ = _; rw [R.phys]
  · intro z hz j t ht h
    have h1 := (mem_spast τ R.val ht h)
    rw [ec_exp R hb τ (H_sub hz)] at h1
    obtain ⟨x, -, e⟩ := ec_dom R τ
    have h2 : d.f τ (pt (An (w τ) z)) ∈ onSphere (win (d.regionAt τ)) := C.ext.1.2.2.1.mapsTo ⟨_, an_D.2 hz, rfl⟩
    rw [e] at h2
    exact connectedComponentIn_subset _ _ h2 h1
  · intro G hG hGP ⟨g, hg, ⟨z, hz, e⟩⟩ g' hg'
    obtain ⟨x, -, hU⟩ := ec_dom R τ
    have hexp : ContinuousOn (fun v : ℂ => pt (Complex.exp v)) G := (OnePoint.continuous_coe.comp Complex.continuous_exp).continuousOn
    have h1 : (fun v : ℂ => pt (Complex.exp v)) '' G ⊆ (spast d τ)ᶜ := by
      rintro _ ⟨v, hv, rfl⟩ (h | ⟨_, ⟨t, ht, rfl⟩, h⟩)
      · exact OnePoint.coe_ne_infty _ h
      · have h := OnePoint.coe_injective h
        rw [← (R.val.2.2.2.2.1 t).1] at h
        obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
        refine hGP v hv (-m) t ht ?_
        rw [hm]; unfold deck fullTurn; push_cast; ring
    have h2 : pt (Complex.exp g) ∈ onSphere (win (d.regionAt τ)) := by
      rw [← e, ec_exp R hb τ (H_sub hz)]; exact C.ext.1.2.2.1.mapsTo ⟨_, an_D.2 hz, rfl⟩
    rw [hU] at h2
    have h4 := (hG.image _ hexp).subset_connectedComponentIn ⟨g, hg, rfl⟩ h1 ⟨g', hg', rfl⟩
    rw [← connectedComponentIn_eq h2, ← hU] at h4
    obtain ⟨_, ⟨ζ, hζ, rfl⟩, h5⟩ := C.ext.1.2.2.1.surjOn h4
    obtain ⟨z', h6, h7, h8⟩ := ec_over R hb τ (subset_closure hζ) h5
    exact ⟨z', an_D.1 (h7 ▸ hζ), h8⟩
  · have h1 : ∀ t, ‖r.tip t‖ = Real.exp (-(radialCoverTip (drv w τ) t).im) := fun t => by
      show ‖radialTip r.W t‖ = _
      rw [hr, N45_1Fin.radialTip_turn, ← radialCoverTip_exp hA.cont (hA.gen0 t), Complex.norm_exp]; simp
    have h2 : Tendsto (fun t => (radialCoverTip (drv w τ) t).im) atTop atTop := by
      have h4 : Tendsto (fun t => ‖r.tip t‖) atTop (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨by simpa using hl.norm, Eventually.of_forall fun t => ?_⟩
        rw [mem_Ioi, h1]; exact Real.exp_pos _
      have h5 := tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp h4)
      refine h5.congr fun t => ?_
      show -Real.log ‖r.tip t‖ = _
      rw [h1, Real.log_exp, neg_neg]
    simp_rw [hyi]
    exact h2.atTop_div_const hp
  · intro M
    -- away from the center the chart is away from zero
    set S : Set ℂ := {v | v ∈ closure D ∧ Real.exp (-(2 * π * M)) ≤ ‖v‖}
    have hS : IsCompact S := by
      have : S = closure D ∩ {v | Real.exp (-(2 * π * M)) ≤ ‖v‖} := rfl
      rw [this]
      refine IsCompact.inter_right ?_ (isClosed_le continuous_const continuous_norm)
      rw [N74_1Full.closure_D]; exact isCompact_closedBall _ _
    have hSf : ∀ v ∈ S, ∃ u ≠ (0:ℂ), d.f τ (pt v) = pt u := fun v hv => by
      have h1 : d.f τ (pt v) ≠ pole := N45_1Fin.fin_cl R.val R.drv.1 hb τ hv.1
      obtain ⟨u, hu⟩ := OnePoint.ne_infty_iff_exists.1 h1
      refine ⟨u, ?_, hu.symm⟩
      rintro rfl
      have h2 : v ∈ D := (C.in_iff hv.1 hu.symm).1 C.zero_mem
      have h4 : v = 0 := N34_5Fin.chart_inj C.norm h2 N45_1Fin.zero_D (by
        rw [C.at_zero]; show value (d.f τ (pt v)) = 0; rw [← hu]; rfl)
      have h5 := hv.2; rw [h4, norm_zero] at h5
      exact absurd h5 (not_le.2 (Real.exp_pos _))
    have hcv : ContinuousOn (fun v => ‖localCoord (d.f τ) v‖) S := fun v hv =>
      ((C.cont_val hv.1 (N45_1Fin.fin_cl R.val R.drv.1 hb τ hv.1)).norm).mono fun _ h => h.1
    obtain ⟨c, hc0, hc1⟩ : ∃ c > 0, ∀ v ∈ S, c ≤ ‖localCoord (d.f τ) v‖ := by
      rcases S.eq_empty_or_nonempty with h | h
      · exact ⟨1, one_pos, fun v hv => absurd hv (h ▸ notMem_empty v)⟩
      · obtain ⟨v, hv, h1⟩ := hS.exists_isMinOn h hcv
        obtain ⟨u, hu, h2⟩ := hSf v hv
        refine ⟨_, ?_, fun v' hv' => h1 hv'⟩
        show 0 < ‖value (d.f τ (pt v))‖
        rw [h2]; exact norm_pos_iff.2 hu
    refine ⟨Real.log c, fun z hz h => ?_⟩
    by_contra hn
    push Not at hn
    have h1 : An (w τ) z ∈ S := ⟨an_cl.2 hz, by rw [an_norm]; exact Real.exp_le_exp.2 (by nlinarith)⟩
    have h2 := hc1 _ h1
    have h4 : localCoord (d.f τ) (An (w τ) z) = Complex.exp (Ec d w τ z) := by
      show value (d.f τ (pt _)) = _; rw [← ec_exp R hb τ hz]; rfl
    rw [h4, Complex.norm_exp] at h2
    have := (Real.lt_log_iff_exp_lt hc0).1 h
    linarith

omit R hb in
theorem proper_L (hd : d.valid) : IsProperMap d.L := by
  have h := N56_1Fin.re_ends hd
  rw [isProperMap_iff_tendsto_cocompact]
  refine ⟨hd.2.2.2.1, ?_⟩
  have h1 : Tendsto (fun s => ‖d.L s‖) (cocompact ℝ) atTop := by
    rw [cocompact_eq_atBot_atTop]
    refine Tendsto.sup ?_ ?_
    · exact tendsto_atTop_mono (fun s => (le_abs_self _).trans (Complex.abs_re_le_norm _)) h.1
    · exact tendsto_atTop_mono (fun s => (neg_le_abs _).trans (Complex.abs_re_le_norm _)) (tendsto_neg_atBot_atTop.comp h.2)
  rw [← Metric.cobounded_eq_cocompact (α := ℂ)]; exact tendsto_norm_atTop_iff_cobounded.1 h1

/-- **The boundary at a collision**: the piece `[j-1, j]` is on the copy `j` of the past. -/
theorem ec_rim {v : ℝ → ℝ} (hv : Continuous v) (hT : Dense {s | d.test s (w s) (v s)}) (hg : w τ - v τ = fullTurn) (x : ℝ) (j : ℤ)
    (hx : x ∈ Icc ((j:ℝ)-1) j) : ∃ t ≤ τ, Ec d w τ x = deck j (d.L t) := by
  have hP := drives_pre R.drv
  have hp := Real.two_pi_pos
  have hft : fullTurn = 2 * π := rfl
  set θ : ℝ := w τ + 2 * π * x with hθ
  set S := {s | d.test s (w s) (v s)} with hS
  have hne : (𝓝[Ioi τ ∩ S] τ).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 ?_
    have h1 : closure (Ioi τ) ⊆ closure (Ioi τ ∩ S) := closure_minimal (hT.open_subset_closure_inter isOpen_Ioi) isClosed_closure
    exact h1 (by rw [closure_Ioi]; exact self_mem_Ici)
  set F := 𝓝[Ioi τ ∩ S] τ with hF
  have hs1 : ∀ᶠ s in F, τ < s ∧ s ∈ S := self_mem_nhdsWithin
  -- the moved point
  set θ' : ℝ → ℝ := fun s => θ + (v s - v τ) with hθ'
  have h1 : Tendsto θ' F (𝓝 θ) := by
    have : Tendsto (fun s => θ + (v s - v τ)) (𝓝 τ) (𝓝 (θ + (v τ - v τ))) := (by fun_prop : Continuous fun s => θ + (v s - v τ)).tendsto τ
    rw [sub_self, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun s => N45_1Fin.st w τ s (θ' s) - (θ' s : ℂ)) F (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨δ, hδ, h3⟩ := N45_1Fin.st_near hP τ (half_pos hε)
    filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (show τ - δ < τ by linarith) (show τ < τ + δ by linarith)), hs1] with s hs hs'
    rw [dist_zero_right]
    have h4 := (h3 τ s hs'.1.le (by simpa using hδ) (abs_lt.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩)).1 (θ' s) (by simp)
    exact h4.trans_lt (half_lt_self hε)
  have h3 : Tendsto (fun s => N45_1Fin.st w τ s (θ' s)) F (𝓝 (θ : ℂ)) := by
    have := h2.add ((Complex.continuous_ofReal.tendsto θ).comp h1)
    simpa using this
  have hlift : Ec d w τ x = N45_1Fin.lift (d.f τ) τ (θ : ℂ) := by
    unfold Ec; congr 1; rw [hθ]; push_cast; ring
  have h4 : Tendsto (fun s => d.impression s (θ' s)) F (𝓝 (Ec d w τ x)) := by
    rw [hlift]
    have hc := (chart R.drv.1 τ).lift_cont (θ : ℂ) ⟨by simp, N45_1Fin.fin_cl R.val R.drv.1 hb τ (N45_1Fin.exp_cl (by simp))⟩
    have h5 : ∀ s, 0 ≤ (N45_1Fin.st w τ s (θ' s)).im := fun s => N45_1Fin.st_im hP τ s (by simp)
    have h6 := hc.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h3, Eventually.of_forall fun s =>
      ⟨h5 s, N45_1Fin.fin_cl R.val R.drv.1 hb τ (N45_1Fin.exp_cl (h5 s))⟩⟩)
    refine h6.congr' ?_
    filter_upwards [hs1] with s hs
    rw [N45_1Fin.impression_eq, N45_1Fin.lift_st hP R.val R.drv.1 hb hs.1.le (by simp)]; rfl
  have h5 : ∀ᶠ s in F, ∃ t ≤ s, d.impression s (θ' s) = deck j (d.L t) := by
    filter_upwards [hs1] with s hs
    have h6 : θ' s ∈ N45_1Fin.turnIcc (v s) j := by
      constructor <;> rw [hθ', hθ] <;> beta_reduce <;> rw [hft] at hg ⊢ <;> nlinarith [hx.1, hx.2]
    obtain ⟨_, ⟨t, ht, rfl⟩, e⟩ := N45_1Fin.test_copy (w := w) hs.2 h6
    rw [mem_Iic, R.phys] at ht
    exact ⟨t, ht, e.symm⟩
  have hpr := proper_L R.val
  have hdc : Continuous (deck (-j)) := by unfold deck; fun_prop
  set u := deck (-j) (Ec d w τ x) with hu
  have hback : ∀ z, deck (-j) (deck j z) = z := fun z => by unfold deck; push_cast; ring
  have hback' : ∀ z, deck j (deck (-j) z) = z := fun z => by unfold deck; push_cast; ring
  have h6 : ∀ δ > 0, ∃ t ≤ τ + δ, d.L t = u := fun δ hδ => by
    have hcl : IsClosed (d.L '' Iic (τ + δ)) := hpr.isClosedMap _ isClosed_Iic
    have h7 : Tendsto (fun s => deck (-j) (d.impression s (θ' s))) F (𝓝 u) := (hdc.tendsto _).comp h4
    obtain ⟨t, ht, e⟩ := hcl.mem_of_tendsto h7 (by
      filter_upwards [h5, nhdsWithin_le_nhds (Iio_mem_nhds (show τ < τ + δ by linarith))] with s ⟨t, ht, e⟩ hs
      have hs : s < τ + δ := hs
      exact ⟨t, mem_Iic.2 (by linarith), by rw [e, hback]⟩)
    exact ⟨t, ht, e⟩
  have hK : IsCompact (d.L ⁻¹' {u}) := hpr.isCompact_preimage isCompact_singleton
  obtain ⟨t1, -, e1⟩ := h6 1 one_pos
  obtain ⟨t0, ht0, hmin⟩ := hK.exists_isMinOn ⟨t1, e1⟩ continuousOn_id
  refine ⟨t0, le_of_forall_pos_le_add fun δ hδ => ?_, ?_⟩
  · obtain ⟨t, ht, e⟩ := h6 δ hδ
    exact (hmin (show t ∈ d.L ⁻¹' {u} from e)).trans ht
  · rw [show d.L t0 = u from ht0, hu, hback']

end IGBlueprint.Lib.N72_3Fin.Roo
