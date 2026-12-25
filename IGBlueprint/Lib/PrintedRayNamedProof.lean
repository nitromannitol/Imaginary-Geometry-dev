import IGBlueprint.Lib.PrintedRayNamedAux
/-!
# IG IV, two rays with a common arc: the integer of one ray is named

The proof is that of `ray_sides`, with the integer read at the end from the lifted argument of the ray.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.PrintedP5
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N24_3Fin
open IGBlueprint.Lib.N21_3 (puncDisc)

theorem ray_sides_named_of (hTA : TipAngleStmt) : RaySidesNamedStmt := by
  intro k hk arc h τ₀ hτ P ρ hρ h0 h1 θ hθ hθa e T q he uu tt s₀ hu hs0 htt hinj' hfresh hne0 htl
    hηu hηt himg' hηs jθ hθj
  have h2π : 0 < 2 * π := by positivity
  have heA := he
  obtain ⟨s, hS⟩ := split_trace h hτ hρ h0 h1 he
  obtain ⟨hc, ⟨u, t, hut, htT, hinj, hu0, ht1, himg⟩, hnear, hfree⟩ := he
  have hg := hc.1
  set K := e.trace T with hKdef
  have hK : Hull K := hull_trace hg le_rfl
  obtain ⟨-, hex, hjc⟩ := Hull.ray_eq (e := e) (K := K) (by rw [capOf_trace hg le_rfl])
  rw [capOf_trace hg le_rfl] at hex hjc
  have hcap : capOf K = T := capOf_trace hg le_rfl
  -- the arc lies in the trace
  have hq : ∀ z ∈ arc '' Icc 0 1, z - q ∈ K := by
    intro z hz
    rw [← himg] at hz
    obtain ⟨σ, hσ, rfl⟩ := hz
    rw [add_sub_cancel_right]
    exact mem_insert_of_mem _ (mem_image_of_mem _ (hσ.2.trans htT))
  have hF1 : ∀ z ∈ ball (arc τ₀) ρ, z ∉ arc '' Icc 0 1 → z - q ∈ ext K := by
    intro z hz hz'
    have := hfree z ⟨hz, hz'⟩
    rwa [hex] at this
  obtain ⟨N, hNd, hN0, hNe⟩ := exists_log_beta h hK hq
  obtain ⟨Λ, hΛd, hΛ0, hΛe⟩ := exists_log_psi h hK hq
  have hsub : (puncDisc : Set ℂ) ⊆ ball (0 : ℂ) 1 := fun z hz =>
    mem_ball_zero_iff.2 (mem_punc.1 hz).1
  have hNc : ContinuousOn N (puncDisc : Set ℂ) := hNd.continuousOn.mono hsub
  have hΛc : ContinuousOn Λ (puncDisc : Set ℂ) := hΛd.continuousOn.mono hsub
  set b : ℂ := arc 0 - q with hb
  set x' : ℂ := arc τ₀ - q with hx'
  set W : ℝ := -e.U T with hW
  set V : ℝ := -(e.U T + e.X T) with hV
  set C : ℝ := (Seed.flow k 0 0).C with hC
  -- the constants
  have hlam : lam k = π / Real.sqrt k := rfl
  have hchi : chi k = 2 / Real.sqrt k - Real.sqrt k / 2 := rfl
  have hsk : 0 < Real.sqrt k := Real.sqrt_pos.2 hk
  have hsk2 : Real.sqrt k * Real.sqrt k = k := Real.mul_self_sqrt hk.le
  have hρ' : (Seed.flow k 0 0).ρ = 2 - k := by simp [Seed.flow]
  have hrel : (2 + (2 - k)) / (2 * Real.sqrt k) = chi k := by
    rw [hchi]
    field_simp
    linear_combination hsk2
  have ha' : (Seed.flow k 0 0).a = 2 * chi k := by
    have h1 : (Seed.flow k 0 0).A = 0 := by
      rw [Seed.A, Seed.r, Seed.σ, hρ']
      show (2 - k + 2) * lam k / fullTurn - chi k = 0
      rw [← hrel, hlam, show fullTurn = 2 * π from rfl]
      field_simp
      ring
    rw [Seed.a, h1, add_zero]
    rfl
  have hper : period k = 2 * π * chi k := rfl
  -- the formula in the exterior disk
  set Δ : ℂ → ℝ := fun y => e.mean (Seed.flow k 0 0) T (F K y) -
    arcField k (arc '' Icc 0 1) (arc 0) θ (F K y + q) with hΔ
  have hFq : ∀ y ∈ (puncDisc : Set ℂ), F K y + q ∉ arc '' Icc 0 1 := fun y hy hc' => by
    have h2 := hq _ hc'
    rw [add_sub_cancel_right] at h2
    exact Hull.ext_disjoint (hK.F_mem hy) h2
  have hform : ∀ y ∈ (puncDisc : Set ℂ), Δ y =
      (CircleWord.reciprocal W V (2 - k)).harmonic k C y - π * chi k +
        chi k * ((N y).im + (Λ y).im - θ (F K y + q)) := by
    obtain ⟨-, -, hAd, hAt, -⟩ := p5_S6a_arc arc h.cont h.inj
    obtain ⟨hQd, hQt, hQe⟩ := IGBlueprint.Lib.N21_3.extLog_Q_spec (e := e) (s := T)
      (hg.2.2.2 T le_rfl).2.1.1
    obtain ⟨hLd, hLt, hLe⟩ := IGBlueprint.Lib.N21_3.extLog_L_spec (e := e) (s := T)
      (hg.2.2.2 T le_rfl).2.1.1
    set Q := e.extLog T (fun x => x * e.jCoord T x / Real.exp T) with hQ
    set Lf := e.extLog T (fun x => -x ^ 2 * deriv (e.jCoord T) x / Real.exp T) with hLf
    set A := arcLog (arc '' Icc 0 1) (arc 0) with hA
    set M : ℂ → ℂ := fun y => 2 * Q (F K y) - Lf (F K y) - A (F K y + q) - N y - Λ y with hM
    have hmapsE : MapsTo (F K) (puncDisc : Set ℂ) (e.exterior T) := fun y hy => by
      rw [hex]; exact hK.F_mem hy
    have hFc : ContinuousOn (F K) (puncDisc : Set ℂ) := hK.F_diff.continuousOn
    have hMc : ContinuousOn M (puncDisc : Set ℂ) := by
      refine ((((continuousOn_const.mul (hQd.continuousOn.comp hFc hmapsE)).sub
        (hLd.continuousOn.comp hFc hmapsE)).sub ?_).sub hNc).sub hΛc
      exact hAd.continuousOn.comp (hFc.add continuousOn_const) fun y hy => hFq y hy
    have hM1 : ∀ y ∈ (puncDisc : Set ℂ), Complex.exp (M y) = 1 := by
      intro y hy
      obtain ⟨hy1, hy0⟩ := mem_punc.1 hy
      have hFy : F K y ∈ e.exterior T := hmapsE hy
      have hj : e.jCoord T (F K y) = y := by rw [hjc]; exact hK.J_F hy
      have hj' : deriv (e.jCoord T) (F K y) = (deriv (F K) y)⁻¹ := by
        rw [hjc, (hK.J_deriv (hK.F_mem hy)).deriv, hK.J_F hy]
      have hpm : psi arc K q y ∈ (puncDisc : Set ℂ) := psi_mem h hK hq hy
      have hsubm : F K y - b ∈ ext (baseArc arc) := F_sub_mem h hK hq hy
      have hArc : Complex.exp (A (F K y + q)) =
          -(psi arc K q y * deriv (F (baseArc arc)) (psi arc K q y)) / (F K y - b) := by
        have h3 := (p5_S6a_arc arc h.cont h.inj).2.2.2.2 _ (hFq y hy)
        rw [ArcData.arcCoord_eq h, ArcData.deriv_arcCoord h] at h3
        rw [hA, h3]
        have h4 : F K y + q - arc 0 = F K y - b := by rw [hb]; ring
        have h5 : deriv (J (baseArc arc)) (F K y - b) =
            (deriv (F (baseArc arc)) (psi arc K q y))⁻¹ :=
          (h.hull.J_deriv hsubm).deriv
        rw [h4, h5, show J (baseArc arc) (F K y - b) = psi arc K q y from rfl]
        rw [div_mul_eq_div_div, div_inv_eq_mul]
        ring
      have hpsi' : deriv (psih arc K q) y =
          (deriv (F (baseArc arc)) (psi arc K q y))⁻¹ * deriv (F K) y := by
        have h3 : psih arc K q =ᶠ[𝓝 y] psi arc K q := by
          filter_upwards [(puncDisc.isOpen).mem_nhds hy] with z hz
          exact psih_of_ne hz
        have h4 : HasDerivAt (F K) (deriv (F K) y) y :=
          (hK.F_diff.differentiableAt (puncDisc.isOpen.mem_nhds hy)).hasDerivAt
        have h5 := (h.hull.J_deriv hsubm).comp y (h4.sub_const b)
        rw [h3.deriv_eq]
        exact h5.deriv
      have hd1 : deriv (F K) y ≠ 0 := hK.deriv_F_ne hy
      have hd2 : deriv (F (baseArc arc)) (psi arc K q y) ≠ 0 := h.hull.deriv_F_ne hpm
      have hp0 : psi arc K q y ≠ 0 := (mem_punc.1 hpm).2
      have hFb : F K y - b ≠ 0 := fun hz => by
        refine Hull.ext_disjoint hsubm ?_
        rw [hz]
        exact ⟨0, ⟨le_rfl, zero_le_one⟩, sub_self _⟩
      have hF0 : F K y ≠ 0 := fun hz => by
        refine Hull.ext_disjoint (hK.F_mem hy) ?_
        rw [hz]
        exact mem_insert _ _
      have hexp : Complex.exp (T : ℂ) ≠ 0 := Complex.exp_ne_zero _
      have h2Q : Complex.exp (2 * Q (F K y)) = (F K y * y / Real.exp T) ^ 2 := by
        rw [two_mul, Complex.exp_add, hQe _ hFy, hj, sq]
      rw [hM]
      simp only
      rw [Complex.exp_sub, Complex.exp_sub, Complex.exp_sub, Complex.exp_sub, h2Q, hLe _ hFy, hArc,
        hNe y hy, hΛe y hy, hj', hpsi', psih_of_ne hy, hcap]
      rw [Complex.ofReal_exp]
      field_simp
    have hMt : Tendsto M (𝓝[(puncDisc : Set ℂ)] 0) (𝓝 0) := by
      have hFt := tendsto_F_zero hK
      have hN' : Tendsto N (𝓝[(puncDisc : Set ℂ)] 0) (𝓝 0) := by
        have := (hNd.continuousOn.continuousAt (ball_mem_nhds 0 one_pos)).tendsto
        rw [hN0] at this
        exact this.mono_left nhdsWithin_le_nhds
      have hΛ' : Tendsto Λ (𝓝[(puncDisc : Set ℂ)] 0) (𝓝 0) := by
        have := (hΛd.continuousOn.continuousAt (ball_mem_nhds 0 one_pos)).tendsto
        rw [hΛ0] at this
        exact this.mono_left nhdsWithin_le_nhds
      have hAq : Tendsto (fun y => A (F K y + q)) (𝓝[(puncDisc : Set ℂ)] 0) (𝓝 0) :=
        hAt.comp (Tendsto.comp (show Tendsto (fun z : ℂ => z + q) (cocompact ℂ) (cocompact ℂ) from
          (Homeomorph.addRight q).map_cocompact.le) hFt)
      have := ((((hQt.comp hFt).const_mul 2).sub (hLt.comp hFt)).sub hAq).sub hN' |>.sub hΛ'
      simpa using this
    have hne : (𝓝[(puncDisc : Set ℂ)] (0 : ℂ)).NeBot := by
      rw [nhds_punc]; infer_instance
    have hM0 : ∀ y ∈ (puncDisc : Set ℂ), M y = 0 := by
      intro y hy
      have h3 : Tendsto M (𝓝[(puncDisc : Set ℂ)] 0) (𝓝 (M y)) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with z hz
        exact const_of_exp_eq_one isPreconnected_punc hMc hM1 hy hz
      exact tendsto_nhds_unique h3 hMt
    intro y hy
    have hFy : F K y ∈ e.exterior T := hmapsE hy
    have hj : e.jCoord T (F K y) = y := by rw [hjc]; exact hK.J_F hy
    have hmean : e.mean (Seed.flow k 0 0) T (F K y) =
        (CircleWord.reciprocal W V (2 - k)).harmonic k C y +
          (2 * chi k * (Q (F K y)).im - chi k * (Lf (F K y)).im - π * chi k) := by
      have h3 : (e.lifted (2 - k) T) = CircleWord.reciprocal W V (2 - k) := rfl
      rw [PlaneRay.mean, ite_eq_left hFy, PlaneRay.extMean, hj, hρ', h3, PlaneRay.chartTerm, ← hQ,
        ← hLf, ha', show (Seed.flow k 0 0).b = 0 from rfl,
        show (Seed.flow k 0 0).σ = chi k from rfl, show (Seed.flow k 0 0).q = k from rfl, ← hC]
      ring
    have him := congrArg Complex.im (hM0 y hy)
    simp only [hM, Complex.sub_im, Complex.zero_im] at him
    rw [show (2 * Q (F K y)).im = 2 * (Q (F K y)).im by
      rw [two_mul, Complex.add_im, two_mul]] at him
    simp only [hΔ]
    rw [hmean, arcField, ← hA]
    linear_combination (chi k) * him
  -- the boundary value at a point of a side
  set Vt : ℝ → ℝ := fun t =>
    (CircleWord.reciprocal W V (2 - k)).harmonic k C (cis t) - π * chi k +
      chi k * ((cN N (cis t)).im - θ (F K (cis t) + q)) with hVt
  have hVtp : ∀ t t' : ℝ, cis t = cis t' → Vt t = Vt t' := fun t t' h => by
    simp only [hVt, h]
  have hside : ∀ (θS a c : ℝ), θS ∈ Ioo a c → InjOn P.φ (Icc a c) → P.φ θS = τ₀ →
      ∃ (r : ℝ) (θT : ℝ → ℝ) (r₀ : ℝ), 0 < r ∧ r ≤ r₀ ∧
        ContinuousOn θT (Ioo (-r) r) ∧ StrictMonoOn θT (Ioo (-r) r) ∧
        ∀ w ∈ Ioo (-r) r, θS + w ∈ Ioo a c ∧ arc (P.φ (θS + w)) ∈ ball (arc τ₀) ρ ∧
          Tendsto (fun z => J K (arcSide arc θS z - q)) (𝓝[halfDisk r₀] (w : ℂ))
            (𝓝 (cis (θT w))) ∧
          F K (cis (θT w)) = arc (P.φ (θS + w)) - q ∧
          Tendsto (psi arc K q) (𝓝[(puncDisc : Set ℂ)] cis (θT w)) (𝓝 (cis (θS + w))) ∧
          (cis (θT w) ≠ cis W → cis (θT w) ≠ cis V →
            Tendsto Δ (𝓝[(puncDisc : Set ℂ)] cis (θT w)) (𝓝 (Vt (θT w)))) := by
    intro θS a c hθS hm hφS
    have h0x : arcSide arc θS 0 = arc τ₀ := by
      have := arcSide_real P.F_eq θS 0
      simp only [Complex.ofReal_zero, add_zero] at this
      rw [this, hφS]
    obtain ⟨R, hR, hRI, hfc, hfi, hfd, hfm⟩ := exists_sideChart h P.F_eq P.mem hθS hm hρ
    have hm' : ∀ z ∈ halfDisk R, arcSide arc θS z - q ∈ ext K := fun z hz => by
      obtain ⟨h3, h4⟩ := hfm hz
      rw [h0x] at h3
      exact hF1 _ h3 h4
    obtain ⟨θT, A, hθc, hθm, hlim, -⟩ :=
      hull_side hK (f := arcSide arc θS) (c := q) hR hfc (hfi.mono subset_closure) hfd hm'
        fun y _ => by
          rw [arcSide_real P.F_eq]
          exact hq _ (mem_image_of_mem _ (P.mem _))
    have hcont : Continuous fun w : ℝ => arc (P.φ (θS + w)) :=
      h.cont.comp_continuous (P.cont.comp (continuous_const.add continuous_id)) fun _ => P.mem _
    have hev : ∀ᶠ w : ℝ in 𝓝 0, arc (P.φ (θS + w)) ∈ ball (arc τ₀) ρ := by
      refine hcont.tendsto 0 (isOpen_ball.mem_nhds ?_)
      rw [add_zero, hφS]
      exact mem_ball_self hρ
    obtain ⟨r1, hr1, hr1b⟩ := Metric.eventually_nhds_iff_ball.1 hev
    set r := min r1 R with hr
    have hr0 : 0 < r := lt_min hr1 hR
    have hrR : r ≤ R := min_le_right _ _
    have hsubI : Ioo (-r) r ⊆ Ioo (-R) R := Ioo_subset_Ioo (neg_le_neg hrR) hrR
    refine ⟨r, θT, R, hr0, hrR, hθc.mono hsubI, hθm.mono hsubI, fun w hw => ?_⟩
    have hwR := hsubI hw
    have hwb : arc (P.φ (θS + w)) ∈ ball (arc τ₀) ρ := by
      refine hr1b w (mem_ball_zero_iff.2 ?_)
      rw [Real.norm_eq_abs, abs_lt]
      have h3 : r ≤ r1 := min_le_left _ _
      exact ⟨by linarith [hw.1], by linarith [hw.2]⟩
    have hw1 := (hlim w hwR).1
    have hw2 : F K (cis (θT w)) = arc (P.φ (θS + w)) - q := by
      rw [(hlim w hwR).2, arcSide_real P.F_eq]
    obtain ⟨t', Ψ, ε, d, r', hε, hε2, hd, hr', hl', hFt, hΨd, hΨe, hΨa, hΨ'⟩ :=
      side_core h hK hq P.F_eq P.mem (hRI w hwR) hm hF1 hwb
    have htt : cis t' = cis (θT w) := by
      have h3 : Tendsto (fun z : ℂ => z + w) (𝓝[halfDisk r'] 0) (𝓝[halfDisk R] (w : ℂ)) := by
        have h4 : Tendsto (fun z : ℂ => z + w) (𝓝[halfDisk r'] 0) (𝓝 (w : ℂ)) := by
          have : Tendsto (fun z : ℂ => z + w) (𝓝 0) (𝓝 (0 + (w : ℂ))) :=
            tendsto_id.add_const _
          rw [zero_add] at this
          exact this.mono_left nhdsWithin_le_nhds
        refine tendsto_nhdsWithin_iff.2 ⟨h4, ?_⟩
        have h5 : ‖(w : ℂ)‖ < R := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]
          exact hwR
        filter_upwards [self_mem_nhdsWithin, h4.norm.eventually_lt_const h5] with z hz hz'
        refine mem_halfDisk'.2 ⟨?_, hz'⟩
        simpa using (mem_halfDisk'.1 hz).1
      have h6 : Tendsto (fun z => J K (arcSide arc (θS + w) z - q)) (𝓝[halfDisk r'] 0)
          (𝓝 (cis (θT w))) := by
        refine (hw1.comp h3).congr fun z => ?_
        show J K (arcSide arc θS (z + w) - q) = J K (arcSide arc (θS + w) z - q)
        rw [show arcSide arc θS (z + w) = arcSide arc (θS + w) z by
          unfold arcSide
          rw [Complex.ofReal_add]
          ring_nf]
      have : (𝓝[halfDisk r'] ((0 : ℝ) : ℂ)).NeBot :=
        neBot_halfDisk' ⟨neg_lt_zero.2 hr', hr'⟩
      rw [Complex.ofReal_zero] at this
      exact tendsto_nhds_unique hl' h6
    rw [htt] at hFt hΨd hΨe hΨa hΨ'
    set a' := cis (θT w) with ha'def
    have ha1 : ‖a'‖ = 1 := norm_cis' _
    have haε : a' ∈ ball a' ε := mem_ball_self hε
    have hΨc : ContinuousAt Ψ a' := hΨd.continuousOn.continuousAt (isOpen_ball.mem_nhds haε)
    have hpsit : Tendsto (psi arc K q) (𝓝[(puncDisc : Set ℂ)] a') (𝓝 (cis (θS + w))) := by
      rw [← hΨa]
      refine (hΨc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds haε)] with y hy hy'
      exact hΨe ⟨hy, hy'⟩
    refine ⟨hRI w hwR, hwb, hw1, hw2, hpsit, fun haW haV => ?_⟩
    have hFab : F K a' ≠ b := by
      rw [hw2]
      intro hc'
      have h3 : arc (P.φ (θS + w)) = arc 0 := sub_left_inj.1 hc'
      rw [h3] at hwb
      exact h0 (ball_subset_closedBall hwb)
    obtain ⟨-, hNt, -⟩ := exists_boundary_N hK hNc hNe ha1 hFab
    have hFa : F K a' + q = arc (P.φ (θS + w)) := by rw [hw2, sub_add_cancel]
    have hFct : Tendsto (fun y => F K y + q) (𝓝[(puncDisc : Set ℂ)] a') (𝓝 (F K a' + q)) := by
      have h3 : ContinuousWithinAt (F K) (closedBall 0 1 \ {0}) a' := by
        refine hK.F_cont a' ⟨mem_closedBall_zero_iff.2 ha1.le, fun h4 => ?_⟩
        rw [mem_singleton_iff.1 h4, norm_zero] at ha1
        exact zero_ne_one ha1
      refine (h3.mono_left (nhdsWithin_mono _ fun y hy => ?_)).add_const q
      exact ⟨mem_closedBall_zero_iff.2 (mem_punc.1 hy).1.le, (mem_punc.1 hy).2⟩
    have hθt : Tendsto (fun y => θ (F K y + q)) (𝓝[(puncDisc : Set ℂ)] a')
        (𝓝 (θ (F K a' + q))) :=
      (hθ.continuousAt (isOpen_ball.mem_nhds (by rw [hFa]; exact hwb))).tendsto.comp hFct
    -- the logarithm of `psi` has a real boundary value
    have hΛt : Tendsto (fun y => (Λ y).im) (𝓝[(puncDisc : Set ℂ)] a') (𝓝 0) := by
      have hΨ0 : Ψ a' ≠ 0 := by
        rw [hΨa]
        exact Complex.exp_ne_zero _
      obtain ⟨ε1, hε1, hε1b⟩ := Metric.eventually_nhds_iff_ball.1 (hΨc.eventually_ne hΨ0)
      set ε' := min ε1 ε with hε'
      have hε'0 : 0 < ε' := lt_min hε1 hε
      have hε'ε : ε' ≤ ε := min_le_right _ _
      have hε'2 : ε' ≤ 1 / 2 := hε'ε.trans hε2
      have hne' : ∀ y ∈ ball a' ε', Ψ y ≠ 0 := fun y hy =>
        hε1b y (ball_subset_ball (min_le_left _ _) hy)
      set Pf : ℂ → ℂ := fun y => y * deriv Ψ y / Ψ y with hPf
      have hPc : ContinuousOn Pf (closedBall 0 1 ∩ ball a' ε') := by
        have h3 : ContinuousOn Pf (ball a' ε') :=
          (continuousOn_id.mul ((hΨd.deriv isOpen_ball).continuousOn.mono
            (ball_subset_ball hε'ε))).div (hΨd.continuousOn.mono (ball_subset_ball hε'ε)) hne'
        exact h3.mono inter_subset_right
      have hPa : Pf a' = 1 / (d : ℂ) := by
        show a' * deriv Ψ a' / Ψ a' = 1 / (d : ℂ)
        rw [hΨ', div_right_comm, div_self hΨ0]
      have hPa0 : Pf a' ≠ 0 := by
        rw [hPa]
        exact div_ne_zero one_ne_zero (Complex.ofReal_ne_zero.2 hd.ne')
      have hPΛ : ∀ y ∈ (puncDisc : Set ℂ) ∩ ball a' ε', Complex.exp (Λ y) = Pf y := by
        intro y hy
        have hyε : y ∈ ball a' ε := ball_subset_ball hε'ε hy.2
        have h3 : psih arc K q =ᶠ[𝓝 y] Ψ := by
          filter_upwards [(puncDisc.isOpen.inter isOpen_ball).mem_nhds
            (show y ∈ (puncDisc : Set ℂ) ∩ ball a' ε from ⟨hy.1, hyε⟩)] with z hz
          rw [psih_of_ne hz.1]
          exact (hΨe hz).symm
        rw [hΛe y hy.1, h3.deriv_eq, h3.eq_of_nhds]
      obtain ⟨c0, hc0, δ1, hδ1, hδ1ε, -, hΛeq⟩ :=
        exists_boundary_log ha1 hε'0 hPc hPa0 hΛc hPΛ
      have hΛT : Tendsto Λ (𝓝[(puncDisc : Set ℂ)] a') (𝓝 c0) :=
        tendsto_boundary_log ha1 hδ1 hδ1ε hPc hPa0 hΛeq
      -- the radial limit
      set g : ℂ → ℂ := fun y => if ‖y‖ < 1 then psih arc K q y else Ψ y with hgdef
      have hg1 : EqOn g (psih arc K q) (ball 0 1) := fun y hy => ite_eq_left (mem_ball_zero_iff.1 hy)
      have hg2 : EqOn g Ψ (ball a' ε') := by
        intro y hy
        by_cases hy1 : y ∈ ball (0 : ℂ) 1
        · have hy0 : y ≠ 0 := fun h3 => by
            have := mem_ball.1 hy
            rw [h3, dist_zero_left, ha1] at this
            linarith
          have hyp : y ∈ (puncDisc : Set ℂ) := mem_punc.2 ⟨mem_ball_zero_iff.1 hy1, hy0⟩
          rw [hg1 hy1, psih_of_ne hyp]
          exact (hΨe ⟨hyp, ball_subset_ball hε'ε hy⟩).symm
        · exact ite_eq_right (mt mem_ball_zero_iff.2 hy1)
      have hga : g a' = Ψ a' := hg2 (mem_ball_self hε'0)
      have hdg1 : ∀ y ∈ ball (0 : ℂ) 1, deriv g y = deriv (psih arc K q) y := fun y hy =>
        (hg1.eventuallyEq_of_mem (isOpen_ball.mem_nhds hy)).deriv_eq
      have hdg2 : deriv g a' = deriv Ψ a' :=
        (hg2.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self hε'0))).deriv_eq
      have hrn : ∀ r : ℝ, 0 ≤ r → ‖(r : ℂ) * a'‖ = r := fun r hr => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr, ha1, mul_one]
      have hrb : ∀ r : ℝ, 0 ≤ r → r < 1 → (r : ℂ) * a' ∈ ball (0 : ℂ) 1 := fun r hr hr1 =>
        mem_ball_zero_iff.2 (by rw [hrn r hr]; exact hr1)
      have hlt : ∀ r ∈ Ico (0 : ℝ) 1, ‖g ((r : ℂ) * a')‖ < 1 := fun r hr => by
        rw [hg1 (hrb r hr.1 hr.2)]
        exact mem_ball_zero_iff.1 (psih_maps h hK hq (hrb r hr.1 hr.2))
      have hg1n : ‖g a'‖ = 1 := by rw [hga, hΨa, norm_cis']
      have hgd : DifferentiableOn ℂ g (ball 0 1 ∪ ball a' ε') := by
        intro y hy
        refine DifferentiableAt.differentiableWithinAt ?_
        rcases hy with hy | hy
        · exact ((psih_diff h hK hq).differentiableAt
            (isOpen_ball.mem_nhds hy)).congr_of_eventuallyEq
            (hg1.eventuallyEq_of_mem (isOpen_ball.mem_nhds hy))
        · exact (hΨd.differentiableAt (isOpen_ball.mem_nhds
            (ball_subset_ball hε'ε hy))).congr_of_eventuallyEq
            (hg2.eventuallyEq_of_mem (isOpen_ball.mem_nhds hy))
      have hseg : ∀ r ∈ Icc (0 : ℝ) 1, (r : ℂ) * a' ∈ ball (0 : ℂ) 1 ∪ ball a' ε' := by
        intro r hr
        rcases lt_or_eq_of_le hr.2 with h3 | h3
        · exact Or.inl (hrb r hr.1 h3)
        · refine Or.inr ?_
          rw [h3, Complex.ofReal_one, one_mul]
          exact mem_ball_self hε'0
      have hgi : InjOn (fun r : ℝ => g ((r : ℂ) * a')) (Icc 0 1) := by
        intro r1 hr1 r2 hr2 h12
        simp only at h12
        have h3 : ∀ r ∈ Icc (0 : ℝ) 1, r = 1 → ‖g ((r : ℂ) * a')‖ = 1 := fun r _ h => by
          rw [h, Complex.ofReal_one, one_mul, hg1n]
        rcases lt_or_eq_of_le hr1.2 with h4 | h4 <;> rcases lt_or_eq_of_le hr2.2 with h5 | h5
        · rw [hg1 (hrb r1 hr1.1 h4), hg1 (hrb r2 hr2.1 h5)] at h12
          have h6 := psih_inj h hK hq (hrb r1 hr1.1 h4) (hrb r2 hr2.1 h5) h12
          have h7 := congrArg norm h6
          rwa [hrn r1 hr1.1, hrn r2 hr2.1] at h7
        · have h6 := hlt r1 ⟨hr1.1, h4⟩
          rw [h12, h3 r2 hr2 h5] at h6
          exact absurd h6 (lt_irrefl _)
        · have h6 := hlt r2 ⟨hr2.1, h5⟩
          rw [← h12, h3 r1 hr1 h4] at h6
          exact absurd h6 (lt_irrefl _)
        · rw [h4, h5]
      have hgd' : ∀ r ∈ Icc (0 : ℝ) 1, deriv g ((r : ℂ) * a') ≠ 0 := by
        intro r hr
        rcases lt_or_eq_of_le hr.2 with h3 | h3
        · rw [hdg1 _ (hrb r hr.1 h3)]
          exact psih_deriv_ne h hK hq (hrb r hr.1 h3)
        · rw [h3, Complex.ofReal_one, one_mul, hdg2]
          intro h4
          rw [h4, mul_zero] at hΨ'
          exact (div_ne_zero hΨ0 (Complex.ofReal_ne_zero.2 hd.ne')) hΨ'.symm
      have hpos : a' * deriv g a' = ((d⁻¹ : ℝ) : ℂ) * g a' := by
        rw [hdg2, hga, hΨ', Complex.ofReal_inv, div_eq_inv_mul]
      have ha0 : a' ≠ 0 := norm_pos_iff.1 (by rw [ha1]; exact one_pos)
      have hrp : ∀ r ∈ Ioo (0 : ℝ) 1, (r : ℂ) * a' ∈ (puncDisc : Set ℂ) := fun r hr =>
        mem_punc.2 ⟨mem_ball_zero_iff.1 (hrb r hr.1.le hr.2),
          mul_ne_zero (Complex.ofReal_ne_zero.2 hr.1.ne') ha0⟩
      have hmulc : Continuous fun r : ℝ => (r : ℂ) * a' :=
        Complex.continuous_ofReal.mul continuous_const
      obtain ⟨m0, hm0, hm0t⟩ := secant_lemma (g := g) (Λ := Λ) (a := a')
        (N := ball 0 1 ∪ ball a' ε') (isOpen_ball.union isOpen_ball) hgd hseg
        (by rw [hg1 (mem_ball_self one_pos)]; exact ite_eq_left rfl) hlt hg1n hgi hgd' ha0
        (inv_pos.2 hd) hpos
        (hΛc.comp hmulc.continuousOn fun r hr => hrp r hr)
        (by
          have h3 : Tendsto (fun r : ℝ => (r : ℂ) * a') (𝓝[>] 0) (𝓝 0) := by
            have h4 := hmulc.tendsto 0
            rw [Complex.ofReal_zero, zero_mul] at h4
            exact h4.mono_left nhdsWithin_le_nhds
          have h5 := (hΛd.continuousOn.continuousAt (ball_mem_nhds 0 one_pos)).tendsto
          rw [hΛ0] at h5
          exact h5.comp h3)
        (fun r hr => by
          have h3 := hrb r hr.1.le hr.2
          rw [hΛe _ (hrp r hr), hdg1 _ h3, hg1 h3])
      have h7 : Tendsto (fun r : ℝ => (r : ℂ) * a') (𝓝[<] 1) (𝓝[(puncDisc : Set ℂ)] a') := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have h4 := hmulc.tendsto 1
          rw [Complex.ofReal_one, one_mul] at h4
          exact h4.mono_left nhdsWithin_le_nhds
        · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
          exact hrp r hr
      have h8 : m0 = c0 := tendsto_nhds_unique hm0t (hΛT.comp h7)
      have h9 := (Complex.continuous_im.tendsto c0).comp hΛT
      rwa [← h8, hm0] at h9
    -- all together
    have hharm : Tendsto (fun y => (CircleWord.reciprocal W V (2 - k)).harmonic k C y)
        (𝓝[(puncDisc : Set ℂ)] a')
        (𝓝 ((CircleWord.reciprocal W V (2 - k)).harmonic k C a')) := by
      have harg : ∀ x : ℝ, a' ≠ cis x →
          ContinuousAt (fun y : ℂ => (1 - y * cis (-x)).arg) a' := by
        intro x hx
        have h3 : 1 - a' * cis (-x) ∈ slitPlane := by
          refine one_sub_mem_slit (by rw [norm_mul, ha1, norm_cis', mul_one]) fun h4 => hx ?_
          have h5 : cis (-x) * cis x = 1 := by
            rw [mul_comm, cis_mul_cis_neg, sub_self]
            simp [cis]
          calc a' = a' * (cis (-x) * cis x) := by rw [h5, mul_one]
            _ = cis x := by rw [← mul_assoc, h4, one_mul]
        have h6 : ContinuousAt (fun y : ℂ => 1 - y * cis (-x)) a' := by fun_prop
        exact ContinuousAt.comp (g := Complex.arg) (Complex.continuousAt_arg h3) h6
      have h3 : ContinuousAt (fun y => (CircleWord.reciprocal W V (2 - k)).harmonic k C y) a' := by
        simp only [harmonic_word]
        exact (continuousAt_const.sub (continuousAt_const.mul (harg W haW))).sub
          (continuousAt_const.mul (harg V haV))
      exact h3.tendsto.mono_left nhdsWithin_le_nhds
    have hsum := (hharm.sub_const (π * chi k)).add
      (((((Complex.continuous_im.tendsto _).comp hNt).add hΛt).sub hθt).const_mul (chi k))
    have hval : (CircleWord.reciprocal W V (2 - k)).harmonic k C a' - π * chi k +
        chi k * ((cN N a').im + 0 - θ (F K a' + q)) = Vt (θT w) := by
      rw [add_zero]
    rw [hval] at hsum
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (hform y hy).symm
  -- the two sides
  have hLi : InjOn P.φ (Icc P.θ₀ P.θ₁) := P.mono.injOn
  have hRi : InjOn P.φ (Icc P.θ₁ (P.θ₀ + 2 * π)) := P.anti.injOn
  obtain ⟨rL, θTL, r0L, hrL, hrL0, hcL, hmL, hL⟩ := hside P.θL _ _ P.L hLi P.φL
  obtain ⟨rR, θTR, r0R, hrR, hrR0, hcR, hmR, hR⟩ := hside P.θR _ _ P.R hRi P.φR
  have h0L : (0 : ℝ) ∈ Ioo (-rL) rL := ⟨neg_lt_zero.2 hrL, hrL⟩
  have h0R : (0 : ℝ) ∈ Ioo (-rR) rR := ⟨neg_lt_zero.2 hrR, hrR⟩
  set αL := θTL 0 with hαL
  set m' : ℤ := -⌊(θTR 0 - αL) / (2 * π)⌋ with hm'
  set αR := θTR 0 + m' * (2 * π) with hαR
  have hcisR : cis αR = cis (θTR 0) := cis_add_int _ _
  have hαRl : αL ≤ αR := by
    have h3 : (⌊(θTR 0 - αL) / (2 * π)⌋ : ℝ) ≤ (θTR 0 - αL) / (2 * π) := Int.floor_le _
    rw [le_div_iff₀ h2π] at h3
    rw [hαR, hm']
    push_cast
    linarith
  have hαRu : αR < αL + 2 * π := by
    have h3 : (θTR 0 - αL) / (2 * π) < ⌊(θTR 0 - αL) / (2 * π)⌋ + 1 := Int.lt_floor_add_one _
    rw [div_lt_iff₀ h2π] at h3
    rw [hαR, hm']
    push_cast
    linarith
  have haL : F K (cis αL) = x' := by
    rw [(hL 0 h0L).2.2.2.1, add_zero, P.φL]
  have haR : F K (cis αR) = x' := by
    rw [hcisR, (hR 0 h0R).2.2.2.1, add_zero, P.φR]
  have hane : cis αL ≠ cis αR := by
    intro hc'
    have h3 := (hL 0 h0L).2.2.2.2.1
    have h4 := (hR 0 h0R).2.2.2.2.1
    rw [add_zero, ← hαL] at h3
    rw [add_zero, ← hcisR, ← hc'] at h4
    have := neBot_punc (norm_cis' αL)
    have h5 := tendsto_nhds_unique h3 h4
    have h6 := cis_inj_near (x := P.θL) (y := P.θR) (by
      rw [abs_lt]
      exact ⟨by linarith [P.L.1, P.R.2], by linarith [P.L.2, P.R.1, Real.pi_pos]⟩) h5
    linarith [P.L.2, P.R.1]
  have hαlt : αL < αR := lt_of_le_of_ne hαRl fun h => hane (by rw [h])
  set Pp := insert 0 (e.η '' Iio s) with hPp
  set Fu := e.η '' Ioc s T with hFu
  have hx'P : x' ∉ Pp := hS.past_not_mem
  have hx'F : x' ∉ Fu := hS.future_not_mem
  have hsplit : K = Pp ∪ {x'} ∪ Fu := hS.split
  have hKx : K \ {x'} = Pp ∪ Fu := by
    rw [hsplit]
    ext z
    constructor
    · rintro ⟨(h3 | h3) | h3, h4⟩
      · exact Or.inl h3
      · exact absurd h3 h4
      · exact Or.inr h3
    · rintro (h3 | h3)
      · exact ⟨Or.inl (Or.inl h3), fun h4 => hx'P (by rwa [← mem_singleton_iff.1 h4])⟩
      · exact ⟨Or.inr h3, fun h4 => hx'F (by rwa [← mem_singleton_iff.1 h4])⟩
  have hPF : Disjoint Pp Fu := by
    rw [disjoint_left]
    intro z hzP hzF
    have h3 : IsPreconnected (K \ {x'}) := by
      rw [hKx]
      exact IsPreconnected.union z hzP hzF hS.past_conn hS.future_conn
    exact hane (circle_fibre_one hK h3 (norm_cis' _) (norm_cis' _) haL haR)
  -- the arc before and after the point
  have hsu : s ∈ Icc u t := by
    have h3 : arc τ₀ ∈ (fun s => e.η s + q) '' Icc u t := by
      rw [himg]
      exact mem_image_of_mem _ ⟨hτ.1.le, hτ.2.le⟩
    obtain ⟨σ, hσ, hσe⟩ := h3
    have hσx : e.η σ = x' := by
      rw [hx', ← hσe]
      ring
    rcases lt_trichotomy σ s with h4 | h4 | h4
    · exact absurd (show x' ∈ Pp from mem_insert_of_mem _ ⟨σ, h4, hσx⟩) hx'P
    · rwa [h4] at hσ
    · exact absurd (show x' ∈ Fu from ⟨σ, ⟨h4, hσ.2.trans htT⟩, hσx⟩) hx'F
  have harcK : ∀ τ ∈ Icc (0 : ℝ) 1, τ ≠ τ₀ → arc τ - q ∈ K \ {x'} := by
    intro τ hτ' hne
    refine ⟨hq _ (mem_image_of_mem _ hτ'), fun h3 => hne ?_⟩
    exact h.inj hτ' ⟨hτ.1.le, hτ.2.le⟩ (sub_left_inj.1 (mem_singleton_iff.1 h3))
  have hqc : ContinuousOn (fun τ => arc τ - q) (Icc 0 1) := h.cont.sub continuousOn_const
  have hend : ∀ τ ∈ Icc (0 : ℝ) 1, τ ≠ τ₀ → ∀ σ, e.η σ + q = arc τ → σ ≠ s := by
    intro τ hτ' hne σ hσ h3
    rw [h3, hS.eta] at hσ
    exact hne (h.inj hτ' ⟨hτ.1.le, hτ.2.le⟩ (by rw [← hσ]; ring))
  have harcF : ∀ τ ∈ Ioc τ₀ 1, arc τ - q ∈ Fu := by
    have h3 : (fun τ => arc τ - q) '' Ioc τ₀ 1 ⊆ Pp ∨ (fun τ => arc τ - q) '' Ioc τ₀ 1 ⊆ Fu := by
      have h4 : Ioc τ₀ 1 ⊆ Icc (0 : ℝ) 1 := fun τ h => ⟨hτ.1.le.trans h.1.le, h.2⟩
      refine subset_or_of_split (x := x') (isPreconnected_Ioc.image _ (hqc.mono h4)) ?_
        hS.past_closure hS.future_closure ?_ hPF
      · rintro _ ⟨τ, h5, rfl⟩
        rw [← hKx]
        exact harcK τ (h4 h5) h5.1.ne'
      · rintro ⟨τ, h5, h6⟩
        exact (harcK τ (h4 h5) h5.1.ne').2 h6
    have h5 : arc 1 - q ∈ Fu := by
      have h6 : t ≠ s := hend 1 ⟨zero_le_one, le_rfl⟩ hτ.2.ne' t ht1
      exact ⟨t, ⟨lt_of_le_of_ne hsu.2 h6.symm, htT⟩, by rw [← ht1]; ring⟩
    rcases h3 with h3 | h3
    · exact absurd h5 (disjoint_left.1 hPF (h3 (mem_image_of_mem _ ⟨hτ.2, le_rfl⟩)))
    · exact fun τ h => h3 (mem_image_of_mem _ h)
  have harcP : ∀ τ ∈ Ico 0 τ₀, arc τ - q ∈ Pp := by
    have h3 : (fun τ => arc τ - q) '' Ico 0 τ₀ ⊆ Pp ∨ (fun τ => arc τ - q) '' Ico 0 τ₀ ⊆ Fu := by
      have h4 : Ico 0 τ₀ ⊆ Icc (0 : ℝ) 1 := fun τ h => ⟨h.1, h.2.le.trans hτ.2.le⟩
      refine subset_or_of_split (x := x') (isPreconnected_Ico.image _ (hqc.mono h4)) ?_
        hS.past_closure hS.future_closure ?_ hPF
      · rintro _ ⟨τ, h5, rfl⟩
        rw [← hKx]
        exact harcK τ (h4 h5) h5.2.ne
      · rintro ⟨τ, h5, h6⟩
        exact (harcK τ (h4 h5) h5.2.ne).2 h6
    have h5 : arc 0 - q ∈ Pp := by
      have h6 : u ≠ s := hend 0 ⟨le_rfl, zero_le_one⟩ hτ.1.ne u hu0
      refine mem_insert_of_mem _ ⟨u, lt_of_le_of_ne hsu.1 h6, ?_⟩
      rw [← hu0]
      ring
    rcases h3 with h3 | h3
    · exact fun τ h => h3 (mem_image_of_mem _ h)
    · exact absurd (h3 (mem_image_of_mem _ ⟨le_rfl, hτ.1⟩)) (disjoint_left.1 hPF h5)
  -- the two arcs of the circle
  have hcisF : Continuous fun t => F K (cis t) := by
    refine hK.F_cont.comp_continuous continuous_cis' fun t => ⟨?_, fun h3 => ?_⟩
    · exact mem_closedBall_zero_iff.2 (norm_cis' t).le
    · have h4 := norm_cis' t
      rw [mem_singleton_iff.1 h3, norm_zero] at h4
      exact zero_ne_one h4
  have harc2 : ∀ x y : ℝ, αL ≤ x → y ≤ αL + 2 * π → (∀ t ∈ Ioo x y, cis t ≠ cis αL) →
      (∀ t ∈ Ioo x y, cis t ≠ cis αR) →
      (fun t => F K (cis t)) '' Ioo x y ⊆ Pp ∨ (fun t => F K (cis t)) '' Ioo x y ⊆ Fu := by
    intro x y hx hy hnL hnR
    have hmem : ∀ t ∈ Ioo x y, F K (cis t) ∈ K \ {x'} := by
      intro t ht
      refine ⟨hK.F_circle (norm_cis' t), fun h3 => ?_⟩
      exact circle_fibre_two hK hS.past_conn hS.future_conn hKx (norm_cis' αL) (norm_cis' αR)
        (norm_cis' t) haL haR (mem_singleton_iff.1 h3) hane (hnL t ht).symm (hnR t ht).symm
    refine subset_or_of_split (x := x') (isPreconnected_Ioo.image _ hcisF.continuousOn) ?_
      hS.past_closure hS.future_closure ?_ hPF
    · rintro _ ⟨t, ht, rfl⟩
      rw [← hKx]
      exact hmem t ht
    · rintro ⟨t, ht, h3⟩
      exact (hmem t ht).2 h3
  have hne1 : ∀ t α : ℝ, t ≠ α → |t - α| < 2 * π → cis t ≠ cis α := fun t α h1 h2 h3 =>
    h1 (cis_inj_near h2 h3)
  have h1F : (fun t => F K (cis t)) '' Ioo αL αR ⊆ Fu := by
    have h3 := harc2 αL αR le_rfl hαRu.le
      (fun t ht => hne1 t αL ht.1.ne' (by
        rw [abs_lt]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩))
      (fun t ht => hne1 t αR ht.2.ne (by
        rw [abs_lt]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩))
    -- a point of the left side just after `αL`
    obtain ⟨y, hy1, hy2, hy3⟩ : ∃ y : ℝ, 0 < y ∧ y ∈ Ioo (-rL) rL ∧ θTL y < αR := by
      have h4 : ContinuousAt θTL 0 := hcL.continuousAt (Ioo_mem_nhds h0L.1 h0L.2)
      have h5 : ∀ᶠ y in 𝓝[>] (0 : ℝ), 0 < y ∧ y ∈ Ioo (-rL) rL ∧ θTL y < αR := by
        refine (eventually_mem_nhdsWithin.mono fun _ h => h).and (Eventually.and ?_ ?_)
        · exact mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds h0L.1 h0L.2)
        · exact nhdsWithin_le_nhds (h4.eventually_lt_const hαlt)
      exact h5.exists
    have h6 : F K (cis (θTL y)) ∈ Fu := by
      rw [(hL y hy2).2.2.2.1]
      refine harcF _ ⟨?_, (P.mem _).2⟩
      exact P.φL.symm.trans_lt (P.mono ⟨P.L.1.le, P.L.2.le⟩
        ⟨(hL y hy2).1.1.le, (hL y hy2).1.2.le⟩ (lt_add_of_pos_right _ hy1))
    rcases h3 with h3 | h3
    · exact absurd h6 (disjoint_left.1 hPF (h3 ⟨θTL y, ⟨hmL h0L hy2 hy1, hy3⟩, rfl⟩))
    · exact h3
  have h2P : (fun t => F K (cis t)) '' Ioo αR (αL + 2 * π) ⊆ Pp := by
    have hcisL : cis (αL + 2 * π) = cis αL := by
      have := cis_add_int αL 1
      rwa [Int.cast_one, one_mul] at this
    have h3 := harc2 αR (αL + 2 * π) hαRl le_rfl
      (fun t ht => by
        rw [← hcisL]
        exact hne1 t _ ht.2.ne (by
          rw [abs_lt]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩))
      (fun t ht => hne1 t αR ht.1.ne' (by
        rw [abs_lt]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩))
    obtain ⟨y, hy1, hy2, hy3⟩ : ∃ y : ℝ, y < 0 ∧ y ∈ Ioo (-rL) rL ∧ αR < θTL y + 2 * π := by
      have h4 : ContinuousAt θTL 0 := hcL.continuousAt (Ioo_mem_nhds h0L.1 h0L.2)
      have h5 : ∀ᶠ y in 𝓝[<] (0 : ℝ), y < 0 ∧ y ∈ Ioo (-rL) rL ∧ αR < θTL y + 2 * π := by
        refine (eventually_mem_nhdsWithin.mono fun _ h => h).and (Eventually.and ?_ ?_)
        · exact mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds h0L.1 h0L.2)
        · exact nhdsWithin_le_nhds ((h4.add_const (2 * π)).eventually_const_lt hαRu)
      exact h5.exists
    have h6 : F K (cis (θTL y + 2 * π)) ∈ Pp := by
      have h7 : cis (θTL y + 2 * π) = cis (θTL y) := by
        have := cis_add_int (θTL y) 1
        rwa [Int.cast_one, one_mul] at this
      rw [h7, (hL y hy2).2.2.2.1]
      refine harcP _ ⟨(P.mem _).1, ?_⟩
      exact (P.mono ⟨(hL y hy2).1.1.le, (hL y hy2).1.2.le⟩ ⟨P.L.1.le, P.L.2.le⟩
        (add_lt_of_neg_right _ hy1)).trans_eq P.φL
    rcases h3 with h3 | h3
    · exact h3
    · exact absurd h6 (disjoint_right.1 hPF (h3 ⟨_, ⟨hy3, by
        have h8 : θTL y < αL := hmL hy2 h0L hy1
        linarith⟩, rfl⟩))
  -- the driver and the force point
  have hplace : ∀ z : ℝ, F K (cis z) ≠ x' → ∃ n : ℤ, z + n * (2 * π) ∈ Ioo αL (αL + 2 * π) ∧
      z + n * (2 * π) ≠ αR := by
    intro z hz
    set n : ℤ := -⌊(z - αL) / (2 * π)⌋ with hn
    have h3 : (⌊(z - αL) / (2 * π)⌋ : ℝ) ≤ (z - αL) / (2 * π) := Int.floor_le _
    have h4 : (z - αL) / (2 * π) < ⌊(z - αL) / (2 * π)⌋ + 1 := Int.lt_floor_add_one _
    rw [le_div_iff₀ h2π] at h3
    rw [div_lt_iff₀ h2π] at h4
    have h5 : αL ≤ z + n * (2 * π) := by rw [hn]; push_cast; linarith
    have h6 : z + n * (2 * π) < αL + 2 * π := by rw [hn]; push_cast; linarith
    have h7 : cis (z + n * (2 * π)) = cis z := cis_add_int z n
    refine ⟨n, ⟨lt_of_le_of_ne h5 fun h => hz ?_, h6⟩, fun h => hz ?_⟩
    · rw [← h7, ← h, haL]
    · rw [← h7, h, haR]
  have htip : F K (cis W) ∈ Fu := hS.tip
  have hforce : F K (cis V) ∈ Pp := hS.force
  obtain ⟨kW, hW1, hW2⟩ := hplace W fun h => hx'F (h ▸ htip)
  obtain ⟨kV, hV1, hV2⟩ := hplace V fun h => hx'P (h ▸ hforce)
  have hWa : W + kW * (2 * π) ∈ Ioo αL αR := by
    refine ⟨hW1.1, lt_of_not_ge fun h3 => ?_⟩
    have h4 := h2P ⟨_, ⟨lt_of_le_of_ne h3 hW2.symm, hW1.2⟩, rfl⟩
    simp only [cis_add_int] at h4
    exact disjoint_left.1 hPF h4 htip
  have hVa : V + kV * (2 * π) ∈ Ioo αR (αL + 2 * π) := by
    refine ⟨lt_of_not_ge fun h3 => ?_, hV1.2⟩
    have h4 := h1F ⟨_, ⟨hV1.1, lt_of_le_of_ne h3 hV2⟩, rfl⟩
    simp only [cis_add_int] at h4
    exact disjoint_left.1 hPF hforce h4
  have hkk : kV = kW + 1 := by
    have hX : e.X T ∈ Icc 0 (2 * π) := (hg.2.2.2 T le_rfl).1
    have hVW : V = W - e.X T := by rw [hV, hW]; ring
    have h3 : 0 < ((kV - kW : ℤ) : ℝ) * (2 * π) - e.X T := by
      push_cast
      linarith [hWa.2, hVa.1]
    have h4 : ((kV - kW : ℤ) : ℝ) * (2 * π) - e.X T < 2 * π := by
      push_cast
      linarith [hWa.1, hVa.2]
    have h5 : (0 : ℝ) < ((kV - kW : ℤ) : ℝ) :=
      pos_of_mul_pos_left (lt_of_le_of_lt hX.1 (sub_pos.1 h3)) h2π.le
    have h6 : ((kV - kW : ℤ) : ℝ) < 2 := by
      refine lt_of_mul_lt_mul_right ?_ h2π.le
      linarith [hX.2]
    have h7 : (0 : ℤ) < kV - kW := by exact_mod_cast h5
    have h8 : kV - kW < 2 := by exact_mod_cast h6
    omega
  have hfl : ∀ (α z : ℝ) (n m : ℤ), α - (z + n * (2 * π)) ∈ Ico (((m - n : ℤ) : ℝ) * (2 * π))
      (((m - n : ℤ) : ℝ) * (2 * π) + 2 * π) → ⌊(α - z) / (2 * π)⌋ = m := by
    intro α z n m h
    rw [Int.floor_eq_iff, le_div_iff₀ h2π, div_lt_iff₀ h2π]
    obtain ⟨h1, h2⟩ := h
    push_cast at h1 h2
    constructor <;> linarith
  have hfWL : ⌊(αL - W) / (2 * π)⌋ = kW - 1 := by
    refine hfl αL W kW (kW - 1) ?_
    rw [show kW - 1 - kW = -1 by ring]
    push_cast
    exact ⟨by linarith [hWa.2], by linarith [hWa.1]⟩
  have hfWR : ⌊(αR - W) / (2 * π)⌋ = kW := by
    refine hfl αR W kW kW ?_
    rw [sub_self]
    push_cast
    exact ⟨by linarith [hWa.2], by linarith [hWa.1]⟩
  have hfVL : ⌊(αL - V) / (2 * π)⌋ = kW := by
    refine hfl αL V kV kW ?_
    rw [show kW - kV = -1 by omega]
    push_cast
    exact ⟨by linarith [hVa.2], by linarith [hVa.1]⟩
  have hfVR : ⌊(αR - V) / (2 * π)⌋ = kW := by
    refine hfl αR V kV kW ?_
    rw [show kW - kV = -1 by omega]
    push_cast
    exact ⟨by linarith [hVa.2], by linarith [hVa.1]⟩
  -- the integer of the logarithm
  have hFαb : ∀ α : ℝ, F K (cis α) = x' → F K (cis α) ≠ b := by
    intro α hα h3
    rw [hα] at h3
    have h4 : arc τ₀ = arc 0 := sub_left_inj.1 h3
    rw [← h4] at h0
    exact h0 (mem_closedBall_self hρ.le)
  have hbP : b ∈ Pp := by
    have := harcP 0 ⟨le_rfl, hτ.1⟩
    exact this
  have hj : ∀ t : ℝ, F K (cis t) ≠ b → F K (cis t) + q ∈ ball (arc τ₀) ρ →
      ∃ j : ℤ, (cN N (cis t)).im - θ (F K (cis t) + q) - t = 2 * π * j := by
    intro t htb htm
    obtain ⟨h3, -, -⟩ := exists_boundary_N hK hNc hNe (norm_cis' t) htb
    set z := F K (cis t) with hz
    set y := θ (z + q) with hy
    have h4 := (hθa _ htm).2
    have h5 : z + q - arc 0 = z - b := by rw [hb]; ring
    rw [h5] at h4
    have hzb : z - b ≠ 0 := sub_ne_zero.2 htb
    have h6 : Complex.exp (cN N (cis t) - (y : ℂ) * I - (t : ℂ) * I) =
        ((‖z - b‖ / Real.exp T : ℝ) : ℂ) := by
      have h7 : (z - b) / cis y = (‖z - b‖ : ℂ) := by
        rw [div_eq_iff (show cis y ≠ 0 from Complex.exp_ne_zero _)]
        exact h4
      rw [Complex.exp_sub, Complex.exp_sub, h3, hcap,
        show Complex.exp ((y : ℂ) * I) = cis y from rfl,
        show Complex.exp ((t : ℂ) * I) = cis t from rfl, Complex.ofReal_div, ← h7]
      field_simp [show cis t ≠ 0 from Complex.exp_ne_zero _]
    have h8 : 0 < ‖z - b‖ / Real.exp T := div_pos (norm_pos_iff.2 hzb) (Real.exp_pos _)
    have h9 : Complex.exp (cN N (cis t) - (y : ℂ) * I - (t : ℂ) * I -
        (Real.log (‖z - b‖ / Real.exp T) : ℂ)) = 1 := by
      rw [Complex.exp_sub, h6, ← Complex.ofReal_exp, Real.exp_log h8,
        div_self (Complex.ofReal_ne_zero.2 h8.ne')]
    obtain ⟨j, hj⟩ := Complex.exp_eq_one_iff.1 h9
    refine ⟨j, ?_⟩
    have := congrArg Complex.im hj
    simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_one, mul_zero, add_zero, sub_zero, Complex.intCast_re, Complex.intCast_im,
      Complex.mul_re, zero_mul, Complex.re_ofNat, Complex.im_ofNat] at this
    linarith
  have hαm : ∀ α : ℝ, F K (cis α) = x' → F K (cis α) + q ∈ ball (arc τ₀) ρ := by
    intro α hα
    rw [hα, hx', sub_add_cancel]
    exact mem_ball_self hρ
  obtain ⟨jL, hjL⟩ := hj αL (hFαb _ haL) (hαm _ haL)
  obtain ⟨jR, hjR⟩ := hj αR (hFαb _ haR) (hαm _ haR)
  have hjj : jR = jL := by
    set Γ : ℝ → ℂ := fun t => F K (cis t) with hΓ
    have hΓc : ContinuousOn Γ (Icc αL αR) := hcisF.continuousOn
    have hΓe : Γ αL = Γ αR := by simp only [hΓ, haL, haR]
    have hΓmem : ∀ t ∈ Icc αL αR, Γ t = x' ∨ Γ t ∈ Fu := by
      intro t ht
      rcases eq_or_lt_of_le ht.1 with h3 | h3
      · exact Or.inl (by simp only [hΓ, ← h3, haL])
      rcases eq_or_lt_of_le ht.2 with h4 | h4
      · exact Or.inl (by simp only [hΓ, h4, haR])
      exact Or.inr (h1F ⟨t, ⟨h3, h4⟩, rfl⟩)
    have hdisP : ∀ z ∈ Pp, z ∉ Γ '' Icc αL αR := by
      rintro z hz ⟨t, ht, rfl⟩
      rcases hΓmem t ht with h3 | h3
      · exact hx'P (h3 ▸ hz)
      · exact disjoint_left.1 hPF hz h3
    have hdisE : ∀ z ∈ ext K, z ∉ Γ '' Icc αL αR := by
      rintro z hz ⟨t, -, rfl⟩
      exact Hull.ext_disjoint hz (hK.F_circle (norm_cis' t))
    have hext : ∀ z ∈ ext K, Unwound Γ αL αR z := by
      have h3 : IsPreconnected (ext K) := by
        rw [← hK.F_image]
        exact isPreconnected_punc.image _ hK.F_diff.continuousOn
      obtain ⟨M, hM⟩ := unwound_far hαlt.le hΓc hΓe
      have h4 : (𝓝[(puncDisc : Set ℂ)] (0 : ℂ)).NeBot := by
        rw [nhds_punc]; infer_instance
      have h5 := tendsto_norm_cocompact_atTop.comp (tendsto_F_zero hK)
      obtain ⟨y, hy1, hy2⟩ := ((h5.eventually_gt_atTop M).and self_mem_nhdsWithin).exists
      exact unwound_preconnected hαlt.le hΓc hΓe h3 hdisE (hK.F_mem hy2) (hM _ hy1)
    have hPu : ∀ z ∈ Pp, Unwound Γ αL αR z := by
      set β := (αR + αL + 2 * π) / 2 with hβ
      set p := F K (cis β) with hp
      have hpP : p ∈ Pp := h2P ⟨β, ⟨by rw [hβ]; linarith, by rw [hβ]; linarith⟩, rfl⟩
      have hCc : IsClosed (Γ '' Icc αL αR) := (isCompact_Icc.image_of_continuousOn hΓc).isClosed
      have hCne : (Γ '' Icc αL αR).Nonempty := ⟨Γ αL, mem_image_of_mem _ ⟨le_rfl, hαlt.le⟩⟩
      have hd : 0 < infDist p (Γ '' Icc αL αR) :=
        (hCc.notMem_iff_infDist_pos hCne).1 (hdisP p hpP)
      obtain ⟨z, hz, hzp⟩ : ∃ z ∈ ext K, ‖z - p‖ < infDist p (Γ '' Icc αL αR) := by
        have h3 := neBot_punc (norm_cis' β)
        have h4 : Tendsto (F K) (𝓝[(puncDisc : Set ℂ)] cis β) (𝓝 p) := by
          have h5 : ContinuousWithinAt (F K) (closedBall 0 1 \ {0}) (cis β) := by
            refine hK.F_cont _ ⟨mem_closedBall_zero_iff.2 (norm_cis' β).le, fun h6 => ?_⟩
            have h7 := norm_cis' β
            rw [mem_singleton_iff.1 h6, norm_zero] at h7
            exact zero_ne_one h7
          refine h5.mono_left (nhdsWithin_mono _ fun y hy => ?_)
          exact ⟨mem_closedBall_zero_iff.2 (mem_punc.1 hy).1.le, (mem_punc.1 hy).2⟩
        obtain ⟨y, hy1, hy2⟩ := ((h4.eventually (ball_mem_nhds p hd)).and
          self_mem_nhdsWithin).exists
        exact ⟨F K y, hK.F_mem hy2, by rwa [← dist_eq_norm]⟩
      have hpu : Unwound Γ αL αR p := by
        refine (unwound_near hΓc hΓe (z := p) (z' := z)
          (d := infDist p (Γ '' Icc αL αR)) (fun t ht => ?_) hzp).2 (hext z hz)
        rw [← dist_eq_norm, dist_comm]
        exact infDist_le_dist_of_mem (mem_image_of_mem _ ht)
      exact unwound_preconnected hαlt.le hΓc hΓe hS.past_conn hdisP hpP hpu
    obtain ⟨l, hlc, hle, hlab⟩ := hPu b hbP
    set Lg : ℝ → ℂ := fun t => cN N (cis t) - (t : ℂ) * I with hLg
    have hΓb : ∀ t ∈ Icc αL αR, Γ t ≠ b := by
      intro t ht h3
      exact hdisP b hbP ⟨t, ht, h3⟩
    have hLgc : ContinuousOn Lg (Icc αL αR) := by
      intro t ht
      refine ContinuousWithinAt.sub ?_ (by fun_prop)
      obtain ⟨-, -, h3⟩ := exists_boundary_N hK hNc hNe (norm_cis' t) (hΓb t ht)
      exact h3.comp continuous_cis'.continuousWithinAt fun y _ =>
        mem_sphere_zero_iff_norm.2 (norm_cis' y)
    have h3 : ∀ t ∈ Icc αL αR, Complex.exp (Lg t - l t + (T : ℂ)) = 1 := by
      intro t ht
      obtain ⟨h4, -, -⟩ := exists_boundary_N hK hNc hNe (norm_cis' t) (hΓb t ht)
      have h5 : Γ t - b ≠ 0 := sub_ne_zero.2 (hΓb t ht)
      rw [hLg]
      simp only
      rw [Complex.exp_add, Complex.exp_sub, Complex.exp_sub, h4, hle t ht, hcap,
        show Complex.exp ((t : ℂ) * I) = cis t from rfl, Complex.ofReal_exp]
      simp only [hΓ] at h5 ⊢
      field_simp [show cis t ≠ 0 from Complex.exp_ne_zero _]
    have h6 := const_of_exp_eq_one isPreconnected_Icc ((hLgc.sub hlc).add continuousOn_const) h3
      (left_mem_Icc.2 hαlt.le) (right_mem_Icc.2 hαlt.le)
    have h7 : Lg αL = Lg αR := by
      simp only [Pi.add_apply, Pi.sub_apply] at h6
      rw [hlab] at h6
      linear_combination h6
    have h8 := congrArg Complex.im h7
    simp only [hLg, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero] at h8
    have h9 : F K (cis αL) + q = F K (cis αR) + q := by rw [haL, haR]
    rw [h9] at hjL
    have h10 : 2 * π * (jR : ℝ) = 2 * π * jL := by linarith
    exact_mod_cast mul_left_cancel₀ h2π.ne' h10
  -- the values
  have haway : ∀ α : ℝ, F K (cis α) = x' → cis α ≠ cis W ∧ cis α ≠ cis V := by
    intro α hα
    constructor
    · intro h3
      rw [h3] at hα
      exact hx'F (hα ▸ htip)
    · intro h3
      rw [h3] at hα
      exact hx'P (hα ▸ hforce)
  have hrel2 : (2 + (2 - k)) * lam k = 2 * π * chi k := by
    rw [← hrel, hlam]
    field_simp
  have hVform : ∀ (α : ℝ) (j : ℤ), F K (cis α) = x' →
      (cN N (cis α)).im - θ (F K (cis α) + q) - α = 2 * π * j →
      Vt α = C + 2 * lam k * ⌊(α - W) / (2 * π)⌋ + (2 - k) * lam k * ⌊(α - V) / (2 * π)⌋ +
        2 * π * chi k * j := by
    intro α j hα hjα
    obtain ⟨h3, h4⟩ := haway α hα
    simp only [hVt]
    rw [harmonic_cis h3 h4, hrel, ← hlam]
    linear_combination (chi k) * hjα
  set m : ℤ := kW + jL with hm
  -- the integer is named by the lifted argument of the ray
  have hmj : m = -jθ := by
    have huT : uu ≤ T := (hu.trans (hs0.trans_le htt)).le
    have hs0T : s₀ < T := hs0.trans_le htt
    have hb' : b = e.η uu := by rw [hb, ← hηu, add_sub_cancel_right]
    have hx'' : x' = e.η s₀ := by rw [hx', ← hηs, add_sub_cancel_right]
    have hbK : b ∈ e.trace uu :=
      by
        rw [hb']
        exact mem_insert_of_mem _ (mem_image_of_mem _ (mem_Iic.2 le_rfl))
    have haL1 : ‖cis αL‖ = 1 := norm_cis' _
    have hx'0 : x' ≠ 0 := by
      rw [hx'']
      exact hne0 s₀ hs0T.le
    have hx'u : x' ∈ e.exterior uu := by
      rw [hx'']
      refine mem_exterior_of_near hg huT ?_ (a := cis αL) haL1 (by rw [← hKdef, haL, hx''])
      rintro (h3 | ⟨σ, hσ, h3⟩)
      · exact hne0 s₀ hs0T.le h3
      · exact disjoint_left.1 hfresh (mem_image_of_mem e.η ⟨hu, hs0T.le⟩)
          (show e.η s₀ ∈ e.trace uu by
            rw [← h3]
            exact mem_insert_of_mem _ (mem_image_of_mem _ hσ))
    obtain ⟨N0, hN0d, hN00, hN0e⟩ := exists_log_at hK (b := 0) hK.zero
    rw [hcap] at hN0e
    have hN0e' : ∀ v ∈ (puncDisc : Set ℂ),
        Complex.exp (N0 v) = v * F (e.trace T) v / Real.exp T := by
      intro v hv
      have h := hN0e v hv
      rwa [sub_zero] at h
    set r' : ℝ := αL - kW * (2 * π) with hr'
    have hcisr : cis r' = cis αL := by
      have h3 := cis_add_int αL (-kW)
      rw [show r' = αL + ((-kW : ℤ) : ℝ) * (2 * π) by rw [hr']; push_cast; ring]
      exact h3
    have hrI : r' ∈ Ioo (-(e.U T + e.X T)) (-(e.U T + e.X T) + 2 * π) := by
      have h3 : (kV : ℝ) = kW + 1 := by exact_mod_cast hkk
      have h4 := hVa.2
      rw [h3] at h4
      have h5 := hWa.1
      have hX2 : e.X T ≤ 2 * π := (hg.2.2.2 T le_rfl).1.2
      have h6 : W - V ≤ 2 * π := by
        rw [hW, hV]
        linarith
      rw [← hV]
      constructor
      · rw [hr']; linarith
      · rw [hr']; linarith
    have htip := hTA hρ heA uu s₀ hu hs0T hinj' hfresh hne0 htl hηs N0 hN0d hN00 hN0e' r' hrI
      (show F (e.trace T) (cis r') = e.η s₀ by rw [hcisr, ← hKdef, haL, hx''])
    rw [hcisr] at htip
    have hsplit' := cN_split hg huT hbK hNd hN0 (fun v hv => by have h := hNe v hv; rwa [hcap] at h) hN0d hN00 hN0e' haL1
      (by exact hFαb _ haL)
      (by rw [← hKdef, haL]; exact hx'0) (by rw [← hKdef, haL]; exact hx'u)
    rw [← hKdef, haL] at hsplit'
    have hjL' := hjL
    rw [haL, show x' + q = arc τ₀ by rw [hx', sub_add_cancel], hθj, hsplit', Complex.add_im,
      ← hb', ← hx''] at hjL'
    have h7 : (2 * π) * ((jL : ℝ) + kW + jθ) = 0 := by
      rw [hr'] at htip
      linear_combination -hjL' + htip
    have h8 : (jL : ℝ) + kW + jθ = 0 := (mul_eq_zero.1 h7).resolve_left h2π.ne'
    have h9 : jL + kW + jθ = 0 := by exact_mod_cast h8
    omega
  have hVL : Vt αL = C - 2 * lam k + m * period k := by
    rw [hVform αL jL haL hjL, hfWL, hfVL, hper, hm]
    push_cast
    linear_combination (kW : ℝ) * hrel2
  have hVR : Vt αR = C + m * period k := by
    rw [hVform αR jR haR hjR, hfWR, hfVR, hper, hm, hjj]
    push_cast
    linear_combination (kW : ℝ) * hrel2
  -- the values are constant near the two points
  have hconst : ∀ α : ℝ, F K (cis α) = x' → ∀ᶠ t in 𝓝 α, Vt t = Vt α := by
    intro α hα
    obtain ⟨h3, h4⟩ := haway α hα
    have hFb := hFαb α hα
    have hFm := hαm α hα
    have e1 : ∀ᶠ t in 𝓝 α, F K (cis t) ≠ b := (hcisF.tendsto α).eventually_ne hFb
    have e2 : ∀ᶠ t in 𝓝 α, F K (cis t) + q ∈ ball (arc τ₀) ρ :=
      ((hcisF.add continuous_const).tendsto α) (isOpen_ball.mem_nhds hFm)
    have e3 : ∀ᶠ t in 𝓝 α, cis t ≠ cis W := (continuous_cis'.tendsto α).eventually_ne h3
    have e4 : ∀ᶠ t in 𝓝 α, cis t ≠ cis V := (continuous_cis'.tendsto α).eventually_ne h4
    have hfloor : ∀ z : ℝ, cis α ≠ cis z →
        ∀ᶠ t in 𝓝 α, ⌊(t - z) / (2 * π)⌋ = ⌊(α - z) / (2 * π)⌋ := by
      intro z hz
      set n := ⌊(α - z) / (2 * π)⌋ with hn
      have h5 : (n : ℝ) < (α - z) / (2 * π) := by
        refine lt_of_le_of_ne (Int.floor_le _) fun h6 => hz ?_
        rw [eq_div_iff h2π.ne'] at h6
        have h7 : α = z + n * (2 * π) := by linarith
        rw [h7, cis_add_int]
      have h8 : (α - z) / (2 * π) < n + 1 := Int.lt_floor_add_one _
      have h9 : ContinuousAt (fun t : ℝ => (t - z) / (2 * π)) α := by fun_prop
      filter_upwards [h9.eventually_const_lt h5, h9.eventually_lt_const h8] with t ht1 ht2
      exact Int.floor_eq_iff.2 ⟨ht1.le, ht2⟩
    set gf : ℝ → ℝ := fun t => (cN N (cis t)).im - θ (F K (cis t) + q) - t with hgf
    have hgc : ContinuousAt gf α := by
      obtain ⟨-, -, h5⟩ := exists_boundary_N hK hNc hNe (norm_cis' α) hFb
      have h6 : ContinuousAt (fun t => cN N (cis t)) α := by
        rw [← continuousWithinAt_univ]
        exact h5.comp continuous_cis'.continuousWithinAt fun y _ =>
          mem_sphere_zero_iff_norm.2 (norm_cis' y)
      have h7 : ContinuousAt (fun t => θ (F K (cis t) + q)) α :=
        ContinuousAt.comp (g := θ) (hθ.continuousAt (isOpen_ball.mem_nhds hFm))
          (hcisF.add continuous_const).continuousAt
      exact ((Complex.continuous_im.continuousAt.comp h6).sub h7).sub continuousAt_id
    have e5 : ∀ᶠ t in 𝓝 α, gf t ∈ ball (gf α) (2 * π) := hgc.tendsto (ball_mem_nhds _ h2π)
    filter_upwards [e1, e2, e3, e4, e5, hfloor W h3, hfloor V h4] with t t1 t2 t3 t4 t5 t6 t7
    obtain ⟨j1, hj1⟩ := hj t t1 t2
    obtain ⟨j2, hj2⟩ := hj α hFb hFm
    have h10 : j1 = j2 := by
      rw [mem_ball, Real.dist_eq] at t5
      simp only [hgf, hj1, hj2] at t5
      rw [← mul_sub, abs_mul, abs_of_pos h2π] at t5
      have h11 : |(j1 : ℝ) - j2| < 1 :=
        lt_of_mul_lt_mul_left (by rwa [mul_one]) h2π.le
      have h12 : |j1 - j2| < 1 := by exact_mod_cast h11
      exact sub_eq_zero.1 (Int.abs_lt_one_iff.1 h12)
    have h13 : gf t = gf α := by simp only [hgf, hj1, hj2, h10]
    simp only [hgf] at h13
    simp only [hVt]
    rw [harmonic_cis t3 t4, harmonic_cis h3 h4, t6, t7, hrel]
    linear_combination (chi k) * h13
  -- the limits
  have hlimit : ∀ (θS w t' L r0 : ℝ) (l : Filter ℂ) (g : ℂ → ℂ), |w| < r0 →
      Tendsto (fun z => J K (arcSide arc θS z - q)) (𝓝[halfDisk r0] (w : ℂ)) (𝓝 (cis t')) →
      Tendsto Δ (𝓝[(puncDisc : Set ℂ)] cis t') (𝓝 L) →
      (∀ᶠ z in l, g z ∈ ball (arc τ₀) ρ \ arc '' Icc 0 1) →
      Tendsto (fun z => J (baseArc arc) (g z - arc 0)) l (𝓝 (cis (θS + w))) →
      Tendsto (fun z => e.mean (Seed.flow k 0 0) T (g z - q) -
        arcField k (arc '' Icc 0 1) (arc 0) θ (g z)) l (𝓝 L) := by
    intro θS w t' L r0 l g hw hlim hΔt hgm hvt
    set v : ℂ → ℂ := fun z => J (baseArc arc) (g z - arc 0) with hv
    set z' : ℂ → ℂ := fun z => (w : ℂ) - I * Complex.log (v z * cis (-(θS + w))) with hz'
    have h1c : cis (θS + w) * cis (-(θS + w)) = 1 := by
      rw [cis_mul_cis_neg, sub_self]
      simp [cis]
    have h3 : Tendsto (fun z => v z * cis (-(θS + w))) l (𝓝 1) := by
      rw [← h1c]
      exact hvt.mul_const _
    have h4 : Tendsto z' l (𝓝 (w : ℂ)) := by
      have h5 := h3.clog (show (1 : ℂ) ∈ slitPlane from one_mem_slitPlane)
      rw [Complex.log_one] at h5
      have h6 := (h5.const_mul I).const_sub (w : ℂ)
      rwa [mul_zero, sub_zero] at h6
    have hvp : ∀ᶠ z in l, v z ∈ (puncDisc : Set ℂ) ∧ arcSide arc θS (z' z) = g z ∧
        0 < (z' z).im ∧ g z - q ∈ ext K := by
      filter_upwards [hgm] with z hz
      have h5 : g z - arc 0 ∈ ext (baseArc arc) := h.mem_ext hz.2
      have h6 : v z ∈ (puncDisc : Set ℂ) := h.hull.J_mem h5
      obtain ⟨h7, h8⟩ := mem_punc.1 h6
      have h9 : v z * cis (-(θS + w)) ≠ 0 := mul_ne_zero h8 (Complex.exp_ne_zero _)
      have h10 : Complex.exp (((θS : ℂ) + z' z) * I) = v z := by
        have e1 : ((θS : ℂ) + z' z) * I =
            ((θS + w : ℝ) : ℂ) * I + Complex.log (v z * cis (-(θS + w))) := by
          rw [hz']
          push_cast
          linear_combination (-Complex.log (v z * cis (-(θS + w)))) * Complex.I_mul_I
        rw [e1, Complex.exp_add, Complex.exp_log h9,
          show Complex.exp (((θS + w : ℝ) : ℂ) * I) = cis (θS + w) from rfl, mul_left_comm, h1c,
          mul_one]
      refine ⟨h6, ?_, ?_, hF1 _ hz.1 hz.2⟩
      · rw [arcSide, h10, hv]
        simp only
        rw [h.hull.F_J h5, sub_add_cancel]
      · have h11 : (z' z).im = -Real.log ‖v z‖ := by
          rw [hz']
          simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
            zero_mul, one_mul, zero_add, zero_sub, Complex.log_re, norm_mul, norm_cis', mul_one]
        rw [h11]
        exact neg_pos.2 (Real.log_neg (norm_pos_iff.2 h8) h7)
    have h5 : Tendsto z' l (𝓝[halfDisk r0] (w : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨h4, ?_⟩
      have h6 : ‖(w : ℂ)‖ < r0 := by rwa [Complex.norm_real, Real.norm_eq_abs]
      filter_upwards [hvp, h4.norm.eventually_lt_const h6] with z hz hzn
      exact mem_halfDisk'.2 ⟨hz.2.2.1, hzn⟩
    have h7 : Tendsto (fun z => J K (g z - q)) l (𝓝[(puncDisc : Set ℂ)] cis t') := by
      refine tendsto_nhdsWithin_iff.2 ⟨(hlim.comp h5).congr' ?_, ?_⟩
      · filter_upwards [hvp] with z hz
        show J K (arcSide arc θS (z' z) - q) = J K (g z - q)
        rw [hz.2.1]
      · filter_upwards [hvp] with z hz
        exact hK.J_mem hz.2.2.2
    refine (hΔt.comp h7).congr' ?_
    filter_upwards [hvp] with z hz
    simp only [Function.comp_apply, hΔ]
    rw [hK.F_J hz.2.2.2, sub_add_cancel]
  -- conclusion
  have hfin : ∀ (θS r r0 : ℝ) (θT : ℝ → ℝ) (α L : ℝ), 0 < r → r ≤ r0 → ContinuousOn θT (Ioo (-r) r) →
      cis (θT 0) = cis α → F K (cis α) = x' → Vt α = L →
      (∀ w ∈ Ioo (-r) r,
        Tendsto (fun z => J K (arcSide arc θS z - q)) (𝓝[halfDisk r0] (w : ℂ))
          (𝓝 (cis (θT w))) ∧
        (cis (θT w) ≠ cis W → cis (θT w) ≠ cis V →
          Tendsto Δ (𝓝[(puncDisc : Set ℂ)] cis (θT w)) (𝓝 (Vt (θT w))))) →
      ∀ᶠ w in 𝓝 (0 : ℝ), ∀ (l : Filter ℂ) (g : ℂ → ℂ),
        (∀ᶠ z in l, g z ∈ ball (arc τ₀) ρ \ arc '' Icc 0 1) →
        Tendsto (fun z => J (baseArc arc) (g z - arc 0)) l (𝓝 (cis (θS + w))) →
        Tendsto (fun z => e.mean (Seed.flow k 0 0) T (g z - q) -
          arcField k (arc '' Icc 0 1) (arc 0) θ (g z)) l (𝓝 L) := by
    intro θS r r0 θT α L hr hr0 hcT h0α hFα hVα hdata
    have h0I : (0 : ℝ) ∈ Ioo (-r) r := ⟨neg_lt_zero.2 hr, hr⟩
    have hTc : ContinuousAt θT 0 := hcT.continuousAt (Ioo_mem_nhds h0I.1 h0I.2)
    -- a representative of `α` near `θT 0`
    have hsh : ∀ w : ℝ, cis (θT w) = cis (θT w + (α - θT 0)) := by
      intro w
      have h3 : cis (α - θT 0) = 1 := by
        rw [← cis_mul_cis_neg, ← h0α, cis_mul_cis_neg, sub_self]
        simp [cis]
      have h4 : cis (θT w + (α - θT 0)) = cis (θT w) * cis (α - θT 0) := by
        unfold cis
        rw [← Complex.exp_add, Complex.ofReal_add, add_mul]
      rw [h4, h3, mul_one]
    have hsT : Tendsto (fun w => θT w + (α - θT 0)) (𝓝 0) (𝓝 α) := by
      have := hTc.tendsto.add_const (α - θT 0)
      rwa [add_sub_cancel] at this
    have e1 : ∀ᶠ w in 𝓝 (0 : ℝ), Vt (θT w) = L := by
      filter_upwards [hsT.eventually (hconst α hFα)] with w hw
      rw [hVtp _ _ (hsh w), hw, hVα]
    obtain ⟨h3, h4⟩ := haway α hFα
    have hcc : Tendsto (fun w => cis (θT w)) (𝓝 0) (𝓝 (cis α)) := by
      rw [← h0α]
      exact continuous_cis'.continuousAt.tendsto.comp hTc.tendsto
    filter_upwards [e1, hcc.eventually_ne h3, hcc.eventually_ne h4,
      (Ioo_mem_nhds h0I.1 h0I.2 : Ioo (-r) r ∈ 𝓝 (0 : ℝ))] with w w1 w2 w3 w4
    intro l g hgm hvt
    refine hlimit θS w (θT w) L r0 l g ?_ (hdata w w4).1 ?_ hgm hvt
    · exact (abs_lt.2 w4).trans_le hr0
    · rw [← w1]
      exact (hdata w w4).2 w2 w3
  have eL := hfin P.θL rL r0L θTL αL (C - 2 * lam k + m * period k) hrL hrL0 hcL rfl haL hVL
    fun w hw => ⟨(hL w hw).2.2.1, (hL w hw).2.2.2.2.2⟩
  have eR := hfin P.θR rR r0R θTR αR (C + m * period k) hrR hrR0 hcR hcisR.symm haR hVR
    fun w hw => ⟨(hR w hw).2.2.1, (hR w hw).2.2.2.2.2⟩
  obtain ⟨r, hr, hrb⟩ := Metric.eventually_nhds_iff_ball.1 (eL.and eR)
  rw [← hmj]
  refine ⟨r, hr, fun w hw l g hgm => ?_⟩
  have hwb : w ∈ ball (0 : ℝ) r := by
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt]
    exact hw
  exact ⟨fun hvt => (hrb w hwb).1 l g hgm hvt, fun hvt => (hrb w hwb).2 l g hgm hvt⟩

end IGBlueprint.PrintedP5
