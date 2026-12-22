import IGBlueprint.Lib.N27_4_CutZero
import IGBlueprint.Lib.N27_4_CutPocket
import IGBlueprint.Lib.N27_4_RefSample
import IGBlueprint.Lib.N27_4Secant

/-! The integer in the angle clause is zero for a visible curve (Node 27.4, H3d).

The visible incoming curve is bounded and starts at a real point, so the integer cannot be read at a
far time of the curve. The past of the curve lies off the pocket, hence the chart of the cut read in
the corridor is defined on the whole pocket, and the identity at the cut extends to a far point of
the pocket. There both sides differ by less than one turn. -/

open Set Filter Topology Complex Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE IGBlueprint.N27_4HeldCut
open N27_4LandingAngle
open IGBlueprint.Lib.N4_2 (dd)
open QuantumZipper (Hbar)

/-- A univalent map has a continuous inverse on its image. -/
theorem continuousOn_invFunOn_of_univalent {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hUc : IsPreconnected U) (hUn : U.Nontrivial) (hfd : DifferentiableOn ℂ f U)
    (hfi : InjOn f U) : ContinuousOn (Function.invFunOn f U) (f '' U) := by
  have hop : ∀ s ⊆ U, IsOpen s → IsOpen (f '' s) := by
    rcases (hfd.analyticOnNhd hU).is_constant_or_isOpen hUc with ⟨c, hc⟩ | h
    · obtain ⟨x, hx, y, hy, hxy⟩ := hUn
      exact absurd (hfi hx hy ((hc x hx).trans (hc y hy).symm)) hxy
    · exact h
  have hinv : ∀ y ∈ U, Function.invFunOn f U (f y) = y := fun y hy => hfi.leftInvOn_invFunOn hy
  rintro _ ⟨x, hx, rfl⟩
  rw [ContinuousWithinAt, hinv x hx]
  refine tendsto_def.2 fun N hN => ?_
  obtain ⟨V, hVN, hVo, hxV⟩ := _root_.mem_nhds_iff.1 hN
  have h1 : f '' (V ∩ U) ∈ 𝓝 (f x) :=
    (hop _ inter_subset_right (hVo.inter hU)).mem_nhds ⟨x, ⟨hxV, hx⟩, rfl⟩
  refine mem_nhdsWithin_of_mem_nhds (mem_of_superset h1 ?_)
  rintro _ ⟨y, hy, rfl⟩
  change Function.invFunOn f U (f y) ∈ N
  rw [hinv y hy.2]
  exact hVN hy.1

/-- Shortly after the cut the curve of the cut stage is off the real line. -/
theorem pocketCut_inner {σ : ℝ} {Q : Stage} {P f : ℂ → ℂ} {a b : ℝ → ℂ} {X : ℝ → ℝ}
    {φ : ℝ → ℝ≥0} {s₁ t₀ : ℝ} (hc : PocketCut σ Q P f a b X φ s₁ t₀) :
    ∃ v₀ ∈ Ioo t₀ 1, ∀ u ∈ Ioc t₀ v₀, Q.η (φ u) ∈ QuantumZipper.H := by
  have ht1 := hc.t_mem.2
  have hηc : Continuous Q.η := by
    have h1 := hc.gen.1.2.1
    rw [hc.life] at h1
    simpa only [le_top, setOf_true, continuousOn_univ] using h1
  have hη0 : Q.η 0 = 0 := hc.gen.1.1
  have h1 : ContinuousOn (fun u => ‖Q.η (φ u)‖) (Ico t₀ 1) :=
    (hηc.comp_continuousOn hc.φ_cont).norm
  have h2 : ∀ᶠ y in 𝓝 ‖Q.η (φ t₀)‖, y < 1 :=
    eventually_lt_nhds (by rw [hc.φ_zero, hη0, norm_zero]; exact one_pos)
  have h3 : ∀ᶠ u in 𝓝[Ico t₀ 1] t₀, ‖Q.η (φ u)‖ < 1 := (h1 t₀ ⟨le_rfl, ht1⟩).tendsto.eventually h2
  obtain ⟨δ, hδ, h4⟩ := Metric.mem_nhdsWithin_iff.1 h3
  set m : ℝ := min (δ / 2) ((1 - t₀) / 2) with hm
  have hm0 : 0 < m := lt_min (half_pos hδ) (by linarith)
  have hm1 : m ≤ δ / 2 := min_le_left _ _
  have hm2 : m ≤ (1 - t₀) / 2 := min_le_right _ _
  refine ⟨t₀ + m, ⟨by linarith, by linarith⟩, fun u hu => ?_⟩
  have hu1 : u < 1 := by linarith [hu.2]
  have hball : u ∈ ball t₀ δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith [hu.1])]
    linarith [hu.2]
  have h5 : ‖Q.η (φ u)‖ < 1 := h4 ⟨hball, hu.1.le, hu1⟩
  have h6 : 0 ≤ (Q.η (φ u)).im := hc.η_mem (φ u)
  rcases h6.eq_or_lt with h | h
  · exfalso
    have h7 := hc.hits _ (hc.φ_pos ⟨hu.1, hu1⟩) h.symm
    have h8 := Complex.abs_re_le_norm (Q.η (φ u))
    rcases hc.sign with hs | hs
    · rw [hs, one_mul] at h7
      linarith [le_abs_self (Q.η (φ u)).re]
    · rw [hs, neg_one_mul] at h7
      linarith [neg_abs_le (Q.η (φ u)).re]
  · exact h

/-- The lift of the divided differences of the cut map extends to the base point `0`. -/
theorem exists_base_lift {P : ℂ → ℂ} {α : ℂ → ℝ} (hPc : ContinuousOn P Hbar)
    (hPd : DifferentiableOn ℂ P QuantumZipper.H) (hα : Lift QuantumZipper.H P α)
    (hPi : InjOn P QuantumZipper.H) (hP0 : P 0 ∉ P '' QuantumZipper.H) :
    ∃ L : ℂ × ℂ → ℝ,
      ContinuousOn L (insert (0 : ℂ) QuantumZipper.H ×ˢ QuantumZipper.H) ∧
      (∀ p ∈ insert (0 : ℂ) QuantumZipper.H ×ˢ QuantumZipper.H, ArgOf (L p) (dd P p.1 p.2)) ∧
      ∀ z ∈ QuantumZipper.H, L (z, z) = α z := by
  have convH : Convex ℝ QuantumZipper.H := convex_halfSpace_im_gt 0
  have h0bar : (0 : ℂ) ∈ Hbar := by
    change (0 : ℝ) ≤ (0 : ℂ).im
    simp
  have hI : (I : ℂ) ∈ QuantumZipper.H := by
    change 0 < (I : ℂ).im
    simp
  set S : Set ℂ := insert (0 : ℂ) QuantumZipper.H with hSdef
  have hSbar : S ⊆ Hbar := insert_subset h0bar QuantumZipper.H_subset_Hbar
  have hSc : Convex ℝ S := by
    refine convex_iff_forall_pos.2 fun p hp q hq a c ha hc hac => ?_
    rcases hp with rfl | hp <;> rcases hq with rfl | hq
    · left
      rw [← add_smul, hac, one_smul]
    · right
      have hq' : 0 < q.im := hq
      change 0 < (a • (0 : ℂ) + c • q).im
      simpa using mul_pos hc hq'
    · right
      have hp' : 0 < p.im := hp
      change 0 < (a • p + c • (0 : ℂ)).im
      simpa using mul_pos ha hp'
    · exact Or.inr (convH hp hq ha.le hc.le hac)
  have hne : ∀ w ∈ QuantumZipper.H, (0 : ℂ) ≠ w := fun w hw h => by
    have hw' : 0 < w.im := hw
    rw [← h] at hw'
    simp at hw'
  have hPne : ∀ w ∈ QuantumZipper.H, P 0 ≠ P w := fun w hw h => hP0 ⟨w, hw, h.symm⟩
  have hddc : ContinuousOn (fun p : ℂ × ℂ => dd P p.1 p.2) (S ×ˢ QuantumZipper.H) := by
    rintro ⟨z, w⟩ ⟨hz, hw⟩
    rcases hz with rfl | hz
    · have hne' : (0 : ℂ) ≠ w := hne w hw
      have hev : (fun p : ℂ × ℂ => dd P p.1 p.2) =ᶠ[𝓝[S ×ˢ QuantumZipper.H] ((0 : ℂ), w)]
          fun p => (P p.1 - P p.2) / (p.1 - p.2) := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds
          ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds
            (show ((0 : ℂ), w) ∈ {p : ℂ × ℂ | p.1 ≠ p.2} from hne'))] with p hp
        exact N27_4LandingAngle.dd_of_ne hp
      refine ContinuousWithinAt.congr_of_eventuallyEq ?_ hev (N27_4LandingAngle.dd_of_ne hne')
      have h1 : ContinuousWithinAt (fun p : ℂ × ℂ => P p.1) (S ×ˢ QuantumZipper.H) ((0 : ℂ), w) :=
        ContinuousWithinAt.comp (g := P) (f := Prod.fst) (t := Hbar) (hPc _ h0bar)
          continuous_fst.continuousWithinAt fun p hp => hSbar hp.1
      have h2 : ContinuousWithinAt (fun p : ℂ × ℂ => P p.2) (S ×ˢ QuantumZipper.H) ((0 : ℂ), w) :=
        ContinuousWithinAt.comp (g := P) (f := Prod.snd) (t := Hbar)
          (hPc _ (QuantumZipper.H_subset_Hbar hw)) continuous_snd.continuousWithinAt
          fun p hp => QuantumZipper.H_subset_Hbar hp.2
      exact (h1.sub h2).div (continuous_fst.sub continuous_snd).continuousWithinAt
        (sub_ne_zero.2 hne')
    · exact ((N4_2.continuousOn_dd QuantumZipper.isOpen_H hPd).continuousAt
        ((QuantumZipper.isOpen_H.prod QuantumZipper.isOpen_H).mem_nhds
          ⟨hz, hw⟩)).continuousWithinAt
  have hddne : ∀ p ∈ S ×ˢ QuantumZipper.H, dd P p.1 p.2 ≠ 0 := by
    rintro ⟨z, w⟩ ⟨hz, hw⟩
    change dd P z w ≠ 0
    rcases hz with rfl | hz
    · rw [N27_4LandingAngle.dd_of_ne (hne w hw)]
      exact div_ne_zero (sub_ne_zero.2 (hPne w hw)) (sub_ne_zero.2 (hne w hw))
    · rcases eq_or_ne z w with rfl | h
      · rw [N27_4LandingAngle.dd_self]
        exact (hα.2 z hz).1
      · rw [N27_4LandingAngle.dd_of_ne h]
        exact div_ne_zero (sub_ne_zero.2 fun e => h (hPi hz hw e)) (sub_ne_zero.2 h)
  have hcmem : ((I : ℂ), (I : ℂ)) ∈ S ×ˢ QuantumZipper.H := ⟨mem_insert_of_mem _ hI, hI⟩
  obtain ⟨L, hLc, hLa, hLI⟩ := exists_lift ((hSc.prod convH).starConvex hcmem) hcmem
    (q := fun p : ℂ × ℂ => dd P p.1 p.2) hddc hddne (θ := α I)
    (by change ArgOf (α I) (dd P I I); rw [N27_4LandingAngle.dd_self]; exact hα.2 I hI)
  have hmem : ∀ z ∈ QuantumZipper.H, (z, z) ∈ S ×ˢ QuantumZipper.H := fun z hz =>
    ⟨mem_insert_of_mem _ hz, hz⟩
  refine ⟨L, hLc, hLa, ?_⟩
  refine N5_3LiftBase.arg_lifts_eqOn convH.isPreconnected (f := deriv P)
    (a := fun z => L (z, z)) ?_ hα.1 (fun z hz => ?_) hα.2 hI hLI
  · exact hLc.comp (continuousOn_id.prodMk continuousOn_id) hmem
  · have h1 := hLa (z, z) (hmem z hz)
    rwa [show dd P (z, z).1 (z, z).2 = deriv P z from N27_4LandingAngle.dd_self z] at h1

/-- **H3d, integer zero for a visible curve.** The angle clause of the cut holds for the given lift
of `f` when the incoming curve is bounded and starts at a real point. -/
theorem cutAngle_zero_of_visible {σ : ℝ} {Q : Stage} {P f : ℂ → ℂ} {α a₀ : ℂ → ℝ} {a b : ℝ → ℂ}
    {X : ℝ → ℝ} {φ : ℝ → ℝ≥0} {s₁ t₀ : ℝ} {A : ℝ → ℝ → ℝ} {x l R₀ C R₁ : ℝ} {μ : ℂ}
    (hc : PocketCut σ Q P f a b X φ s₁ t₀) (ht₀ : 0 < t₀)
    (hPd : DifferentiableOn ℂ P QuantumZipper.H) (hα : Lift QuantumZipper.H P α)
    (hPH : MapsTo P QuantumZipper.H QuantumZipper.H) (hx : (P x).im = 0)
    (hsmall : ∀ᶠ z in 𝓝[QuantumZipper.H] (x : ℂ), |α z| < π / 2)
    (hfd : DifferentiableOn ℂ f QuantumZipper.H) (ha₀ : Lift QuantumZipper.H f a₀) (hl : 0 < l)
    (hfar : ∀ w ∈ QuantumZipper.H, R₀ < ‖w‖ → ‖f w - ((l : ℂ) * w + μ)‖ ≤ C)
    (hhigh : ∀ w ∈ QuantumZipper.H, R₁ < w.im → |a₀ w| < π / 2)
    (hfb : ∀ N : ℝ, ∃ M : ℝ, ∀ w ∈ QuantumZipper.H, ‖w‖ ≤ N → ‖f w‖ ≤ M)
    (hsub : P '' QuantumZipper.H ⊆ f '' QuantumZipper.H)
    (hA : liftedSecants (Ico (0 : ℝ) 1) b A) (hbc : ContinuousOn b (Ico 0 1))
    (hb0 : (b 0).im = 0) (hA0 : ∀ t ∈ Ioo (0 : ℝ) 1, A 0 t = (b t - b 0).arg) :
    CutAngle Q P f α a₀ b φ t₀ A := by
  obtain ⟨n, Lf, LP, M, hLf, hLPd, hid, hcut, hLPc, hLPa, hMc, -, hM0⟩ :=
    cutAngle_shift hc hPd hα hfd ha₀ hA
  suffices hn : n = 0 by
    have e : (fun z => a₀ z + (n : ℝ) * (2 * π)) = a₀ := by
      funext z
      simp [hn]
    rwa [e] at hcut
  have convH : Convex ℝ QuantumZipper.H := convex_halfSpace_im_gt 0
  have hI : (I : ℂ) ∈ QuantumZipper.H := by
    change 0 < (I : ℂ).im
    simp
  have hPi : InjOn P QuantumZipper.H := hc.P_inj.mono subset_union_left
  have hP0 : P 0 ∉ P '' QuantumZipper.H := by
    have h1 := hc.P_real 0
    rwa [Complex.ofReal_zero] at h1
  have ht01 : t₀ ∈ Ioo (0 : ℝ) 1 := ⟨ht₀, hc.t_mem.2⟩
  have hηc : Continuous Q.η := by
    have h1 := hc.gen.1.2.1
    rw [hc.life] at h1
    simpa only [le_top, setOf_true, continuousOn_univ] using h1
  have hη0 : Q.η 0 = 0 := hc.gen.1.1
  -- the lift of the cut map up to the base point
  obtain ⟨L, hLc, hLa, hLd⟩ := exists_base_lift hc.P_cont hPd hα hPi hP0
  have hHS : QuantumZipper.H ×ˢ QuantumZipper.H ⊆
      insert (0 : ℂ) QuantumZipper.H ×ˢ QuantumZipper.H :=
    prod_mono (subset_insert _ _) Subset.rfl
  have hLLP : EqOn LP L (QuantumZipper.H ×ˢ QuantumZipper.H) :=
    N5_3LiftBase.arg_lifts_eqOn (convH.prod convH).isPreconnected
      (f := fun p : ℂ × ℂ => dd P p.1 p.2)
      (hLPc.mono fun p hp => ⟨Or.inl hp.1, Or.inl hp.2, fun _ => hp.1⟩) (hLc.mono hHS) hLPa
      (fun p hp => hLa p (hHS hp)) (z₀ := ((I : ℂ), (I : ℂ))) ⟨hI, hI⟩
      (by rw [hLPd I hI, hLd I hI])
  -- one time shortly after the cut
  obtain ⟨v₀, hv₀, hin⟩ := pocketCut_inner hc
  have hv01 : v₀ ∈ Ioo (0 : ℝ) 1 := ⟨ht₀.trans hv₀.1, hv₀.2⟩
  set w₀ : ℂ := Q.η (φ v₀) with hw₀def
  have hw₀ : w₀ ∈ QuantumZipper.H := hin v₀ ⟨hv₀.1, le_rfl⟩
  have hφ0 : 0 < φ v₀ := hc.φ_pos hv₀
  have hφc : ContinuousOn φ (Ico t₀ v₀) := hc.φ_cont.mono (Ico_subset_Ico_right hv₀.2.le)
  have hφη : ContinuousOn (fun u => Q.η (φ u)) (Ico t₀ v₀) := hηc.comp_continuousOn hφc
  have hφη0 : Q.η (φ t₀) = 0 := by rw [hc.φ_zero, hη0]
  have hcl : Ico t₀ v₀ ⊆ closure (Ioo t₀ v₀) := by
    rw [closure_Ioo hv₀.1.ne]
    exact Ico_subset_Icc_self
  have hmemI : Ico t₀ v₀ ⊆ Ioo (0 : ℝ) 1 := fun u hu => ⟨ht₀.trans_le hu.1, hu.2.trans hv₀.2⟩
  have htI : t₀ ∈ Ico t₀ v₀ := ⟨le_rfl, hv₀.1⟩
  have hbI : ContinuousOn b (Ico t₀ v₀) := hc.b_cont.mono hmemI
  have hP0f : f (b t₀) = P 0 := by
    have h1 : EqOn (fun u => f (b u)) (fun u => P (Q.η (φ u))) (Ioo t₀ v₀) := fun u hu =>
      hc.φ_eq u ⟨hu.1, hu.2.trans hv₀.2⟩
    have h2 : f (b t₀) = P (Q.η (φ t₀)) :=
      h1.of_subset_closure (hc.f_cont.comp hbI fun u hu => hc.b_H u (hmemI hu))
        (hc.P_cont.comp hφη fun u _ => hc.η_mem _) Ioo_subset_Ico_self hcl htI
    rwa [hφη0] at h2
  -- the identity at the cut
  have hE0 : Lf (b t₀, b v₀) + A t₀ v₀ + (n : ℝ) * (2 * π) = L (0, w₀) + arg w₀ := by
    have h1 : EqOn (fun u => Lf (b u, b v₀) + A u v₀ + (n : ℝ) * (2 * π))
        (fun u => L (Q.η (φ u), w₀) + M ((φ u : ℝ), (φ v₀ : ℝ))) (Ioo t₀ v₀) := fun u hu => by
      have h2 := (hid u v₀ hu.1 hu.2 hv₀.2).2.2
      have h3 := hLLP (show (Q.η (φ u), w₀) ∈ QuantumZipper.H ×ˢ QuantumZipper.H from
        ⟨hin u ⟨hu.1, hu.2.le⟩, hw₀⟩)
      change Lf (b u, b v₀) + A u v₀ + (n : ℝ) * (2 * π) =
        L (Q.η (φ u), w₀) + M ((φ u : ℝ), (φ v₀ : ℝ))
      rw [← h3]
      exact h2
    have hcL : ContinuousOn (fun u => Lf (b u, b v₀) + A u v₀ + (n : ℝ) * (2 * π))
        (Ico t₀ v₀) := by
      refine (ContinuousOn.add ?_ ?_).add continuousOn_const
      · exact hLf.cont.comp (hbI.prodMk continuousOn_const) fun u hu =>
          ⟨hc.b_H u (hmemI hu), hc.b_H v₀ hv01⟩
      · exact hA.1.comp (continuousOn_id.prodMk continuousOn_const) fun u hu =>
          ⟨Ioo_subset_Ico_self (hmemI hu), Ioo_subset_Ico_self hv01, hu.2⟩
    have hcR : ContinuousOn (fun u => L (Q.η (φ u), w₀) + M ((φ u : ℝ), (φ v₀ : ℝ)))
        (Ico t₀ v₀) := by
      refine ContinuousOn.add ?_ ?_
      · refine hLc.comp (hφη.prodMk continuousOn_const) fun u hu => ⟨?_, hw₀⟩
        rcases hu.1.eq_or_lt with h | h
        · refine Or.inl ?_
          change Q.η (φ u) = 0
          rw [← h, hφη0]
        · exact Or.inr (hin u ⟨h, hu.2.le⟩)
      · refine hMc.comp ((NNReal.continuous_coe.comp_continuousOn hφc).prodMk
          continuousOn_const) fun u hu => ⟨NNReal.coe_nonneg _, NNReal.coe_lt_coe.2 ?_⟩
        exact hc.φ_mono ⟨hu.1, hu.2.trans hv₀.2⟩ ⟨hv₀.1.le, hv₀.2⟩ hu.2
    have h4 : Lf (b t₀, b v₀) + A t₀ v₀ + (n : ℝ) * (2 * π) =
        L (Q.η (φ t₀), w₀) + M ((φ t₀ : ℝ), (φ v₀ : ℝ)) :=
      h1.of_subset_closure hcL hcR Ioo_subset_Ico_self hcl htI
    have h5 : M ((φ t₀ : ℝ), (φ v₀ : ℝ)) = arg w₀ := by
      rw [hc.φ_zero, NNReal.coe_zero, hM0 _ (NNReal.coe_pos.2 hφ0), Real.toNNReal_coe]
    rw [h4, h5, hφη0]
  -- the chart of the cut read in the corridor
  set F : ℂ → ℂ := fun w => Function.invFunOn f QuantumZipper.H (P w) with hFdef
  have hFex : ∀ w ∈ QuantumZipper.H, ∃ z ∈ QuantumZipper.H, f z = P w := fun w hw =>
    hsub ⟨w, hw, rfl⟩
  have hFH : ∀ w ∈ QuantumZipper.H, F w ∈ QuantumZipper.H := fun w hw =>
    Function.invFunOn_mem (hFex w hw)
  have hfF : ∀ w ∈ QuantumZipper.H, f (F w) = P w := fun w hw =>
    Function.invFunOn_eq (hFex w hw)
  have hnt : QuantumZipper.H.Nontrivial := by
    refine ⟨I, hI, 2 * I, ?_, fun h => ?_⟩
    · change 0 < (2 * I : ℂ).im
      simp
    · have h1 := congrArg Complex.im h
      norm_num at h1
  have hFc : ContinuousOn F QuantumZipper.H :=
    (continuousOn_invFunOn_of_univalent QuantumZipper.isOpen_H convH.isPreconnected hnt hfd
      hc.f_inj).comp (hc.P_cont.mono QuantumZipper.H_subset_Hbar) fun w hw => hsub ⟨w, hw, rfl⟩
  have hFw₀ : F w₀ = b v₀ :=
    hc.f_inj (hFH w₀ hw₀) (hc.b_H v₀ hv01) ((hfF w₀ hw₀).trans (hc.φ_eq v₀ hv₀).symm)
  -- the secants from the past of the curve to the pocket
  have hbn : ∀ s ∈ Icc 0 t₀, ∀ w ∈ QuantumZipper.H, F w - b s ≠ 0 := by
    intro s hs w hw he
    have he' : F w = b s := sub_eq_zero.1 he
    rcases hs.1.eq_or_lt with h | h
    · have h1 : 0 < (F w).im := hFH w hw
      rw [he', ← h, hb0] at h1
      exact lt_irrefl _ h1
    · exact hc.b_past s ⟨h, hs.2⟩ ⟨w, hw, by rw [← he', hfF w hw]⟩
  have hbD : ContinuousOn b (Icc 0 t₀) := hbc.mono fun s hs => ⟨hs.1, hs.2.trans_lt ht01.2⟩
  have hqc : ContinuousOn (fun p : ℝ × ℂ => F p.2 - b p.1) (Icc 0 t₀ ×ˢ QuantumZipper.H) :=
    (hFc.comp continuousOn_snd fun p hp => hp.2).sub
      (hbD.comp continuousOn_fst fun p hp => hp.1)
  have h0t : (0 : ℝ) ∈ Icc 0 t₀ := ⟨le_rfl, ht₀.le⟩
  have htt : t₀ ∈ Icc 0 t₀ := ⟨ht₀.le, le_rfl⟩
  have hDc : ((0 : ℝ), (I : ℂ)) ∈ Icc 0 t₀ ×ˢ QuantumZipper.H := ⟨h0t, hI⟩
  obtain ⟨Θ, hΘc, hΘa, hΘI⟩ := exists_lift (((convex_Icc 0 t₀).prod convH).starConvex hDc) hDc
    (q := fun p : ℝ × ℂ => F p.2 - b p.1) hqc (fun p hp => hbn p.1 hp.1 p.2 hp.2)
    (θ := (F I - b 0).arg) (N6_4.argOf_arg (hbn 0 h0t I hI))
  have hF0H : ∀ w ∈ QuantumZipper.H, F w - b 0 ∈ QuantumZipper.H := fun w hw => by
    have h1 : 0 < (F w).im := hFH w hw
    change 0 < (F w - b 0).im
    rwa [Complex.sub_im, hb0, sub_zero]
  have hne0 : ∀ w ∈ QuantumZipper.H, w ≠ 0 := fun w hw h => by
    have hw' : 0 < w.im := hw
    rw [h] at hw'
    simp at hw'
  have hargH : ContinuousOn arg QuantumZipper.H :=
    N27_4LandingAngle.continuousOn_arg.mono fun w hw =>
      ⟨QuantumZipper.H_subset_Hbar hw, hne0 w hw⟩
  have hΘ0 : ∀ w ∈ QuantumZipper.H, Θ (0, w) = (F w - b 0).arg :=
    N5_3LiftBase.arg_lifts_eqOn convH.isPreconnected (f := fun w => F w - b 0)
      (a := fun w => Θ (0, w)) (b := fun w => (F w - b 0).arg)
      (hΘc.comp (continuousOn_const.prodMk continuousOn_id) fun w hw => ⟨h0t, hw⟩)
      (hargH.comp (hFc.sub continuousOn_const) hF0H) (fun w hw => hΘa (0, w) ⟨h0t, hw⟩)
      (fun w hw => N6_4.argOf_arg (hbn 0 h0t w hw)) hI hΘI
  have hsec : ∀ s ∈ Icc 0 t₀, (s, v₀) ∈ secantDomain (Ico (0 : ℝ) 1) := fun s hs =>
    ⟨⟨hs.1, hs.2.trans_lt ht01.2⟩, Ioo_subset_Ico_self hv01, hs.2.trans_lt hv₀.1⟩
  have hΘt : Θ (t₀, w₀) = A t₀ v₀ :=
    N5_3LiftBase.arg_lifts_eqOn (convex_Icc 0 t₀).isPreconnected (f := fun s => b v₀ - b s)
      (a := fun s => Θ (s, w₀)) (b := fun s => A s v₀)
      (hΘc.comp (continuousOn_id.prodMk continuousOn_const) fun s hs => ⟨hs, hw₀⟩)
      (hA.1.comp (continuousOn_id.prodMk continuousOn_const) hsec)
      (fun s hs => by
        have h1 : ArgOf (Θ (s, w₀)) (F w₀ - b s) := hΘa (s, w₀) ⟨hs, hw₀⟩
        rwa [hFw₀] at h1)
      (fun s hs => hA.2 (s, v₀) (hsec s hs)) h0t
      (by
        change Θ (0, w₀) = A 0 v₀
        rw [hΘ0 w₀ hw₀, hFw₀, hA0 v₀ hv01]) htt
  -- the identity on the whole pocket
  have hbt : b t₀ ∈ QuantumZipper.H := hc.b_H t₀ ht01
  have hrel : ∀ w ∈ QuantumZipper.H,
      Lf (b t₀, F w) + Θ (t₀, w) + (n : ℝ) * (2 * π) = L (0, w) + arg w := by
    refine N5_3LiftBase.arg_lifts_eqOn convH.isPreconnected (f := fun w => P w - P 0)
      (a := fun w => Lf (b t₀, F w) + Θ (t₀, w) + (n : ℝ) * (2 * π))
      (b := fun w => L (0, w) + arg w) ?_ ?_ (fun w hw => ?_) (fun w hw => ?_) hw₀ ?_
    · refine (ContinuousOn.add ?_ ?_).add continuousOn_const
      · exact hLf.cont.comp (continuousOn_const.prodMk hFc) fun w hw => ⟨hbt, hFH w hw⟩
      · exact hΘc.comp (continuousOn_const.prodMk continuousOn_id) fun w hw => ⟨htt, hw⟩
    · refine ContinuousOn.add ?_ hargH
      exact hLc.comp (continuousOn_const.prodMk continuousOn_id) fun w hw =>
        ⟨mem_insert _ _, hw⟩
    · have h1 : ArgOf (Lf (b t₀, F w)) (dd f (b t₀) (F w)) := hLf.arg _ ⟨hbt, hFH w hw⟩
      have h2 : ArgOf (Θ (t₀, w)) (F w - b t₀) := hΘa (t₀, w) ⟨htt, hw⟩
      have hne : b t₀ ≠ F w := fun h => hbn t₀ htt w hw (sub_eq_zero.2 h.symm)
      have h3 := argOf_shift (argOf_mul_add h1 h2) n
      rwa [dd_of_ne' hne, div_mul_cancel₀ _ (sub_ne_zero.2 hne.symm), hfF w hw, hP0f] at h3
    · have h1 : ArgOf (L (0, w)) (dd P 0 w) := hLa (0, w) ⟨mem_insert _ _, hw⟩
      have h2 : ArgOf (arg w) (w - 0) := by
        rw [sub_zero]
        exact N6_4.argOf_arg (hne0 w hw)
      have h3 := argOf_mul_add h1 h2
      rwa [dd_of_ne' (hne0 w hw).symm, div_mul_cancel₀ _ (sub_ne_zero.2 (hne0 w hw))] at h3
    · change Lf (b t₀, F w₀) + Θ (t₀, w₀) + (n : ℝ) * (2 * π) = L (0, w₀) + arg w₀
      rw [hFw₀, hΘt]
      exact hE0
  -- the lift of the cut map at a far point
  obtain ⟨R, hR⟩ := lift_dd_far (x := x) (LP := L) hc.P_cont hPd hα hPH hPi hLd (hLc.mono hHS)
    (fun p hp => hLa p (hHS hp)) hc.P_proper hx hsmall 1 (ε := 1 / 10) (by norm_num)
  have hL0 : ∀ w ∈ QuantumZipper.H, R < ‖w‖ →
      |L (0, w) - (arg (P w - P x) - arg (w - x))| ≤ 1 / 10 := by
    intro w hw hRw
    have hpair : Tendsto (fun z : ℂ => (z, w)) (𝓝[QuantumZipper.H] 0) (𝓝 ((0 : ℂ), w)) :=
      ((by fun_prop : Continuous fun z : ℂ => (z, w)).tendsto 0).mono_left nhdsWithin_le_nhds
    have h1 : Tendsto (fun z => L (z, w)) (𝓝[QuantumZipper.H] 0) (𝓝 (L (0, w))) :=
      (hLc (0, w) ⟨mem_insert _ _, hw⟩).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hpair,
        eventually_nhdsWithin_of_forall fun z hz => ⟨mem_insert_of_mem _ hz, hw⟩⟩)
    haveI : (𝓝[QuantumZipper.H] (0 : ℂ)).NeBot := by
      refine mem_closure_iff_nhdsWithin_neBot.1 ?_
      rw [InteractingSLE.closure_H]
      change (0 : ℝ) ≤ (0 : ℂ).im
      simp
    refine le_of_tendsto (h1.sub_const _).abs ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds (0 : ℂ) one_pos),
      self_mem_nhdsWithin] with z hz hzH
    exact hR z hzH (mem_closedBall_zero_iff.1 hz) w hw hRw
  obtain ⟨δ, hδ, hδ1, harg⟩ := exists_arg_near_one (ε := 1 / 10) (by norm_num)
  have hγ : ContinuousOn (fun s => b s - b 0) (Icc 0 t₀) := hbD.sub continuousOn_const
  obtain ⟨Bb, hBb⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := t₀)).exists_bound_of_continuousOn hγ
  -- points going to infinity on the imaginary axis
  set y : ℝ → ℂ := fun v => (((1 - v)⁻¹ : ℝ) : ℂ) * I with hydef
  have hyim : ∀ v, (y v).im = (1 - v)⁻¹ := fun v => by
    simp only [hydef, Complex.im_ofReal_mul, Complex.I_im, mul_one]
  have hyH : ∀ v : ℝ, v < 1 → y v ∈ QuantumZipper.H := fun v hv => by
    change 0 < (y v).im
    rw [hyim]
    exact inv_pos.2 (by linarith)
  have hyn : ∀ v : ℝ, v < 1 → ‖y v‖ = (1 - v)⁻¹ := fun v hv => by
    have h1 : 0 ≤ (1 - v)⁻¹ := (inv_pos.2 (by linarith)).le
    simp only [hydef, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg h1]
  have hev : ∀ K : ℝ, ∀ᶠ v in 𝓝[<] (1 : ℝ), v < 1 ∧ 1 / 2 < v ∧ K < ‖y v‖ := by
    intro K
    have hK : 0 < |K| + 1 := by positivity
    have h1 : max (1 / 2) (1 - (|K| + 1)⁻¹) < 1 :=
      max_lt (by norm_num) (by linarith [inv_pos.2 hK])
    filter_upwards [Ioo_mem_nhdsLT h1] with v hv
    have h2 := max_lt_iff.1 hv.1
    refine ⟨hv.2, h2.1, ?_⟩
    rw [hyn v hv.2]
    have h3 : 0 < 1 - v := by linarith [hv.2]
    have h4 : 1 - v < (|K| + 1)⁻¹ := by linarith [h2.2]
    have h5 : |K| + 1 < (1 - v)⁻¹ := (lt_inv_comm₀ h3 hK).1 h4
    linarith [le_abs_self K]
  have hFfar : ∀ K : ℝ, ∃ R' : ℝ, ∀ w ∈ QuantumZipper.H, R' < ‖w‖ → K < ‖F w‖ := by
    intro K
    obtain ⟨M', hM'⟩ := hfb K
    obtain ⟨R', hR'⟩ := far_of_proper hc.P_proper M'
    refine ⟨R', fun w hw hn => ?_⟩
    by_contra hcon
    have h1 := hM' (F w) (hFH w hw) (not_lt.1 hcon)
    rw [hfF w hw] at h1
    exact absurd (hR' w (QuantumZipper.H_subset_Hbar hw) hn.le) (not_lt.2 h1)
  set β : ℝ → ℂ := fun v => if v ≤ 1 / 2 then b t₀ else F (y v) with hβdef
  have hβ1 : ∀ v : ℝ, v ≤ 1 / 2 → β v = b t₀ := fun v hv => if_pos hv
  have hβ2 : ∀ v : ℝ, 1 / 2 < v → β v = F (y v) := fun v hv => if_neg (not_le.2 hv)
  have hβH : ∀ v ∈ Ioo (0 : ℝ) 1, β v ∈ QuantumZipper.H := fun v hv => by
    rcases le_or_gt v (1 / 2) with h | h
    · rw [hβ1 v h]
      exact hbt
    · rw [hβ2 v h]
      exact hFH _ (hyH v hv.2)
  have hβf : Tendsto (fun v => ‖β v‖) (𝓝[<] 1) atTop := tendsto_atTop.2 fun K => by
    obtain ⟨R', hR'⟩ := hFfar K
    filter_upwards [hev R'] with v hv
    rw [hβ2 v hv.2.1]
    exact (hR' _ (hyH v hv.1) hv.2.2).le
  have hLfev := lift_dd_bound hfd ha₀ hLf hl hfar hhigh hβH hβf (u := 1 / 2)
    ⟨by norm_num, by norm_num⟩
  obtain ⟨R₂, hR₂⟩ := hFfar (|Bb| / δ + ‖b 0‖)
  obtain ⟨v, hv1, hv2, hv3, hv4⟩ := (hLfev.and (hev (max (max R R₂) (|x| / δ)))).exists
  rw [hβ1 (1 / 2) le_rfl, hβ2 v hv3] at hv1
  set w : ℂ := y v with hwdef
  have hw : w ∈ QuantumZipper.H := hyH v hv2
  have hwR : R < ‖w‖ := ((le_max_left _ _).trans (le_max_left _ _)).trans_lt hv4
  have hwR₂ : R₂ < ‖w‖ := ((le_max_right _ _).trans (le_max_left _ _)).trans_lt hv4
  have hwx : |x| < δ * ‖w‖ := by
    have h1 : |x| / δ < ‖w‖ := (le_max_right _ _).trans_lt hv4
    rwa [div_lt_iff₀ hδ, mul_comm] at h1
  have hwB : Bb < δ * ‖F w - b 0‖ := by
    have h1 := hR₂ w hw hwR₂
    have h2 := norm_sub_norm_le (F w) (b 0)
    have h3 : |Bb| / δ < ‖F w - b 0‖ := by linarith
    rw [div_lt_iff₀ hδ, mul_comm] at h3
    exact (le_abs_self Bb).trans_lt h3
  -- the secant from the cut point
  have hΘw : |Θ (t₀, w) - arg (F w - b 0)| < 1 / 10 :=
    secant_far (N := fun s => Θ (s, w)) (γ := fun s => b s - b 0) (c := F w - b 0) (s := t₀)
      (B := Bb) ht₀.le
      (hΘc.comp (continuousOn_id.prodMk continuousOn_const) fun s hs => ⟨hs, hw⟩) hγ
      (fun s hs => by
        have h1 : ArgOf (Θ (s, w)) (F w - b s) := hΘa (s, w) ⟨hs, hw⟩
        change ArgOf (Θ (s, w)) (F w - b 0 - (b s - b 0))
        rwa [sub_sub_sub_cancel_right])
      (hΘ0 w hw) (by simp) hBb harg hδ1 hwB
  -- the real base point
  have hXw : |arg (w - x) - arg w| < 1 / 10 := by
    have hmem : ∀ t ∈ Icc (0 : ℝ) 1, w - (t : ℂ) * x ∈ QuantumZipper.H := fun t _ => by
      have h1 : 0 < w.im := hw
      change 0 < (w - (t : ℂ) * x).im
      simpa using h1
    have h := secant_far (N := fun t : ℝ => arg (w - (t : ℂ) * x)) (γ := fun t : ℝ => (t : ℂ) * x)
      (c := w) (s := 1) (B := |x|) zero_le_one
      (hargH.comp (by fun_prop) hmem) (by fun_prop)
      (fun t ht => N6_4.argOf_arg (hne0 _ (hmem t ht))) (by simp) (by simp)
      (fun t ht => by
        rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ht.1,
          Real.norm_eq_abs]
        exact mul_le_of_le_one_left (abs_nonneg _) ht.2)
      harg hδ1 hwx
    simpa using h
  -- less than one turn
  have hLw := hL0 w hw hwR
  have hPw : arg (P w - P x) ∈ Ioo 0 π := by
    refine arg_mem_of_mem_H ?_
    have h1 : 0 < (P w).im := hPH hw
    change 0 < (P w - P x).im
    rwa [Complex.sub_im, hx, sub_zero]
  have hFw := arg_mem_of_mem_H (hF0H w hw)
  have h5 := hrel w hw
  have h6 : |(n : ℝ) * (2 * π)| < 1 * (2 * π) := by
    have e1 := abs_le.1 hLw
    have e2 := abs_lt.1 hΘw
    have e3 := abs_lt.1 hXw
    have e4 := abs_lt.1 hv1
    have hπ := Real.pi_gt_three
    rw [abs_lt]
    constructor <;>
      linarith [hPw.1, hPw.2, hFw.1, hFw.2, e1.1, e1.2, e2.1, e2.2, e3.1, e3.2, e4.1, e4.2]
  rw [abs_mul, abs_of_pos Real.two_pi_pos] at h6
  have h7 := lt_of_mul_lt_mul_right h6 Real.two_pi_pos.le
  exact Int.abs_lt_one_iff.1 (by exact_mod_cast h7)

/-- A connected set off the closure of `Γ` which leaves the filling of `Γ` at one point avoids the
filling. -/
theorem subset_off_fillH {Γ S : Set ℂ} (hS : IsPreconnected S)
    (hSΓ : S ⊆ QuantumZipper.H \ closure Γ) {p : ℂ} (hp : p ∈ S) (hpF : p ∉ fillH Γ) :
    S ⊆ QuantumZipper.H \ fillH Γ := by
  have hcomp := hS.subset_connectedComponentIn hp hSΓ
  intro z hz
  refine ⟨(hSΓ hz).1, ?_⟩
  rintro ⟨-, h | h⟩
  · exact (hSΓ hz).2 h
  · refine hpF ⟨(hSΓ hp).1, Or.inr ?_⟩
    rw [connectedComponentIn_eq (hcomp hz)]
    exact h

/-- The pocket after the cut lies in the image of the corridor chart as soon as one of its points
does. -/
theorem cutMap_image_subset {k b : ℝ} {e : Side} {p : Pocket} {A B Q : Stage} {r : ℝ≥0}
    (h : HeldPocket k b e p A B Q) (hr : 0 < r) (hrH : Q.η r ∈ IGBlueprint.H) {sA sB T : ℝ≥0}
    (hT : B.η sB = chartRead p.chart Q T) (hTr : T ≤ r) {f : ℂ → ℂ}
    (hf : BijOn f IGBlueprint.H (IGBlueprint.H \ refHull A B sA sB)) {z₀ : ℂ}
    (hz₀ : z₀ ∈ IGBlueprint.H)
    (hfz : cutMap p Q r (cutScale e.opp Q b r) z₀ ∈ f '' IGBlueprint.H) :
    cutMap p Q r (cutScale e.opp Q b r) '' IGBlueprint.H ⊆ f '' IGBlueprint.H := by
  obtain ⟨hℓ, hPc, -, -, hPH, -⟩ := cutMap_facts h hr hrH
  set ℓ : ℝ := cutScale e.opp Q b r with hℓdef
  set P : ℂ → ℂ := cutMap p Q r ℓ with hPdef
  have hg := isReadChart_of_pocket h.chord h.first h.last h.receiver.2.2.2.2.2.1
  have hQinj : Function.Injective Q.η := fun s t hst =>
    h.simple.1 (by rw [mem_setOf_eq, h.life]; exact ENNReal.coe_lt_top)
      (by rw [mem_setOf_eq, h.life]; exact ENNReal.coe_lt_top) hst
  have hQbar : ∀ t : ℝ≥0, Q.η t ∈ QuantumZipper.Hbar := fun t =>
    h.gen.2.1 t (by rw [h.life]; exact le_top)
  have hchartH : ∀ w ∈ IGBlueprint.H, ∃ z ∈ IGBlueprint.H, z ∉ fillH (Q.track r) ∧
      pt (P w) = p.chart (pt z) := by
    intro w hw
    have hℓw : (ℓ : ℂ) * w ∈ IGBlueprint.H := by
      change 0 < ((ℓ : ℂ) * w).im
      rw [Complex.im_ofReal_mul]
      exact mul_pos hℓ hw
    obtain ⟨z, hz, hzf, hze⟩ := zipChart_off_fillH h.gen h.cont h.zero h.life hr hℓw
    refine ⟨z, hz, hzf, ?_⟩
    have h1 : P w = value (p.chart (pt z)) := by
      change value (p.chart (Q.zipChart r (pt ((ℓ : ℂ) * w)))) = _
      rw [hze]
    rw [h1]
    exact hg.pt_value (QuantumZipper.H_subset_Hbar hz)
  have hbr := branch_path_of_pocket h.chord h.first h.last h.receiver.2.2.2.2.2.1
    h.incoming.2.2.2.2.2.1 h.incoming.2.2.2.2.1 h.follows
  have hfol : B.path.trace ⊆ p.chart '' closure half := hbr.1
  have hpath : B.path.map (InverseOn p.chart (closure half)) = Q.path :=
    hbr.2.symm.trans h.branch
  have htrackB : B.track sB = chartRead p.chart Q '' Icc 0 T :=
    track_eq_chart_image hg h.incoming.1 h.gen h.life hQinj hfol hpath hT
  have hAg : A.generated := h.receiver.1
  have hAL : 0 < Curve.clock (PathMeasurable.raw A) 1 :=
    StrongMarkov.clock_raw_pos (PathMeasurable.good_of_generated hAg) h.receiver.2.2.2.1 hAg.1.1
  -- the pocket misses the receiver
  have hoffA : ∀ w ∈ IGBlueprint.H, ∀ t : ℝ≥0, P w ≠ A.η t := by
    intro w hw t he
    have hPw : 0 < (P w).im := hPH hw
    have h1 : A.path.run (StrongMarkov.cl A t) = pt (P w) := by
      rw [N4_6ClockAlive.run_cl_eq hAg hAL, he]
    have hcl := StrongMarkov.cl_mem A t
    have h0 : StrongMarkov.cl A t ≠ 0 := fun h0 => by
      rw [h0] at h1
      have h2 : pt (P w) = pt 0 := h1.symm.trans h.receiver.2.2.2.2.2.1.1
      rw [OnePoint.coe_injective h2] at hPw
      simp at hPw
    have h1' : StrongMarkov.cl A t ≠ 1 := fun h1' => by
      rw [h1'] at h1
      exact OnePoint.coe_ne_infty _ (h1.symm.trans h.receiver.2.2.2.2.2.1.2.1)
    have hmem : StrongMarkov.cl A t ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne hcl.1 (Ne.symm h0), lt_of_le_of_ne hcl.2 h1'⟩
    obtain ⟨z, hz, -, hze⟩ := hchartH w hw
    have h2 : A.path.run (StrongMarkov.cl A t) ∈ bank p.chart p.side.opp := by
      rw [h.chord.2.2.2.2.2.2.2.1]
      have h3 : p.arc A.path = A.path := by
        unfold Pocket.arc
        rw [h.first, h.last]
        exact N1_1.part_zero_one _
      rw [h3]
      exact ⟨_, hmem, rfl⟩
    obtain ⟨_, ⟨x, -, rfl⟩, hx⟩ := h2
    have h3 : p.chart (pt z) = p.chart (pt (x : ℂ)) := by
      rw [← hze, ← h1]
      exact hx.symm
    have hxbar : (x : ℂ) ∈ QuantumZipper.Hbar := by
      change (0 : ℝ) ≤ (x : ℂ).im
      simp
    have h4 := OnePoint.coe_injective
      (hg.inj (N1_1.pt_mem_cl (QuantumZipper.H_subset_Hbar hz)) (N1_1.pt_mem_cl hxbar) h3)
    have h5 : (0 : ℝ) < z.im := hz
    rw [h4] at h5
    simp at h5
  -- the pocket misses the stopped incoming curve
  have hoffB : ∀ w ∈ IGBlueprint.H, P w ∉ B.track sB := by
    intro w hw hmem
    rw [htrackB] at hmem
    obtain ⟨t, ht, he⟩ := hmem
    obtain ⟨z, hz, hzf, hze⟩ := hchartH w hw
    have h1 : p.chart (pt z) = p.chart (pt (Q.η t)) := by
      rw [← hze, ← he]
      exact pt_chartRead hg h.gen h.life t
    have h2 := OnePoint.coe_injective (hg.inj
      (N1_1.pt_mem_cl (QuantumZipper.H_subset_Hbar hz)) (N1_1.pt_mem_cl (hQbar _)) h1)
    exact hzf ⟨hz, Or.inl (subset_closure ⟨t, ⟨zero_le, ht.2.trans hTr⟩, h2.symm⟩)⟩
  have hclosed : closure (Restart.prefixSet A.η sA B.η sB) = Restart.prefixSet A.η sA B.η sB := by
    refine IsClosed.closure_eq (IsCompact.isClosed ?_)
    exact (isCompact_Icc.image (N2_5.continuous_eta_of_generated hAg)).union
      (isCompact_Icc.image (N2_5.continuous_eta_of_generated h.incoming.1))
  have hpre : IsPreconnected (P '' IGBlueprint.H) :=
    (convex_halfSpace_im_gt 0).isPreconnected.image _
      (hPc.mono QuantumZipper.H_subset_Hbar)
  have hoff : P '' IGBlueprint.H ⊆
      QuantumZipper.H \ closure (Restart.prefixSet A.η sA B.η sB) := by
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨hPH hw, ?_⟩
    rw [hclosed]
    rintro (⟨t, -, he⟩ | hB)
    · exact hoffA w hw t he.symm
    · exact hoffB w hw hB
  rw [hf.image_eq] at hfz ⊢
  exact subset_off_fillH hpre hoff ⟨z₀, hz₀, rfl⟩ hfz.2

/-- The point of the pocket from which the inclusion of the pocket is read. -/
theorem cutMap_image_subset_of_cut {k b : ℝ} {e : Side} {p : Pocket} {A B Q Qc : Stage} {r : ℝ≥0}
    (h : HeldPocket k b e p A B Q) (hr : 0 < r) (hrH : Q.η r ∈ IGBlueprint.H) {sA sB T : ℝ≥0}
    (hT : B.η sB = chartRead p.chart Q T) (hTr : T ≤ r) {f : ℂ → ℂ}
    (hf : BijOn f IGBlueprint.H (IGBlueprint.H \ refHull A B sA sB)) {σ : ℝ} {a c : ℝ → ℂ}
    {X : ℝ → ℝ} {φ : ℝ → ℝ≥0} {s₁ t₀ : ℝ}
    (hcut : PocketCut σ Qc (cutMap p Q r (cutScale e.opp Q b r)) f a c X φ s₁ t₀) :
    cutMap p Q r (cutScale e.opp Q b r) '' IGBlueprint.H ⊆ f '' IGBlueprint.H := by
  obtain ⟨v₀, hv₀, hin⟩ := pocketCut_inner hcut
  refine cutMap_image_subset h hr hrH hT hTr hf (hin v₀ ⟨hv₀.1, le_rfl⟩) ?_
  exact ⟨c v₀, hcut.b_H v₀ ⟨hcut.t_mem.1.trans_lt hv₀.1, hv₀.2⟩, hcut.φ_eq v₀ hv₀⟩

/-- **H3d for the reference sample.** The angle clause of the cut holds with integer zero. -/
theorem cutAngle_of_refSample {δ_col k c : ℝ} {e : Side} {g : GatePair}
    {p : CorridorNestSpec g δ_col} {sx sy : ℝ≥0} {f : ℂ → ℂ} {α : ℂ → ℝ} {A B : Stage}
    {Y : Curve × Curve} (hs : RefSample k e g p sx sy f α A B Y) (hsy : 0 < sy) {pk : Pocket}
    {Q Qc : Stage} (hQ : HeldPocket k c e pk A B Q) {r : ℝ≥0} (hr : 0 < r)
    (hrH : Q.η r ∈ IGBlueprint.H) {σ : ℝ} {a : ℝ → ℂ} {X : ℝ → ℝ} {φ : ℝ → ℝ≥0} {s₁ t₀ : ℝ}
    (hcut : PocketCut σ Qc (cutMap pk Q r (cutScale e.opp Q c r)) f a
      (fun u => value (Y.2.run u)) X φ s₁ t₀) (ht₀ : 0 < t₀)
    (hsub : cutMap pk Q r (cutScale e.opp Q c r) '' IGBlueprint.H ⊆ f '' IGBlueprint.H) :
    CutAngle Qc (cutMap pk Q r (cutScale e.opp Q c r)) f (cutArg pk Q r (cutScale e.opp Q c r)) α
      (fun u => value (Y.2.run u)) φ t₀ (boundaryPassage k g.β Y.2).arg := by
  obtain ⟨-, -, hPd, hPl, hPH, -⟩ := cutMap_facts hQ hr hrH
  obtain ⟨x, hx, hsm⟩ := cutMap_base hQ hr hrH
  obtain ⟨l, m, hl, haff⟩ := hs.affine
  obtain ⟨R, hR⟩ := chart_far hs.hull hl hs.diff hs.bij haff
  obtain ⟨R₁, hR₁⟩ := chart_high hs.hull hl hR hs.arg
  obtain ⟨hsimple, hstart, hmaps, τ, hv⟩ := hs.read_y hsy
  obtain ⟨Fe, hFe, hFef, -⟩ := hs.ext
  have hfb : ∀ N : ℝ, ∃ M : ℝ, ∀ w ∈ QuantumZipper.H, ‖w‖ ≤ N → ‖f w‖ ≤ M := by
    intro N
    have hK : IsCompact (closedBall (0 : ℂ) N ∩ Hbar) :=
      (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hFe.mono inter_subset_right)
    refine ⟨M, fun w hw hn => ?_⟩
    rw [← hFef hw]
    exact hM w ⟨mem_closedBall_zero_iff.2 hn, QuantumZipper.H_subset_Hbar hw⟩
  have h0 : (value (Y.2.run 0)).im = 0 := by
    have h1 : Y.2.run 0 = realPt g.y := hstart
    rw [h1]
    change ((g.y : ℂ)).im = 0
    simp
  have him : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ (value (Y.2.run t)).im := fun t ht =>
    QuantumZipper.H_subset_Hbar (hv.mem (Ioo_subset_Ioc_self ht))
  have hfin : ∀ t ∈ Ico (0 : ℝ) 1, Y.2.run t ≠ pole := by
    intro t ht
    rcases ht.1.eq_or_lt with h | h
    · have h1 : Y.2.run 0 = realPt g.y := hstart
      rw [← h, h1]
      exact OnePoint.coe_ne_infty _
    · obtain ⟨z, -, hz⟩ := hmaps ⟨h, ht.2.le⟩
      rw [← hz]
      exact OnePoint.coe_ne_infty _
  have hinj : InjOn Y.2.run (Ico 0 1) := InjOn.mono Ico_subset_Icc_self hsimple
  obtain ⟨hsec, hsec0, -⟩ := boundaryPassage_spec (k := k) (θ := g.β) hfin hinj h0 him
  exact cutAngle_zero_of_visible hcut ht₀ hPd hPl hPH hx hsm hs.diff hs.lift hl (μ := (m : ℂ)) hR
    hR₁ hfb hsub hsec (hv.cont.mono Ico_subset_Icc_self) h0 hsec0

end IGBlueprint.Lib.N27_4
