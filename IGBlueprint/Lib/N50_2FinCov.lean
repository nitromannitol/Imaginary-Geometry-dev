import IGBlueprint.Lib.N50_2FinCvg

/-!
# Node 50.2: the common disk lifts to the cover

`covStep`: the step `CovStep`. The chart is `up ∘ T ∘ toRound` with the lift `T` of `lift_host`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib
open Complex (exp)
open IGBlueprint.Lib.N5_3Fin (ofRound toRound)

open IGBlueprint.Lib.N62_7Fin (up up_cont up_inj up_half up_ne exchange_up)

/-- A region of `A` which is relatively closed in `A` is a component. -/
theorem comp_of {A U : Region} (hc : IsConnected U) (ho : IsOpen U) (hs : U ⊆ A) (hf : closure U ∩ A ⊆ U) : IsComp A U := by
  obtain ⟨x, hx⟩ := hc.1
  refine ⟨x, hs hx, Subset.antisymm (hc.2.subset_connectedComponentIn hx hs) ?_⟩
  have h1 : IsPreconnected (connectedComponentIn A x) := isPreconnected_connectedComponentIn
  refine h1.subset_left_of_subset_union (v := (closure U)ᶜ) ho isClosed_closure.isOpen_compl
    (disjoint_compl_right.mono_left subset_closure) (fun y hy => ?_) ⟨x, mem_connectedComponentIn (hs hx), hx⟩
  by_cases h : y ∈ closure U
  · exact Or.inl (hf ⟨h, connectedComponentIn_subset _ _ hy⟩)
  · exact Or.inr h

theorem half_up {t : ℂ} (h : up t ∈ half) : t.re < 0 := by
  have h1 := exch_half h
  rw [exchange_up] at h1
  obtain ⟨w, hw, e⟩ := h1
  have h2 : 0 < w.im := hw
  rw [OnePoint.coe_injective e] at h2
  simpa using h2

theorem up_open {S : Set ℂ} (h : IsOpen S) : IsOpen (up '' S) := by
  have h1 : up '' S = exchange ⁻¹' (pt '' ((fun z : ℂ => Complex.I * z) ⁻¹' S)) := by
    ext x; constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨-Complex.I * t, ?_, (exchange_up t).symm⟩
      show Complex.I * (-Complex.I * t) ∈ S
      rw [show Complex.I * (-Complex.I * t) = t by linear_combination (-t) * Complex.I_sq]; exact ht
    · rintro ⟨w, hw, e⟩
      refine ⟨Complex.I * w, hw, ?_⟩
      show exchange (pt (-Complex.I * (Complex.I * w))) = x
      rw [show -Complex.I * (Complex.I * w) = w by linear_combination (-w) * Complex.I_sq, e, N3_2.exchange_exchange]
  rw [h1]
  exact (OnePoint.isOpenEmbedding_coe.isOpenMap _ (h.preimage (continuous_const.mul continuous_id))).preimage N17_2Rev.continuous_exchange

theorem coverIn_up (d : Host) (t : ℂ) : coverIn d.q (up t) = diskToHalf d.q (pt (trn d * exp t)) := by
  show diskToHalf d.q (coverDisk d.q _) = _
  rw [N60_2Fin.cover_up]; rfl

/-- **The common disk lifts to the cover, and the lift is a Jordan disk.** -/
theorem covStep : CovStep := by
  intro d hK hc S R
  obtain ⟨T, hTc, hTi, hTd, hT0, hTM, hTb, hTs⟩ := lift_host hc S R
  have hb := R.2.2.2.2.1.1.1.2.2.1
  set F : SphereMap := fun x => up (T (toRound x)) with hF
  have mr : MapsTo toRound (closure half) (closedBall (0:ℂ) 1) := fun x hx => mem_closedBall_zero_iff.2 (N5_3Fin.norm_toRound hx)
  have mb : MapsTo toRound half (ball (0:ℂ) 1) := fun x hx => N5_3Fin.toRound_mem_ball hx
  have himg : toRound '' half = ball (0:ℂ) 1 := by
    refine Subset.antisymm (image_subset_iff.2 mb) fun z hz => ⟨ofRound z, N5_3Fin.ofRound_mem_half hz, N5_3Fin.toRound_ofRound z⟩
  have hU : F '' half = up '' (T '' ball 0 1) := by rw [← himg, image_image, image_image]
  have hFc : ContinuousOn F (closure half) := up_cont.comp_continuousOn (hTc.comp N5_3Fin.continuousOn_toRound mr)
  have hFi : InjOn F (closure half) := fun x hx y hy e => N5_3Fin.injOn_toRound hx hy (hTi (mr hx) (mr hy) (up_inj e))
  have hFh : MapsTo F half half := fun x hx => up_half (hTb _ (mb hx))
  have heq : EqOn (d.inC ∘ coverIn d.q ∘ F) (inD d) (closure half) := fun x hx => by
    show d.inC (coverIn d.q (up (T (toRound x)))) = _
    rw [coverIn_up, Mh_eq hc S (exp_cball (hTM _ (mr hx)).1), (hTM _ (mr hx)).2, ← Gh_eq S R (mr hx), N5_3Fin.ofRound_toRound hx]
  have hTo : IsOpen (T '' ball 0 1) := by
    have h1 : AnalyticOnNhd ℂ T (ball 0 1) := hTd.analyticOnNhd isOpen_ball
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨z, hz, rfl⟩
    have h2 := QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball hTd (hTi.mono ball_subset_closedBall) hz
    rw [← (h1 z hz).hasStrictDerivAt.map_nhds_eq h2]
    exact image_mem_map (isOpen_ball.mem_nhds hz)
  have ho : IsOpen (F '' half) := hU ▸ up_open hTo
  have hcn : IsConnected (F '' half) := N1_2.isRegion_half.2.image _ (hFc.mono subset_closure)
  have hF0 : F (pt 0) = pole := by show up (T (toRound (pt 0))) = _; rw [hT0]; exact N60_2Fin.up_zero
  have hD : ∀ x ∈ half, d.inC (coverIn d.q (F x)) ∈ d.D := fun x hx => by
    have := heq (subset_closure hx)
    show (d.inC ∘ coverIn d.q ∘ F) x ∈ _
    rw [this]; exact hb.mapsTo hx
  refine ⟨F, ⟨F '' half, pole, F pole⟩, ?_, ?_, heq, rfl, ⟨⟨⟨⟨N1_2.isRegion_half, ⟨ho, hcn⟩, ?_, hFc.mono subset_closure, ?_⟩, hFc⟩, hF0, rfl⟩, hFi⟩⟩
  · refine comp_of hcn ho ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩; exact ⟨hFh hx, hD x hx⟩
    · rintro y ⟨hy, hyh, hyD⟩
      have h1 : closure (F '' half) ⊆ F '' closure half :=
        closure_minimal (image_mono subset_closure) (isClosed_closure.isCompact.image_of_continuousOn hFc).isClosed
      obtain ⟨x, hx, rfl⟩ := h1 hy
      by_cases hr : toRound x ∈ ball (0:ℂ) 1
      · exact ⟨x, by rw [← N5_3Fin.ofRound_toRound hx]; exact N5_3Fin.ofRound_mem_half hr, rfl⟩
      · exfalso
        have h2 := mr hx
        have h3 : toRound x ∈ sphere (0:ℂ) 1 := by
          rw [← closedBall_sdiff_ball]; exact ⟨h2, hr⟩
        refine hTs _ h3 (half_up hyh) ?_
        have h4 : inD d x ∈ d.D := by rw [← heq hx]; exact hyD
        rw [← N5_3Fin.ofRound_toRound hx, Gh_eq S R h2, memD hc S R] at h4
        exact h4.2
  · refine ⟨?_, ?_, fun p hp => ?_⟩
    · rintro _ ⟨x, hx, rfl⟩; exact hD x hx
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ e
      have h1 := (heq (subset_closure hx)).symm.trans (e.trans (heq (subset_closure hy)))
      rw [hb.injOn hx hy h1]
    · obtain ⟨x, hx, e⟩ := hb.surjOn hp
      exact ⟨F x, mem_image_of_mem _ hx, (heq (subset_closure hx)).trans e⟩
  · exact (hFi.mono subset_closure).bijOn_image
  · intro z hz _
    obtain ⟨w, hw, e⟩ := hz
    have hw' : z ∈ H := OnePoint.coe_injective e ▸ hw
    have h1 : QuantumZipper.CA.cayley z ∈ ball (0:ℂ) 1 := QuantumZipper.CA.cayley_mem_ball hw'
    have h2 : T (QuantumZipper.CA.cayley z) ≠ 0 := fun h => by have := hTb _ h1; rw [h] at this; simp at this
    have hi0 : z + Complex.I ≠ 0 := fun h => by
      have h7 := congrArg Complex.im h
      have h8 : 0 < z.im := hw'
      rw [Complex.add_im, Complex.I_im, Complex.zero_im] at h7; linarith
    have h3 : DifferentiableAt ℂ (fun w : ℂ => QuantumZipper.CA.cayley w) z := QuantumZipper.CA.differentiableAt_cayley hi0
    have h4 : DifferentiableAt ℂ (fun w : ℂ => T (QuantumZipper.CA.cayley w)) z :=
      DifferentiableAt.comp (g := T) (f := fun w : ℂ => QuantumZipper.CA.cayley w) z (hTd.differentiableAt (isOpen_ball.mem_nhds h1)) h3
    have h5 : DifferentiableAt ℂ (fun w : ℂ => -(-Complex.I * T (QuantumZipper.CA.cayley w))⁻¹) z :=
      ((h4.const_mul _).inv (mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) h2)).neg
    refine h5.congr_of_eventuallyEq ?_
    filter_upwards [N29_7Fin.H_open.mem_nhds hw'] with v hv
    have h6 : T (QuantumZipper.CA.cayley v) ≠ 0 := fun h => by
      have := hTb _ (QuantumZipper.CA.cayley_mem_ball hv); rw [h] at this; simp at this
    show value (exchange (pt (-Complex.I * T (QuantumZipper.CA.cayley v)))) = _
    rw [N6_3.exchange_pt (mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) h6)]; rfl

end IGBlueprint.Lib.N50_2Fin
