import IGBlueprint.Lib.N27_4_ReadChart
import IGBlueprint.Lib.N74_1Full

/-!
# Node 34.4: the landing chain of node 27.4 for the chart of a slot

The chart of a slot is not the record chart of node 27.4. This file states the properties of a
chart that the landing argument uses, and repeats that argument from them.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N27_4 InteractingSLE
open QuantumZipper (Hbar fwdHull fwdMap fwdMapInv)
open Sec2.Assembly Exist.Param12

/-- A cap chart at a contact of the curves `c₁` and `c₂`, at the times `s₀` and `t₁`. -/
structure SlotCap (F : ℂ → ℂ) (K : Set ℂ) (c₁ c₂ : Curve) (s₀ t₁ : ℝ) : Prop where
  cpt : IsCompact K
  maps : MapsTo F (closure (halfDisk 4)) K
  cont : ContinuousOn F (closure (halfDisk 4))
  inj : InjOn F (closure (halfDisk 4))
  diff : DifferentiableOn ℂ F (halfDisk 4)
  off : ∀ z ∈ halfDisk 4, ∀ u ∈ Icc 0 t₁, F z ≠ value (c₂.run u)
  flat : ∀ x ∈ Icc (-4 : ℝ) 4, F x ∈ (fun u => value (c₁.run u)) '' Icc 0 1 ∪
    (fun u => value (c₂.run u)) '' Icc 0 t₁
  tip : F 0 = value (c₁.run s₀)
  recv : ∀ u₁, s₀ < u₁ → ∃ u ∈ Ioo s₀ u₁, value (c₁.run u) ∈ closure (F '' halfDisk 4)
  freq : ∃ᶠ u in 𝓝[<] t₁, value (c₂.run u) ∈ closure (F '' halfDisk 4)

theorem slot_shore_miss {c₁ c₂ : Curve} {t₁ : ℝ}
    {σ : ℝ} {Q : Stage} {P f : ℂ → ℂ} {X : ℝ → ℝ} {φ : ℝ → ℝ≥0}
    {s₁ t₀ : ℝ} (hc : N27_4HeldCut.PocketCut σ Q P f (fun u => value (c₁.run u))
      (fun u => value (c₂.run u)) X φ s₁ t₀)
    (ht : t₁ ∈ Ioo t₀ 1)
    {s : ℝ} {K S : Set ℂ}
    (h : N27_4HeldCut.HeldCut σ Q P f K S (fun u => value (c₁.run u))
      (fun u => value (c₂.run u)) X φ s t₀ (t₁))
    {u y : ℂ} (hu : u ∈ H) (hy : y ∈ H)
    (he : f u = h.shore y) :
    pt u ∉ c₁.run '' Icc 0 1 ∪ c₂.run '' Icc 0 (t₁) := by
  have hy' : extendFrom H (fwdMapInv Q.toDrive.realDriver (φ (t₁))) y =
      fwdMapInv Q.toDrive.realDriver (φ (t₁)) y := h.bdry_of_mem hy
  have hfu : f u = P (fwdMapInv Q.toDrive.realDriver (φ (t₁)) y) := by
    rw [he, ← hy']
    rfl
  have hv : fwdMapInv Q.toDrive.realDriver (φ (t₁)) y ∈
      H \ fwdHull Q.toDrive.realDriver (φ (t₁)) :=
    (isConformalBijection_fwdMapInv h.driver_cont h.driver_zero
      (φ (t₁)).coe_nonneg).2.mapsTo hy
  have hfP : f u ∈ P '' H := ⟨_, hv.1, hfu.symm⟩
  have hcont : ∀ (c : Curve) (t : ℝ), c.run t = pt u →
      ContinuousAt (fun t => f (value (c.run t))) t := fun c t hct => by
    have h1 : ContinuousAt value (c.run t) := by
      rw [hct]; exact SphereRiemann.continuousAt_value u
    have h2 : value (c.run t) = u := by rw [hct]; rfl
    have h3 : ContinuousAt f (value (c.run t)) := by
      rw [h2]; exact hc.f_cont.continuousAt (N1_1.isOpen_H.mem_nhds hu)
    exact ContinuousAt.comp (g := f) (f := fun t => value (c.run t)) h3
      (ContinuousAt.comp (g := value) (f := c.run) h1
        (N17_2Window.continuous_run c).continuousAt)
  have hnhds : ∀ (c : Curve) (t : ℝ), c.run t = pt u →
      (fun t => f (value (c.run t))) ⁻¹' (P '' H) ∈ 𝓝 t := fun c t hct => by
    refine (hcont c t hct).preimage_mem_nhds (hc.P_open.mem_nhds ?_)
    change f (value (c.run t)) ∈ P '' H
    rw [hct]; exact hfP
  rintro (⟨s', hs', hrun⟩ | ⟨t', ht', hrun⟩)
  · have hcl : s' ∈ closure (Ioo (0 : ℝ) 1) := by rwa [closure_Ioo zero_ne_one]
    obtain ⟨t, htP, htI⟩ := mem_closure_iff_nhds.1 hcl _ (hnhds _ _ hrun)
    exact hc.a_off t htI htP
  · rcases ht'.1.lt_or_eq with h0 | h0
    · have hmem : f (value (c₂.run t')) ∈ P '' H := by
        rw [hrun]; exact hfP
      obtain ⟨r, hr, hrH, hfr⟩ := hc.exists_position ht (u := t') ⟨h0, ht'.2⟩ hmem
      have heq : Q.η r = fwdMapInv Q.toDrive.realDriver (φ (t₁)) y := by
        refine hc.P_inj (Or.inl hrH) (Or.inl hv.1) ?_
        rw [← hfr, ← hfu, hrun]
        rfl
      apply hv.2
      rw [h.trace.2.2 _ (φ (t₁)).coe_nonneg, ← heq]
      exact ⟨hrH, Or.inl (subset_closure ⟨(r : ℝ), ⟨r.coe_nonneg, by exact_mod_cast hr⟩,
        by simp⟩)⟩
    · subst h0
      have hcl : (0 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
        rw [closure_Ioo zero_ne_one]; exact ⟨le_rfl, zero_le_one⟩
      haveI : (𝓝[Ioo (0 : ℝ) 1] (0 : ℝ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
      rcases hc.t_mem.1.lt_or_eq with ht0 | ht0
      · obtain ⟨t, htP, htI⟩ := mem_closure_iff_nhds.1 hcl _
          (inter_mem (hnhds _ _ hrun) (Iio_mem_nhds ht0))
        exact hc.b_past t ⟨htI.1, htP.2.le⟩ htP.1
      · have hg : Tendsto (fun t => f (value (c₂.run t))) (𝓝[Ioo (0 : ℝ) 1] 0)
            (𝓝 (f u)) := by
          have h1 : Tendsto (fun t => f (value (c₂.run t))) (𝓝 0)
              (𝓝 (f (value (c₂.run 0)))) := hcont _ _ hrun
          have h2 : f (value (c₂.run 0)) = f u := by rw [hrun]; rfl
          rw [h2] at h1
          exact h1.mono_left nhdsWithin_le_nhds
        have hφ : Tendsto (fun t => (φ t : ℝ)) (𝓝[Ioo (0 : ℝ) 1] 0) (𝓝[Ici 0] 0) := by
          refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun t => (φ t).coe_nonneg⟩
          have h1 := hc.φ_cont t₀ ⟨le_rfl, hc.t_mem.2⟩
          have h2 := hc.φ_zero
          rw [← ht0] at h1 h2
          have h3 : Tendsto φ (𝓝[Ioo (0 : ℝ) 1] 0) (𝓝 (φ 0)) :=
            h1.mono_left (nhdsWithin_mono _ Ioo_subset_Ico_self)
          rw [h2] at h3
          exact NNReal.tendsto_coe.2 h3
        have hη : Tendsto (fun t => Q.η (φ t)) (𝓝[Ioo (0 : ℝ) 1] 0) (𝓝[Hbar] 0) := by
          refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun t => hc.η_mem (φ t)⟩
          have h1 := (h.trace.2.1 0 self_mem_Ici).tendsto.comp hφ
          have h2 : Q.η (Real.toNNReal 0) = 0 := h.trace.1
          rw [h2] at h1
          exact h1.congr fun t => by simp
        have hP : Tendsto (fun t => P (Q.η (φ t))) (𝓝[Ioo (0 : ℝ) 1] 0) (𝓝 (P 0)) :=
          (hc.P_cont 0 (show (0 : ℂ).im ≥ 0 by simp)).tendsto.comp hη
        have heq : (fun t => P (Q.η (φ t))) =ᶠ[𝓝[Ioo (0 : ℝ) 1] 0]
            fun t => f (value (c₂.run t)) := by
          filter_upwards [self_mem_nhdsWithin] with t htI
          exact (hc.φ_eq t ⟨by rw [← ht0]; exact htI.1, htI.2⟩).symm
        have h0P : f u = P ((0 : ℝ) : ℂ) := by
          rw [Complex.ofReal_zero]
          exact tendsto_nhds_unique hg (hP.congr' heq)
        exact hc.P_real 0 (h0P ▸ hfP)

theorem slot_live_chart {c₁ c₂ : Curve} {F : ℂ → ℂ} {K : Set ℂ} {s₀ t₁ : ℝ}
    (hF : SlotCap F K c₁ c₂ s₀ t₁)
    {σ : ℝ} {Q : Stage} {P f : ℂ → ℂ} {X : ℝ → ℝ} {φ : ℝ → ℝ≥0}
    {s₁ t₀ : ℝ} (hc : N27_4HeldCut.PocketCut σ Q P f (fun u => value (c₁.run u))
      (fun u => value (c₂.run u)) X φ s₁ t₀)
    (ht : t₁ ∈ Ioo t₀ 1)
    {S : Set ℂ}
    (h : N27_4HeldCut.HeldCut σ Q P f K S (fun u => value (c₁.run u))
      (fun u => value (c₂.run u)) X φ s₀ t₀ t₁)
    {Φ : ℂ → ℂ} (hl : ∀ z ∈ H, Φ (P z) = z)
    (hΦ : DifferentiableOn ℂ Φ (P '' H)) (hf : DifferentiableOn ℂ f H)
    (hclear : ∀ z ∈ halfDisk 4, f (F z) ∉ S) :
    let A := fun z => Φ (f (F z))
    let L := N37_3.lchart Q.toDrive.realDriver (φ t₁)
    MapsTo A (halfDisk 4) L.dom ∧ DifferentiableOn ℂ (L.1 ∘ A) (halfDisk 4) ∧
      InjOn (L.1 ∘ A) (halfDisk 4) ∧ MapsTo (L.1 ∘ A) (halfDisk 4) H ∧
      Bornology.IsBounded ((L.1 ∘ A) '' halfDisk 4) ∧
      ∀ z ∈ halfDisk 4, f (F z) = h.shore (L.1 (A z)) := by
  intro A L
  have hb : MapsTo F (halfDisk 4) K := hF.maps.mono_left subset_closure
  have hFd : DifferentiableOn ℂ F (halfDisk 4) := hF.diff
  have hFi : InjOn F (halfDisk 4) := hF.inj.mono subset_closure
  have hsub : K ⊆ K := Subset.rfl
  have hFK : MapsTo F (halfDisk 4) K := hb
  have hm := hF.off
  have hFH : MapsTo (F) (halfDisk 4) H := fun z hz => h.K_sub (hFK hz)
  have hFP : MapsTo (fun z => f (F z)) (halfDisk 4) (P '' H) :=
    h.mapsTo_pocket hFd.continuousOn hFK hclear hF.freq
  have hA : ∀ z ∈ halfDisk 4, A z ∈ H ∧ P (A z) = f (F z) := fun z hz => by
    obtain ⟨v, hv, hve⟩ := hFP hz
    have hAv : A z = v := by
      change Φ (f (F z)) = v
      have hve' : P v = f (F z) := hve
      rw [← hve', hl v hv]
    rw [hAv]; exact ⟨hv, hve⟩
  have hAd : DifferentiableOn ℂ A (halfDisk 4) := hΦ.comp (hf.comp hFd hFH) hFP
  obtain ⟨u, hu, hread⟩ := hF.recv 1 h.s_mem.2
  have hCcl : closure (F '' halfDisk 4) ⊆
      K :=
    closure_minimal (image_subset_iff.2 hb) hF.cpt.isClosed
  obtain ⟨z₀, hz₀, hlive⟩ := h.exists_live (Φ := Φ) (F := F) (r := 4) hl hFP hu
    (hsub (hCcl hread)) hread
  have htrack : MapsTo A (halfDisk 4) (H \ Q.track (φ (t₁))) := by
    intro z hz
    refine ⟨(hA z hz).1, ?_⟩
    rintro ⟨r, hr', hre⟩
    obtain ⟨v, hv, hfv⟩ := hc.exists_incoming ht (r := r) hr'.2 (hre ▸ (hA z hz).1)
    have hv0 : 0 < v := h.t_mem.1.trans_lt hv.1
    have hvH : value (c₂.run v) ∈ H := hc.b_H v ⟨hv0, hv.2.trans_lt ht.2⟩
    have h1 : f (value (c₂.run v)) = f (F z) := by
      rw [← (hA z hz).2, ← hre]; exact hfv
    exact hm z hz v ⟨hv0.le, hv.2⟩ (hc.f_inj hvH (hFH hz) h1).symm
  have hpre : IsPreconnected (halfDisk 4) :=
    ((convex_halfSpace_im_gt 0).inter (convex_ball _ _)).isPreconnected
  have hliveA : MapsTo A (halfDisk 4)
      (H \ fwdHull Q.toDrive.realDriver (φ (t₁))) :=
    N62_4.connected_image_live h.gen (h.life ▸ ENNReal.coe_lt_top) hpre hAd.continuousOn
      htrack hz₀ hlive
  have hW := h.driver_cont
  have hW0 := h.driver_zero
  have hτ : (0 : ℝ) ≤ (φ (t₁) : ℝ) := (φ (t₁)).coe_nonneg
  have hchart := N37_3.isConformal_lchart (W := Q.toDrive.realDriver) hW hW0 hτ
  have hbij := isConformalBijection_fwdMapInv hW hW0 hτ
  have hg := isMapOut_fwdMap hW hW0 hτ
  have hL1 : ∀ v, L.1 v = fwdMap Q.toDrive.realDriver (φ (t₁)) v := fun _ => rfl
  have hLA : MapsTo A (halfDisk 4) L.dom := fun z hz => by
    rw [hchart.coe_dom]
    exact hbij.2.image_eq.symm ▸ hliveA hz
  have hLd : DifferentiableOn ℂ (L.1 ∘ A) (halfDisk 4) := by
    refine DifferentiableOn.comp ?_ hAd hliveA
    exact (hg.1.1.sub_const (Q.toDrive.realDriver (φ (t₁)) : ℂ)).congr
      fun v _ => by rw [hL1]; ring
  have hLi : InjOn (L.1 ∘ A) (halfDisk 4) := by
    intro a ha b hb' hab
    have h1 : A a = A b := by
      refine hg.1.2.injOn (hliveA ha) (hliveA hb') ?_
      change fwdMap _ _ (A a) + _ = fwdMap _ _ (A b) + _
      exact congrArg (· + _) hab
    have h2 : f (F a) = f (F b) := by
      rw [← (hA a ha).2, ← (hA b hb').2, h1]
    exact hFi ha hb' (hc.f_inj (hFH ha) (hFH hb') h2)
  have hLH : MapsTo (L.1 ∘ A) (halfDisk 4) H := fun z hz => by
    have h1 : 0 < (fwdMap Q.toDrive.realDriver (φ (t₁)) (A z) +
        (Q.toDrive.realDriver (φ (t₁)) : ℂ)).im := hg.1.2.mapsTo (hliveA hz)
    rw [Complex.add_im, Complex.ofReal_im, add_zero] at h1
    exact h1
  have hLb : Bornology.IsBounded ((L.1 ∘ A) '' halfDisk 4) := by
    have hCK : IsCompact (f '' K) :=
      hF.cpt.image_of_continuousOn
        (hf.continuousOn.mono (hsub.trans h.K_sub))
    obtain ⟨R₀, hR₀⟩ := isBounded_iff_forall_norm_le.1 (hc.isBounded_preimage hCK)
    obtain ⟨M, hM⟩ := hg.exists_norm_sub_le (isHPHull_fwdHull hW hτ)
    refine isBounded_iff_forall_norm_le.2
      ⟨M + R₀ + |Q.toDrive.realDriver (φ (t₁))|, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have h1 : ‖A z‖ ≤ R₀ := by
      refine hR₀ _ ⟨QuantumZipper.H_subset_Hbar (hA z hz).1, ?_⟩
      change P (A z) ∈ f '' K
      rw [(hA z hz).2]
      exact mem_image_of_mem f (hb hz)
    have h2 := hM _ (hliveA hz)
    have h3 := norm_le_norm_add_norm_sub' (fwdMap Q.toDrive.realDriver
      (φ (t₁)) (A z) +
        (Q.toDrive.realDriver (φ (t₁)) : ℂ)) (A z)
    have h4 := norm_sub_le (fwdMap Q.toDrive.realDriver
      (φ (t₁)) (A z) +
        (Q.toDrive.realDriver (φ (t₁)) : ℂ))
      (Q.toDrive.realDriver (φ (t₁)) : ℂ)
    rw [add_sub_cancel_right, Complex.norm_real, Real.norm_eq_abs] at h4
    change ‖fwdMap Q.toDrive.realDriver (φ (t₁)) (A z)‖ ≤ _
    linarith
  refine ⟨hLA, hLd, hLi, hLH, hLb, fun z hz => ?_⟩
  have hv : L.1 (A z) ∈ H := hLH hz
  have hinv : fwdMapInv Q.toDrive.realDriver (φ (t₁)) (L.1 (A z)) = A z := by
    obtain ⟨y, hy, hye⟩ := hbij.2.surjOn (hliveA hz)
    have h1 : L.1 (A z) = y := by
      rw [← hye]; exact hchart.2.2 y hy
    rw [h1]; exact hye
  have h2 : extendFrom H (fwdMapInv Q.toDrive.realDriver (φ (t₁))) (L.1 (A z)) =
      fwdMapInv Q.toDrive.realDriver (φ (t₁)) (L.1 (A z)) := h.bdry_of_mem hv
  rw [← (hA z hz).2]
  change P (A z) = P (extendFrom H (fwdMapInv Q.toDrive.realDriver (φ (t₁)))
    (L.1 (A z)))
  rw [h2, hinv]

theorem slot_real_limit {c₁ c₂ : Curve} {F : ℂ → ℂ} {K₀ : Set ℂ} {s₀ t₁ : ℝ}
    (hF : SlotCap F K₀ c₁ c₂ s₀ t₁) (hKH : K₀ ⊆ H)
    {σ : ℝ} {Q : Stage} {P f : ℂ → ℂ} {X : ℝ → ℝ} {φ : ℝ → ℝ≥0}
    {s₁ t₀ : ℝ} (hc : N27_4HeldCut.PocketCut σ Q P f (fun u => value (c₁.run u))
      (fun u => value (c₂.run u)) X φ s₁ t₀)
    (ht : t₁ ∈ Ioo t₀ 1)
    {s : ℝ} {K S : Set ℂ}
    (h : N27_4HeldCut.HeldCut σ Q P f K S (fun u => value (c₁.run u))
      (fun u => value (c₂.run u)) X φ s t₀ t₁)
    {G : ℂ → ℂ} (hg : MapsTo G (halfDisk 4) H)
    (hbd : Bornology.IsBounded (G '' halfDisk 4))
    (he : ∀ z ∈ halfDisk 4, f (F z) = h.shore (G z)) :
    ∀ x : ℝ, (x : ℂ) ∈ Metric.ball (0 : ℂ) 4 →
      Tendsto (fun z => (G z).im) (𝓝[H] (x : ℂ)) (𝓝 0) := by
  intro x hx
  by_contra hcon
  rw [Metric.tendsto_nhdsWithin_nhds] at hcon
  push_neg at hcon
  obtain ⟨ε, hε, hbad⟩ := hcon
  have hx4 : ‖(x : ℂ)‖ < 4 := mem_ball_zero_iff.1 hx
  have hδ : ∀ n : ℕ, (0 : ℝ) < min (1 / ((n : ℝ) + 1)) ((4 - ‖(x : ℂ)‖) / 2) := fun n =>
    lt_min (by positivity) (by linarith)
  choose z hzH hzd hzim using fun n => hbad _ (hδ n)
  have hz4 : ∀ n, z n ∈ halfDisk 4 := fun n => by
    refine ⟨hzH n, mem_ball_zero_iff.2 ?_⟩
    have h1 : ‖z n‖ ≤ ‖(x : ℂ)‖ + dist (z n) (x : ℂ) := by
      rw [dist_eq_norm]
      calc ‖z n‖ = ‖(x : ℂ) + (z n - x)‖ := by congr 1; ring
        _ ≤ ‖(x : ℂ)‖ + ‖z n - x‖ := norm_add_le _ _
    have h2 := (hzd n).trans_le (min_le_right _ _)
    linarith
  have hzt : Tendsto z atTop (𝓝 (x : ℂ)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg)
      (fun n => ((hzd n).trans_le (min_le_left _ _)).le) tendsto_one_div_add_atTop_nhds_zero_nat
  have him : ∀ n, ε ≤ (G (z n)).im := fun n => by
    have h1 := hzim n
    have h2 : 0 < (G (z n)).im := hg (hz4 n)
    rwa [Real.dist_eq, sub_zero, abs_of_pos h2] at h1
  obtain ⟨R, hR⟩ := hbd.subset_closedBall 0
  obtain ⟨y, -, ψ, hψ, hy⟩ := (isCompact_closedBall (0 : ℂ) R).tendsto_subseq
    (x := fun n => G (z n)) fun n => hR ⟨z n, hz4 n, rfl⟩
  have hyim : ε ≤ y.im := (isClosed_le continuous_const Complex.continuous_im).mem_of_tendsto hy
    (Eventually.of_forall fun n => him (ψ n))
  have hyH : y ∈ H := lt_of_lt_of_le hε hyim
  obtain ⟨u, hu, ψ', hψ', hFu⟩ :=
    hF.cpt.tendsto_subseq (x := fun n => F (z (ψ n)))
      fun n => hF.maps (subset_closure (hz4 (ψ n)))
  have huH : u ∈ H := hKH hu
  have hxcl : (x : ℂ) ∈ closure (halfDisk 4) :=
    mem_closure_of_tendsto hzt (Eventually.of_forall hz4)
  have hux : u = F (x : ℂ) := by
    have h6 : Tendsto (fun n => z (ψ (ψ' n))) atTop (𝓝[closure (halfDisk 4)] (x : ℂ)) :=
      tendsto_nhdsWithin_iff.2 ⟨hzt.comp (hψ.comp hψ').tendsto_atTop,
        Eventually.of_forall fun n => subset_closure (hz4 _)⟩
    exact tendsto_nhds_unique hFu ((hF.cont _ hxcl).tendsto.comp h6)
  have htr : pt u ∈ c₁.run '' Icc 0 1 ∪ c₂.run '' Icc 0 t₁ := by
    have hxI : x ∈ Icc (-4 : ℝ) 4 := by
      have h7 := abs_le.1 (show |x| ≤ 4 by
        rw [← Real.norm_eq_abs, ← Complex.norm_real]; exact hx4.le)
      exact ⟨h7.1, h7.2⟩
    have hfl := hF.flat x hxI
    rw [← hux] at hfl
    have key : ∀ (c : Curve) (v : ℝ), value (c.run v) = u → pt u = c.run v := by
      intro c v hv
      have hne : c.run v ≠ pole := by
        intro hp
        rw [hp, show value pole = 0 from rfl] at hv
        rw [← hv] at huH
        exact lt_irrefl (0 : ℝ) (show (0 : ℝ) < (0 : ℂ).im from huH)
      rw [← hv]; exact N74_1Full.pt_value hne
    rcases hfl with ⟨v, hv, hve⟩ | ⟨v, hv, hve⟩
    · exact Or.inl ⟨v, hv, (key c₁ v hve).symm⟩
    · exact Or.inr ⟨v, hv, (key c₂ v hve).symm⟩
  have h1 : Tendsto (fun n => f (F (z (ψ (ψ' n))))) atTop (𝓝 (f u)) :=
    (hc.f_cont.continuousAt (N1_1.isOpen_H.mem_nhds huH)).tendsto.comp hFu
  have h2 : Tendsto (fun n => h.shore (G (z (ψ (ψ' n))))) atTop (𝓝 (h.shore y)) := by
    have h3 : Tendsto (fun n => G (z (ψ (ψ' n)))) atTop (𝓝[Hbar] y) := by
      refine tendsto_nhdsWithin_iff.2 ⟨hy.comp hψ'.tendsto_atTop, Eventually.of_forall fun n => ?_⟩
      have h4 : 0 < (G (z (ψ (ψ' n)))).im := hg (hz4 _)
      exact h4.le
    exact (h.shore_cont y (show 0 ≤ y.im from (hε.le.trans hyim))).tendsto.comp h3
  have h5 : f u = h.shore y :=
    tendsto_nhds_unique (h1.congr fun n => he _ (hz4 _)) h2
  exact slot_shore_miss hc ht h huH hyH h5 htr

theorem slot_read_chart {c₁ c₂ : Curve} {F : ℂ → ℂ} {K : Set ℂ} {s₀ t₁ : ℝ}
    (hF : SlotCap F K c₁ c₂ s₀ t₁) (hKH : K ⊆ H)
    {σ : ℝ} {Q : Stage} {P f : ℂ → ℂ} {X : ℝ → ℝ} {φ : ℝ → ℝ≥0}
    {s₁ t₀ : ℝ} (hc : N27_4HeldCut.PocketCut σ Q P f (fun u => value (c₁.run u))
      (fun u => value (c₂.run u)) X φ s₁ t₀)
    (ht : t₁ ∈ Ioo t₀ 1)
    {S : Set ℂ}
    (h : N27_4HeldCut.HeldCut σ Q P f K S (fun u => value (c₁.run u))
      (fun u => value (c₂.run u)) X φ s₀ t₀ t₁)
    {Φ : ℂ → ℂ} (hl : ∀ z ∈ H, Φ (P z) = z)
    (hΦ : DifferentiableOn ℂ Φ (P '' H)) (hf : DifferentiableOn ℂ f H)
    (hclear : ∀ z ∈ halfDisk 4, f (F z) ∉ S) :
    let A := fun z => Φ (f (F z))
    let L := N37_3.lchart Q.toDrive.realDriver (φ t₁)
    MapsTo A (halfDisk 4) L.dom ∧
    ∃ G : ℂ → ℂ, N27_4HeldCut.CapChart h K F G ∧ EqOn G (L.1 ∘ A) (halfDisk 4) ∧
      ∀ x ∈ Ioo (-4 : ℝ) 4, ∃ d : ℝ, 0 < d ∧ deriv G (x : ℂ) = (d : ℂ) := by
  intro A L
  obtain ⟨hLA, hLd, hLi, hLH, hLb, hsh⟩ :=
    slot_live_chart hF hc ht h hl hΦ hf hclear
  have hlim := slot_real_limit hF hKH hc ht h (G := L.1 ∘ A) hLH hLb hsh
  obtain ⟨G, hGd, hGg, hreal, hderiv, hmono, hinj⟩ := flat_reflect hLd hLi hLH hlim
  have c : N27_4HeldCut.CapRead h K F G :=
    { cpt := hF.cpt
      sub := Subset.rfl
      maps := hF.maps.mono_left subset_closure
      G_diff := hGd
      G_H := fun z hz => by rw [hGg hz]; exact hLH hz
      G_real := hreal
      G_mono := hmono
      G_inj := hinj
      eq := fun z hz => by rw [hGg hz]; exact hsh z hz }
  have h0 : (0 : ℂ) ∈ closure (halfDisk 4) := by
    rw [closure_halfDisk_eq (by norm_num : (0 : ℝ) < 4)]
    exact ⟨by simp, by simp⟩
  have hy : ∀ n : ℕ, (((1 / ((n : ℝ) + 1) : ℝ)) : ℂ) * I ∈ halfDisk 4 := by
    intro n
    have h1 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have h2 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    refine ⟨?_, mem_ball_zero_iff.2 ?_⟩
    · show 0 < (((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * I).im
      simpa only [Complex.mul_I_im, Complex.ofReal_re] using h1
    · rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg h1.le]
      linarith
  have hyt : Tendsto (fun n : ℕ => (((1 / ((n : ℝ) + 1) : ℝ)) : ℂ) * I) atTop (𝓝 0) := by
    have h1 := ((Complex.continuous_ofReal.tendsto 0).comp
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).mul_const I
    simpa only [Complex.ofReal_zero, zero_mul, Function.comp_def] using h1
  have htip : Tendsto (fun n : ℕ => F ((((1 / ((n : ℝ) + 1) : ℝ)) : ℂ) * I)) atTop
      (𝓝 (value (c₁.run s₀))) := by
    have h6 : Tendsto (fun n : ℕ => (((1 / ((n : ℝ) + 1) : ℝ)) : ℂ) * I) atTop
        (𝓝[closure (halfDisk 4)] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨hyt, Eventually.of_forall fun n => subset_closure (hy n)⟩
    rw [← hF.tip]
    exact (hF.cont 0 h0).tendsto.comp h6
  exact ⟨hLA, G, { toCapRead := c, tip := ⟨_, hy, hyt, htip⟩ }, hGg, hderiv⟩

end IGBlueprint.Lib.N34_4
