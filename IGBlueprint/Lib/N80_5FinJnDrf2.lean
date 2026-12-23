import IGBlueprint.Lib.N80_5FinJnDrf1

/-! # Node 80.5: `DriftRead` (2 of 2)

Taken over from the other group, `80.5/P20_driftRead.lean`; names and statements unchanged. Declarations which other
modules of the tree have already are imported in place of repeated. -/

noncomputable section

namespace IGBlueprint.CutGeo

set_option autoImplicit false

open MeasureTheory Set Filter Topology

open scoped Real ENNReal Classical

open IGBlueprint

open Metric Complex IGBlueprint.Lib.N79_1RingEdge

/-- A prefix of a prefix of a generated ray is a prefix of the ray. -/
theorem part_prefixTo {e : PlaneRay} (hg : e.generated) (t : ℝ) (u : unitInterval) (hu : 0 < (u : ℝ))
    (hne : ∃ x ∈ Icc (0 : ℝ) 1, (e.prefixTo t).run x ≠ (e.prefixTo t).run 0) :
    ∃ U : ℝ, 0 < U ∧ (e.prefixTo t).part 0 u = e.prefixTo (t + Real.log U) ∧ (U = 1 → (u : ℝ) = 1) := by
  set F : ℝ → Sph := fun x => if x ≤ 0 then pt 0 else pt (e.η (t + Real.log x)) with hFdef
  have hF : ContinuousOn F unitInterval := IGBlueprint.Lib.N27_1.PrefixState.continuousOn_prefixFun hg t
  have hc : e.prefixTo t = Curve.ofFun F := rfl
  set p : RawCurve := IGBlueprint.Lib.N5_2.rawOf F with hpdef
  have hp : ∀ u : unitInterval, p u = F u := fun u => IGBlueprint.Lib.N1_2.ofFun_spec hF u
  have hcr : Curve.ofFun F = Curve.ofRaw p := rfl
  have hex : ∃ U : unitInterval, p U ≠ p 0 := by
    by_contra h
    push Not at h
    obtain ⟨x, hx, hxne⟩ := hne
    apply hxne
    have htr : (e.prefixTo t).trace = range p := by
      rw [hc, hcr, IGBlueprint.Lib.N15_3G1Cut.trace_ofRaw]
    have hmem : ∀ y ∈ Icc (0 : ℝ) 1, (e.prefixTo t).run y = p 0 := by
      intro y hy
      have : (e.prefixTo t).run y ∈ range p := htr ▸ mem_image_of_mem _ hy
      obtain ⟨v, hv⟩ := this
      rw [← hv, h v]
    rw [hmem x hx, hmem 0 ⟨le_rfl, zero_le_one⟩]
  obtain ⟨V, hV⟩ := hex
  have hL : 0 < Curve.clock p 1 := IGBlueprint.Lib.N5_2.clock_pos_of_ne p hV
  obtain ⟨U, hUu⟩ := IGBlueprint.Lib.N4_3Rep.Phi_surj p hL u
  have hU0 : 0 < (U : ℝ) := by
    rcases U.2.1.eq_or_lt with h | h
    · have hU : U = 0 := Subtype.ext h.symm
      rw [hU, IGBlueprint.Lib.N4_3Rep.Phi_zero p hL] at hUu
      rw [← hUu] at hu
      exact absurd hu (lt_irrefl 0)
    · exact h
  have hΦ : 0 < (IGBlueprint.Lib.N4_3Rep.Phi p U : ℝ) := by rw [hUu]; exact hu
  refine ⟨U, hU0, ?_, fun h1 => ?_⟩
  · rw [hc, ← hUu, IGBlueprint.Lib.N1_1J.part0_Phi hF hL U hΦ]
    show Curve.ofFun (fun x => F (U * x)) =
      Curve.ofFun fun x => if x ≤ 0 then pt 0 else pt (e.η (t + Real.log U + Real.log x))
    congr 1
    funext x
    by_cases hx : x ≤ 0
    · have hUx : (U : ℝ) * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hU0.le hx
      rw [if_pos hx]
      exact if_pos hUx
    · have hx' : 0 < x := lt_of_not_ge hx
      have hUx : ¬ (U : ℝ) * x ≤ 0 := not_le.2 (mul_pos hU0 hx')
      rw [if_neg hx]
      show F _ = _
      rw [hFdef]
      simp only
      rw [if_neg hUx, Real.log_mul hU0.ne' hx'.ne', add_assoc]
  · have hU : U = 1 := Subtype.ext h1
    rw [hU, IGBlueprint.Lib.N4_3Rep.Phi_one p hL] at hUu
    rw [← hUu]
    rfl

theorem stub_eq_of_part (I I' : AnnularCut) (hI : I.marked) (hI' : I'.marked) (ho : I.outer = I'.outer)
    (hm : I.modulus = I'.modulus) (u : ℝ) (hu : u ∈ unitInterval) (hpart : I'.stub.part 0 u = I.stub) :
    I.stub = I'.stub := by
  have htr : I.stub.trace ⊆ I'.stub.trace := by
    rw [← hpart, IGBlueprint.Lib.N15_1.trace_part I'.stub le_rfl hu.1 hu.2]
    exact image_mono (Icc_subset_Icc_right hu.2)
  have hfill : I.fill ⊆ I'.fill :=
    compl_subset_compl.2 (connectedComponentIn_mono pole (compl_subset_compl.2 htr))
  have hfill' : I'.fill ⊆ I.fill := by
    obtain ⟨F, hF, -⟩ := cut_ringMap I hI
    obtain ⟨F', hF', hsub'⟩ := cut_ringMap I' hI'
    rw [ho] at hF
    obtain ⟨-, hDi, -⟩ := chart_facts I' hI'
    obtain ⟨-, hKs, -⟩ := hole_facts I' hI'
    have hXX : pt ⁻¹' I.fill ⊆ pt ⁻¹' I'.fill := preimage_mono hfill
    set D := localCoord I'.outer.diskChart with hD
    set E := Function.invFunOn D (ball 0 1) with hE
    have hEX : E '' (pt ⁻¹' I'.fill) ⊆ E '' (pt ⁻¹' I.fill) := by
      by_contra hne
      have := smaller_modulus hF hF' (image_mono hXX) hne hsub'
      exact absurd this (by rw [hm]; exact lt_irrefl _)
    intro q hq
    have hqp : q ≠ pole := fun h => pole_notin_outer I' hI' (hI'.2.1 (h ▸ hq))
    obtain ⟨x, hx⟩ := OnePoint.ne_infty_iff_exists.1 hqp
    subst hx
    have hxK : x ∈ pt ⁻¹' I'.fill := hq
    obtain ⟨y, hy, hxy⟩ := hEX (mem_image_of_mem E hxK)
    have hDE : ∀ z ∈ D '' ball 0 1, D (E z) = z := fun z hz =>
      (hDi.bijOn_image).surjOn.rightInvOn_invFunOn hz
    have hyx : y = x := by
      rw [← hDE y (hKs (hXX hy)), ← hDE x (hKs hxK), hxy]
    exact hyx ▸ hy
  have hfe : I.fill = I'.fill := Subset.antisymm hfill hfill'
  obtain ⟨e, hg, he, -⟩ := hI.2.2.2.2.2.2.2.1
  obtain ⟨e', hg', he', -⟩ := hI'.2.2.2.2.2.2.2.1
  have hst : ∀ (J : AnnularCut) (f : PlaneRay), f.generated → J.stub = f.prefixTo J.time →
      J.stub.trace = pt '' f.trace J.time := by
    intro J f hf h
    rw [h, IGBlueprint.Lib.N26_1.prefixTo_eq_ofRaw_of_geometricTo (hf J.time),
      IGBlueprint.Lib.N15_3G1Cut.trace_ofRaw, IGBlueprint.Lib.N30_1PrefixParts.range_prefixRaw]
    rfl
  have hunb : unboundedComp (e.trace I.time) = unboundedComp (e'.trace I'.time) := by
    unfold unboundedComp
    rw [← hst I e hg he, ← hst I' e' hg' he']
    exact compl_injective hfe
  have htime : I.time = I'.time := by
    have h1 := ((hg I.time).2.2.2 I.time le_rfl).2.1.1
    have h2 := ((hg' I'.time).2.2.2 I'.time le_rfl).2.1.1
    have h3 : ∃ f, reciprocalDisk (e.trace I.time) I'.time f := by
      refine ⟨(e'.inv I'.time), ?_⟩
      unfold reciprocalDisk at h2 ⊢
      rw [hunb]
      exact h2
    obtain ⟨f, h3⟩ := h3
    exact IGBlueprint.Lib.N26_1.reciprocalDisk_time_unique (mem_insert 0 _) h1 h3
  by_cases hcon : ∀ x ∈ Icc (0 : ℝ) 1, I'.stub.run x = I'.stub.run 0
  · rw [← hpart]
    have : I'.stub.part 0 u = I'.stub.part 0 1 := by
      unfold Curve.part
      refine IGBlueprint.Lib.N1_2.ofFun_congr fun s hs => ?_
      refine (hcon _ ?_).trans (hcon _ ?_).symm
      all_goals
        have h1 := mul_nonneg hu.1 hs.1
        have h2 : u * s ≤ 1 := mul_le_one₀ hu.2 hs.1 hs.2
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rw [this, IGBlueprint.Lib.N1_1.part_zero_one]
  push Not at hcon
  have hne' : ∃ x ∈ Icc (0 : ℝ) 1, (e'.prefixTo I'.time).run x ≠ (e'.prefixTo I'.time).run 0 := he' ▸ hcon
  rcases hu.1.eq_or_lt with h0 | h0
  · exfalso
    have hx0 : I.stub.trace ⊆ {I'.stub.run 0} := by
      rw [← hpart, IGBlueprint.Lib.N15_1.trace_part I'.stub le_rfl hu.1 hu.2, ← h0, Icc_self, image_singleton]
    have hx : I'.stub.run 0 ∈ I'.fill := by
      intro h
      exact connectedComponentIn_subset _ _ h ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    have hxp : I'.stub.run 0 ≠ pole := fun h => pole_notin_outer I' hI' (hI'.2.1 (h ▸ hx))
    obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 hxp
    have hfz : I.fill ⊆ {pt z} := by
      have h1 : ({pt z}ᶜ : Set Sph) ⊆ connectedComponentIn I.stub.traceᶜ pole := by
        refine (unit_compl_point z).subset_connectedComponentIn (by
          simp only [mem_compl_iff, mem_singleton_iff]
          exact (OnePoint.infty_ne_coe z)) (compl_subset_compl.2 ?_)
        rw [show pt z = I'.stub.run 0 from hz]
        exact hx0
      have h2 := compl_subset_compl.2 h1
      rwa [compl_compl] at h2
    obtain ⟨x, hxm, hxne⟩ := hcon
    apply hxne
    have hin : ∀ y ∈ Icc (0 : ℝ) 1, I'.stub.run y = pt z := by
      intro y hy
      refine hfz (hfill' fun h => ?_)
      exact connectedComponentIn_subset _ _ h ⟨y, hy, rfl⟩
    rw [hin x hxm, hin 0 ⟨le_rfl, zero_le_one⟩]
  · obtain ⟨U, hU0, hUp, hU1⟩ := part_prefixTo hg' I'.time ⟨u, hu⟩ h0 hne'
    have heq : e.prefixTo I.time = e'.prefixTo (I'.time + Real.log U) := by
      rw [← he, ← hpart, he']
      exact hUp
    have ht := time_det e e' _ _ hg hg' heq
    have hlog : Real.log U = 0 := by rw [htime] at ht; linarith
    have hU : U = 1 := by
      have := Real.exp_log hU0
      rw [hlog, Real.exp_zero] at this
      exact this.symm
    have hu1 : u = 1 := hU1 hU
    rw [← hpart, hu1, IGBlueprint.Lib.N1_1.part_zero_one]

theorem stub_eq (I I' J : AnnularCut) (hI : I.marked) (hI' : I'.marked) (ho : I.outer = I'.outer)
    (hm : I.modulus = I'.modulus) (h : I.stub.Prefix J.stub) (h' : I'.stub.Prefix J.stub) : I.stub = I'.stub := by
  obtain ⟨a, ha, ea⟩ := h
  obtain ⟨b, hb, eb⟩ := h'
  have key : ∀ (K K' : AnnularCut), K.marked → K'.marked → K.outer = K'.outer → K.modulus = K'.modulus →
      ∀ s t : ℝ, s ∈ unitInterval → t ∈ unitInterval → s ≤ t → J.stub.part 0 s = K.stub →
      J.stub.part 0 t = K'.stub → K.stub = K'.stub := by
    intro K K' hK hK' hoK hmK s t hs ht hst es et
    have hu : ∃ u ∈ unitInterval, K'.stub.part 0 u = K.stub := by
      rcases ht.1.eq_or_lt with h0 | h0
      · have hs0 : s = 0 := le_antisymm (hst.trans h0.symm.le) hs.1
        refine ⟨0, unitInterval.zero_mem, ?_⟩
        rw [← et, IGBlueprint.Lib.N1_1.part_part J.stub ht unitInterval.zero_mem, mul_zero, ← es, hs0]
      · have hu : s / t ∈ unitInterval := ⟨div_nonneg hs.1 h0.le, (div_le_one h0).2 hst⟩
        refine ⟨s / t, hu, ?_⟩
        rw [← et, IGBlueprint.Lib.N1_1.part_part J.stub ht hu, mul_div_cancel₀ _ h0.ne', es]
    obtain ⟨u, hu, e⟩ := hu
    exact stub_eq_of_part K K' hK hK' hoK hmK u hu e
  rcases le_total a b with hab | hab
  · exact key I I' hI hI' ho hm a b ha hb hab ea eb
  · exact (key I' I hI' hI ho.symm hm.symm b a hb ha hab eb ea).symm

/-! ### The driver -/

theorem close_eq (I : AnnularCut) (sI : StripFacts I) {z z' : ℂ} (hz : z ∈ strip I.modulus)
    (hz' : z' ∈ strip I.modulus) (h : value (I.logPoint z) = value (I.logPoint z'))
    (hd : ‖z' - z‖ < 2 * π) : z' = z := by
  obtain ⟨n, hn⟩ := (sI.inj z hz z' hz').1 h
  have h1 : ‖z' - z‖ = |(n : ℝ)| * (2 * π) := by
    rw [hn, add_sub_cancel_left, norm_mul, show (τ : ℂ) = 2 * π * Complex.I from rfl]
    simp [abs_of_pos Real.pi_pos]
  have h2 : |(n : ℝ)| < 1 := by
    have := h1 ▸ hd
    nlinarith [Real.pi_pos]
  have h3 : n = 0 := by
    have : |n| < 1 := by exact_mod_cast h2
    exact Int.abs_lt_one_iff.1 this
  rw [hn, h3]
  simp

/-- A simple piece in the half-open strip is not sent to one point on any interval. -/
theorem not_const (I : AnnularCut) (hI : I.marked) (b : unitInterval → ℂ) (hbc : Continuous b)
    (hbi : Function.Injective b) (hre : ∀ s, (b s).re ∈ Ico 0 I.modulus) {s1 s2 : unitInterval} (h12 : s1 < s2)
    (hc : ∀ s ∈ Icc s1 s2, I.logPoint (b s) = I.logPoint (b s1)) : False := by
  have sI := strip_facts I hI
  have hm : 0 < I.modulus := hI.2.2.2.1
  by_cases hcase : ∃ s ∈ Ioo s1 s2, 0 < (b s).re
  · obtain ⟨s, hs, hpos⟩ := hcase
    have hbs : b s ∈ strip I.modulus := ⟨hpos, (hre s).2⟩
    have hne : (𝓝[>] s).NeBot := nhdsGT_neBot_of_exists_gt ⟨s2, hs.2⟩
    have h1 : ∀ᶠ x in 𝓝[>] s, x ∈ Ioo s1 s2 := nhdsWithin_le_nhds (Ioo_mem_nhds hs.1 hs.2)
    have h2 : ∀ᶠ x in 𝓝[>] s, b x ∈ strip I.modulus :=
      nhdsWithin_le_nhds (hbc.continuousAt.preimage_mem_nhds ((isOpen_strip _).mem_nhds hbs))
    have h3 : ∀ᶠ x in 𝓝[>] s, ‖b x - b s‖ < 2 * π := by
      have : Tendsto (fun x => ‖b x - b s‖) (𝓝 s) (𝓝 0) := by
        have := ((hbc.tendsto s).sub_const (b s)).norm
        simpa using this
      exact nhdsWithin_le_nhds (this.eventually (gt_mem_nhds (by positivity)))
    obtain ⟨x, ⟨⟨hx1, hx2⟩, hx3⟩, hx4⟩ := (((h1.and h2).and h3).and self_mem_nhdsWithin).exists
    have e1 : I.logPoint (b x) = I.logPoint (b s) :=
      (hc x (Ioo_subset_Icc_self hx1)).trans (hc s (Ioo_subset_Icc_self hs)).symm
    have := close_eq I sI hbs hx2 (congrArg value e1).symm hx3
    exact (ne_of_gt (show s < x from hx4)) (hbi this)
  · push Not at hcase
    have hz : ∀ s ∈ Ioo s1 s2, (b s).re = 0 := fun s hs => le_antisymm (hcase s hs) (hre s).1
    obtain ⟨p, hp1, hp2⟩ := exists_between h12
    obtain ⟨q, hq1, hq2⟩ := exists_between hp2
    have hsub : uIcc p q ⊆ Ioo s1 s2 := by
      rw [uIcc_of_le hq1.le]
      exact fun x hx => ⟨hp1.trans_le hx.1, hx.2.trans_lt hq2⟩
    have hpm : p ∈ Ioo s1 s2 := hsub left_mem_uIcc
    have hqm : q ∈ Ioo s1 s2 := hsub right_mem_uIcc
    set c := (b p).im with hcdef
    set d := (b q).im with hddef
    have hcd : c ≠ d := by
      intro h
      have : b p = b q := Complex.ext (by rw [hz p hpm, hz q hqm]) h
      exact hq1.ne (hbi this)
    set y0 := (c + d) / 2 with hy0
    set δ := min (|c - d| / 4) (I.modulus / 2) with hδdef
    have hδ : 0 < δ := lt_min (by
      have : 0 < |c - d| := abs_pos.2 (sub_ne_zero.2 hcd)
      positivity) (by positivity)
    have hδm : δ < I.modulus := (min_le_right _ _).trans_lt (by linarith)
    have hedge : ∀ y ∈ Icc (y0 - δ) (y0 + δ), I.logPoint (y * Complex.I) = I.logPoint (b s1) := by
      intro y hy
      have h4 : δ ≤ |c - d| / 4 := min_le_left _ _
      have hy' : y ∈ uIcc c d := by
        rcases le_total c d with h | h
        · rw [uIcc_of_le h]
          rw [abs_of_nonpos (sub_nonpos.2 h)] at h4
          exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
        · rw [uIcc_of_ge h]
          rw [abs_of_nonneg (sub_nonneg.2 h)] at h4
          exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have hcont : ContinuousOn (fun x => (b x).im) (uIcc p q) :=
        (Complex.continuous_im.comp hbc).continuousOn
      obtain ⟨x, hx, hxy⟩ := intermediate_value_uIcc hcont hy'
      have hbx : b x = y * Complex.I :=
        Complex.ext (by simp [hz x (hsub hx)]) (by simpa using hxy)
      rw [← hbx]
      exact hc x (Ioo_subset_Icc_self (hsub hx))
    set Q : ℂ → ℂ := fun w => value (I.logPoint w) with hQ
    set U : Set ℂ := Ioo 0 δ ×ℂ Ioo (y0 - δ) (y0 + δ) with hU
    set Kc : Set ℂ := Icc 0 δ ×ℂ Icc (y0 - δ) (y0 + δ) with hKc
    have hUK : U ⊆ Kc := fun w hw => ⟨Ioo_subset_Icc_self hw.1, Ioo_subset_Icc_self hw.2⟩
    have hUS : U ⊆ strip I.modulus := fun w hw => ⟨hw.1.1, hw.1.2.trans hδm⟩
    have hKQ : ContinuousOn Q Kc := by
      intro w hw
      have hw' : w.re ∈ Ico 0 I.modulus := ⟨hw.1.1, hw.1.2.trans_lt hδm⟩
      have h1 : ContinuousWithinAt I.logPoint Kc w :=
        (sI.cont.mono fun z hz => ⟨hz.1.1, hz.1.2.trans hδm.le⟩) w hw
      have h2 : ContinuousAt value (I.logPoint w) := by
        obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 (sI.fin w hw')
        rw [← hz]
        exact OnePoint.continuousAt_coe.2 (by exact continuousAt_id)
      exact h2.comp_continuousWithinAt h1
    obtain ⟨M, hM⟩ := (isCompact_Icc.reProdIm isCompact_Icc).exists_bound_of_continuousOn hKQ
    have hlim : ∀ y ∈ Ioo (y0 - δ) (y0 + δ), Tendsto Q (𝓝[U] (y * Complex.I)) (𝓝 (value (I.logPoint (b s1)))) := by
      intro y hy
      have hmem : (y * Complex.I : ℂ) ∈ Kc := by
        refine ⟨?_, ?_⟩
        · show (y * Complex.I : ℂ).re ∈ Icc 0 δ
          simp [hδ.le]
        · show (y * Complex.I : ℂ).im ∈ Icc (y0 - δ) (y0 + δ)
          simpa using Ioo_subset_Icc_self hy
      have h1 := ((hKQ _ hmem).mono hUK).tendsto
      have h2 : Q (y * Complex.I) = value (I.logPoint (b s1)) :=
        congrArg value (hedge y (Ioo_subset_Icc_self hy))
      rwa [h2] at h1
    obtain ⟨w0, hw0, hev⟩ := const_of_edge (Φ := Q) (a := value (I.logPoint (b s1))) (y0 := y0) (δ0 := δ) (M := M) hδ
      (sI.diff.mono hUS) (fun w hw => hM w (hUK hw)) hlim
    have hUo : IsOpen U := isOpen_Ioo.reProdIm isOpen_Ioo
    have hne : (𝓝[≠] w0).NeBot := inferInstance
    have h1 : ∀ᶠ w in 𝓝[≠] w0, w ∈ U := nhdsWithin_le_nhds (hUo.mem_nhds hw0)
    have h2 : ∀ᶠ w in 𝓝[≠] w0, Q w = value (I.logPoint (b s1)) := nhdsWithin_le_nhds hev
    have h3 : ∀ᶠ w in 𝓝[≠] w0, ‖w - w0‖ < 2 * π := by
      have : Tendsto (fun w => ‖w - w0‖) (𝓝 w0) (𝓝 0) := by
        have := ((continuous_id.tendsto w0).sub_const w0).norm
        simpa using this
      exact nhdsWithin_le_nhds (this.eventually (gt_mem_nhds (by positivity)))
    obtain ⟨w, ⟨⟨hw1, hw2⟩, hw3⟩, hw4⟩ := (((h1.and h2).and h3).and self_mem_nhdsWithin).exists
    have e0 : Q w0 = value (I.logPoint (b s1)) := hev.self_of_nhds
    exact hw4 (close_eq I sI (hUS hw0) (hUS hw1) (e0.trans hw2.symm) hw3)

theorem conc_low {p q : RawCurve} (h : p 1 = q 0) (t : unitInterval) (ht : (t : ℝ) ≤ 1 / 2) :
    IGBlueprint.Lib.N1_1J.conc (p, q) t = p (projIcc 0 1 zero_le_one (2 * (t : ℝ))) := by
  unfold IGBlueprint.Lib.N1_1J.conc
  rw [dif_pos h]
  change IGBlueprint.Lib.N1_1J.concF p q t = _
  unfold IGBlueprint.Lib.N1_1J.concF
  rw [if_pos ht]

theorem conc_high {p q : RawCurve} (h : p 1 = q 0) (t : unitInterval) (ht : 1 / 2 ≤ (t : ℝ)) :
    IGBlueprint.Lib.N1_1J.conc (p, q) t = q (projIcc 0 1 zero_le_one (2 * (t : ℝ) - 1)) := by
  unfold IGBlueprint.Lib.N1_1J.conc
  rw [dif_pos h]
  change IGBlueprint.Lib.N1_1J.concF p q t = _
  unfold IGBlueprint.Lib.N1_1J.concF
  split_ifs with h'
  · have e : (t : ℝ) = 1 / 2 := le_antisymm h' ht
    rw [e, show (2 : ℝ) * (1 / 2) = 1 by norm_num, sub_self, IGBlueprint.Lib.N1_1J.proj_one,
      IGBlueprint.Lib.N1_1J.proj_zero]
    exact h
  · rfl

def half (s : unitInterval) : unitInterval :=
  ⟨(1 + (s : ℝ)) / 2, by linarith [s.2.1], by linarith [s.2.2]⟩

theorem half_mono {s t : unitInterval} (h : s ≤ t) : half s ≤ half t := by
  have h' : (s : ℝ) ≤ t := h
  show (1 + (s : ℝ)) / 2 ≤ (1 + (t : ℝ)) / 2
  linarith

theorem conc_half {r g : RawCurve} (h : r 1 = g 0) (s : unitInterval) :
    IGBlueprint.Lib.N1_1J.conc (r, g) (half s) = g s := by
  rw [conc_high h (half s) (by show 1 / 2 ≤ (1 + (s : ℝ)) / 2; linarith [s.2.1])]
  have e : 2 * ((half s : unitInterval) : ℝ) - 1 = s := by
    show 2 * ((1 + (s : ℝ)) / 2) - 1 = s
    ring
  rw [e, projIcc_val]

theorem conc_image {r g : RawCurve} (h : r 1 = g 0) (s : unitInterval) :
    IGBlueprint.Lib.N1_1J.conc (r, g) '' Iic (half s) = range r ∪ g '' Iic s := by
  apply Subset.antisymm
  · rintro _ ⟨u, hu, rfl⟩
    rcases le_total (u : ℝ) (1 / 2) with h' | h'
    · exact Or.inl ⟨_, (conc_low h u h').symm⟩
    · refine Or.inr ⟨_, ?_, (conc_high h u h').symm⟩
      have h2 : (u : ℝ) ≤ (1 + (s : ℝ)) / 2 := hu
      have h3 : 2 * (u : ℝ) - 1 ∈ unitInterval := ⟨by linarith, by linarith [u.2.2]⟩
      rw [projIcc_of_mem zero_le_one h3]
      show 2 * (u : ℝ) - 1 ≤ s
      linarith
  · rintro _ (⟨v, rfl⟩ | ⟨v, hv, rfl⟩)
    · have hv2 : (v : ℝ) / 2 ∈ unitInterval := ⟨by linarith [v.2.1], by linarith [v.2.2]⟩
      refine ⟨⟨_, hv2⟩, ?_, ?_⟩
      · show (v : ℝ) / 2 ≤ (1 + (s : ℝ)) / 2
        linarith [v.2.2, s.2.1]
      · rw [conc_low h _ (by show (v : ℝ) / 2 ≤ 1 / 2; linarith [v.2.2])]
        have e : 2 * ((v : ℝ) / 2) = v := by ring
        show r (projIcc 0 1 zero_le_one (2 * ((v : ℝ) / 2))) = r v
        rw [e, projIcc_val]
    · exact ⟨half v, half_mono hv, conc_half h v⟩

/-- The joined curve adds something to its trace at every later time of the drawn piece. -/
theorem grows_strictly (I : AnnularCut) (hI : I.marked) (b : unitInterval → ℂ) (hbc : Continuous b)
    (hbi : Function.Injective b) (hre : ∀ s, (b s).re ∈ Ico 0 I.modulus) (r g : RawCurve)
    (hg : ∀ s, g s = I.logPoint (b s)) (h : r 1 = g 0) {e : PlaneRay} (heg : e.generated) {t : ℝ}
    (hj : Curve.ofRaw (IGBlueprint.Lib.N1_1J.conc (r, g)) = e.prefixTo t) {s1 s2 : unitInterval} (h12 : s1 ≤ s2)
    (hsub : g '' Iic s2 ⊆ range r ∪ g '' Iic s1) : s1 = s2 := by
  rcases h12.eq_or_lt with h' | h'
  · exact h'
  exfalso
  refine not_const I hI b hbc hbi hre h' fun s hs => ?_
  have himg : IGBlueprint.Lib.N1_1J.conc (r, g) '' Iic (half s)
      = IGBlueprint.Lib.N1_1J.conc (r, g) '' Iic (half s1) := by
    rw [conc_image h, conc_image h]
    apply Subset.antisymm
    · refine union_subset subset_union_left ?_
      exact (image_mono (Iic_subset_Iic.2 hs.2)).trans hsub
    · exact union_subset_union_right _ (image_mono (Iic_subset_Iic.2 hs.1))
  have := IGBlueprint.Lib.N79_1RingEdge.no_retrace heg hj himg
  rw [conc_half h, conc_half h, hg, hg] at this
  exact this.symm

/-- The raw curve of the drawn piece in the sphere, joined to the old stub. -/
theorem piece_data (I J : AnnularCut) (A : Curve) (T : ℝ) (hI : I.marked) (hA : LineData I A)
    (hT : T ∈ Ioo (0 : ℝ) 1) (hs : J.stub = stubAfter I (A.part 0 T)) :
    ∃ (b : unitInterval → ℂ) (g : RawCurve), Continuous b ∧ Function.Injective b ∧
      (∀ s, (b s).re ∈ Ico 0 I.modulus) ∧ b 0 = I.driver * Complex.I ∧ b 1 = value (A.part 0 T).finish ∧
      (∀ s, g s = I.logPoint (b s)) ∧ I.stub.rep 1 = g 0 ∧
      J.stub = Curve.ofRaw (IGBlueprint.Lib.N1_1J.conc (I.stub.rep, g)) := by
  obtain ⟨αc, αi, hpt, h0, hre, h1, hst, -, hfc, hjoin⟩ := line_facts I J A T hI hA hT hs
  set B := A.part 0 T with hB
  set b : unitInterval → ℂ := fun s => value (B.run s) with hb
  have hbc : Continuous b := by
    have := continuousOn_iff_continuous_restrict.1 αc
    exact this
  have hmem : ∀ s : unitInterval, B.run s ∈ B.trace := fun s => mem_image_of_mem _ s.2
  have hgc : Continuous fun s : unitInterval => (I.logPoint ∘ value) (B.run s) :=
    hfc.comp_continuous ((IGBlueprint.Lib.N17_2Window.continuous_run B).comp continuous_subtype_val) hmem
  set g : RawCurve := ⟨fun s : unitInterval => I.logPoint (b s), hgc⟩ with hg
  have hjn : I.stub.rep 1 = g 0 := by
    have h2 : I.stub.finish = I.logPoint (I.driver * Complex.I) := hI.2.2.2.2.2.1.symm
    have h3 : b 0 = I.driver * Complex.I := h0
    show I.stub.rep 1 = I.logPoint (b 0)
    rw [h3, ← h2]
    exact (IGBlueprint.Lib.N17_2Chart.run_coe I.stub 1).symm
  have hmap : B.map (I.logPoint ∘ value) = Curve.ofRaw g := by
    rw [IGBlueprint.Lib.N17_2Chart.map_eq (isCompact_trace' B) subset_rfl hfc]
    congr 1
    refine ContinuousMap.ext fun s => ?_
    rw [IGBlueprint.Lib.N17_2Chart.comp_apply]
    show I.logPoint (value (B.rep s)) = I.logPoint (value (B.run s))
    rw [IGBlueprint.Lib.N17_2Chart.run_coe]
  refine ⟨b, g, hbc, fun x y e => Subtype.ext (αi x.2 y.2 e), fun s => hre _ s.2, h0, h1, fun s => rfl, hjn, ?_⟩
  rw [hs, stubAfter, hmap, ← IGBlueprint.Lib.N8_2Arc.join_ofRaw _ _ hjn, IGBlueprint.Lib.CurveMeas.ofRaw_rep]

theorem driver_eq (I I' J : AnnularCut) (A A' : Curve) (T T' : ℝ) (hI : I.marked) (hI' : I'.marked)
    (hJ : J.marked) (ho : I.outer = I'.outer) (hm : I.modulus = I'.modulus) (hstub : I.stub = I'.stub)
    (hA : LineData I A) (hA' : LineData I' A') (hT : T ∈ Ioo (0 : ℝ) 1) (hT' : T' ∈ Ioo (0 : ℝ) 1)
    (hs : J.stub = stubAfter I (A.part 0 T)) (hs' : J.stub = stubAfter I' (A'.part 0 T'))
    (hg : I.grownAlong (A.part 0 T) J) (hg' : I'.grownAlong (A'.part 0 T') J) : I.driver = I'.driver := by
  have hmap : I.map = I'.map := by
    unfold AnnularCut.map AnnularCut.openStrip AnnularCut.region AnnularCut.fill
    rw [ho, hstub, hm]
  have hlp : ∀ w, I'.logPoint w = I.logPoint w := fun w => by
    unfold AnnularCut.logPoint
    rw [hmap, hm]
  have hopen : I'.openStrip = I.openStrip := by
    unfold AnnularCut.openStrip
    rw [hm]
  have hJm : 0 < J.modulus := hJ.2.2.2.1
  -- the far ends agree
  obtain ⟨Φ, hΦc, hΦv, hΦm, hΦd, -⟩ := hg
  obtain ⟨Φ', hΦc', hΦv', hΦm', hΦd', -⟩ := hg'
  have hΦv'' : ∀ w ∈ J.openStrip, Φ' w ∈ I.openStrip ∧ I.logPoint (Φ' w) = J.logPoint w := fun w hw => by
    have h := hΦv' w hw
    rw [hopen, hlp] at h
    exact h
  have heq := phi_unique I J hI hJm Φ Φ' hΦc hΦc' hΦv hΦv'' hΦm (hm ▸ hΦm')
  have hend : value (A.part 0 T).finish = value (A'.part 0 T').finish := by
    have hne : (𝓝[J.openStrip] (J.driver * Complex.I)).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot]
      have : J.openStrip = Complex.re ⁻¹' Ioo 0 J.modulus := rfl
      rw [this, Complex.closure_preimage_re, closure_Ioo hJm.ne]
      show (J.driver * Complex.I : ℂ).re ∈ Icc 0 J.modulus
      simp [hJm.le]
    exact tendsto_nhds_unique (hΦd.congr' (eventually_nhdsWithin_of_forall heq)) hΦd'
  obtain ⟨b, g, hbc, hbi, hre, hb0, hb1, hgv, hjn, hJs⟩ := piece_data I J A T hI hA hT hs
  obtain ⟨b', g', hbc', hbi', hre', hb0', hb1', hgv', hjn', hJs'⟩ := piece_data I' J A' T' hI' hA' hT' hs'
  have hre'' : ∀ s, (b' s).re ∈ Ico 0 I.modulus := fun s => hm ▸ hre' s
  have hgv'' : ∀ s, g' s = I.logPoint (b' s) := fun s => (hgv' s).trans (hlp _)
  rw [← hstub] at hjn' hJs'
  set r : RawCurve := I.stub.rep with hr
  set C := IGBlueprint.Lib.N1_1J.conc (r, g) with hC
  set C' := IGBlueprint.Lib.N1_1J.conc (r, g') with hC'
  obtain ⟨e, heg, he, -⟩ := hJ.2.2.2.2.2.2.2.1
  have hj : Curve.ofRaw C = e.prefixTo J.time := hJs.symm.trans he
  have hj' : Curve.ofRaw C' = e.prefixTo J.time := hJs'.symm.trans he
  have hmc : matchCost C C' = 0 :=
    IGBlueprint.Lib.matchCost_eq_zero_of_ofRaw_eq (hJs.symm.trans hJs')
  have hmc' : matchCost C' C = 0 :=
    IGBlueprint.Lib.matchCost_eq_zero_of_ofRaw_eq (hJs'.symm.trans hJs)
  have hstr : ∀ s1 s2 : unitInterval, s1 ≤ s2 → g '' Iic s2 ⊆ range r ∪ g '' Iic s1 → s1 = s2 :=
    fun s1 s2 h h' => grows_strictly I hI b hbc hbi hre r g hgv hjn heg hj h h'
  have hstr' : ∀ s1 s2 : unitInterval, s1 ≤ s2 → g' '' Iic s2 ⊆ range r ∪ g' '' Iic s1 → s1 = s2 :=
    fun s1 s2 h h' => grows_strictly I hI b' hbc' hbi' hre'' r g' hgv'' hjn' heg hj' h h'
  have h00 : g 0 = g' 0 := hjn.symm.trans hjn'
  have key : ∀ (g g' : RawCurve) (hjn : r 1 = g 0) (hjn' : r 1 = g' 0),
      matchCost (IGBlueprint.Lib.N1_1J.conc (r, g)) (IGBlueprint.Lib.N1_1J.conc (r, g')) = 0 →
      (∀ s1 s2 : unitInterval, s1 ≤ s2 → g '' Iic s2 ⊆ range r ∪ g '' Iic s1 → s1 = s2) →
      ∀ s, ∃ s', g' s' = g s ∧ range r ∪ g' '' Iic s' = range r ∪ g '' Iic s := by
    intro g g' hjn hjn' hmc hstr s
    rcases (unitInterval.nonneg s).eq_or_lt with h0 | h0
    · have h00 : g' 0 = g 0 := hjn'.symm.trans hjn
      have hs0 : s = 0 := Subtype.ext h0.symm
      subst hs0
      refine ⟨0, h00, ?_⟩
      have e1 : ∀ f : RawCurve, f '' Iic (0 : unitInterval) = {f 0} := fun f => by
        have : Iic (0 : unitInterval) = {0} :=
          Set.ext fun x => ⟨fun h => le_antisymm h (unitInterval.nonneg x), fun h => le_of_eq h⟩
        rw [this, image_singleton]
      rw [e1, e1, h00]
    · obtain ⟨u, hu1, hu2⟩ := IGBlueprint.Lib.N26_1.exists_match_prefix_image hmc (half s)
      rw [conc_half hjn] at hu1
      rw [conc_image hjn] at hu2
      have hu : 1 / 2 < (u : ℝ) := by
        by_contra hle
        push Not at hle
        have hT : IGBlueprint.Lib.N1_1J.conc (r, g') '' Iic u ⊆ range r := by
          rintro _ ⟨v, hv, rfl⟩
          have hv' : (v : ℝ) ≤ u := hv
          exact ⟨_, (conc_low hjn' v (hv'.trans hle)).symm⟩
        have h2 : g '' Iic s ⊆ range r ∪ g '' Iic 0 :=
          (subset_union_right.trans (hu2.le.trans hT)).trans subset_union_left
        have := hstr 0 s (unitInterval.nonneg s) h2
        exact h0.ne (congrArg Subtype.val this)
      have hmem : 2 * (u : ℝ) - 1 ∈ unitInterval := ⟨by linarith, by linarith [u.2.2]⟩
      set s' : unitInterval := ⟨_, hmem⟩ with hs'
      have hus : u = half s' := by
        apply Subtype.ext
        show (u : ℝ) = (1 + (2 * (u : ℝ) - 1)) / 2
        ring
      refine ⟨s', ?_, ?_⟩
      · rw [hu1, hus, conc_half hjn']
      · rw [hu2, hus, conc_image hjn']
  have k1 := key g g' hjn hjn' hmc hstr
  have k2 := key g' g hjn' hjn hmc' hstr'
  choose σ hσg hσS using k1
  have hmono : StrictMono σ := by
    intro s1 s2 h
    by_contra hle
    push Not at hle
    have h2 : g '' Iic s2 ⊆ range r ∪ g '' Iic s1 := by
      refine (subset_union_right : g '' Iic s2 ⊆ range r ∪ g '' Iic s2).trans ?_
      rw [← hσS s2, ← hσS s1]
      exact union_subset_union_right _ (image_mono (Iic_subset_Iic.2 hle))
    exact h.ne (hstr s1 s2 h.le h2)
  have hsurj : Function.Surjective σ := by
    intro t
    obtain ⟨s, -, hS⟩ := k2 t
    refine ⟨s, ?_⟩
    have hS' : range r ∪ g' '' Iic (σ s) = range r ∪ g' '' Iic t := (hσS s).trans hS
    rcases le_total (σ s) t with h | h
    · exact hstr' (σ s) t h (subset_union_right.trans hS'.ge)
    · exact (hstr' t (σ s) h (subset_union_right.trans hS'.le)).symm
  have hσc : Continuous σ := hmono.monotone.continuous_of_surjective hsurj
  have hσ0 : σ 0 = 0 := by
    obtain ⟨s, hs⟩ := hsurj 0
    have h1 := hmono.monotone (show (0 : unitInterval) ≤ s from unitInterval.nonneg s)
    rw [hs] at h1
    exact le_antisymm h1 (unitInterval.nonneg _)
  have hσ1 : σ 1 = 1 := by
    obtain ⟨s, hs⟩ := hsurj 1
    have h1 := hmono.monotone (show s ≤ (1 : unitInterval) from unitInterval.le_one s)
    rw [hs] at h1
    exact le_antisymm (unitInterval.le_one _) h1
  set D : unitInterval → ℂ := fun s => b' (σ s) - b s with hD
  have hDc : Continuous D := (hbc'.comp hσc).sub hbc
  have sI := strip_facts I hI
  set P : Set unitInterval := {x | 0 < (b x).re} with hP
  have hPd : Dense P := by
    rw [dense_iff_inter_open]
    intro V hV hVne
    by_contra hemp
    obtain ⟨p, q, hpq, hsubV⟩ := hV.exists_Ioo_subset hVne
    obtain ⟨s1, hs1a, hs1b⟩ := exists_between hpq
    obtain ⟨s2, hs2a, hs2b⟩ := exists_between hs1b
    have hbase : ∀ x ∈ Ioc s1 s2, g x ∈ range r := by
      intro x hx
      have hxV : x ∈ V := hsubV ⟨hs1a.trans hx.1, hx.2.trans_lt hs2b⟩
      have h0 : (b x).re = 0 :=
        le_antisymm (not_lt.1 fun h => hemp ⟨x, hxV, h⟩) (hre x).1
      rw [hgv, ← IGBlueprint.Lib.N15_3G1Cut.trace_eq_range]
      exact sI.edge _ h0
    have h2 : g '' Iic s2 ⊆ range r ∪ g '' Iic s1 := by
      rintro _ ⟨x, hx, rfl⟩
      rcases le_or_gt x s1 with h | h
      · exact Or.inr ⟨x, h, rfl⟩
      · exact Or.inl (hbase x ⟨h, hx⟩)
    exact hs2a.ne (hstr s1 s2 hs2a.le h2)
  set Z : Set unitInterval := {x | (D x).re = 0 ∧ (D x).im / (2 * π) ∈ range ((↑) : ℤ → ℝ)} with hZ
  have hZc : IsClosed Z :=
    (isClosed_eq (Complex.continuous_re.comp hDc) continuous_const).inter
      (Int.isClosedEmbedding_coe_real.isClosed_range.preimage
        ((Complex.continuous_im.comp hDc).div_const _))
  have hPZ : P ⊆ Z := by
    intro x hx
    have hbx : b x ∈ strip I.modulus := ⟨hx, (hre x).2⟩
    have he : I.logPoint (b' (σ x)) = I.logPoint (b x) := by
      rw [← hgv'', ← hgv]
      exact hσg x
    have hbx' : b' (σ x) ∈ strip I.modulus := by
      refine ⟨?_, (hre'' _).2⟩
      rcases (hre'' (σ x)).1.eq_or_lt with h0 | h0
      · exfalso
        have h1 := sI.edge _ h0.symm
        rw [he] at h1
        have h2 := (sI.mem _ hbx).2
        exact h2 fun h => connectedComponentIn_subset _ _ h h1
      · exact h0
    obtain ⟨n, hn⟩ := (sI.inj _ hbx _ hbx').1 (congrArg value he).symm
    have hDx : D x = n * (2 * π * Complex.I) := by
      show b' (σ x) - b x = _
      rw [hn, add_sub_cancel_left]
      rfl
    refine ⟨?_, n, ?_⟩
    · rw [hDx]; simp
    · rw [hDx]
      simp [Real.pi_ne_zero]
  have hall : ∀ x, x ∈ Z := fun x => (hZc.closure_subset_iff.2 hPZ) (hPd x)
  have hconst : ∀ x y : unitInterval, ¬ (D x).im / (2 * π) < (D y).im / (2 * π) := by
    intro x y hlt
    obtain ⟨-, nx, ex⟩ := hall x
    obtain ⟨-, ny, ey⟩ := hall y
    have hn : nx < ny := by
      rw [← ex, ← ey] at hlt
      exact_mod_cast hlt
    have h1 : (nx : ℝ) + 1 / 2 ∈ Icc ((D x).im / (2 * π)) ((D y).im / (2 * π)) := by
      rw [← ex, ← ey]
      have : (nx : ℝ) + 1 ≤ ny := by exact_mod_cast hn
      constructor <;> linarith
    obtain ⟨c, -, hc⟩ := isPreconnected_univ.intermediate_value (mem_univ x) (mem_univ y)
      (((Complex.continuous_im.comp hDc).div_const (2 * π)).continuousOn) h1
    obtain ⟨-, nc, ec⟩ := hall c
    have h2 : (nc : ℝ) = nx + 1 / 2 := ec.trans hc
    have h3 : (2 : ℤ) * nc = 2 * nx + 1 := by
      have : (2 : ℝ) * nc = 2 * nx + 1 := by rw [h2]; ring
      exact_mod_cast this
    omega
  have hD1 : D 1 = 0 := by
    show b' (σ 1) - b 1 = 0
    rw [hσ1, hb1, hb1', hend, sub_self]
  have hD0 : D 0 = 0 := by
    have h1 : (D 0).im / (2 * π) = (D 1).im / (2 * π) :=
      le_antisymm (not_lt.1 (hconst 1 0)) (not_lt.1 (hconst 0 1))
    have h2 : (D 0).im = 0 := by
      rw [hD1, Complex.zero_im, zero_div, div_eq_zero_iff] at h1
      exact h1.resolve_right (by positivity)
    exact Complex.ext (hall 0).1 h2
  have h3 : b' 0 = b 0 := by
    have := sub_eq_zero.1 hD0
    rwa [hσ0] at this
  rw [hb0, hb0'] at h3
  have h4 := congrArg Complex.im h3
  simp at h4
  exact h4.symm

theorem backDet : IGBlueprint.Piece.BackDet := by
  intro I I' J hI hI' ho hm h h'
  obtain ⟨A, hA, -, hJ, -, -, hpre, T, hT, hs, hg⟩ := h
  obtain ⟨A', hA', -, -, -, -, hpre', T', hT', hs', hg'⟩ := h'
  have hstub := stub_eq I I' J hI hI' ho hm hpre.1 hpre'.1
  exact ⟨hstub, driver_eq I I' J A A' T T' hI hI' hJ ho hm hstub hA hA' hT hT' hs hs' hg hg'⟩

end IGBlueprint.CutGeo

namespace IGBlueprint.Piece

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib

open scoped ENNReal Real

attribute [local instance] IGBlueprint.Lib.CurveMeas.sph_borel IGBlueprint.Lib.CurveBorel.sphMetric
  IGBlueprint.Lib.CurveBorel.sph_secondCountable

def basicLine (I : AnnularCut) (A : Curve) : Prop :=
  A.Simple ∧ A.start = I.start false ∧ A.finish ∈ I.strip ∧ A.trace ⊆ I.strip ∪ I.base

/-- PIECE: on a marked cut, "`J` is the cut grown along `A` to level `s`" is an analytic relation. -/
def GrowthAnalytic : Prop :=
  ∃ (Y : Type) (_ : MeasurableSpace Y) (_ : StandardBorelSpace Y)
    (Q : Set ((((AnnularCut × ℝ) × Curve) × AnnularCut) × Y)), MeasurableSet Q ∧
    ∀ (I J : AnnularCut) (s : ℝ) (A : Curve), I.marked → basicLine I A →
      (I.growthCut A s J ↔ ∃ y, ((((I, s), A), J), y) ∈ Q)

theorem value_pt_piece (w : ℂ) : value (pt w) = w := rfl

theorem measurableSet_basicLine : ∃ M : Set (AnnularCut × Curve), MeasurableSet M ∧
    ∀ I A, 0 < I.modulus → ((I, A) ∈ M ↔ basicLine I A) := by
  set Z := AnnularCut × Curve
  have hrun : ∀ t : ℝ, Measurable fun q : Z => q.2.run t := fun t =>
    N27_4.measurable_curve_run_uncurry.comp (measurable_const.prodMk measurable_snd)
  have hmod : Measurable fun q : Z => q.1.modulus := IGBlueprint.Root80_5.cut_modulus.comp measurable_fst
  have hre : ∀ t : ℝ, Measurable fun q : Z => (value (q.2.run t)).re := fun t =>
    Complex.measurable_re.comp (IGBlueprint.Lib.N1_1.measurable_value.comp (hrun t))
  have hstart : Measurable fun q : Z => q.1.start false :=
    OnePoint.continuous_coe.measurable.comp
      ((Complex.measurable_ofReal.comp (IGBlueprint.Root80_5.cut_driver.comp measurable_fst)).mul_const _)
  have htr : MeasurableSet {q : Z | pole ∈ q.2.trace} :=
    measurable_snd (N15_3.measurableSet_mem_trace' pole)
  obtain ⟨DQ, hDQ, hDQd⟩ := TopologicalSpace.exists_countable_dense unitInterval
  refine ⟨{q | q.2.Simple} ∩ {q | q.2.run 0 = q.1.start false} ∩
    ({q | q.2.run 1 ≠ pole} ∩ {q | 0 < (value (q.2.run 1)).re} ∩ {q | (value (q.2.run 1)).re < q.1.modulus}) ∩
    ({q | pole ∈ q.2.trace}ᶜ ∩ ⋃ r : ℚ, ({q : Z | (r : ℝ) < q.1.modulus} ∩ ⋂ t ∈ DQ,
      {q : Z | 0 ≤ (value (q.2.run (t : ℝ))).re ∧ (value (q.2.run (t : ℝ))).re ≤ r})), ?_, fun I A hm => ?_⟩
  · refine (((measurable_snd N15_6P.measurableSet_simple).inter (measurableSet_eq_fun (hrun 0) hstart)).inter
      ((((hrun 1) (measurableSet_singleton pole)).compl.inter (measurableSet_lt measurable_const (hre 1))).inter
        (measurableSet_lt (hre 1) hmod))).inter (htr.compl.inter (MeasurableSet.iUnion fun r => ?_))
    exact (measurableSet_lt measurable_const hmod).inter (MeasurableSet.biInter hDQ fun t _ =>
      (measurableSet_le measurable_const (hre t)).inter (measurableSet_le (hre t) measurable_const))
  have hfin : A.finish ∈ I.strip ↔
      A.run 1 ≠ pole ∧ 0 < (value (A.run 1)).re ∧ (value (A.run 1)).re < I.modulus := by
    constructor
    · rintro ⟨w, hw, he⟩
      change A.run 1 ≠ pole ∧ 0 < (value A.finish).re ∧ (value A.finish).re < I.modulus
      change A.finish ≠ pole ∧ _
      rw [← he, value_pt_piece]
      exact ⟨OnePoint.coe_ne_infty _, hw.1, hw.2⟩
    · rintro ⟨hn, h0, h1⟩
      exact ⟨value A.finish, ⟨h0, h1⟩, IGBlueprint.Lib.N17_2Chart.pt_value hn⟩
  have htrace : A.trace ⊆ I.strip ∪ I.base ↔ pole ∉ A.trace ∧ ∃ r : ℚ, (r : ℝ) < I.modulus ∧
      ∀ t ∈ DQ, 0 ≤ (value (A.run (t : ℝ))).re ∧ (value (A.run (t : ℝ))).re ≤ r := by
    have hc : pole ∉ A.trace → Continuous fun t : unitInterval => (value (A.run (t : ℝ))).re := by
      intro hp
      have hn : ∀ t : unitInterval, A.run (t : ℝ) ≠ pole := fun t h' => hp ⟨t, t.2, h'⟩
      refine Complex.continuous_re.comp (continuous_iff_continuousAt.2 fun t => ?_)
      have h1 : ContinuousAt (fun t : unitInterval => A.run (t : ℝ)) t :=
        ((IGBlueprint.Lib.N17_2Window.continuous_run A).comp continuous_subtype_val).continuousAt
      have h2 : ContinuousAt value (A.run (t : ℝ)) := by
        rw [← IGBlueprint.Lib.N17_2Chart.pt_value (hn t)]
        exact OnePoint.continuousAt_coe.2 continuousAt_id
      exact ContinuousAt.comp (f := fun t : unitInterval => A.run (t : ℝ)) h2 h1
    constructor
    · intro h
      have hp : pole ∉ A.trace := fun hp => by
        rcases h hp with ⟨w, -, he⟩ | ⟨w, -, he⟩ <;> exact OnePoint.coe_ne_infty _ he
      have hb : ∀ t : unitInterval, 0 ≤ (value (A.run (t : ℝ))).re ∧ (value (A.run (t : ℝ))).re < I.modulus := by
        intro t
        have hmem : A.run (t : ℝ) ∈ A.trace := mem_image_of_mem _ t.2
        rcases h hmem with ⟨w, hw, he⟩ | ⟨w, hw, he⟩
        all_goals rw [← he, value_pt_piece]
        · exact ⟨hw.1.le, hw.2⟩
        · exact ⟨le_of_eq hw.symm, lt_of_eq_of_lt hw hm⟩
      obtain ⟨t₀, -, ht₀⟩ := isCompact_univ.exists_isMaxOn univ_nonempty (hc hp).continuousOn
      obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (hb t₀).2
      exact ⟨hp, r, hr2, fun t _ => ⟨(hb t).1, (ht₀ (mem_univ t)).trans hr1.le⟩⟩
    · rintro ⟨hp, r, hr, h⟩
      have hcl : IsClosed {t : unitInterval | 0 ≤ (value (A.run (t : ℝ))).re ∧
          (value (A.run (t : ℝ))).re ≤ (r : ℝ)} :=
        (isClosed_le continuous_const (hc hp)).inter (isClosed_le (hc hp) continuous_const)
      rintro _ ⟨t, ht, rfl⟩
      have h3 := (hcl.closure_subset_iff.2 fun d hd => h d hd) (hDQd ⟨t, ht⟩)
      have h4 := IGBlueprint.Lib.N17_2Chart.pt_value (p := A.run t) (fun h' => hp ⟨t, ht, h'⟩)
      rcases h3.1.eq_or_lt with h0 | h0
      · exact Or.inr ⟨_, h0.symm, h4⟩
      · exact Or.inl ⟨_, ⟨h0, h3.2.trans_lt hr⟩, h4⟩
  unfold basicLine
  rw [hfin, htrace]
  simp only [mem_inter_iff, mem_setOf_eq, mem_compl_iff, mem_iUnion, mem_iInter]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩, h6, h7⟩
    exact ⟨h1, h2, ⟨h3, h4, h5⟩, h6, h7⟩
  · rintro ⟨h1, h2, ⟨h3, h4, h5⟩, h6, h7⟩
    exact ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩, h6, h7⟩

theorem growthRelNull_of (hGA : GrowthAnalytic) : GrowthRelNull := by
  intro lam _ M hlam
  obtain ⟨Mb, hMm, hM⟩ := measurableSet_basicLine
  obtain ⟨Y, _, _, Q, hQm, hQ⟩ := hGA
  haveI := IGBlueprint.Root80_5.cut_standard
  set E : Set (((AnnularCut × AnnularCut) × Curve) × Y) :=
    {q | (q.1.1.1, q.1.2) ∈ Mb} ∩ {q | ((((q.1.1.1, q.1.1.2.modulus), q.1.2), q.1.1.2), q.2) ∈ Q} with hE
  have h1 : Measurable fun q : ((AnnularCut × AnnularCut) × Curve) × Y => q.1.1.1 :=
    measurable_fst.comp (measurable_fst.comp measurable_fst)
  have h2 : Measurable fun q : ((AnnularCut × AnnularCut) × Curve) × Y => q.1.1.2 :=
    measurable_snd.comp (measurable_fst.comp measurable_fst)
  have hA : Measurable fun q : ((AnnularCut × AnnularCut) × Curve) × Y => q.1.2 :=
    measurable_snd.comp measurable_fst
  have hEm : MeasurableSet E :=
    ((h1.prodMk hA) hMm).inter
      (((((h1.prodMk (IGBlueprint.Root80_5.cut_modulus.comp h2)).prodMk hA).prodMk h2).prodMk
        measurable_snd) hQm)
  have hproj : Measurable fun q : ((AnnularCut × AnnularCut) × Curve) × Y => q.1.1 :=
    measurable_fst.comp measurable_fst
  have hPn : NullMeasurableSet ((fun q : ((AnnularCut × AnnularCut) × Curve) × Y => q.1.1) '' E) lam := by
    letI := upgradeStandardBorel (AnnularCut × AnnularCut)
    exact InteractingSLE.analyticSet_nullMeasurableSet (hEm.analyticSet_image hproj) _
  refine hPn.congr (Filter.eventuallyEq_set.2 ?_)
  filter_upwards [hlam] with z hz
  have hm : 0 < z.1.modulus := hz.1.2.2.2.1
  constructor
  · rintro ⟨q, hq, rfl⟩
    have hb : basicLine q.1.1.1 q.1.2 := (hM _ _ hm).1 hq.1
    exact ⟨q.1.2, hb, (hQ _ _ _ _ hz.1 hb).2 ⟨q.2, hq.2⟩⟩
  · rintro ⟨A, hb, hg⟩
    have hb' : basicLine z.1 A := hb
    obtain ⟨y, hy⟩ := (hQ _ _ _ _ hz.1 hb').1 hg
    exact ⟨((z, A), y), ⟨(hM _ _ hm).2 hb', hy⟩, rfl⟩

end IGBlueprint.Piece

namespace IGBlueprint.Root80_5

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib IGBlueprint.Piece

open scoped NNReal ENNReal Real Classical

/-- `DriftRead` from node 79.1, the edge angle and the two named pieces. -/
theorem driftRead_of (p : PairParameters) (hp : p.good) (h79 : N79_1) (hE : EdgeAngleBorel)
    (hN : GrowthRelNull) (hB : BackDet) : DriftRead p := by
  intro M _ hmatch s μ hsel R hR ζ hζ n
  have htop : Tendsto s atTop atTop := hsel.2.1
  have hlev := fun k : ℕ => driftLevel p hp h79 hE hN hB M hmatch s μ hsel R hR n (n+1+k) (by omega)
  choose φ hφm hφ using hlev
  refine ⟨fun J => limUnder atTop fun k => φ k J,
    (StronglyMeasurable.limUnder fun k => (hφm k).stronglyMeasurable).measurable, ?_⟩
  have hlim : ∀ᵐ x ∂ R, Tendsto (fun k => (x.1 k).slope p) atTop (𝓝 (annularLimit p x.1)) :=
    ae_of_ae_map measurable_fst.aemeasurable
      (p := fun I : ℕ → AnnularCut => Tendsto (fun k => (I k).slope p) atTop
        (𝓝 (limUnder atTop fun k => (I k).slope p))) hζ.1
  filter_upwards [hlim, ae_all_iff.2 hφ] with x hx hk
  have hidx : Tendsto (fun k : ℕ => n+1+k) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_add_left k (n+1)) tendsto_id
  have h0 : Tendsto (fun k => (x.1 (n+1+k)).slope p - φ k (x.1 n)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun k => (Real.norm_eq_abs _).trans_le (hk k)) ?_
    exact tendsto_const_nhds.div_atTop (htop.comp hidx)
  have := (hx.comp hidx).sub h0
  rw [sub_zero] at this
  refine (Tendsto.limUnder_eq (this.congr fun k => ?_)).symm
  simp

/-- `DriftRead` from node 79.1, the edge angle and the analytic description of the grown cut. -/
theorem driftRead (p : PairParameters) (hp : p.good) (h79 : N79_1) (hE : EdgeAngleBorel)
    (hGA : GrowthAnalytic) : DriftRead p :=
  driftRead_of p hp h79 hE (IGBlueprint.Piece.growthRelNull_of hGA) IGBlueprint.CutGeo.backDet

end IGBlueprint.Root80_5

end
