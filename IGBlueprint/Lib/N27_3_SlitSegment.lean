import IGBlueprint.Lib.N27_3_SlitRead
import IGBlueprint.Lib.N27_3_SlitNest
import IGBlueprint.Lib.N4_6BankNhd
import IGBlueprint.Lib.N6_1Curve
import IGBlueprint.Lib.N17_2Chart

/-!
# Node 27.3: the segment identity of the continuation from a common slit

Both sides of the field-free identity of `Reach` read the same cut of the chart path.
Deterministic.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal Real

namespace IGBlueprint.Lib.N27_3

open IGBlueprint IGBlueprint.Lib

local notation "I01" => unitInterval

/-! ### Two topological facts -/

/-- An inverse of a map which is continuous on a compact set and inverted there is continuous. -/
theorem continuousOn_inverse_image {f g : Sph → Sph} {K : Set Sph} (hK : IsCompact K)
    (hf : ContinuousOn f K) (hg : ∀ y ∈ K, g (f y) = y) : ContinuousOn g (f '' K) := by
  haveI : CompactSpace K := isCompact_iff_compactSpace.1 hK
  set e : K → Sph := fun y => f y with he
  have hec : Continuous e := continuousOn_iff_continuous_restrict.1 hf
  have hei : Function.Injective e := fun a b hab => by
    apply Subtype.ext
    have := congrArg g hab
    simpa only [he, hg _ a.2, hg _ b.2] using this
  have hcl := hec.isClosedEmbedding hei
  have h : ContinuousOn g (e '' univ) := by
    rw [hcl.isInducing.continuousOn_image_iff]
    have : g ∘ e = Subtype.val := funext fun y => hg _ y.2
    rw [this]
    exact continuous_subtype_val.continuousOn
  have hr : e '' univ = f '' K := by
    rw [image_univ]
    ext z
    simp [he]
  rwa [hr] at h

/-- The value of `InverseOn` at a point with one preimage. -/
theorem inverseOn_apply {f : SphereMap} {S : Set Sph} {y : Sph} (hy : y ∈ S)
    (h : ∀ x ∈ S, f x = f y → x = y) : InverseOn f S (f y) = y := by
  have hs := Classical.epsilon_spec (p := fun x => x ∈ S ∧ f x = f y) ⟨y, hy, rfl⟩
  exact h _ hs.1 hs.2

theorem meets_frontier {X : Type*} [TopologicalSpace X] {s V : Set X} (hs : IsPreconnected s)
    (hV : IsOpen V) (h1 : (s ∩ V).Nonempty) {y : X} (hy : y ∈ s) (hyV : y ∉ V) :
    (s ∩ frontier V).Nonempty := by
  by_contra h
  have hsub : s ⊆ V ∪ (closure V)ᶜ := by
    intro x hx
    by_cases hxc : x ∈ closure V
    · refine Or.inl (by_contra fun hxV => h ⟨x, hx, ?_⟩)
      rw [hV.frontier_eq]
      exact ⟨hxc, hxV⟩
    · exact Or.inr hxc
  have := hs.subset_left_of_subset_union hV isClosed_closure.isOpen_compl
    (disjoint_compl_right.mono_left subset_closure) hsub h1
  exact hyV (this hy)

/-! ### The edge of a cap and the real line -/

theorem cap_edge_real {C : Cap} (hC : C.valid) {y : ℝ} (hy : realPt y ∈ C.edge.trace) :
    y = C.l ∨ y = C.r := by
  obtain ⟨u, hu, he⟩ := hy
  rcases hu.1.eq_or_lt with h0 | h0
  · rw [← h0, show C.edge.run 0 = C.edge.start from rfl, hC.2.2.2.1] at he
    exact Or.inl (Complex.ofReal_injective (OnePoint.coe_injective he)).symm
  rcases hu.2.lt_or_eq with h1 | h1
  · have hm := hC.2.2.1.1.2.1 (show realPt y ∈ C.edge.openTrace from ⟨u, ⟨h0, h1⟩, he⟩)
    obtain ⟨z, hz, hz'⟩ := hm
    have heq : z = (y : ℂ) := OnePoint.coe_injective hz'
    subst z
    simp [H, QuantumZipper.H] at hz
  · rw [h1, show C.edge.run 1 = C.edge.finish from rfl, hC.2.2.2.2.1] at he
    exact Or.inr (Complex.ofReal_injective (OnePoint.coe_injective he)).symm

theorem cap_inside_half {C : Cap} (hC : C.valid) : onSphere C.inside ⊆ half := by
  obtain ⟨z, -, hU⟩ := hC.2.2.2.2.2.1
  rw [hU]
  exact (connectedComponentIn_subset _ _).trans diff_subset

theorem im_nonneg_of_closure_half {w : ℂ} (hw : pt w ∈ closure half) : 0 ≤ w.im := by
  have h : w ∈ closure H := by
    rw [OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image]
    exact hw
  have e : closure H = {z : ℂ | 0 ≤ z.im} := Complex.closure_setOf_lt_im 0
  rw [e] at h
  exact h

/-! ### The chart side -/

/-- The chart side: a nest whose outer flat goes into the slit is left through its inner edge
before the continuation leaves the slit disk, and the slit segment reads the chart path up to
that first time. -/
theorem slit_segment_read {c : SlitCode} {A : Launch} {a : Passage} {r : ℚ} {u τ σ ρ : ℝ}
    (hc : Cut a c r u τ σ) (hA : SlitChartOf c A a u τ) (hρ : 0 < ρ)
    (had : ∀ x : ℝ, |x| ≤ ρ → A.embed (realPt x) ∈ pt '' (a.pos '' Ioc u τ))
    {N : Nest} (hN : N.valid) (hflat : N.outer.flat ⊆ Ioo (-ρ) ρ) :
    ∃ T, τ < T ∧ T < σ ∧
      (∀ t ∈ Icc τ T, pt (chartPath A a τ t) ∈ closure (onSphere N.inner.inside)) ∧
      pt (chartPath A a τ T) ∈ N.inner.edge.trace ∧
      (∀ t ∈ Ico τ T, pt (chartPath A a τ t) ∉ N.inner.edge.trace) ∧
      ∃ W : RawCurve, (∀ x : unitInterval, W x = pt (chartPath A a τ (seg τ T x))) ∧
        slitSegment A N (a.piece τ σ) = Curve.ofRaw W := by
  have huτ := hc.uτ
  have hτσ := hc.τσ
  have hi : N.inner.valid := hN.1
  have hlr : N.inner.l < 0 ∧ 0 < N.inner.r := ⟨hi.1, hi.2.1⟩
  set V := onSphere N.inner.inside with hV
  have hVo : IsOpen V := N4_1.isOpen_onSphere _
  have hVh : V ⊆ half := cap_inside_half hi
  set f : ℝ → Sph := fun t => pt (chartPath A a τ t) with hf
  have hfc : ContinuousOn f (Ico τ σ) :=
    OnePoint.continuous_coe.comp_continuousOn (continuousOn_chartPath hc hA)
  have hf0 : f τ = realPt 0 := by
    show pt (chartPath A a τ τ) = pt ((0 : ℝ) : ℂ)
    rw [chartPath_tip, Complex.ofReal_zero]
  have h0flat : (0 : ℝ) ∈ N.inner.flat := ⟨hlr.1.le, hlr.2.le⟩
  have h0E : realPt 0 ∉ N.inner.edge.trace :=
    N4_6BankNhd.base_not_mem_edge hi ⟨hlr.1, hlr.2⟩
  have hpath : ∀ t ∈ Ioo τ σ, chartPath A a τ t ∈ H ∧
      localCoord A.embed (chartPath A a τ t) = a.pos t := fun t ht =>
    chartPath_of_mem hc hA ht
  have hemb : ∀ t ∈ Ico τ σ, f t ∈ closure half ∧ A.embed (f t) = pt (a.pos t) :=
    fun t ht => embed_chartPath hc hA ht
  have hfh : ∀ t ∈ Ioo τ σ, f t ∈ half := fun t ht => ⟨_, (hpath t ht).1, rfl⟩
  -- the flat of the inner cap goes into the slit
  have hflatin : ∀ x ∈ N.inner.flat, |x| ≤ ρ := by
    intro x hx
    have h1 := hN.2.2.2.1.1
    have h2 := hN.2.2.2.1.2.1
    have h3 := hN.2.2.2.2.1
    have h4 := hN.2.2.2.2.2.1
    have hxo : x ∈ N.outer.flat :=
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
    exact (abs_lt.2 (hflat hxo)).le
  have hVcl : closure V ⊆ closure half := closure_mono hVh
  -- the point where the passage leaves the disk is not in the image of the closed inner cap
  have hout : pt (a.pos σ) ∉ A.embed '' closure V := by
    rintro ⟨z, hz, hz'⟩
    have hzp : z ≠ pole := fun h => hi.2.2.2.2.2.2.2 (h ▸ hz)
    obtain ⟨w, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hzp
    change A.embed (pt w) = pt (a.pos σ) at hz'
    change pt w ∈ closure V at hz
    rcases (im_nonneg_of_closure_half (hVcl hz)).lt_or_eq with hw | hw
    · rw [hA.fin w hw] at hz'
      have h1 := OnePoint.coe_injective hz'
      have h2 := dom_sub (hA.bij.mapsTo hw)
      rw [h1] at h2
      exact hc.exit h2.1
    · have hwr : w = (w.re : ℂ) := Complex.ext (by simp) (by simp [← hw])
      set y := w.re with hy
      rw [hwr] at hz hz'
      have hyflat : y ∈ N.inner.flat := by
        have hfr : realPt y ∈ frontier V := by
          rw [hVo.frontier_eq]
          refine ⟨hz, fun h => ?_⟩
          obtain ⟨z, hzH, hz''⟩ := hVh h
          have : z = (y : ℂ) := OnePoint.coe_injective hz''
          subst z
          simp [H, QuantumZipper.H] at hzH
        rw [N4_1.frontier_of_valid hi] at hfr
        rcases hfr with h | h
        · rcases cap_edge_real hi h with h | h
          · rw [h]; exact ⟨le_rfl, (hlr.1.trans hlr.2).le⟩
          · rw [h]; exact ⟨(hlr.1.trans hlr.2).le, le_rfl⟩
        · obtain ⟨x, hx, hx'⟩ := h
          have := Complex.ofReal_injective (OnePoint.coe_injective hx')
          exact this ▸ hx
      obtain ⟨_, ⟨s, hs, rfl⟩, hs'⟩ := had y (hflatin y hyflat)
      change pt (a.pos s) = A.embed (realPt y) at hs'
      have h1 : a.pos s = a.pos σ := OnePoint.coe_injective (hs'.trans hz')
      have h2 := hc.inj_eq ⟨hs.1.le, hs.2.trans hτσ.le⟩ ⟨(huτ.trans hτσ).le, le_rfl⟩ h1
      linarith [hs.2]
  have hIc : IsCompact (A.embed '' closure V) :=
    isClosed_closure.isCompact.image_of_continuousOn (hA.cont.mono hVcl)
  -- so the chart path leaves the closed inner cap before `σ`
  -- near the tip it is inside
  obtain ⟨δ, hδ, hnear⟩ : ∃ δ > 0, ∀ t ∈ Ioo τ (τ + δ), t < σ ∧ f t ∈ V := by
    obtain ⟨ε, hε, hup, -⟩ := N4_1.nhd_inside hi h0flat h0E
    have h1 : ContinuousWithinAt (chartPath A a τ) (Ico τ σ) τ :=
      continuousOn_chartPath hc hA τ ⟨le_rfl, hτσ⟩
    obtain ⟨δ, hδ, h⟩ := Metric.continuousWithinAt_iff.1 h1 ε hε
    refine ⟨min δ (σ - τ), lt_min hδ (sub_pos.2 hτσ), fun t ht => ?_⟩
    have htσ : t < σ := by linarith [ht.2, min_le_right δ (σ - τ)]
    refine ⟨htσ, hup _ ?_ (hpath t ⟨ht.1, htσ⟩).1⟩
    have hd : dist t τ < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.2 ht.1)]
      linarith [ht.2, min_le_left δ (σ - τ)]
    have := h ⟨ht.1.le, htσ⟩ hd
    rwa [chartPath_tip] at this
  obtain ⟨t₁, ht₁, hout₁⟩ : ∃ t₁, t₁ ∈ Ioo τ σ ∧ f t₁ ∉ closure V := by
    have h1 : ContinuousWithinAt (fun t => pt (a.pos t)) (Ioo τ σ) σ := by
      have h2 : ContinuousWithinAt a.pos (Icc u σ) σ :=
        hc.cont σ ⟨(huτ.trans hτσ).le, le_rfl⟩
      exact OnePoint.continuous_coe.continuousAt.comp_continuousWithinAt
        (h2.mono fun x hx => ⟨(huτ.trans hx.1).le, hx.2.le⟩)
    have h3 : ∀ᶠ t in 𝓝[Ioo τ σ] σ, pt (a.pos t) ∈ (A.embed '' closure V)ᶜ :=
      h1 (hIc.isClosed.isOpen_compl.mem_nhds hout)
    haveI : (𝓝[Ioo τ σ] σ).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hτσ.ne]
      exact ⟨hτσ.le, le_rfl⟩
    obtain ⟨t, ht, ht'⟩ := (h3.and self_mem_nhdsWithin).exists
    refine ⟨t, ht', fun h => ht ⟨f t, h, ?_⟩⟩
    exact (hemb t ⟨ht'.1.le, ht'.2⟩).2
  -- crossing the edge
  have hcross : ∀ s ∈ Ioo τ σ, ∀ b ∈ Ioo τ σ, f s ∈ V → f b ∉ V →
      ∃ t ∈ uIcc s b, f t ∈ N.inner.edge.trace := by
    intro s hs b hb hsV hbV
    have hsub : uIcc s b ⊆ Ioo τ σ := ordConnected_Ioo.uIcc_subset hs hb
    have hpc : IsPreconnected (f '' uIcc s b) :=
      isPreconnected_uIcc.image _ (hfc.mono (hsub.trans Ioo_subset_Ico_self))
    obtain ⟨z, ⟨t, ht, rfl⟩, hz⟩ := meets_frontier hpc hVo
      ⟨f s, mem_image_of_mem f left_mem_uIcc, hsV⟩ (mem_image_of_mem f right_mem_uIcc) hbV
    refine ⟨t, ht, ?_⟩
    rw [N4_1.frontier_of_valid hi] at hz
    rcases hz with h | ⟨x, -, hx⟩
    · exact h
    · obtain ⟨z, hzH, hz'⟩ := hfh t (hsub ht)
      have : z = (x : ℂ) := OnePoint.coe_injective (hz'.trans hx.symm)
      subst z
      simp [H, QuantumZipper.H] at hzH
  set s₀ := τ + min δ (t₁ - τ) / 2 with hs₀
  have hmin : 0 < min δ (t₁ - τ) := lt_min hδ (sub_pos.2 ht₁.1)
  have hs₀τ : τ < s₀ := by rw [hs₀]; linarith
  have hs₀t : s₀ < t₁ := by rw [hs₀]; linarith [min_le_right δ (t₁ - τ), ht₁.1]
  have hs₀V : f s₀ ∈ V :=
    (hnear s₀ ⟨hs₀τ, by rw [hs₀]; linarith [min_le_left δ (t₁ - τ)]⟩).2
  have hs₀I : s₀ ∈ Ioo τ σ := ⟨hs₀τ, hs₀t.trans ht₁.2⟩
  set E := Icc τ t₁ ∩ f ⁻¹' N.inner.edge.trace with hE
  have hEc : IsClosed E :=
    (hfc.mono fun x hx => ⟨hx.1, lt_of_le_of_lt hx.2 ht₁.2⟩).preimage_isClosed_of_isClosed
      isClosed_Icc (isCompact_Icc.image_of_continuousOn
        (N1_2.continuousOn_run N.inner.edge)).isClosed
  have hEne : E.Nonempty := by
    obtain ⟨t, ht, htE⟩ := hcross s₀ hs₀I t₁ ht₁ hs₀V (fun h => hout₁ (subset_closure h))
    rw [uIcc_of_le hs₀t.le] at ht
    exact ⟨t, ⟨hs₀τ.le.trans ht.1, ht.2⟩, htE⟩
  have hEb : BddBelow E := ⟨τ, fun x hx => hx.1.1⟩
  set T := sInf E with hT
  have hTE : T ∈ E := hEc.csInf_mem hEne hEb
  have hτT : τ < T := by
    refine lt_of_le_of_ne hTE.1.1 fun h => h0E ?_
    rw [← hf0, h]
    exact hTE.2
  have hTσ : T < σ := lt_of_le_of_lt hTE.1.2 ht₁.2
  have hbef : ∀ t ∈ Ico τ T, f t ∉ N.inner.edge.trace := fun t ht h =>
    absurd (csInf_le hEb ⟨⟨ht.1, ht.2.le.trans hTE.1.2⟩, h⟩) (not_le.2 ht.2)
  have hin : ∀ t ∈ Ioo τ T, f t ∈ V := by
    intro t ht
    by_contra hbad
    set s := τ + min δ (t - τ) / 2 with hs
    have hm : 0 < min δ (t - τ) := lt_min hδ (sub_pos.2 ht.1)
    have hsτ : τ < s := by rw [hs]; linarith
    have hst : s < t := by rw [hs]; linarith [min_le_right δ (t - τ), ht.1]
    have hsV := hnear s ⟨hsτ, by rw [hs]; linarith [min_le_left δ (t - τ)]⟩
    obtain ⟨t', ht', htE⟩ := hcross s ⟨hsτ, hsV.1⟩ t ⟨ht.1, ht.2.trans hTσ⟩ hsV.2 hbad
    rw [uIcc_of_le hst.le] at ht'
    exact hbef t' ⟨hsτ.le.trans ht'.1, lt_of_le_of_lt ht'.2 ht.2⟩ htE
  have hcl : ∀ t ∈ Icc τ T, f t ∈ closure V := by
    intro t ht
    rcases ht.1.eq_or_lt with h | h
    · rw [← h, hf0]
      exact N4_1.realPt_mem_closure hi h0flat
    rcases ht.2.lt_or_eq with h' | h'
    · exact subset_closure (hin t ⟨h, h'⟩)
    · rw [h']
      refine frontier_subset_closure ?_
      rw [N4_1.frontier_of_valid hi]
      exact Or.inl hTE.2
  -- the curve read up to `T`
  have hTI : Icc τ T ⊆ Ico τ σ := fun x hx => ⟨hx.1, lt_of_le_of_lt hx.2 hTσ⟩
  have hsegc : Continuous fun x : I01 => seg τ T x := continuous_seg τ T
  set W : RawCurve := ⟨fun x => f (seg τ T x),
    hfc.comp_continuous hsegc fun x => hTI (seg_mem hτT.le x)⟩ with hW
  refine ⟨T, hτT, hTσ, hcl, hTE.2, hbef, W, fun x => rfl, ?_⟩
  obtain ⟨P, hP, hPa⟩ := piece_eq_ofRaw (a := a) hτσ.le
    (hc.cont.mono (Icc_subset_Icc_left huτ.le))
  set x₀ : I01 := ⟨(T - τ) / (σ - τ), div_nonneg (by linarith) (by linarith),
    (div_le_one (sub_pos.2 hτσ)).2 (by linarith)⟩ with hx₀
  have hseg : ∀ s : I01, seg τ σ (N6_1C.tmul x₀ s) = seg τ T s := by
    intro s
    show τ + (σ - τ) * ((T - τ) / (σ - τ) * (s : ℝ)) = τ + (T - τ) * s
    rw [← mul_assoc, mul_div_cancel₀ _ (sub_pos.2 hτσ).ne']
  have hsx₀ : seg τ σ x₀ = T := by
    show τ + (σ - τ) * ((T - τ) / (σ - τ)) = T
    rw [mul_div_cancel₀ _ (sub_pos.2 hτσ).ne']; ring
  have hPx₀ : P x₀ ∈ A.embed '' N.inner.edge.trace := by
    refine ⟨f T, hTE.2, ?_⟩
    rw [(hemb T ⟨hτT.le, hTσ⟩).2, hP, hsx₀]
  have hPbef : ∀ x : I01, x < x₀ → P x ∉ A.embed '' N.inner.edge.trace := by
    rintro x hx ⟨z, hz, hz'⟩
    have htT : seg τ σ x < T := by
      rw [← hsx₀]; exact seg_strictMono hτσ hx
    have htτ : τ ≤ seg τ σ x := (seg_mem hτσ.le x).1
    set t := seg τ σ x with ht
    rw [hP, ← ht] at hz'
    have hzV : z ∈ closure V := by
      refine frontier_subset_closure ?_
      rw [N4_1.frontier_of_valid hi]
      exact Or.inl hz
    have hzp : z ≠ pole := fun h => hi.2.2.2.2.2.2.2 (h ▸ hzV)
    obtain ⟨w, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hzp
    change A.embed (pt w) = pt (a.pos t) at hz'
    change pt w ∈ closure V at hzV
    change pt w ∈ N.inner.edge.trace at hz
    have htσ : t < σ := htT.trans hTσ
    rcases (im_nonneg_of_closure_half (hVcl hzV)).lt_or_eq with hw | hw
    · have hzz := hz'
      rw [hA.fin w hw] at hz'
      have h1 := OnePoint.coe_injective hz'
      rcases htτ.eq_or_lt with h | h
      · have h2 := hA.tipOnly (pt w) (hVcl hzV) (by rw [hzz, ← h])
        have h3 : w = 0 := OnePoint.coe_injective h2
        rw [h3] at hw
        simp at hw
      · have h2 := hpath t ⟨h, htσ⟩
        have h3 : w = chartPath A a τ t := hA.bij.injOn hw h2.1 (h1.trans h2.2.symm)
        apply hbef t ⟨htτ, htT⟩
        show pt (chartPath A a τ t) ∈ N.inner.edge.trace
        rw [← h3]; exact hz
    · have hwr : w = (w.re : ℂ) := Complex.ext (by simp) (by simp [← hw])
      set y := w.re with hy
      rw [hwr] at hz hz' hzV
      have hyflat : y ∈ N.inner.flat := by
        rcases cap_edge_real hi hz with h | h
        · rw [h]; exact ⟨le_rfl, (hlr.1.trans hlr.2).le⟩
        · rw [h]; exact ⟨(hlr.1.trans hlr.2).le, le_rfl⟩
      obtain ⟨_, ⟨s, hs, rfl⟩, hs'⟩ := had y (hflatin y hyflat)
      change pt (a.pos s) = A.embed (realPt y) at hs'
      have h1 : a.pos s = a.pos t := OnePoint.coe_injective (hs'.trans hz')
      have h2 := hc.inj_eq ⟨hs.1.le, hs.2.trans hτσ.le⟩
        ⟨huτ.le.trans htτ, htσ.le⟩ h1
      have h3 : t = τ := le_antisymm (h2 ▸ hs.2) htτ
      have h4 := hA.tipOnly (realPt y) (hVcl hzV) (hz'.trans (by rw [h3]))
      have h5 : realPt y = realPt 0 := by
        rw [h4]
        show pt 0 = pt ((0 : ℝ) : ℂ)
        rw [Complex.ofReal_zero]
      exact h0E (h5 ▸ hz)
  have hcut : (a.piece τ σ).through (A.embed '' N.inner.edge.trace)
      = Curve.ofRaw (N6_1C.cut.curry (P, x₀)) := by
    rw [hPa]
    exact N6_1.through_ofRaw P hPbef (Or.inl hPx₀)
  -- the inverse chart on the range of the read curve
  set K := range W with hK
  have hKc : IsCompact K := isCompact_range W.continuous
  have hKsub : K ⊆ closure half := by
    rintro _ ⟨x, rfl⟩
    exact hVcl (hcl _ (seg_mem hτT.le x))
  set S : Set Sph := insert (pt 0) (onSphere N.outer.inside) with hS
  have hinv : ∀ y ∈ K, InverseOn A.embed S (A.embed y) = y := by
    rintro _ ⟨x, rfl⟩
    set t := seg τ T x with ht
    have htI : t ∈ Icc τ T := seg_mem hτT.le x
    have htσ : t < σ := lt_of_le_of_lt htI.2 hTσ
    change InverseOn A.embed S (A.embed (f t)) = f t
    have hyS : f t ∈ S := by
      rcases htI.1.eq_or_lt with h | h
      · left
        rw [← h]
        show pt (chartPath A a τ τ) = pt 0
        rw [chartPath_tip]
      · right
        have hw := (hpath t ⟨h, htσ⟩).1
        have hmid := mem_middle_of_closure_inner hN (hcl t htI) hw
        exact hN.2.2.2.2.2.2.1 ⟨_, hmid, rfl⟩
    refine inverseOn_apply hyS fun z hz hzz => ?_
    rw [(hemb t ⟨htI.1, htσ⟩).2] at hzz
    rcases hz with rfl | hz
    · rw [hA.zero] at hzz
      have h1 : a.pos τ = a.pos t := OnePoint.coe_injective hzz
      have h2 := hc.inj_eq ⟨huτ.le, hτσ.le⟩ ⟨huτ.le.trans htI.1, htσ.le⟩ h1
      show pt 0 = pt (chartPath A a τ t)
      rw [← h2, chartPath_tip]
    · obtain ⟨w, hw, rfl⟩ := cap_inside_half hN.2.2.1 hz
      rw [hA.fin w hw] at hzz
      have h1 := OnePoint.coe_injective hzz
      rcases htI.1.eq_or_lt with h | h
      · have h2 := dom_sub (hA.bij.mapsTo hw)
        refine absurd ?_ h2.2
        rw [h1, ← h]
        exact ⟨τ, ⟨huτ.le, le_rfl⟩, rfl⟩
      · have h2 := hpath t ⟨h, htσ⟩
        exact congrArg pt (hA.bij.injOn hw h2.1 (h1.trans h2.2.symm))
  have hg : ContinuousOn (InverseOn A.embed S) (A.embed '' K) :=
    continuousOn_inverse_image hKc (hA.cont.mono hKsub) hinv
  have hQ : ∀ s : I01, (N6_1C.cut.curry (P, x₀)) s = A.embed (W s) := by
    intro s
    show P (N6_1C.tmul x₀ s) = A.embed (f (seg τ T s))
    rw [hP, hseg, (hemb _ (hTI (seg_mem hτT.le s))).2]
  have hQK : ∀ s : I01, (N6_1C.cut.curry (P, x₀)) s ∈ A.embed '' K := fun s => by
    rw [hQ]; exact mem_image_of_mem _ (mem_range_self s)
  unfold slitSegment
  rw [hcut, N17_2Chart.map_ofRaw (hKc.image_of_continuousOn (hA.cont.mono hKsub)) hQK hg]
  refine congrArg Curve.ofRaw (ContinuousMap.ext fun s => ?_)
  show InverseOn A.embed S ((N6_1C.cut.curry (P, x₀)) s) = W s
  rw [hQ]
  exact hinv _ (mem_range_self s)

/-! ### The launch side -/

/-- The launch side: an injective curve which is the launch of the same path, run beyond the first
time on the inner edge, has the same segment. -/
theorem launch_segment_read {N : Nest} (hN : N.valid) {B : Launch} (hB : B.valid N)
    {w : ℝ → ℂ} {τ T C : ℝ} (hτT : τ < T) (hTC : T - τ ≤ C)
    (hcl : ∀ t ∈ Icc τ T, pt (w t) ∈ closure (onSphere N.inner.inside))
    (hon : pt (w T) ∈ N.inner.edge.trace)
    (hbef : ∀ t ∈ Ico τ T, pt (w t) ∉ N.inner.edge.trace)
    (d W : RawCurve) (hd : ∀ x : unitInterval, d x = B.embed (pt (w (τ + C * x))))
    (hdi : Function.Injective d) (hW : ∀ x : unitInterval, W x = pt (w (seg τ T x))) :
    B.segment N (Curve.ofRaw d) = Curve.ofRaw W := by
  have hC : 0 < C := lt_of_lt_of_le (sub_pos.2 hτT) hTC
  have hi : N.inner.valid := hN.1
  set V := onSphere N.inner.inside with hV
  set U := closure (onSphere N.outer.inside) with hU
  have hVU : closure V ⊆ U := closure_mono
    (hN.2.2.2.1.2.2.1.trans hN.2.2.2.2.2.2.1)
  have hBc : ContinuousOn B.embed U := hB.2.2.1
  have hBi : InjOn B.embed U := hB.2.2.2.1
  have hEV : N.inner.edge.trace ⊆ closure V := by
    intro z hz
    refine frontier_subset_closure ?_
    rw [N4_1.frontier_of_valid hi]
    exact Or.inl hz
  set x₀ : I01 := ⟨(T - τ) / C, div_nonneg (by linarith) hC.le,
    (div_le_one hC).2 hTC⟩ with hx₀
  have hCx₀ : τ + C * (x₀ : ℝ) = T := by
    show τ + C * ((T - τ) / C) = T
    rw [mul_div_cancel₀ _ hC.ne']; ring
  have h2 : d x₀ ∈ B.embed '' N.inner.edge.trace := by
    refine ⟨pt (w T), hon, ?_⟩
    rw [hd, hCx₀]
  have h1 : ∀ x : I01, x < x₀ → d x ∉ B.embed '' N.inner.edge.trace := by
    rintro x hx ⟨z, hz, hz'⟩
    have htT : τ + C * (x : ℝ) < T := by
      rw [← hCx₀]
      have := mul_lt_mul_of_pos_left (show (x : ℝ) < x₀ from hx) hC
      linarith
    have htτ : τ ≤ τ + C * (x : ℝ) := le_add_of_nonneg_right (mul_nonneg hC.le x.2.1)
    rw [hd] at hz'
    have h := hBi (hVU (hEV hz)) (hVU (hcl _ ⟨htτ, htT.le⟩)) hz'
    exact hbef _ ⟨htτ, htT⟩ (h ▸ hz)
  have hcut : (Curve.ofRaw d).through (B.embed '' N.inner.edge.trace)
      = Curve.ofRaw (N6_1C.cut.curry (d, x₀)) :=
    N6_1.through_ofRaw d h1 (Or.inl h2)
  have hQ : ∀ s : I01, (N6_1C.cut.curry (d, x₀)) s = B.embed (W s) := by
    intro s
    show d (N6_1C.tmul x₀ s) = B.embed (W s)
    rw [hd, hW]
    have : τ + C * ((N6_1C.tmul x₀ s : I01) : ℝ) = seg τ T s := by
      show τ + C * ((T - τ) / C * (s : ℝ)) = τ + (T - τ) * s
      rw [← mul_assoc, mul_div_cancel₀ _ hC.ne']
    rw [this]
  have hKsub : closure V ⊆ U := hVU
  have hWK : ∀ s : I01, W s ∈ closure V := fun s => by
    rw [hW]; exact hcl _ (seg_mem hτT.le s)
  have hinv : ∀ y ∈ closure V, InverseOn B.embed U (B.embed y) = y := fun y hy =>
    inverseOn_apply (hVU hy) fun z hz h => hBi hz (hVU hy) h
  have hKc : IsCompact (closure V) := isClosed_closure.isCompact
  have hg : ContinuousOn (InverseOn B.embed U) (B.embed '' closure V) :=
    continuousOn_inverse_image hKc (hBc.mono hVU) hinv
  have hQK : ∀ s : I01, (N6_1C.cut.curry (d, x₀)) s ∈ B.embed '' closure V := fun s => by
    rw [hQ]; exact mem_image_of_mem _ (hWK s)
  unfold Launch.segment
  rw [hcut]
  rw [N17_2Chart.map_ofRaw (hKc.image_of_continuousOn (hBc.mono hVU)) hQK hg]
  refine congrArg Curve.ofRaw (ContinuousMap.ext fun s => ?_)
  show InverseOn B.embed U ((N6_1C.cut.curry (d, x₀)) s) = W s
  rw [hQ]
  exact hinv _ (hWK s)

/-- The segment identity of `Reach`, from the two statements above. -/
theorem segment_read {c : SlitCode} {A : Launch} {a : Passage} {r : ℚ} {u τ σ ρ C : ℝ}
    (hc : Cut a c r u τ σ) (hA : SlitChartOf c A a u τ) (hρ : 0 < ρ)
    (had : ∀ x : ℝ, |x| ≤ ρ → A.embed (realPt x) ∈ pt '' (a.pos '' Ioc u τ))
    {N : Nest} (hN : N.valid) (hflat : N.outer.flat ⊆ Ioo (-ρ) ρ) {B : Launch} (hB : B.valid N)
    (hC : ∀ T ∈ Ioo τ σ, (∀ t ∈ Icc τ T,
      pt (chartPath A a τ t) ∈ closure (onSphere N.inner.inside)) → T - τ ≤ C)
    (d : RawCurve) (hd : ∀ x : unitInterval, d x = B.embed (pt (chartPath A a τ (τ + C * x))))
    (hdi : Function.Injective d) :
    B.segment N (Curve.ofRaw d) = slitSegment A N (a.piece τ σ) := by
  obtain ⟨T, hτT, hTσ, hcl, hon, hbef, W, hW, hseg⟩ :=
    slit_segment_read hc hA hρ had hN hflat
  rw [hseg]
  exact launch_segment_read hN hB hτT (hC T ⟨hτT, hTσ⟩ hcl) hcl hon hbef d W hd hdi hW

end IGBlueprint.Lib.N27_3
