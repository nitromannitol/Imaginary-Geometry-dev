import IGBlueprint.Lib.N6_4Tip
import IGBlueprint.Lib.N14_1MatchingTransition
import IGBlueprint.Lib.N14_1CapHit
import IGBlueprint.Lib.N4_1Seg
import IGBlueprint.Lib.N5_4SubwindowField

/-! Node 6.4, the launch at the common opening. A matched chart through the
opening gives a matching pair of launches on a small semicircular nest. The
local launch graph of the frozen first clause of 4.1 then gives, for any
coupling of the two paired laws whose fields agree through the chart, an
initial read prefix agreement of the two chords. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N6_4
open IGBlueprint IGBlueprint.Lib

/-- The launch of the second chord through the matched chart. -/
def chartLaunch {v w : Word} (M : MatchChart v w) : Launch := ⟨w, M.Φ, M.a⟩

/-- A launch restores the actual piece of a chord up to the image of the
inner edge. -/
theorem launch_restore {N : Nest} (hN : N.valid) {B : Launch} (hB : B.valid N) {c : Curve}
    (h0 : c.start = pt 0) (hc : c.trace ⊆ closure half) :
    (B.segment N c).map B.embed = c.through (B.embed '' N.inner.edge.trace) := by
  let K := closure (onSphere N.outer.inside)
  have hK : IsCompact K := isClosed_closure.isCompact
  have hf : ContinuousOn B.embed K := hB.2.2.1
  have hi : InjOn B.embed K := hB.2.2.2.1
  have ht' : (c.through (B.embed '' N.inner.edge.trace)).trace ⊆ B.embed '' K :=
    (N4_1.segment_trace_subset hN hB h0 hc).trans (image_mono (N4_1.closure_inner_subset hN))
  have hKi : IsCompact (B.embed '' K) := hK.image_of_continuousOn hf
  unfold Launch.segment
  rw [N17_2Chart.map_map hKi hK ht' (N14_1.continuousOn_inverseOn hK hf hi)
    (fun _ hz => (N14_1.inverseOn_spec hz).1) hf]
  rw [N17_2Chart.map_congr (f := B.embed ∘ InverseOn B.embed K) (g := id) ht'
    (fun z hz => (N14_1.inverseOn_spec hz).2)]
  exact N1_1.map_id _

section Opening

variable {v w : Word} {M : MatchChart v w}

/-- A small half disk at a matched opening. -/
theorem MatchChart.opening_radius (M : MatchChart v w) (h0 : (0 : ℝ) ∈ M.I) :
    ∃ ρ > 0, N6_3Nest.cdisk ρ ⊆ points M.W ∪ Complex.ofReal '' M.I ∧
      halfDisk ρ ⊆ points M.W ∧ Icc (-ρ) ρ ⊆ M.I := by
  obtain ⟨ε0, hε0, hcol⟩ := M.collar 0 h0
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 M.I_open 0 h0
  have hm1 := min_le_left ε0 r
  have hm2 := min_le_right ε0 r
  have hm0 : 0 < min ε0 r := lt_min hε0 hr
  refine ⟨min ε0 r / 2, by positivity, ?_, ?_, ?_⟩
  · intro z hz
    rcases hz.1.lt_or_eq with him | him
    · left
      apply hcol z _ him
      rw [Complex.ofReal_zero, sub_zero]
      linarith [hz.2]
    · right
      have hzr : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [← him])
      refine ⟨z.re, hball ?_, hzr.symm⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]
      have hn : ‖z‖ = |z.re| := by
        rw [hzr, Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_re]
      linarith [hz.2]
  · intro z hz
    apply hcol z _ hz.1
    rw [Complex.ofReal_zero, sub_zero]
    have h := hz.2
    rw [Metric.mem_ball, dist_zero_right] at h
    linarith
  · intro x hx
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- **Matched launches at the opening.** -/
theorem exists_opening_launch {k : ℝ} (hv : v.legal) (hw : w.legal)
    (he : ∀ s, v.cum s 0 = w.cum s 0) (M : MatchChart v w) (h0 : (0 : ℝ) ∈ M.I)
    (hf0 : M.f 0 = 0) :
    ∃ η > 0, (∀ z ∈ halfDisk (3 * η), z ∈ points M.W) ∧
      (N6_3Nest.semiNest η).valid ∧ (N37_3.idLaunch v).valid (N6_3Nest.semiNest η) ∧
      (chartLaunch M).valid (N6_3Nest.semiNest η) ∧
      (N37_3.idLaunch v).matchesOn (N6_3Nest.semiNest η) k (chartLaunch M) := by
  obtain ⟨ρ, hρ, hS, hH, hI⟩ := M.opening_radius h0
  have hΦS (z : ℂ) (hz : z ∈ N6_3Nest.cdisk ρ) : M.Φ (pt z) = pt (M.f z) := M.Φ_pt z (hS hz)
  have hcl : closure (pt '' halfDisk ρ) = pt '' N6_3Nest.cdisk ρ := N6_3Nest.closure_semi hρ
  have heq : EqOn (localCoord M.Φ) M.f (halfDisk ρ) := by
    intro z hz
    change value (M.Φ (pt z)) = M.f z
    rw [hΦS z (N6_3Nest.halfDisk_sub_cdisk ρ hz)]
    rfl
  have hFcont : ContinuousOn M.Φ (closure (pt '' halfDisk ρ)) := by
    rw [hcl]
    refine (OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_image_iff
      (g := M.Φ) (s := N6_3Nest.cdisk ρ)).2 ?_
    exact (OnePoint.continuous_coe.comp_continuousOn (M.cont.mono hS)).congr
      fun z hz => hΦS z hz
  have hFinj : InjOn M.Φ (closure (pt '' halfDisk ρ)) := by
    rw [hcl]
    rintro _ ⟨z, hz, rfl⟩ _ ⟨z', hz', rfl⟩ hzz
    rw [hΦS z hz, hΦS z' hz'] at hzz
    rw [M.inj (hS hz) (hS hz') (OnePoint.coe_injective hzz)]
  have hFm : MapsTo M.Φ (pt '' halfDisk ρ) half := by
    rintro _ ⟨z, hz, rfl⟩
    rw [hΦS z (N6_3Nest.halfDisk_sub_cdisk ρ hz)]
    exact ⟨_, M.maps (hH hz), rfl⟩
  have hF0 : M.Φ (pt 0) = pt 0 := by
    rw [M.Φ_pt 0 (Or.inr ⟨0, h0, by simp⟩), hf0]
  have hFpole : pole ∉ M.Φ '' closure (pt '' halfDisk ρ) := by
    rw [hcl]
    rintro ⟨_, ⟨z, hz, rfl⟩, hzp⟩
    rw [hΦS z hz] at hzp
    exact OnePoint.coe_ne_infty _ hzp
  have hFd : DifferentiableOn ℂ (localCoord M.Φ) (halfDisk ρ) :=
    (M.diff.mono hH).congr heq
  have hreal (x : ℝ) (hx : x ∈ Icc (-ρ) ρ) :
      M.Φ (realPt x) = realPt (M.f x).re := by
    rw [show realPt x = pt (x : ℂ) from rfl, M.Φ_pt _ (Or.inr ⟨x, hI hx, rfl⟩)]
    change pt (M.f x) = pt (((M.f x).re : ℝ) : ℂ)
    congr 1
    exact Complex.ext (Complex.ofReal_re _).symm
      (by rw [Complex.ofReal_im]; exact M.real x (hI hx))
  have hray : ∀ side : Side, ∀ x ∈ Icc (-ρ) ρ, x ∈ side.ray →
      ∃ y ∈ side.ray, M.Φ (realPt x) = realPt y := fun side x hx hxs =>
    ⟨(M.f x).re, M.side x (hI hx) side hxs, hreal x hx⟩
  have hopen : IsOpen (halfDisk ρ) := N26_2.isOpen_halfDisk ρ
  have ha : Lift (halfDisk ρ) (localCoord M.Φ) M.a := by
    refine ⟨M.lift.1.mono hH, fun z hz => ?_⟩
    rw [(heq.eventuallyEq_of_mem (hopen.mem_nhds hz)).deriv_eq]
    exact M.lift.2 z (hH hz)
  have halim : ∀ t ∈ Ioo (-ρ) ρ, Tendsto M.a (𝓝[halfDisk ρ] (t : ℂ)) (𝓝 0) := fun t ht =>
    (M.arg_lim t (hI (Ioo_subset_Icc_self ht))).mono_left (nhdsWithin_mono _ hH)
  obtain ⟨η, hη, h3, hN, hA, hB, hmatch⟩ := N14_1.exists_matching_transition_launch hv hw he k
    hρ hρ le_rfl hFcont hFinj hFm hF0 hFpole hFd hray ha halim
  refine ⟨η, hη, fun z hz => hH ⟨hz.1, ?_⟩, hN, hA, hB, hmatch⟩
  have h := hz.2
  rw [Metric.mem_ball] at h ⊢
  linarith

/-- The local fields of the two opening launches agree when the fields agree
through the matched chart. -/
theorem opening_localField {k η : ℝ} (hη : 0 < η)
    (hsub : ∀ z ∈ halfDisk (3 * η), z ∈ points M.W) {hv hw : HField}
    (hrel : restrictField M.W hv = coordField M.W M.f M.a (chi k) hw) :
    (N37_3.idLaunch v).localField (N6_3Nest.semiNest η) k hv =
      (chartLaunch M).localField (N6_3Nest.semiNest η) k hw := by
  have hN := N6_3Nest.semiNest_valid hη
  set N := N6_3Nest.semiNest η with hNdef
  have hmid : points N.middle.inside = halfDisk (2 * η) :=
    (N26_2.isOpen_halfDisk (2 * η)).interior_eq
  have hmW : N.middle.inside ≤ M.W := by
    intro z hz
    change z ∈ points N.middle.inside at hz
    rw [hmid] at hz
    exact hsub z ⟨hz.1, by
      have h := hz.2
      rw [Metric.mem_ball] at h ⊢
      linarith⟩
  have hWU : M.W ≤ hWin := fun z hz => M.W_sub hz
  have hfW : InjOn M.f (points M.W) := M.inj.mono subset_union_left
  have hfm : MapsTo M.f (points M.W) (points hWin) := fun z hz => M.maps hz
  have ha : ContinuousOn (fun z => -chi k * M.a z) (points M.W) :=
    continuousOn_const.mul M.lift.1
  rw [N37_3.localField_id hN k v hv, ← N5_4.restrict_restrict hmW hWU, hrel,
    ← N21_2.pullAdd_id_restrict hmW]
  unfold coordField
  rw [N4_6FieldCompose.pullAdd_comp M.diff hfW hfm ha differentiableOn_id (injOn_id _)
    (fun z hz => hmW hz) continuousOn_const]
  unfold Launch.localField coordField
  apply N4_6FieldRead.pullAdd_congr_on
  · intro z hz
    have hz' : z ∈ points M.W ∪ Complex.ofReal '' M.I := Or.inl (hmW hz)
    change M.f z = value (M.Φ (pt z))
    rw [M.Φ_pt z hz']
    rfl
  · intro z _
    change -chi k * M.a z + 0 = -chi k * M.a z
    ring

end Opening

/-- **An initial read prefix agreement, almost surely.** -/
theorem ae_opening_prefix {k : ℝ} (hk : ordinary k) {v w : Word} (hv : v.legal)
    (hw : w.legal) (he : ∀ s, v.cum s 0 = w.cum s 0) (M : MatchChart v w)
    (h0 : (0 : ℝ) ∈ M.I) (hf0 : M.f 0 = 0)
    {J : Measure ((Curve × HField) × (Curve × HField))}
    (h1 : J.map Prod.fst ≪ paired k w) (h2 : J.map Prod.snd ≪ paired k v)
    (hrel : ∀ᵐ p ∂J, restrictField M.W p.2.2 = coordField M.W M.f M.a (chi k) p.1.2) :
    ∀ᵐ p ∂J, halfChord p.2.1 → halfChord p.1.1 → p.2.1.Simple →
      ∃ t ∈ Ioo (0 : ℝ) 1, ∃ s ∈ Ioo (0 : ℝ) 1, (p.2.1.part 0 t).map M.Φ = p.1.1.part 0 s := by
  obtain ⟨η, hη, hsub, hN, hA, hB, hmatch⟩ := exists_opening_launch (k := k) hv hw he M h0 hf0
  set N := N6_3Nest.semiNest η with hNdef
  obtain ⟨-, G, -, hAg, hBg⟩ := (IGBlueprint.n4_1 k hk.1).1 N _ _ hN hA hB hmatch
  have hAs := ae_of_ae_map measurable_snd.aemeasurable (h2.ae_le hAg.1)
  have hBs := ae_of_ae_map measurable_fst.aemeasurable (h1.ae_le hBg.1)
  filter_upwards [hAs, hBs, hrel] with p hpa hpb hr hX hY hXs
  set X := p.2.1
  set Y := p.1.1
  set E := N.inner.edge.trace
  set K := closure (onSphere N.outer.inside)
  have hK : IsCompact K := isClosed_closure.isCompact
  have hΦK : ContinuousOn M.Φ K := hB.2.2.1
  have hΦi : InjOn M.Φ K := hB.2.2.2.1
  have hpoleK : pole ∉ M.Φ '' K := hB.2.2.2.2.2.1
  -- the two segments agree
  have hseg : X.through E = (chartLaunch M).segment N Y := by
    rw [← N37_3.segment_id hN v hX.1 hX.2.2, ← hpa, ← hpb, opening_localField hη hsub hr]
  have hmapped : (X.through E).map M.Φ = Y.through (M.Φ '' E) := by
    rw [hseg]
    exact launch_restore hN hB hY.1 hY.2.2
  -- the times
  have htX : X.firstTime E ∈ Ioo (0 : ℝ) 1 := N14_1.firstTime_semiCap_interior hX hη
  set t := X.firstTime E with htdef
  set s := Y.firstTime (M.Φ '' E) with hsdef
  have hthrough : (X.through E).trace ⊆ K :=
    (N37_3.through_trace_subset hN.1 hX.1 hX.2.2).trans (N4_1.closure_inner_subset hN)
  have hXt : (X.part 0 t).trace ⊆ K := hthrough
  have hends := map_simple_ends hK hXt hΦK hΦi (N4_5B.simple_part hXs le_rfl htX.1 htX.2.le)
  have hrunK : X.run t ∈ K := by
    apply hXt
    rw [N15_1.trace_part X le_rfl htX.1.le htX.2.le]
    exact ⟨t, ⟨htX.1.le, le_rfl⟩, rfl⟩
  have hfin : M.Φ (X.run t) = Y.run s := by
    have e1 := congrArg Curve.finish hmapped
    change ((X.part 0 t).map M.Φ).finish = (Y.part 0 s).finish at e1
    rw [hends.2.2, N1_1J.part_finish, N1_1J.part_finish] at e1
    exact e1
  have hs01 := N15_3G1Cut.firstTime_mem Y (M.Φ '' E)
  refine ⟨t, htX, s, ⟨?_, ?_⟩, hmapped⟩
  · rcases hs01.1.lt_or_eq with hlt | heq0
    · exact hlt
    · exfalso
      have hY0 : Y.run s = pt 0 := by rw [hsdef, ← heq0]; exact hY.1
      have h0K : pt 0 ∈ K := by
        have h := N4_1.realPt_mem_closure hN.2.2.1 (x := 0) ⟨hN.2.2.1.1.le, hN.2.2.1.2.1.le⟩
        simpa [realPt] using h
      have hΦ0 : M.Φ (pt 0) = pt 0 := hB.2.1
      have hx0 : X.run t = pt 0 := hΦi hrunK h0K (by rw [hfin, hY0, hΦ0])
      have hX0 : X.run 0 = pt 0 := hX.1
      have := hXs ⟨htX.1.le, htX.2.le⟩ ⟨le_rfl, zero_le_one⟩ (hx0.trans hX0.symm)
      exact htX.1.ne' this
  · rcases hs01.2.lt_or_eq with hlt | heq1
    · exact hlt
    · exfalso
      have hY1 : Y.run s = pole := by rw [hsdef, heq1]; exact hY.2.1
      exact hpoleK ⟨X.run t, hrunK, hfin.trans hY1⟩

end IGBlueprint.Lib.N6_4
