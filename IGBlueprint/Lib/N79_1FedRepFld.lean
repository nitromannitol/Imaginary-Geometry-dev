import IGBlueprint.Lib.N79_1FedRepMea
import IGBlueprint.Lib.N79_1FedRepPts
import IGBlueprint.Lib.N40_2RepWord
import IGBlueprint.Lib.N79_1ImageAe
import IGBlueprint.Lib.N79_1FedConFld

/-!
# `follows_edge` of node 79.1: the disk field in a half disc at the inner edge

`half_equiv`: the law of `readHalf` under the reference law, and the law of the half-plane field with the data `edgeSteps` in the half disc, have
the same null sets. `half_transfer`: an almost sure property of the half-plane field in the half disc holds for `readHalf` of the disk field of
almost every pair. `edge_transfer_ref`: the same for `edgeField`, for all fields over the disk field, in the words of `InRefs`.
No measurability is asked of the property.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N79_1Fed

open IGBlueprint IGBlueprint.QLines IGBlueprint.AnnularCut
open IGBlueprint.Lib.N79_1PosSta (jumps jumps_finite halfDisc_eq mem_half turn_re turn_im in_strip edge_inj harmonic_turned edgeSteps_spec)
open IGBlueprint.Lib.N79_1Edge (halfBall)

variable {I : AnnularCut} {p : PairParameters} {c ε : ℝ}

/-- The angle term of `readHalf`, with the sign of `coordField`. -/
def halfArg (p : PairParameters) (I : AnnularCut) (ζ : ℂ) : ℝ :=
  -((refWord p I).strength p.q * refArg I (-Complex.I*ζ) - chi p.q * refTurn I (-Complex.I*ζ) + π*chi p.q/2)

theorem half_mean (p : PairParameters) (I : AnnularCut) (ζ : ℂ) :
    refMean p I (stubMap I (-Complex.I*ζ)) - 1 * halfArg p I ζ = edgeMean p I (-Complex.I*ζ) + π*chi p.q/2 := by
  unfold halfArg edgeMean; ring

/-- Near a real point of the disc, the points of the half-plane are in the half disc. -/
theorem near_half {t : ℝ} (ht : |t - -c| < 2*ε) : ∀ᶠ ζ in 𝓝[H] (t : ℂ), ζ ∈ points (halfBall (-c) (2*ε)) := by
  have h3 : ∀ᶠ ζ : ℂ in 𝓝 (t : ℂ), ‖ζ - ((-c : ℝ) : ℂ)‖ < 2*ε :=
    ((continuous_id.sub continuous_const).norm.tendsto (t : ℂ)).eventually_lt_const (by
      show ‖(t : ℂ) - ((-c : ℝ) : ℂ)‖ < 2*ε
      rw [← Complex.ofReal_sub, Complex.norm_real]; exact ht)
  filter_upwards [nhdsWithin_le_nhds h3, self_mem_nhdsWithin] with ζ h4 h5 using mem_half.2 ⟨h4, h5⟩

theorem turn_lim (hm : 2*ε < I.modulus) {t : ℝ} (ht : |t - -c| < 2*ε) :
    Tendsto (fun ζ : ℂ => -Complex.I*ζ) (𝓝[H] (t : ℂ)) (𝓝[I.openStrip] (((-t : ℝ) : ℂ) * Complex.I)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, (near_half ht).mono fun ζ => in_strip hm⟩
  have h : Continuous fun ζ : ℂ => -Complex.I*ζ := by fun_prop
  have h3 := (h.tendsto (t : ℂ)).mono_left (nhdsWithin_le_nhds (s := H))
  rwa [show -Complex.I*(t : ℂ) = ((-t : ℝ) : ℂ) * Complex.I by push_cast; ring] at h3

/-- **The disk field and the half-plane field in the half disc.** -/
theorem half_equiv (hp : p.good) (hI : I.marked) (hs : I.separated) (ht : TipRead I) (h0 : 0 < ε) (hε : 2*ε < min π I.modulus) :
    Equivalent ((refLaw p I).map (readHalf p I c ε)) ((I.edgeSteps p c ε).law.map (restrictField (halfDisc c ε))) := by
  have hm : 2*ε < I.modulus := hε.trans_le (min_le_right _ _)
  obtain ⟨hv, hval⟩ := edgeSteps_spec p I c ε
  set b := I.edgeSteps p c ε with hb
  obtain ⟨hM, ⟨B, hB⟩, hMl⟩ := N25_6Fin.mean_spec hv
  obtain ⟨hd, hn, -, hinj, -, -, hbd1, -⟩ := ref_read I hI ht
  obtain ⟨α, -, -, -, -, -, -, ⟨-, -, hah, -, -⟩, ⟨-, hbh, -, -⟩⟩ := ref_data hI ht
  have hmaps : MapsTo (fun ζ : ℂ => -Complex.I * ζ) (points (halfBall (-c) (2*ε))) I.openStrip := fun ζ hζ => in_strip hm hζ
  have hF : ((b.changes : Set ℝ) ∪ (fun y => -y) '' (jumps I ∩ Icc (c-2*ε) (c+2*ε))).Finite :=
    b.changes.finite_toSet.union ((jumps_finite I _ _).image _)
  have key := N79_1Edge.equivalent_halfBall (x := -c) (ρ := 2*ε) (ε := ε) (σ := 1) (U := dWin) (m := refMean p I) (M := b.mean)
    (a := halfArg p I) (f := fun ζ => stubMap I (-Complex.I*ζ)) h0 (by linarith) hF N40_2Rep.greenian_dWin ?_
    (hd.comp (differentiable_id.const_mul _).differentiableOn hmaps) ?_ ?_ ?_ hM ?_ ?_ ?_
  · have e : ∀ h : DiskField, readHalf p I c ε h =
        coordField (halfDisc c ε) (fun ζ => stubMap I (-Complex.I*ζ)) (halfArg p I) 1 h := fun h => by
      unfold readHalf coordField
      congr 1
      funext ζ
      unfold halfArg
      ring
    have e' : readHalf p I c ε = coordField (halfDisc c ε) (fun ζ => stubMap I (-Complex.I*ζ)) (halfArg p I) 1 := funext e
    rw [e', halfDisc_eq]
    exact key
  · show Harmonic (points dWin) _
    rw [N21_1Pair.points_diskWin]; exact collar_ref_harmonic p I
  · intro ζ hζ ζ' hζ' e
    refine edge_inj (c := c) hI hε hζ hζ' ?_
    obtain ⟨j, hj⟩ := hinj _ (hmaps hζ) _ (hmaps hζ') e
    show value (I.logPoint (-Complex.I * ζ)) = value (I.logPoint (-Complex.I * ζ'))
    rw [show -Complex.I * ζ' = _ from hj, log_period]
  · intro ζ hζ
    rw [N21_1Pair.points_diskWin]
    exact mem_ball_zero_iff.2 (hn _ (hmaps hζ))
  · have h1 := (harmonic_turned hah hmaps).const_smul (c := (refWord p I).strength p.q)
    have h2 := (harmonic_turned hbh hmaps).const_smul (c := chi p.q)
    have h3 : InnerProductSpace.HarmonicOnNhd (fun _ : ℂ => π*chi p.q/2) (points (halfBall (-c) (2*ε))) := fun z _ =>
      InnerProductSpace.harmonicAt_const _
    exact ((h1.sub h2).add h3).neg
  · intro t htt K hK hKc
    have a1 := (hbd1 (-t)).comp (turn_lim hm htt)
    rw [N21_1Pair.points_diskWin] at hK
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact Eventually.of_forall fun _ => notMem_empty _
    obtain ⟨z₀, hz₀, hmax⟩ := hKc.exists_isMaxOn hne continuous_norm.continuousOn
    have h1 : ‖z₀‖ < 1 := mem_ball_zero_iff.1 (hK hz₀)
    filter_upwards [a1.eventually_const_lt h1] with ζ hζ hk
    exact absurd (hmax hk) (not_le.2 hζ)
  · obtain ⟨B', hB'⟩ := edgeMean_bound p hI ht (K := (fun ζ : ℂ => -Complex.I*ζ) '' (closedBall ((-c : ℝ) : ℂ) (2*ε) ∩ {ζ | 0 ≤ ζ.im}))
      (((isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)).image (by fun_prop)) (by
        rintro _ ⟨ζ, ⟨h1, h2⟩, rfl⟩
        simp only [turn_re]
        refine ⟨h2, ?_⟩
        rw [mem_closedBall_iff_norm] at h1
        have h3 := Complex.abs_im_le_norm (ζ - ((-c : ℝ) : ℂ))
        rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at h3
        linarith [le_abs_self ζ.im])
    refine ⟨B' + |π*chi p.q/2| + B, fun ζ hζ => ?_⟩
    rw [half_mean]
    have h1 := hB' (-Complex.I*ζ) ⟨mem_image_of_mem _ ⟨mem_closedBall_iff_norm.2 (mem_half.1 hζ).1.le, (mem_half.1 hζ).2.le⟩, hmaps hζ⟩
    exact (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h1 le_rfl)) (hB ζ (mem_half.1 hζ).2))
  · intro t htt htF
    rw [mem_union, not_or] at htF
    obtain ⟨h1, h2⟩ := htF
    have ht' := abs_lt.1 htt
    have hj : -t ∉ jumps I := fun h => h2 ⟨-t, ⟨h, by linarith [ht'.2], by linarith [ht'.1]⟩, neg_neg t⟩
    have hbt : b.value t = I.leftHeight p (-t) + π*chi p.q/2 := by
      rw [hval t h1, min_eq_right (by linarith [ht'.1]), max_eq_right (by linarith [ht'.2])]
    have a3 := (((edgeMean_lim hp hI hs ht hj).comp (turn_lim hm htt)).add_const (π*chi p.q/2)).sub (hMl t h1)
    rw [hbt, sub_self] at a3
    exact a3.congr fun ζ => by rw [half_mean]; rfl

/-- The law of the field under the kernel. -/
theorem kernel_snd (hp : p.good) (hI : I.marked) (hs : I.separated) (ht : TipRead I) {L : CircleWord → Measure DiskPair}
    (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L) :
    IsProbabilityMeasure (L (refWord p I)) ∧ (L (refWord p I)).map Prod.snd = refLaw p I :=
  have ha := ref_ordered p I hp hI hs ht
  ⟨hL.1.2 _ ha, (hL.2 (refWord p I) ha).1.2⟩

/-- **Almost sure properties of the half-plane field hold for the disk field.** -/
theorem half_transfer (hp : p.good) (hI : I.marked) (hs : I.separated) (ht : TipRead I) {L : CircleWord → Measure DiskPair}
    (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L) {c ε : ℚ} (h0 : 0 < ε) (hε : 2*(ε : ℝ) < min π I.modulus)
    {P : Fld (halfDisc c ε) → Prop} (h : ∀ᵐ g ∂(I.edgeSteps p c ε).law, P (restrictField (halfDisc c ε) g)) :
    ∀ᵐ y ∂L (refWord p I), P (readHalf p I c ε y.2) := by
  obtain ⟨-, h2⟩ := kernel_snd hp hI hs ht hL
  have h0' : (0 : ℝ) < ε := by exact_mod_cast h0
  have := HalfDiscLine.prob_steps (edgeSteps_spec p I (c : ℝ) ε).1
  have s1 : StandardBorelSpace (Fld (halfDisc (c : ℝ) ε)) := LQGMetric.standardBorelSpace_distOn _
  have s2 : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have k1 := N79_1Image.ae_map_of_standard (N79Transfer.measurable_restrict (N79_1FedCon.disc_le c ε)).aemeasurable h
  have k2 := ae_of_ae_map (readHalf_meas hI ht hε).aemeasurable ((half_equiv (c := (c : ℝ)) hp hI hs ht h0' hε).1.ae_le k1)
  rw [← h2] at k2
  exact ae_of_ae_map measurable_snd.aemeasurable k2

/-- **The same for the field of the edge**, for all fields over the disk field. -/
theorem edge_transfer_ref (hp : p.good) (hI : I.marked) (hs : I.separated) (ht : TipRead I) {x : ℝ} (hx : x ∈ Ioo 0 I.modulus)
    {L : CircleWord → Measure DiskPair} (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L) {c ε : ℚ} (h0 : 0 < ε)
    (hε : 2*(ε : ℝ) < min π I.modulus) (hεx : (ε : ℝ) < mid I x)
    {P : Fld (halfDisc c ε) → Prop} (h : ∀ᵐ g ∂(I.edgeSteps p c ε).law, P (restrictField (halfDisc c ε) g)) :
    ∀ᵐ y ∂L (refWord p I), ∀ h : Fld I.window, restrictField (collar I (mid I x)) h = toCollar p I (mid I x) y.2 →
      P (I.edgeField p h c ε) := by
  have hx' : mid I x ∈ Ioo 0 I.modulus := by unfold mid; exact ⟨by linarith [hx.1, hx.2], by linarith [hx.2]⟩
  filter_upwards [half_transfer hp hI hs ht hL h0 hε h] with y hy h' hh
  rw [edge_is_read hp hI hs ht hx' hε hεx hh]
  exact hy

end IGBlueprint.Lib.N79_1Fed
