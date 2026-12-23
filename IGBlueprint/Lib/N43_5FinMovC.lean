import IGBlueprint.Lib.N43_5FinMovB
import IGBlueprint.Lib.N43_5FinInF
import IGBlueprint.Lib.N43_3FinSym
import IGBlueprint.Lib.N43_3FinVerB
import IGBlueprint.Lib.N15_8FinStrip
import InteractingSLE.Spec.Sec7.FlowReflectLocal

/-!
# Node 43.5: Poisson words under the sign, the mirror and the exchange

`pieces_neg`, `pieces_flip`, `pieces_exch`: the three cases of `Mvh.pieces_move`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N43_5Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N43_3Fin
open SupercriticalConformalCovariance (IsConformalBijection)

/-! ### The sign -/

theorem harm_zero : Harmonic H fun _ => (0 : ℝ) := fun _ _ => InnerProductSpace.harmonicAt_const _

theorem mvh_neg : Mvh (fun h => -h) (fun φ => φ) (fun _ => 0) (-1) id fun _ => 0 where
  toMov := mov_neg
  harmA := harm_zero
  summand φ := by simp
  int _ _ := rfl
  supp V _ φ h := by rwa [image_id] at h
  harm V _ g h := by rw [image_id]; exact h

theorem pieces_neg {k k' : ℝ} (hk : chi k' = -chi k) {A : Set ℂ} (hA : IsOpen A) (hAH : A ⊆ H) {M : HField} (hM : poissonPieces k A M) :
    poissonPieces k' A (-M) := by
  have h := mvh_neg.pieces_move (k := k) (k' := k') (fun V f α b hVH hV h1 h2 h3 => ?_) hA hAH hM
  · rwa [image_id] at h
  have hb' : Steps.valid ⟨fun x => -b.value x, b.changes⟩ := fun y hy => by
    filter_upwards [h3 y hy] with u hu
    show -b.value u = -b.value y
    rw [hu]
  have hs := N25_6Fin.mean_spec h3
  have hm : EqOn (Steps.mean ⟨fun x => -b.value x, b.changes⟩) (fun z => -b.mean z) IGBlueprint.H :=
    mean_of hb' (g := fun x => -b.value x) b.changes.finite_toSet
      ⟨hs.1.neg, by obtain ⟨C, hC⟩ := hs.2.1; exact ⟨C, fun z hz => by rw [abs_neg]; exact hC z hz⟩,
        fun x hx => (hs.2.2 x hx).neg⟩ fun x hx hx' => rfl
  refine ⟨f, α, _, by rwa [image_id], h2, hb', fun u u' h4 h5 w hw => ?_⟩
  have h6 := h4 _ ((conf_of_ext h1).2.mapsTo hw)
  simp only [id] at h6
  rw [hm hw, h6, hk]
  show _ = -b.mean w
  rw [← h5 w hw]; ring

/-! ### The mirror -/

theorem mvh_flip : Mvh flip mir (fun _ => 0) (-1) (fun z => -star z) fun _ => 0 where
  toMov := mov_flip
  harmA := harm_zero
  summand φ := by simp
  int := int_mir
  supp V hV φ h := by
    have e : tsupport (mir φ : ℂ → ℝ) = sigma ⁻¹' tsupport (φ : ℂ → ℝ) := tsupport_comp_eq_preimage φ sigma.toHomeomorph
    rw [e]
    intro z hz
    obtain ⟨v, hv, h1⟩ := h hz
    have h2 : sigma v = sigma z := h1
    rwa [← sigma.injective h2]
  harm V _ g h := by
    rintro _ ⟨v, hv, rfl⟩
    refine InteractingSLE.Sec7.FlowReflect.harmonicAt_comp_reflectC (f := g) ?_
    have e : InteractingSLE.LP.reflectC (-star v) = v := by
      show -(starRingEnd ℂ) (-star v) = v
      simp
    rw [e]; exact h v hv

theorem ext_mirror {f : SphereMap} {V : Set ℂ} (h : Extended f half (pt '' V)) :
    Extended (mirror ∘ f ∘ mirror) half (pt '' ((fun z => -star z) '' V)) := by
  have e0 : pt '' ((fun z => -star z) '' V) = mirror '' (pt '' V) := by rw [image_image, image_image]; rfl
  rw [e0]
  obtain ⟨⟨hH, hR, hb, -, hd⟩, hc⟩ := h
  have hinv : ∀ z, mirror (mirror z) = z := N1_1.mirror_mirror
  have hmh : BijOn mirror half half := ⟨fun z hz => (N5_4.mirror_mem_half_iff z).2 hz,
    (Function.LeftInverse.injective hinv).injOn, fun z hz =>
      ⟨mirror z, (N5_4.mirror_mem_half_iff z).2 hz, hinv z⟩⟩
  have hc' : ContinuousOn (mirror ∘ f ∘ mirror) (closure half) :=
    N3_2.continuous_mirror.comp_continuousOn (hc.comp N3_2.continuous_mirror.continuousOn fun _ hz => N3_2.mapsTo_mirror hz)
  have ho : IsOpen (mirror '' (pt '' V)) := by
    have e : mirror '' (pt '' V) = mirror ⁻¹' (pt '' V) := by
      ext z
      exact ⟨by rintro ⟨w, hw, rfl⟩; show mirror (mirror w) ∈ (pt '' V : Region); rwa [hinv], fun h => ⟨mirror z, h, hinv z⟩⟩
    rw [e]; exact hR.1.preimage N3_2.continuous_mirror
  refine ⟨⟨hH, ⟨ho, hR.2.image _ N3_2.continuous_mirror.continuousOn⟩,
    ((Function.LeftInverse.injective hinv).injOn.bijOn_image).comp (hb.comp hmh), hc'.mono subset_closure, fun z hz _ => ?_⟩, hc'⟩
  have h2 : DifferentiableOn ℂ (localCoord f) QuantumZipper.H := fun w hw =>
    (hd w (N17_2Chart.mem_half.2 hw) fun h => by
      have := hb.mapsTo (N17_2Chart.mem_half.2 hw)
      rw [h] at this
      obtain ⟨v, -, hv⟩ := this
      exact OnePoint.coe_ne_infty _ hv).differentiableWithinAt
  exact (N6_4Fin.fl_diff .right h2).differentiableAt
    (QuantumZipper.isOpen_H.mem_nhds (N17_2Chart.mem_half.1 hz))

theorem coord_mirror {f : SphereMap} {V : Set ℂ} (h : Extended f half (pt '' V)) {w : ℂ} (hw : w ∈ H) :
    localCoord (mirror ∘ f ∘ mirror) w = -star (localCoord f (-star w)) := by
  obtain ⟨y, hy, he⟩ := h.1.2.2.1.mapsTo ⟨-star w, sigma_H hw, rfl⟩
  have h1 : localCoord f (-star w) = y := by show value (f (pt (-star w))) = y; rw [← he]; rfl
  show value (mirror (f (mirror (pt w)))) = _
  rw [N1_1.mirror_pt, h1, ← he, N1_1.mirror_pt]; rfl

theorem deriv_mirror (F : ℂ → ℂ) (w : ℂ) : deriv (fun w => -star (F (-star w))) w = star (deriv F (-star w)) := by
  have h1 : (fun w => -star (F (-star w))) = (starRingEnd ℂ) ∘ (fun u => -F (-u)) ∘ (starRingEnd ℂ) := funext fun u => by
    show _ = (starRingEnd ℂ) (-F (-(starRingEnd ℂ) u))
    rw [map_neg]; rfl
  rw [h1, deriv_conj_conj]
  show (starRingEnd ℂ) (deriv (fun u => -F (-u)) ((starRingEnd ℂ) w)) = _
  have h2 : deriv (fun u => -F (-u)) ((starRingEnd ℂ) w) = deriv F (-star w) := by
    rw [deriv.fun_neg, deriv_comp_neg, neg_neg]; rfl
  rw [h2]; rfl

theorem lift_mirror {f : SphereMap} {V : Set ℂ} (h : Extended f half (pt '' V)) {α : ℂ → ℝ} (hα : Lift H (localCoord f) α) :
    Lift H (localCoord (mirror ∘ f ∘ mirror)) fun w => -α (-star w) := by
  refine ⟨(hα.1.comp sigma.continuous.continuousOn fun w hw => sigma_H hw).neg, fun w hw => ?_⟩
  have h1 : localCoord (mirror ∘ f ∘ mirror) =ᶠ[𝓝 w] fun w => -star (localCoord f (-star w)) :=
    eventuallyEq_of_mem (QuantumZipper.isOpen_H.mem_nhds hw) fun u hu => coord_mirror h hu
  rw [h1.deriv_eq, deriv_mirror]
  obtain ⟨h2, h3⟩ := hα.2 _ (sigma_H hw)
  refine ⟨star_ne_zero.2 h2, ?_⟩
  rw [norm_star]
  conv_lhs => rw [h3]
  show (starRingEnd ℂ) _ = _
  rw [map_mul, Complex.conj_ofReal, N20_2.cis_neg_eq_conj]

theorem pieces_flip {k : ℝ} {A : Set ℂ} (hA : IsOpen A) (hAH : A ⊆ H) {M : HField} (hM : poissonPieces k A M) :
    poissonPieces k ((fun z => -star z) '' A) (flip M) := by
  refine mvh_flip.pieces_move (k := k) (k' := k) (fun V f α b hVH hV h1 h2 h3 => ?_) hA hAH hM
  let b' : Steps := ⟨fun x => -b.value (-x), b.changes.image fun x => -x⟩
  have hmem : ∀ x : ℝ, x ∉ b'.changes → -x ∉ b.changes := fun x hx h => hx (Finset.mem_image.2 ⟨-x, h, neg_neg x⟩)
  have hb' : b'.valid := fun y hy => by
    have h4 : Tendsto (fun x : ℝ => -x) (𝓝 y) (𝓝 (-y)) := continuous_neg.tendsto y
    filter_upwards [h4.eventually (h3 _ (hmem y hy))] with u hu
    show -b.value (-u) = -b.value (-y)
    rw [hu]
  have hs := N25_6Fin.mean_spec h3
  have hS : {x : ℝ | -x ∈ b.changes}.Finite := b.changes.finite_toSet.preimage neg_injective.injOn
  have hm : EqOn b'.mean (fun z => -b.mean (-star z)) IGBlueprint.H := by
    refine mean_of hb' (g := fun x => -b.value (-x)) hS ⟨(harm_sigma hs.1).neg, ?_, fun x hx => ?_⟩ fun x hx _ => rfl
    · obtain ⟨C, hC⟩ := hs.2.1
      exact ⟨C, fun z hz => by rw [abs_neg]; exact hC _ (sigma_H hz)⟩
    · exact ((hs.2.2 (-x) hx).comp (tendsto_sigma x)).neg
  refine ⟨mirror ∘ f ∘ mirror, fun w => -α (-star w), b', ext_mirror h1, lift_mirror h1 h2, hb', fun u u' h4 h5 w hw => ?_⟩
  have h6 := h4 _ ((conf_of_ext h1).2.mapsTo (sigma_H hw))
  rw [hm hw, coord_mirror h1 hw, h6]
  show _ - chi k * -α (-star w) = -b.mean (-star w)
  rw [← h5 _ (sigma_H hw)]; ring

/-! ### The exchange -/

theorem lift_harm' (k : ℝ) : Harmonic H (lift k) := by
  have := (N25_6Fin.harmonic_mul (2 * chi k) (S := IGBlueprint.H) fun w hw =>
    N25_6Fin.harmonicAt_arg (N25_6Fin.slit_of_H hw)).sub (fun z _ => InnerProductSpace.harmonicAt_const (period k / 2))
  exact this

theorem push_supp {V : Set ℂ} (φ : HTest) (h : tsupport (φ : ℂ → ℝ) ⊆ (fun z : ℂ => -z⁻¹) '' V) :
    tsupport (conf_J.push φ : ℂ → ℝ) ⊆ V := by
  set J : ℂ → ℂ := fun z => -z⁻¹ with hJ
  have hJJ : ∀ z, J (J z) = z := fun z => by show -(-z⁻¹)⁻¹ = z; rw [inv_neg, neg_neg, inv_inv]
  have hK : IsCompact (tsupport (φ : ℂ → ℝ)) := φ.hasCompactSupport
  have hKH : tsupport (φ : ℂ → ℝ) ⊆ H := φ.tsupport_subset
  have hc : IsCompact (J '' tsupport (φ : ℂ → ℝ)) := hK.image_of_continuousOn (conf_J.hol.continuousOn.mono hKH)
  refine (closure_minimal (fun z hz => ?_) hc.isClosed).trans ?_
  · by_contra hn
    refine hz ?_
    -- the test vanishes off the image of the support
    have h1 : ∫ y, (J '' tsupport (φ : ℂ → ℝ))ᶜ.indicator (fun y => conf_J.push φ y) y * conf_J.push φ y = 0 := by
      rw [conf_J.push_int]
      refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
      show _ * φ y = 0
      by_cases hy : y ∈ tsupport (φ : ℂ → ℝ)
      · rw [indicator_of_notMem (fun h' : -y⁻¹ ∈ (J '' tsupport (φ : ℂ → ℝ))ᶜ => h' ⟨y, hy, rfl⟩), zero_mul]
      · rw [image_eq_zero_of_notMem_tsupport hy, mul_zero]
    set q : ℂ → ℝ := fun y => conf_J.push φ y with hq
    have hqc : Continuous q := (conf_J.push φ).continuous
    have hO : IsOpen (J '' tsupport (φ : ℂ → ℝ))ᶜ := hc.isClosed.isOpen_compl
    have h2 : (fun y => (J '' tsupport (φ : ℂ → ℝ))ᶜ.indicator q y * q y) = (J '' tsupport (φ : ℂ → ℝ))ᶜ.indicator fun y => q y * q y := by
      funext y
      by_cases hy : y ∈ (J '' tsupport (φ : ℂ → ℝ))ᶜ
      · rw [indicator_of_mem hy, indicator_of_mem hy]
      · rw [indicator_of_notMem hy, indicator_of_notMem hy, zero_mul]
    have h3 : ∫ y in (J '' tsupport (φ : ℂ → ℝ))ᶜ, q y * q y = 0 := by
      rw [← integral_indicator hO.measurableSet, ← h2]; exact h1
    have hi : Integrable fun y => q y * q y := (hqc.mul hqc).integrable_of_hasCompactSupport (conf_J.push φ).hasCompactSupport.mul_left
    have h4 := (setIntegral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun y => mul_self_nonneg _) hi.integrableOn).1 h3
    have h5 : EqOn (fun y => q y * q y) 0 (J '' tsupport (φ : ℂ → ℝ))ᶜ :=
      Measure.eqOn_open_of_ae_eq h4 hO (hqc.mul hqc).continuousOn continuousOn_const
    exact mul_self_eq_zero.1 (h5 hn)
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨v, hv, rfl⟩ := h hy
    rwa [hJJ]

theorem mvh_exch (k : ℝ) : Mvh (exchangeField k) (fun φ => conf_J.push φ) (fun φ => ∫ z, lift k z * φ z) 1 (fun z => -z⁻¹) (lift k) where
  toMov := mov_exch k
  harmA := lift_harm' k
  summand _ := rfl
  int g φ := conf_J.push_int φ g
  supp _ _ φ h := push_supp φ h
  harm V hV g h := by
    rintro _ ⟨v, hv, rfl⟩
    refine N4_1.harmonicAt_comp (m := g) ?_ (conf_J.hol.analyticAt (QuantumZipper.isOpen_H.mem_nhds (conf_J.maps (hV hv))))
    have e : -(-v⁻¹)⁻¹ = v := by rw [inv_neg, neg_neg, inv_inv]
    show InnerProductSpace.HarmonicAt g (-(-v⁻¹)⁻¹)
    rw [e]; exact h v hv

theorem pieces_exch {k : ℝ} {A : Set ℂ} (hA : IsOpen A) (hAH : A ⊆ H) {M : HField} (hM : poissonPieces k A M) :
    poissonPieces k ((fun z => -z⁻¹) '' A) (exchangeField k M) := by
  refine (mvh_exch k).pieces_move (k := k) (k' := k) (fun V f α b hVH hV h1 h2 h3 => ?_) hA hAH hM
  have hg : ∀ v ∈ H, exchange (pt v) = pt (-v⁻¹) := fun v hv => N6_3.exchange_pt (ne_zero_of_H hv)
  have h4 := ext_chart conf_J hg N6_3.iso_exchange.continuous.continuousOn h1 hVH hV
  have h5 := coord_comp hg h1 hVH
  have hF := conf_of_ext h1
  have hFH : ∀ w ∈ H, localCoord f w ∈ H := fun w hw => hVH (hF.2.mapsTo hw)
  refine ⟨exchange ∘ f, fun w => α w - 2 * (localCoord f w).arg, b.withHeight (period k / 2), h4, ⟨?_, fun w hw => ?_⟩, valid_height h3 _,
    fun u u' h6 h7 w hw => ?_⟩
  · refine h2.1.sub (continuousOn_const.mul fun w hw => ?_)
    exact ((Complex.continuousAt_arg (Or.inr (show (localCoord f w).im ≠ 0 from ne_of_gt (hFH w hw)))).comp_continuousWithinAt
      (hF.1.continuousOn w hw))
  · have h8 : localCoord (exchange ∘ f) =ᶠ[𝓝 w] fun w => -(localCoord f w)⁻¹ := eventuallyEq_of_mem (QuantumZipper.isOpen_H.mem_nhds hw) h5
    have h9 := (hF.1.differentiableAt (QuantumZipper.isOpen_H.mem_nhds hw)).hasDerivAt
    have hne : localCoord f w ≠ 0 := ne_zero_of_H (hFH w hw)
    have h10 : HasDerivAt (fun w => -(localCoord f w)⁻¹) (deriv (localCoord f) w * ((localCoord f w)⁻¹ * (localCoord f w)⁻¹)) w := by
      refine (h9.fun_inv hne).fun_neg.congr_deriv ?_
      rw [neg_div, neg_neg, div_eq_mul_inv, sq, mul_inv]
    rw [h8.deriv_eq, h10.deriv]
    have h11 : ArgOf (-(localCoord f w).arg) (localCoord f w)⁻¹ := N27_1Fin.argOf_inv' (N27_1Fin.argOf_arg hne)
    have := N27_3Fin.argOf_mul (h2.2 w hw) (N27_3Fin.argOf_mul h11 h11)
    rwa [show α w + (-(localCoord f w).arg + -(localCoord f w).arg) = α w - 2 * (localCoord f w).arg by ring] at this
  · have h8 := h6 _ (hF.2.mapsTo hw)
    rw [mean_height h3 _ hw, h5 hw, Function.comp_apply, h8, lift_J k (hFH w hw)]
    show _ - chi k * (α w - 2 * (localCoord f w).arg) = b.mean w + period k / 2
    rw [← h7 w hw]
    unfold lift; ring

end IGBlueprint.Lib.N43_5Fin
