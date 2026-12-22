import IGBlueprint.Lib.N42_2_Carry
import IGBlueprint.Lib.N42_2_Move
import IGBlueprint.Lib.N5_2PocketField

/-! Node 42.2, the moved word: the law of the recentred field in the outer coordinates. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N42_2

open IGBlueprint IGBlueprint.Lib

/-- The wall data of a word is piecewise constant off its breaks. -/
theorem wallData_valid422 (k : ℝ) (w : Word) : (w.wallData k).valid := by
  intro y hy
  refine N5_2.wordSteps_valid k w y fun h => hy ?_
  change y ∈ InteractingSLE.Sec5.Cond44Ref.forceJumpFinset w.xL w.xR at h
  show y ∈ w.breaks
  unfold InteractingSLE.Sec5.Cond44Ref.forceJumpFinset at h
  unfold Word.breaks
  rcases Finset.mem_insert.1 h with h | h
  · exact Finset.mem_insert.2 (Or.inl h)
  refine Finset.mem_insert.2 (Or.inr (List.mem_toFinset.2 (List.mem_map.2 ?_)))
  rcases Finset.mem_union.1 h with h | h
  · obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h
    exact ⟨w.left.get i, List.mem_append_left _ (List.get_mem _ _), hi⟩
  · obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h
    exact ⟨w.right.get i, List.mem_append_right _ (List.get_mem _ _), hi⟩

/-- Exchanging the banks keeps wall data piecewise constant. -/
theorem exchange_valid422 (b : Steps) (c : ℝ) (hb : b.valid) : (b.exchangeBanks c).valid := by
  intro y hy
  have hy' : y ∉ insert (0 : ℝ) (b.changes.image fun x => -x⁻¹) := hy
  rw [Finset.mem_insert, not_or] at hy'
  obtain ⟨hy0, hyi⟩ := hy'
  have hm : -y⁻¹ ∉ b.changes := fun h =>
    hyi (Finset.mem_image.2 ⟨-y⁻¹, h, by rw [inv_neg, inv_inv, neg_neg]⟩)
  have hc : Tendsto (fun z : ℝ => -z⁻¹) (𝓝 y) (𝓝 (-y⁻¹)) := (continuousAt_inv₀ hy0).neg
  have hs : ∀ᶠ z in 𝓝 y, (z < 0 ↔ y < 0) := by
    rcases lt_or_gt_of_ne hy0 with h | h
    · filter_upwards [Iio_mem_nhds h] with z hz
      exact iff_of_true hz h
    · filter_upwards [Ioi_mem_nhds h] with z hz
      exact iff_of_false (not_lt.2 (le_of_lt hz)) (not_lt.2 h.le)
  filter_upwards [hc.eventually (hb _ hm), hs] with z hz hs'
  show -b.value (-z⁻¹) + (if z < 0 then -c else c) = -b.value (-y⁻¹) + (if y < 0 then -c else c)
  simp only [hz, hs']

/-- Exchanging the two ends twice gives back the field. -/
theorem turn_turn422 (h : HField) : N7_1F.turn (N7_1F.turn h) = h := by
  have hd : DifferentiableOn ℂ N7_1F.J (points hWin) := N7_1F.differentiableOn_J
  have hi : InjOn N7_1F.J (points hWin) := N7_1F.injOn_J
  have hm : MapsTo N7_1F.J (points hWin) (points hWin) := N7_1F.mapsTo_J
  have hb0 : ContinuousOn (fun _ : ℂ => (0 : ℝ)) (points hWin) := continuousOn_const
  obtain ⟨P, hPs, hP, -, hPj⟩ := N4_6FieldCompose.pullAdd_rule hd hi hm hb0
  have ht : ∀ (g : HField) (φ : HTest), N7_1F.turn g φ = -(g (P φ)) := fun g φ => by
    show pullAdd hWin N7_1F.J (fun _ => 0) (-g) φ = _
    rw [hP]
    simp
  have hder : ∀ w : ℂ, w ≠ 0 → deriv N7_1F.J w = (w ^ 2)⁻¹ := fun w hw => by
    have h' : HasDerivAt N7_1F.J (-(-(w ^ 2)⁻¹)) w := (hasDerivAt_inv hw).neg
    rw [h'.deriv, neg_neg]
  have hPP : ∀ φ : HTest, P (P φ) = φ := by
    intro φ
    ext z
    by_cases hz : z ∈ points hWin
    · have hz0 : z ≠ 0 := N7_1F.ne_zero_of_mem hz
      have hJz : N7_1F.J z ∈ points hWin := hm hz
      have h1 := hPj (P φ) (N7_1F.J z) hJz
      rw [N7_1F.J_J hz0] at h1
      have h2 := hPj φ z hz
      have hsq : N7_1F.J z ^ 2 = (z ^ 2)⁻¹ := by
        show (-z⁻¹) ^ 2 = (z ^ 2)⁻¹
        rw [neg_sq, inv_pow]
      have hJ : ‖deriv N7_1F.J (N7_1F.J z)‖ * ‖deriv N7_1F.J z‖ = 1 := by
        rw [hder _ (N7_1F.ne_zero_of_mem hJz), hder _ hz0, hsq, inv_inv, norm_inv]
        exact mul_inv_cancel₀ (norm_ne_zero_iff.2 (pow_ne_zero 2 hz0))
      calc P (P φ) z = P (P φ) z
            * (‖deriv N7_1F.J (N7_1F.J z)‖ * ‖deriv N7_1F.J z‖) ^ 2 := by rw [hJ]; ring
        _ = (P (P φ) z * ‖deriv N7_1F.J (N7_1F.J z)‖ ^ 2) * ‖deriv N7_1F.J z‖ ^ 2 := by ring
        _ = φ z := by rw [h1, h2]
    · have hnot : z ∉ N7_1F.J '' points hWin := fun ⟨y, hy, e⟩ => hz (e ▸ hm hy)
      rw [image_eq_zero_of_notMem_tsupport (fun h' => hnot (hPs (P φ) h')),
        image_eq_zero_of_notMem_tsupport (fun h' => hz (φ.tsupport_subset h'))]
  refine ContinuousLinearMap.ext fun φ => ?_
  refine (ht (N7_1F.turn h) φ).trans ?_
  have e := ht h (P φ)
  rw [hPP] at e
  exact (congrArg Neg.neg e).trans (neg_neg _)

/-- The inverted angle mean is its negative. -/
theorem angleMean_J (k : ℝ) {z : ℂ} (hz : z ∈ QuantumZipper.H) :
    angleMean k 0 (N7_1F.J z) = -angleMean k 0 z := by
  have him : 0 < z.im := hz
  have hne : z.arg ≠ π := fun h => by
    have := (Complex.arg_eq_pi_iff.1 h).2
    linarith
  have h1 : z⁻¹.im < 0 := by
    rw [Complex.inv_im]
    refine div_neg_of_neg_of_pos (neg_neg_of_pos him) (Complex.normSq_pos.2 ?_)
    rintro rfl
    simp at him
  have h2 : (-z⁻¹).arg = π - z.arg := by
    rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg h1, Complex.arg_inv, if_neg hne]
    ring
  show angleMean k 0 (-z⁻¹) = -angleMean k 0 z
  simp only [angleMean, h2, zero_mul, add_zero]
  ring

/-- Recentring undoes the signed reading. -/
theorem centered_signed422 (k : ℝ) (h : HField) : centeredOut k (signedIn k h) = h := by
  have hd : DifferentiableOn ℂ N7_1F.J (points hWin) := N7_1F.differentiableOn_J
  have hi : InjOn N7_1F.J (points hWin) := N7_1F.injOn_J
  have hm : MapsTo N7_1F.J (points hWin) (points hWin) := N7_1F.mapsTo_J
  have ha : ContinuousOn (angleMean k 0) (points hWin) := continuousOn_angle k 0
  have haloc : LocallyIntegrableOn (angleMean k 0) (points hWin) :=
    ha.locallyIntegrableOn QuantumZipper.isOpen_H.measurableSet
  have hc : ContinuousOn (fun z : ℂ => chi k * (2 * z.arg - π)) (points hWin) := by
    refine (ha.neg).congr fun z _ => ?_
    simp [angleMean]
    ring
  have hb0 : ContinuousOn (fun _ : ℂ => (0 : ℝ)) (points hWin) := continuousOn_const
  obtain ⟨P, hPs, hP, hPa, hPj⟩ := N4_6FieldCompose.pullAdd_rule hd hi hm hb0
  obtain ⟨Q, hQs, hQ, -, hQj⟩ := N4_6FieldCompose.pullAdd_rule hd hi hm hc
  have ht : ∀ (g : HField) (φ : HTest), N7_1F.turn g φ = -(g (P φ)) := fun g φ => by
    show pullAdd hWin N7_1F.J (fun _ => 0) (-g) φ = _
    rw [hP]
    simp
  have he : ∀ φ : HTest, Q φ = P φ := by
    intro φ
    ext y
    by_cases hy : y ∈ N7_1F.J '' points hWin
    · obtain ⟨z, hz, rfl⟩ := hy
      have hne : deriv N7_1F.J z ≠ 0 := N7_1F.deriv_J_ne (N7_1F.ne_zero_of_mem hz)
      exact mul_right_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.2 hne))
        ((hQj φ z hz).trans (hPj φ z hz).symm)
    · rw [image_eq_zero_of_notMem_tsupport (fun h' => hy (hQs φ h')),
        image_eq_zero_of_notMem_tsupport (fun h' => hy (hPs φ h'))]
  have hsig : ∀ (g : HField) (ψ : HTest),
      signedIn k g ψ = N7_1F.turn g ψ + ∫ z, angleMean k 0 z * ψ z := fun g ψ => by
    have := signed_apply k 0 g ψ
    rwa [show shift g (-(0 : ℝ) * chi k) = g by
      rw [show -(0 : ℝ) * chi k = 0 by ring]
      exact N25_2Pin.shift_zero g] at this
  have hcen : ∀ (g : HField) (φ : HTest),
      centeredOut k g φ = N7_1F.turn g φ - ∫ z, angleMean k 0 z * φ z := fun g φ => by
    show pullAdd hWin N7_1F.J (fun z => chi k * (2 * z.arg - π)) (-g) φ = _
    rw [hQ, he, ht, ← sub_neg_eq_add, ← integral_neg]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [angleMean]
    ring
  refine ContinuousLinearMap.ext fun φ => ?_
  have hint : ∫ y, angleMean k 0 y * P φ y = -∫ z, angleMean k 0 z * φ z := by
    rw [hPa, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ points hWin
    · show angleMean k 0 (N7_1F.J z) * φ z = -(angleMean k 0 z * φ z)
      rw [angleMean_J k hz]
      ring
    · have h0 : φ z = 0 := image_eq_zero_of_notMem_tsupport fun h' => hz (φ.tsupport_subset h')
      simp [h0]
  have h2 : N7_1F.turn (signedIn k h) φ = h φ + ∫ z, angleMean k 0 z * φ z := by
    have e : N7_1F.turn h (P φ) = -(h φ) := by
      have := congrArg (fun F : HField => F φ) (turn_turn422 h)
      rw [ht] at this
      rw [← this, neg_neg]
    rw [ht, hsig, e, hint]
    ring
  refine (hcen (signedIn k h) φ).trans ?_
  exact (congrArg (fun t => t - ∫ z, angleMean k 0 z * φ z) h2).trans (add_sub_cancel_right _ _)

theorem measurable_centeredOut (k : ℝ) : Measurable (centeredOut k) := by
  have hd : DifferentiableOn ℂ N7_1F.J (points hWin) := N7_1F.differentiableOn_J
  have hi : InjOn N7_1F.J (points hWin) := N7_1F.injOn_J
  have hm : MapsTo N7_1F.J (points hWin) (points hWin) := N7_1F.mapsTo_J
  have hc : ContinuousOn (fun z : ℂ => chi k * (2 * z.arg - π)) (points hWin) := by
    refine ((continuousOn_angle k 0).neg).congr fun z _ => ?_
    simp [angleMean]
    ring
  obtain ⟨Q, -, hQ, -, -⟩ := N4_6FieldCompose.pullAdd_rule hd hi hm hc
  refine N25_2.measurable_fld_iff.2 fun φ => ?_
  have e : (fun g : HField => centeredOut k g φ)
      = fun g => -(g (Q φ)) + ∫ z, chi k * (2 * z.arg - π) * φ z := by
    funext g
    show pullAdd hWin N7_1F.J (fun z => chi k * (2 * z.arg - π)) (-g) φ = _
    rw [hQ]
    rfl
  rw [e]
  exact (N25_2.measurable_eval (Q φ)).neg.add measurable_const

/-- Second step of the move: recentring gives the law of the outer wall data. -/
theorem move422_centered (K : ℝ) (w : Word) (hK : 4 < K) (hw : w.legal) :
    HasLawOn (w.field K) (centeredOut (dual K)) (w.outerSteps K).law := by
  have hv : (w.outerSteps K).valid := exchange_valid422 _ _ (wallData_valid422 K w)
  have hs := signed_steps K hK w (w.outerSteps K) ⟨hw, hv, fun y _ _ => rfl⟩
  refine ⟨(measurable_centeredOut (dual K)).aemeasurable, ?_⟩
  rw [← hs.2, AEMeasurable.map_map_of_aemeasurable
    (measurable_centeredOut (dual K)).aemeasurable hs.1]
  have e : centeredOut (dual K) ∘ signedIn (dual K) = id :=
    funext fun g => centered_signed422 (dual K) g
  rw [e, Measure.map_id]

end IGBlueprint.Lib.N42_2
