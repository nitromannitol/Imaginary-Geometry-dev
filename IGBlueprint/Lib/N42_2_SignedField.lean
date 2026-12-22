import IGBlueprint.S42FirstData
import IGBlueprint.Targets
import IGBlueprint.Lib.N7_1Field
import IGBlueprint.Lib.N42_1WordField
import IGBlueprint.Lib.N27_1TotalField
import IGBlueprint.Lib.N4_1Mk
import InteractingSLE.Spec.Supplement.HullDetGen

/-! Node 42.2: the signed field of the new tip and its chord. -/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N42_2
open IGBlueprint IGBlueprint.Lib
open InteractingSLE (IsBoundedHarmonicExtension IsGFFWithBoundaryData)
open LQGMetric (IsZBGFFProcess)

def Signed422 (K : ℝ) :=
  ∀ w : Word, ∀ θ : ℝ, w.ordered →
    let k := dual K
    let v := ((w.wallData k).withHeight (-θ*chi k)).innerWord K
    let Y := fun h => signedIn k (shift h (-θ*chi k))
    v.legal → HasLawOn (w.field k) (fun h => (jointGraph ((K,v),Y h),Y h)) (paired K v)

/-- The mean added by the two inversions. -/
noncomputable def angleMean (k θ : ℝ) (z : ℂ) : ℝ := chi k * (π - 2 * z.arg) + θ * chi k

theorem angleMean_eq (k θ : ℝ) : angleMean k θ = fun z =>
    (θ * chi k - chi k * π) + (2 * chi k * π) * InteractingSLE.Impl.jumpExt 0 z := by
  funext z
  rw [InteractingSLE.Impl.jumpExt_eq]
  have hπ : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  simp only [angleMean, Complex.ofReal_zero, sub_zero]
  field_simp
  ring

theorem harmonic_angle (k θ : ℝ) :
    InnerProductSpace.HarmonicOnNhd (angleMean k θ) QuantumZipper.H := by
  rw [angleMean_eq]
  exact (InnerProductSpace.harmonicOnNhd_const _).add
    (InteractingSLE.Impl.harmonicOnNhd_const_mul _ (InteractingSLE.Impl.harmonicOnNhd_jumpExt 0))

theorem abs_angle_le (k θ : ℝ) {z : ℂ} (hz : z ∈ QuantumZipper.H) :
    |angleMean k θ z| ≤ |θ * chi k - chi k * π| + |2 * chi k * π| := by
  rw [angleMean_eq]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left (InteractingSLE.Impl.abs_jumpExt_le 0 hz)
    (abs_nonneg _)).trans_eq (mul_one _)

theorem tendsto_angle (k θ : ℝ) {x : ℝ} (hx : x ≠ 0) :
    Tendsto (angleMean k θ) (𝓝[QuantumZipper.H] (x : ℂ))
      (𝓝 (θ * chi k + (if x < 0 then -(π * chi k) else π * chi k))) := by
  rw [angleMean_eq]
  have h := InteractingSLE.Impl.tendsto_jumpExt (b := 0) (t := x) (Ne.symm hx)
  have h' := (tendsto_const_nhds (x := θ * chi k - chi k * π)).add (h.const_mul (2 * chi k * π))
  refine h'.trans (le_of_eq (congrArg 𝓝 ?_))
  rcases lt_or_gt_of_ne hx with hx' | hx'
  · rw [if_neg (not_le.2 hx'), if_pos hx']; ring
  · rw [if_pos hx'.le, if_neg (not_lt.2 hx'.le)]; ring

theorem continuousOn_angle (k θ : ℝ) : ContinuousOn (angleMean k θ) QuantumZipper.H :=
  fun z hz => ((harmonic_angle k θ) z hz).1.continuousAt.continuousWithinAt

/-- The signed field of the shifted field is the inverted field plus the angle mean. -/
theorem signed_apply (k θ : ℝ) (h : HField) (φ : HTest) :
    signedIn k (shift h (-θ * chi k)) φ =
      N7_1F.turn h φ + ∫ z, angleMean k θ z * φ z := by
  have hd : DifferentiableOn ℂ N7_1F.J (points hWin) := N7_1F.differentiableOn_J
  have hi : InjOn N7_1F.J (points hWin) := N7_1F.injOn_J
  have hm : MapsTo N7_1F.J (points hWin) (points hWin) := N7_1F.mapsTo_J
  have hb : ContinuousOn (fun z : ℂ => chi k * (π - 2 * z.arg)) (points hWin) := by
    refine (continuousOn_angle k 0).congr fun z _ => ?_
    simp [angleMean]
  have hc : ∀ c : ℝ, LocallyIntegrableOn (fun _ : ℂ => c) (points hWin) := fun c =>
    continuousOn_const.locallyIntegrableOn QuantumZipper.isOpen_H.measurableSet
  have hneg : -(shift h (-θ * chi k)) = -h + regular hWin (fun _ => θ * chi k) := by
    refine ContinuousLinearMap.ext fun ψ => ?_
    show -(h ψ + regular hWin (fun _ => -θ * chi k) ψ) = -h ψ + regular hWin (fun _ => θ * chi k) ψ
    rw [N25_2.regular_apply (hc _), N25_2.regular_apply (hc _), neg_add, ← integral_neg]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    ring
  have e1 : signedIn k (shift h (-θ * chi k)) =
      pullAdd hWin N7_1F.J (angleMean k θ) (-h) := by
    show pullAdd hWin N7_1F.J (fun z => chi k * (π - 2 * z.arg)) (-(shift h (-θ * chi k))) = _
    rw [hneg]
    exact N27_1.TotalField.pullAdd_add_regular hd hi hm hb continuousOn_const (hc _) (-h)
  have hb0 : ContinuousOn (fun _ : ℂ => (0 : ℝ)) (points hWin) := continuousOn_const
  have ha : ContinuousOn (angleMean k θ) (points hWin) := continuousOn_angle k θ
  obtain ⟨P, hPs, hP, -, hPj⟩ := N4_6FieldCompose.pullAdd_rule hd hi hm hb0
  obtain ⟨Q, hQs, hQ, -, hQj⟩ := N4_6FieldCompose.pullAdd_rule hd hi hm ha
  have he : Q φ = P φ := by
    ext y
    by_cases hy : y ∈ N7_1F.J '' points hWin
    · obtain ⟨z, hz, rfl⟩ := hy
      have hne : deriv N7_1F.J z ≠ 0 := N7_1F.deriv_J_ne (N7_1F.ne_zero_of_mem hz)
      exact mul_right_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.2 hne))
        ((hQj φ z hz).trans (hPj φ z hz).symm)
    · rw [image_eq_zero_of_notMem_tsupport (fun h' => hy (hQs φ h')),
        image_eq_zero_of_notMem_tsupport (fun h' => hy (hPs φ h'))]
  rw [e1, show N7_1F.turn h = pullAdd hWin N7_1F.J (fun _ => 0) (-h) from rfl, hQ, hP, he]
  simp

/-- The signed field has the law of the field of the inner word. -/
theorem signed_law (K : ℝ) (hK : 4 < K) (w : Word) (θ : ℝ) (hw : w.ordered) :
    let k := dual K
    let v := ((w.wallData k).withHeight (-θ*chi k)).innerWord K
    let Y := fun h => signedIn k (shift h (-θ*chi k))
    Measurable Y ∧ (w.field k).map Y = v.field K := by
  intro k v Y
  have hK0 : 0 < K := by linarith
  have hk0 : 0 < k := by
    show 0 < dual K
    unfold dual
    positivity
  haveI := N7_1F.isProb_word k w
  have hturn := N7_1F.gff_check k w hw
  have hangle : ContinuousOn (angleMean k θ) (points hWin) := continuousOn_angle k θ
  have haloc : LocallyIntegrableOn (angleMean k θ) (points hWin) :=
    hangle.locallyIntegrableOn QuantumZipper.isOpen_H.measurableSet
  have hYe : Y = fun h => N7_1F.turn h + regular hWin (angleMean k θ) := by
    funext h
    refine ContinuousLinearMap.ext fun φ => ?_
    show signedIn k (shift h (-θ * chi k)) φ =
      N7_1F.turn h φ + regular hWin (angleMean k θ) φ
    rw [signed_apply, N25_2.regular_apply haloc]
  have hY : Measurable Y := by
    rw [N25_2.measurable_fld_iff]
    intro φ
    rw [hYe]
    exact ((N25_2.measurable_eval φ).comp N7_1F.measurable_turn).add measurable_const
  refine ⟨hY, ?_⟩
  set b : Steps := (w.wallData k).withHeight (-θ*chi k) with hbdef
  set b' : Steps := b.exchangeBanks (π * chi (dual K)) with hb'def
  have hwd : w.wallData k = N7_1H.stepsOf k w := by
    have hbr : w.breaks = N7_1H.marksF w := by
      simp [Word.breaks, N7_1H.marksF, List.toFinset_append]
    show (⟨w.heights k, w.breaks⟩ : Steps) = ⟨w.heights k, N7_1H.marksF w⟩
    rw [hbr]
  have hwv : (w.wallData k).valid := hwd ▸ N7_1H.stepsOf_valid k w
  have hmem : ∀ y : ℝ, y ∉ b'.changes → y ≠ 0 ∧ -y⁻¹ ∉ w.breaks := by
    intro y hy
    have hy' : y ∉ insert 0 (w.breaks.image fun x => -x⁻¹) := hy
    rw [Finset.mem_insert, not_or] at hy'
    refine ⟨hy'.1, fun h => hy'.2 (Finset.mem_image.2 ⟨-y⁻¹, h, ?_⟩)⟩
    rw [inv_neg, neg_neg, inv_inv]
  have hb' : b'.valid := by
    intro y hy
    obtain ⟨hy0, hyb⟩ := hmem y hy
    have h1 : ∀ᶠ t in 𝓝 (-y⁻¹), w.heights k t = w.heights k (-y⁻¹) := hwv (-y⁻¹) hyb
    have h2 : Tendsto (fun z : ℝ => -z⁻¹) (𝓝 y) (𝓝 (-y⁻¹)) := (tendsto_inv₀ hy0).neg
    have h3 : ∀ᶠ z in 𝓝 y, (z < 0 ↔ y < 0) := by
      rcases lt_or_gt_of_ne hy0 with h | h
      · filter_upwards [Iio_mem_nhds h] with z hz using iff_of_true hz h
      · filter_upwards [Ioi_mem_nhds h] with z hz using
          iff_of_false (not_lt.2 (le_of_lt hz)) (not_lt.2 h.le)
    filter_upwards [h2.eventually h1, h3] with z hz hs
    show -(w.heights k (-z⁻¹) + -θ * chi k) + _ = -(w.heights k (-y⁻¹) + -θ * chi k) + _
    rw [hz]
    simp only [hs]
  have hu : IsBoundedHarmonicExtension b'.value (b'.changes : Set ℝ)
      (fun z => -(w.mean k (N7_1F.J z)) + angleMean k θ z) := by
    obtain ⟨h1, ⟨C, h2⟩, h3⟩ := N7_1F.ext_check k w hw
    refine ⟨h1.add (harmonic_angle k θ),
      ⟨C + (|θ * chi k - chi k * π| + |2 * chi k * π|), fun z hz =>
        (abs_add_le _ _).trans (add_le_add (h2 z hz) (abs_angle_le k θ hz))⟩, fun x hx => ?_⟩
    obtain ⟨hx0, hxb⟩ := hmem x hx
    have hxm : x ∉ w.check.marks := by
      intro hm
      rw [N7_1H.mem_marks] at hm
      have key : ∀ s : Side, ∀ m ∈ w.checkSide s, m.1 = x → False := by
        intro s m hm' he
        unfold Word.checkSide at hm'
        rcases List.mem_cons.1 hm' with rfl | hm'
        · exact hx0 he.symm
        · obtain ⟨m', hm'', rfl⟩ := List.mem_map.1 hm'
          rw [List.mem_reverse, List.mem_filter] at hm''
          apply hxb
          have h4 : -x⁻¹ = m'.1 := by
            rw [← he]
            simp [inv_neg, inv_inv]
          rw [h4]
          unfold Word.breaks
          refine Finset.mem_insert_of_mem (List.mem_toFinset.2 (List.mem_map.2 ⟨m', ?_, rfl⟩))
          have h5 := hm''.1
          cases s
          · exact List.mem_append_left _ h5
          · exact List.mem_append_right _ h5
      rcases hm with h | ⟨m, hm, he⟩ | ⟨m, hm, he⟩
      · exact hx0 h
      · exact key _ m hm he
      · exact key _ m hm he
    have h4 := (h3 x hxm).add (tendsto_angle k θ hx0)
    refine h4.trans (le_of_eq (congrArg 𝓝 ?_))
    rw [N7_1H.heights_check w hw k hx0]
    show _ = -(w.heights k (-x⁻¹) + -θ * chi k) +
      (if x < 0 then -(π * chi (dual K)) else π * chi (dual K))
    show -w.heights k (-x⁻¹) + (θ * chi k + (if x < 0 then -(π * chi k) else π * chi k)) =
      -(w.heights k (-x⁻¹) + -θ * chi k) + (if x < 0 then -(π * chi k) else π * chi k)
    ring
  have hF : ((b'.changes : Set ℝ)).Finite := b'.changes.finite_toSet
  have hYb : IsGFFWithBoundaryData (w.field k) Y b'.value (b'.changes : Set ℝ) := by
    refine ⟨hY, fun u₀ hu₀ => ?_⟩
    have he : EqOn u₀ (fun z => -(w.mean k (N7_1F.J z)) + angleMean k θ z) QuantumZipper.H :=
      InteractingSLE.Impl.eqOn_of_isBoundedHarmonicExtension hF hu hu₀
    have h1 := hturn.2 (fun z => -(w.mean k (N7_1F.J z))) (N7_1F.ext_check k w hw)
    have hw₀ : ContinuousOn (fun z => -(w.mean k (N7_1F.J z))) (points hWin) := fun z hz =>
      ((N7_1F.ext_check k w hw).1 z hz).1.continuousAt.continuousWithinAt
    have key : (fun (φ : HTest) (h : HField) => Y h φ - ∫ z, u₀ z * φ z) =
        fun φ h => N7_1F.turn h φ - ∫ z, -(w.mean k (N7_1F.J z)) * φ z := by
      funext φ h
      have hint : ∫ z, u₀ z * φ z =
          (∫ z, -(w.mean k (N7_1F.J z)) * φ z) + ∫ z, angleMean k θ z * φ z := by
        rw [N7_1F.integral_congr_H he φ, ← integral_add (N25_2.integrable_mul_test hw₀ φ)
          (N25_2.integrable_mul_test hangle φ)]
        exact integral_congr_ae (Eventually.of_forall fun z => add_mul _ _ _)
      rw [show Y h φ = N7_1F.turn h φ + ∫ z, angleMean k θ z * φ z from signed_apply k θ h φ,
        hint]
      ring
    rw [key]
    exact h1
  have hid := N42_1WordField.gffLaw_boundary hF (N42_1WordField.steps_mean_spec hb')
  have h1 : (w.field k).map Y = b'.law.map id :=
    InteractingSLE.Exist.map_eq_of_isGFFWithBoundaryData hYb hid
      (N42_1WordField.steps_mean_spec hb')
  have h2 := N42_1WordField.word_flow_field_law hb' hK0 0 0
  have h3 : InteractingSLE.Exist.flowField 0 (0 * chi K) = id :=
    funext fun g => InteractingSLE.Supp8.HullDetGen.flowField_zero_zero_mul _ g
  rw [h3] at h2
  rw [h1, h2]
  rfl

theorem signed422 (K : ℝ) (hK : 4 < K) (w : Word) (θ : ℝ) (hw : w.ordered)
    (hv : (((w.wallData (dual K)).withHeight (-θ*chi (dual K))).innerWord K).legal)
    (hg : ∀ v : Word, v.ordered → FieldGraph K v (fun h => jointGraph ((K,v),h))) :
    let k := dual K
    let v := ((w.wallData k).withHeight (-θ*chi k)).innerWord K
    let Y := fun h => signedIn k (shift h (-θ*chi k))
    HasLawOn (w.field k) (fun h => (jointGraph ((K,v),Y h),Y h)) (paired K v) := by
  intro k v Y
  have hK0 : 0 < K := by linarith
  obtain ⟨hY, hlaw⟩ := signed_law K hK w θ hw
  have hvo : v.ordered := hv.1
  obtain ⟨hG, hae⟩ := hg v hvo
  set G : HField → Curve := fun h => jointGraph ((K,v),h) with hGdef
  have hpair : Measurable fun y : HField => (G y, y) := hG.prodMk measurable_id
  have hF : Measurable fun h => (G (Y h), Y h) := hpair.comp hY
  refine ⟨hF.aemeasurable, ?_⟩
  calc (w.field k).map (fun h => (G (Y h), Y h))
      = ((w.field k).map Y).map (fun y => (G y, y)) := (Measure.map_map hpair hY).symm
    _ = ((paired K v).map Prod.snd).map (fun y => (G y, y)) := by
        rw [N4_1.paired_snd' hK0 hvo, ← hlaw]
    _ = (paired K v).map (fun p => (G p.2, p.2)) := by
        rw [Measure.map_map hpair measurable_snd]; rfl
    _ = (paired K v).map id := Measure.map_congr (by
        filter_upwards [hae] with p hp
        exact Prod.ext hp rfl)
    _ = paired K v := Measure.map_id

end IGBlueprint.Lib.N42_2
