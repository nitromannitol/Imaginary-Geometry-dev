import IGBlueprint.S42FirstData
import IGBlueprint.Lib.N42_2_Avoid
import IGBlueprint.Lib.N42_2_Permits
import IGBlueprint.Lib.N42_2_SignedField
import IGBlueprint.Lib.N4_1Meas
import IGBlueprint.Lib.N5_4GraphLaw
import IGBlueprint.Lib.N7_4WallCode
import IGBlueprint.Lib.N25_2Pin

/-! Node 42.2: carrying the kernel statement to a field with the law of the wall data. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N42_2

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N7_1F
open InteractingSLE (IsBoundedHarmonicExtension IsGFFWithBoundaryData)
open LQGMetric (IsZBGFFProcess)

/-- The older path, read from the signed field. -/
def old422 (K : ℝ) (v : Word) (h : HField) :=
  (graphPath K v (signedIn (dual K) h)).map exchange

/-- The comparison of the initial parts with the older path. -/
def Compare422 (K : ℝ) (v : Word) (b : Steps) (u : BoundaryPlan) :=
  ∀ᵐ h ∂P422 K b u,
    ∀ t ∈ Ico (0 : ℝ) 1,
      ((D422 K (C422 K b u h)).part 0 t).Prefix (old422 K v h)

/-- The turned field of a field with mean `m` has the turned mean. -/
theorem turn_gff {m : ℂ → ℝ} {P : Measure HField}
    (hG : IsZBGFFProcess hWin (N4_5J.offProc hWin m) P) :
    IsZBGFFProcess hWin (fun φ f => turn f φ - ∫ z, -(m (J z)) * φ z) P := by
  have hdU : cJ.dom ≤ hWin := cJ_conformal.dom_le
  have hsplit : IsOpen ((hWin : Set ℂ) \ cJ.dom) := by
    rw [cJ_dom]
    show IsOpen (QuantumZipper.H \ QuantumZipper.H)
    rw [diff_self]
    exact isOpen_empty
  have hP := InteractingSLE.Sec7.StripSysField.isZBGFFProcess_neg
    (N4_5J.zbgff_pull cJ_conformal hdU hsplit hG)
  have key : ∀ (φ : HTest) (f : HField), turn f φ - ∫ z, -(m (J z)) * φ z =
      -N4_5J.offProc hWin m (N4_5J.ztest cJ_conformal hWin φ) f := by
    intro φ f
    rw [turn, g_zero, N4_5J.pull_apply cJ_conformal injOn_J continuousOn_const hdU le_rfl 0
      (fun z => -m z) (-f) φ, N4_5J.offProc, N4_5J.offProc, N4_5J.pmean]
    have e1 : (-f) (InteractingSLE.GFF.testIncl hWin hWin (N4_5J.ztest cJ_conformal hWin φ)) =
        -f (InteractingSLE.GFF.testIncl hWin hWin (N4_5J.ztest cJ_conformal hWin φ)) := rfl
    have e2 : ∫ z, -m z * (N4_5J.ztest cJ_conformal hWin φ) z =
        -∫ z, m z * (N4_5J.ztest cJ_conformal hWin φ) z := by
      rw [← integral_neg]
      simp only [neg_mul]
    have e3 : ∫ z, -m (J z) * φ z = -∫ z, m (J z) * φ z := by
      rw [← integral_neg]
      simp only [neg_mul]
    rw [e1, e2, e3]
    simp only [zero_mul, sub_zero]
    ring
  have e : (fun φ (f : HField) => turn f φ - ∫ z, -(m (J z)) * φ z) =
      fun φ f => -N4_5J.offProc hWin m (N4_5J.ztest cJ_conformal hWin φ) f := by
    funext φ f
    exact key φ f
  rw [e]
  exact hP

/-- Under fitting wall data, the signed field has the law of the field of the word. -/
theorem signed_steps (K : ℝ) (hK : 4 < K) (v : Word) (b : Steps) (hm : Fits422 K v b) :
    HasLawOn b.law (signedIn (dual K)) (v.field K) := by
  have hK0 : 0 < K := by linarith
  obtain ⟨hv, hb, hfit⟩ := hm
  set k := dual K with hk
  have hbext := N42_1WordField.steps_mean_spec hb
  have hbid := N42_1WordField.gffLaw_boundary b.changes.finite_toSet hbext
  have hG : IsZBGFFProcess hWin (N4_5J.offProc hWin b.mean) b.law := by
    have e : N4_5J.offProc hWin b.mean = fun φ (f : HField) => f φ - ∫ z, b.mean z * φ z := by
      funext φ f
      rw [N4_5J.offProc, testIncl_self]
    rw [e]
    exact hbid.2 b.mean hbext
  have hturn := turn_gff hG
  have hangle : ContinuousOn (angleMean k 0) (points hWin) := continuousOn_angle k 0
  have haloc : LocallyIntegrableOn (angleMean k 0) (points hWin) :=
    hangle.locallyIntegrableOn QuantumZipper.isOpen_H.measurableSet
  have hsh : ∀ h : HField, shift h (-(0 : ℝ) * chi k) = h := fun h => by
    rw [show -(0 : ℝ) * chi k = 0 by ring]
    exact N25_2Pin.shift_zero h
  have happ : ∀ (h : HField) (φ : HTest),
      signedIn k h φ = turn h φ + ∫ z, angleMean k 0 z * φ z := fun h φ => by
    have := signed_apply k 0 h φ
    rwa [hsh] at this
  have hYe : signedIn k = fun h => turn h + regular hWin (angleMean k 0) := by
    funext h
    refine ContinuousLinearMap.ext fun φ => ?_
    show signedIn k h φ = turn h φ + regular hWin (angleMean k 0) φ
    rw [happ, N25_2.regular_apply haloc]
  have hY : Measurable (signedIn k) := by
    rw [N25_2.measurable_fld_iff]
    intro φ
    rw [hYe]
    exact ((N25_2.measurable_eval φ).comp measurable_turn).add measurable_const
  -- the finite set of exceptional real points
  set S : Set ℝ := v.marks ∪ ↑(v.outerSteps K).changes ∪ ↑(b.changes.image (fun y => -y⁻¹)) ∪
    ↑((v.outerSteps K).changes.image (fun y => -y⁻¹)) ∪ {0} with hSdef
  have hSf : S.Finite := by
    rw [hSdef]
    exact ((((N7_1H.finite_marks v).union (Finset.finite_toSet _)).union
      (Finset.finite_toSet _)).union (Finset.finite_toSet _)).union (finite_singleton 0)
  have hw₀ : ContinuousOn (fun z => -(b.mean (J z))) (points hWin) := by
    refine ContinuousOn.neg ?_
    refine ContinuousOn.comp (t := points hWin) (fun z hz =>
      (hbext.1 z hz).1.continuousAt.continuousWithinAt) ?_ mapsTo_J
    exact differentiableOn_J.continuousOn
  have hu : IsBoundedHarmonicExtension (v.heights K) S
      (fun z => -(b.mean (J z)) + angleMean k 0 z) := by
    refine ⟨?_, ?_, fun x hx => ?_⟩
    · have h1 := LQGMetric.harmonicOnNhd_comp_holo QuantumZipper.isOpen_H QuantumZipper.isOpen_H
        hbext.1 differentiableOn_J mapsTo_J
      exact h1.neg.add (harmonic_angle k 0)
    · obtain ⟨C, hC⟩ := hbext.2.1
      refine ⟨C + (|0 * chi k - chi k * π| + |2 * chi k * π|), fun z hz =>
        (abs_add_le _ _).trans (add_le_add ?_ (abs_angle_le k 0 hz))⟩
      rw [abs_neg]
      exact hC _ (J_mem hz)
    · have hx0 : x ≠ 0 := fun h => hx (by simp [hSdef, h])
      have hinv : -(-x⁻¹)⁻¹ = x := by rw [inv_neg, neg_neg, inv_inv]
      have hyb : -x⁻¹ ∉ b.changes := fun h => hx (by
        simp only [hSdef, mem_union, Finset.mem_coe]
        exact Or.inl (Or.inl (Or.inr (Finset.mem_image.2 ⟨_, h, hinv⟩))))
      have hyo : -x⁻¹ ∉ (v.outerSteps K).changes := fun h => hx (by
        simp only [hSdef, mem_union, Finset.mem_coe]
        exact Or.inl (Or.inr (Finset.mem_image.2 ⟨_, h, hinv⟩)))
      have h4 := ((hbext.2.2 (-x⁻¹) hyb).comp (tendsto_J hx0)).neg.add (tendsto_angle k 0 hx0)
      refine h4.trans (le_of_eq (congrArg 𝓝 ?_))
      have hval : b.value (-x⁻¹) = -(v.heights K (-(-x⁻¹)⁻¹)) +
          (if -x⁻¹ < 0 then -(-π * chi (dual K)) else -π * chi (dual K)) :=
        hfit _ hyb hyo
      rw [hval, hinv, ← hk]
      rcases lt_or_gt_of_ne hx0 with h | h
      · have h' : ¬ -x⁻¹ < 0 := not_lt.2 (neg_nonneg.2 (inv_nonpos.2 h.le))
        rw [if_neg h', if_pos h]
        ring
      · have h' : -x⁻¹ < 0 := neg_lt_zero.2 (inv_pos.2 h)
        rw [if_pos h', if_neg (not_lt.2 h.le)]
        ring
  have hYb : IsGFFWithBoundaryData b.law (signedIn k) (v.heights K) S := by
    refine ⟨hY, fun u₀ hu₀ => ?_⟩
    have he : EqOn u₀ (fun z => -(b.mean (J z)) + angleMean k 0 z) QuantumZipper.H :=
      InteractingSLE.Impl.eqOn_of_isBoundedHarmonicExtension hSf hu hu₀
    have key : (fun (φ : HTest) (h : HField) => signedIn k h φ - ∫ z, u₀ z * φ z) =
        fun φ h => turn h φ - ∫ z, -(b.mean (J z)) * φ z := by
      funext φ h
      have hint : ∫ z, u₀ z * φ z =
          (∫ z, -(b.mean (J z)) * φ z) + ∫ z, angleMean k 0 z * φ z := by
        rw [integral_congr_H he φ, ← integral_add (N25_2.integrable_mul_test hw₀ φ)
          (N25_2.integrable_mul_test hangle φ)]
        exact integral_congr_ae (Eventually.of_forall fun z => add_mul _ _ _)
      rw [happ, hint]
      ring
    rw [key]
    exact hturn
  have hmean := N7_1F.mean_spec K v
  have hmS : IsBoundedHarmonicExtension (v.heights K) S (v.mean K) := by
    refine ⟨hmean.1, hmean.2.1, fun x hx => hmean.2.2 x (fun h => hx ?_)⟩
    simp only [hSdef, mem_union, Finset.mem_coe]
    exact Or.inl (Or.inl (Or.inl (Or.inl h)))
  have hid := N42_1WordField.gffLaw_boundary hSf hmS
  have h1 : b.law.map (signedIn k) = (v.field K).map id :=
    InteractingSLE.Exist.map_eq_of_isGFFWithBoundaryData hYb hid hmS
  exact ⟨hY.aemeasurable, h1.trans Measure.map_id⟩

/-- **Node 42.2, carrying.** -/
theorem carry422 (K : ℝ) (v : Word) (b : Steps) (u : BoundaryPlan) (μ : Measure HField)
    (H₀ : HField → HField) (hK : 4 < K) (hm : Fits422 K v b)
    (hh : HasLawOn μ H₀ b.law) (ha : Active422 K b u) (hl : Kernel422 K b u)
    (hd : ∀ᵐ h ∂P422 K b u, Clean422 K (C422 K b u h))
    (hp : Compare422 K v b u) :
    let R := fun h => C422 K b u (H₀ h)
    let P := μ.restrict {h | (R h).insideTip}
    (∀ᵐ h ∂P,
      let p := old422 K v (H₀ h)
      let c := R h
      p.trace ⊆ closure half ∧ c.state.past.trace ⊆ closure half ∧
      (c.tipWord K).legal ∧ Clean422 K c ∧
      ∀ t ∈ Ico (0 : ℝ) 1, ((D422 K c).part 0 t).Prefix p) ∧
    Given P (fun h => ((R h).info,(R h).tipWord K))
      (fun h => ((R h).tipChord K,(R h).tipField K)) (fun z => paired K z.2) := by
  intro R P
  have hK0 : 0 < K := by linarith
  have hv : v.ordered := hm.1.1
  -- the restricted field has the restricted law
  obtain ⟨E', hE'm, hE'⟩ : ∃ E', MeasurableSet E' ∧ E' =ᵐ[b.law] E422 K b u :=
    ⟨toMeasurable b.law (E422 K b u), measurableSet_toMeasurable _ _, ha.1.toMeasurable_ae_eq⟩
  have hpre : H₀ ⁻¹' (E422 K b u) =ᵐ[μ] H₀ ⁻¹' E' := by
    have h0 : ∀ᵐ x ∂μ.map H₀, (x ∈ E422 K b u) = (x ∈ E') := by
      rw [hh.2]
      exact hE'.symm
    exact ae_of_ae_map hh.1 h0
  have hP : P = μ.restrict (H₀ ⁻¹' E') := Measure.restrict_congr_set hpre
  have hmap : P.map H₀ = P422 K b u := by
    rw [hP, ← Measure.restrict_map_of_aemeasurable hh.1 hE'm, hh.2]
    exact Measure.restrict_congr_set hE'
  have hPm : AEMeasurable H₀ P := hh.1.restrict
  have htr : ∀ {φ : HField → Prop}, (∀ᵐ h ∂P422 K b u, φ h) → ∀ᵐ h ∂P, φ (H₀ h) := by
    intro φ hφ
    rw [← hmap] at hφ
    exact ae_of_ae_map hPm hφ
  -- the older path stays in the closed half plane
  have hold : ∀ᵐ h ∂b.law, (old422 K v h).trace ⊆ closure half := by
    have hs := signed_steps K hK v b hm
    have hg := N5_4.hasLawOn_graphPath hK0 hv
    have hc : ∀ᵐ c ∂chordal K v, c.trace ⊆ closure half := by
      have hS : MeasurableSet {c : Curve | c.trace ⊆ closure half} :=
        measurableSet_trace_closed isClosed_closure
      rw [← N4_5ZT.paired_fst hK0 hv]
      exact (ae_map_iff measurable_fst.aemeasurable hS).2
        ((N4_1.ae_paired_geom hK0 hv).mono fun x hx => hx.2)
    have h2 : ∀ᵐ H ∂v.field K, (graphPath K v H).trace ⊆ closure half := by
      rw [← hg.2] at hc
      exact ae_of_ae_map hg.1 hc
    rw [← hs.2] at h2
    filter_upwards [ae_of_ae_map hs.1 h2] with h hh'
    exact N7_4.trace_map_exchange hh'
  have hold' : ∀ᵐ h ∂P422 K b u, (old422 K v h).trace ⊆ closure half :=
    ae_restrict_of_ae hold
  refine ⟨?_, ?_⟩
  · filter_upwards [htr hold', htr ha.2, htr hd, htr hp] with h h1 h2 h3 h4
    exact ⟨h1, h2.2.2.1, h2.2.2.2.2.1, h3, h4⟩
  · obtain ⟨hF, hG, hKm, hpr, heq⟩ := hl
    rw [← hmap] at hF hG
    have hF' := hF.comp_aemeasurable hPm
    have hG' := hG.comp_aemeasurable hPm
    have hFm : (P.map H₀).map (fun h => ((C422 K b u h).info, (C422 K b u h).tipWord K)) =
        P.map (fun h => ((R h).info, (R h).tipWord K)) :=
      AEMeasurable.map_map_of_aemeasurable hF hPm
    rw [← hmap] at hKm hpr
    have hKm0 := hKm
    rw [hFm] at hKm hpr
    refine ⟨hF', hG', hKm, hpr, fun A B hA hB => ?_⟩
    have h1 := heq A B hA hB
    rw [← hmap] at h1
    have hmeas : NullMeasurableSet
        {h | ((C422 K b u h).info, (C422 K b u h).tipWord K) ∈ A ∧
          ((C422 K b u h).tipChord K, (C422 K b u h).tipField K) ∈ B} (P.map H₀) :=
      (hF.nullMeasurable hA).inter (hG.nullMeasurable hB)
    rw [Measure.map_apply₀ hPm hmeas] at h1
    refine h1.trans ?_
    have hA' : NullMeasurableSet
        ((fun h => ((C422 K b u h).info, (C422 K b u h).tipWord K)) ⁻¹' A) (P.map H₀) :=
      hF.nullMeasurable hA
    have hA'' : NullMeasurableSet ((fun h => ((R h).info, (R h).tipWord K)) ⁻¹' A) P :=
      hF'.nullMeasurable hA
    have hφ : AEMeasurable
        (fun h => paired K ((C422 K b u h).info, (C422 K b u h).tipWord K).2 B) (P.map H₀) :=
      (Measure.measurable_coe hB).comp_aemeasurable (hKm0.comp_aemeasurable hF)
    rw [← lintegral_indicator₀ hA', lintegral_map' (hφ.indicator₀ hA') hPm,
      ← lintegral_indicator₀ hA'']
    rfl

end IGBlueprint.Lib.N42_2

