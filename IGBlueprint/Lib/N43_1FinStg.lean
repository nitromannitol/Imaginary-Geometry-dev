import IGBlueprint.Lib.N43_1FinPce
import IGBlueprint.Lib.N8_2FinRst

/-!
# Node 43.1: the pieces of a stage

`stage_pieces`: when the stretches of a stage with rational ends are represented by the codes, the stage
has the interior representatives of the statement.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric TopologicalSpace
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N43_1Fin

open IGBlueprint IGBlueprint.Lib.CurveMeas IGBlueprint.Lib.StrongMarkov
open IGBlueprint.Lib.N28_2Fin (arc arc_eq)

local notation "I" => unitInterval

/-- A stretch cut from the path is the arc of the trace. -/
theorem cut_eq {a : Stage} (hg : a.generated) (hi : InjOn a.η {t : ℝ≥0 | (t : ℝ≥0∞) < a.life}) {r v : ℝ≥0}
    (hr : 0 < r) (hrv : r < v) (hv : (v : ℝ≥0∞) < a.life) : cut a r v = arc (tr a) r v := by
  obtain ⟨v', h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hv
  have h3 : InjOn (tr a) (Icc 0 (v' : ℝ)) := fun x hx y hy hxy => by
    have h4 : ∀ z ∈ Icc (0 : ℝ) v', ((z.toNNReal : ℝ≥0) : ℝ≥0∞) < a.life := fun z hz =>
      lt_of_le_of_lt (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hz.2)) h2
    have h5 := hi (h4 x hx) (h4 y hy) hxy
    rwa [Real.toNNReal_eq_toNNReal_iff hx.1 hy.1] at h5
  obtain ⟨-, -, -, -, -, -, -, -, e⟩ := path_stretch hg (NNReal.coe_pos.2 hr) (NNReal.coe_lt_coe.2 hrv)
    (NNReal.coe_lt_coe.2 (ENNReal.coe_lt_coe.1 h1)) h3
  exact e

/-- The remaining part of a segment. -/
theorem after_seg {a : Stage} (hη : Continuous a.η) {s v : ℝ} (hs : 0 ≤ s) (hsv : s < v)
    (hi : InjOn (tr a) (Icc 0 v)) :
    (a.segment v.toNNReal).after (a.segment s.toNNReal) = arc (tr a) s v := by
  have hv : 0 < v := hs.trans_lt hsv
  rw [N8_2Fin.segment_raw hη]
  set p : RawCurve := ⟨fun u : I => pt (a.η (((v.toNNReal : ℝ≥0) : ℝ) * u).toNNReal), OnePoint.continuous_coe.comp
      (hη.comp (continuous_real_toNNReal.comp (continuous_const.mul continuous_subtype_val)))⟩ with hp
  have hpx : ∀ x ∈ I, p (projIcc 0 1 zero_le_one x) = pt (tr a (v * x)) := fun x hx => by
    rw [projIcc_of_mem _ hx]
    show pt (a.η (((v.toNNReal : ℝ≥0) : ℝ) * x).toNNReal) = _
    rw [Real.coe_toNNReal _ hv.le]; rfl
  have hL : 0 < Curve.clock p 1 := by
    refine clock_pos_of_ne (x := 0) (y := 1) ?_
    unfold ex
    rw [hpx 0 ⟨le_rfl, zero_le_one⟩, hpx 1 ⟨zero_le_one, le_rfl⟩, mul_zero, mul_one]
    exact fun h => hv.ne (hi ⟨le_rfl, hv.le⟩ ⟨hv.le, le_rfl⟩ (OnePoint.coe_injective h))
  have hσ : s / v ∈ I := ⟨div_nonneg hs hv.le, (div_le_one hv).2 hsv.le⟩
  have h1 := StrongMarkov.after_ofRaw hL hσ
  have e1 : a.segment s.toNNReal = Curve.ofFun fun x => p (projIcc 0 1 zero_le_one (s / v * x)) := by
    refine N1_2.ofFun_congr fun x hx => ?_
    rw [hpx _ (unitInterval.mul_mem hσ hx)]
    show pt (a.η (((s.toNNReal : ℝ≥0) : ℝ) * x).toNNReal) = pt (a.η _)
    rw [Real.coe_toNNReal _ hs]
    congr 3
    field_simp
  rw [e1, h1]
  refine N1_2.ofFun_congr fun x hx => ?_
  have h2 : s / v + (1 - s / v) * x ∈ I :=
    ⟨by nlinarith [hσ.1, hσ.2, hx.1], by nlinarith [hσ.2, hx.2]⟩
  rw [hpx _ h2]
  show pt (tr a _) = pt (tr a _)
  congr 2
  field_simp

/-- **The representative, from one represented stretch.** -/
theorem pieces_of_rep {a : Stage} (hη : Continuous a.η) {r u v v₁ : ℝ} (hr : 0 ≤ r) (huv : u ≤ v)
    (hv : v ≤ v₁) (hrv : r < v₁) (hi : InjOn (tr a) (Icc 0 v₁)) (hH : ∀ x ∈ Icc r v₁, tr a x ∈ H)
    {F : ℂ → ℂ} {f : SphereMap} (hFc : ContinuousOn F H) (hFi : InjOn F H)
    (hf : ∀ z ∈ H, f (pt z) = pt (F z)) {B O : Set ℂ} (hBO : B ⊆ O) (hB : ∀ x ∈ Icc u v₁, tr a x ∉ B)
    {c₀ : Curve} (hrep : RepW (pt '' (F '' (B ∩ H))) ((arc (tr a) r v₁).map (atInfinity F)) c₀) :
    ∃ s, r < s ∧ s < u ∧ ∃ d : Curve, d.Nontrivial ∧ d.trace ⊆ f '' (pt '' (O ∩ H)) ∧
      d.finish = f (pt (tr a s)) ∧
      (d.join (((a.segment v.toNNReal).after (a.segment s.toNNReal)).map f)).Prefix c₀ := by
  have hα : Continuous (tr a) := hη.comp continuous_real_toNNReal
  set β : ℝ → ℂ := fun x => F (tr a x) with hβ
  have hβc : ContinuousOn β (Icc r v₁) := hFc.comp hα.continuousOn hH
  rw [map_arc hrv.le hα.continuousOn (hFc.mono (by rintro _ ⟨x, hx, rfl⟩; exact hH x hx)),
    arc_eq hrv.le hβc] at hrep
  set p := N27_3Fin.arcRaw β r v₁ hrv.le hβc with hp
  have hpx : ∀ x ∈ I, ex p x = pt (β (r + (v₁ - r) * x)) := fun x hx => ex_coe p ⟨x, hx⟩
  have hd : 0 < v₁ - r := sub_pos.2 hrv
  have hm : ∀ x ∈ I, r + (v₁ - r) * x ∈ Icc r v₁ := fun x hx => ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
  have h0 : ∀ x ∈ Icc r v₁, x ∈ Icc 0 v₁ := fun x hx => ⟨hr.trans hx.1, hx.2⟩
  have hinj : InjOn (ex p) I := fun x hx y hy hxy => by
    rw [hpx x hx, hpx y hy] at hxy
    have h1 := hi (h0 _ (hm x hx)) (h0 _ (hm y hy))
      (hFi (hH _ (hm x hx)) (hH _ (hm y hy)) (OnePoint.coe_injective hxy))
    exact mul_left_cancel₀ hd.ne' (add_left_cancel h1)
  obtain ⟨σ, hσ, h1, d, d1, d2, d3, d4⟩ := piece hinj hrep
  have hσI : σ ∈ I := ⟨hσ.1.le, hσ.2.le⟩
  set s := r + (v₁ - r) * σ with hs
  have hrs : r < s := by nlinarith [mul_pos hd hσ.1]
  have hsv : s < v₁ := by nlinarith [mul_lt_mul_of_pos_left hσ.2 hd]
  rw [hpx σ hσI] at h1 d3
  have hsB : tr a s ∈ B := by
    obtain ⟨_, ⟨z, hz, rfl⟩, h2⟩ := h1
    rw [← hFi hz.2 (hH _ ⟨hrs.le, hsv.le⟩) (OnePoint.coe_injective h2)]; exact hz.1
  have hsu : s < u := not_le.1 fun h => hB s ⟨h, hsv.le⟩ hsB
  have hsv' : s < v := hsu.trans_le huv
  refine ⟨s, hrs, hsu, d, d1, d2.trans ?_, ?_, ?_⟩
  · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨pt z, ⟨z, ⟨hBO hz.1, hz.2⟩, rfl⟩, hf z hz.2⟩
  · rw [d3, hf _ (hH _ ⟨hrs.le, hsv.le⟩)]
  · have hx : (v - r) / (v₁ - r) ∈ Ioc σ 1 :=
      ⟨(lt_div_iff₀ hd).2 (by linarith), (div_le_one hd).2 (by linarith)⟩
    have hxe : r + (v₁ - r) * ((v - r) / (v₁ - r)) = v := by rw [mul_div_cancel₀ _ hd.ne', add_sub_cancel]
    have h2 := d4 _ hx
    have hsub : ∀ x ∈ Icc s v, tr a x ∈ H := fun x hx => hH x ⟨hrs.le.trans hx.1, hx.2.trans hv⟩
    have e1 : ((a.segment v.toNNReal).after (a.segment s.toNNReal)).map f = arc β s v := by
      rw [after_seg hη (hr.trans hrs.le) hsv' (hi.mono (Icc_subset_Icc_right hv)), ← map_arc hsv'.le
        hα.continuousOn (hFc.mono (by rintro _ ⟨x, hx, rfl⟩; exact hsub x hx))]
      refine N17_2Chart.map_congr (K := pt '' H) ?_ ?_
      · rw [trace_arc hsv'.le hα.continuousOn]
        rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨_, hsub x hx, rfl⟩
      · rintro _ ⟨z, hz, rfl⟩; exact hf z hz
    have e2 : Curve.ofRaw (partOf p σ ((v - r) / (v₁ - r))) = arc β s v := by
      refine (N1_2.ofFun_eq_ofRaw fun u => ?_).symm
      have hu : σ + ((v - r) / (v₁ - r) - σ) * (u : ℝ) ∈ I :=
        ⟨by nlinarith [mul_nonneg (sub_pos.2 hx.1).le u.2.1, hσ.1], by
          nlinarith [mul_le_mul_of_nonneg_left u.2.2 (sub_pos.2 hx.1).le, hx.2]⟩
      rw [← ex_coe (partOf p _ _) u, ex_partOf _ u.2, hpx _ hu]
      show pt (β _) = pt (β _)
      congr 2
      rw [hs]
      generalize (v - r) / (v₁ - r) = y at hxe
      linear_combination (u : ℝ) * hxe
    rw [e1, ← e2]; exact h2

/-- A rational time. -/
def qn (x : ℚ) : ℝ≥0 := (x : ℝ).toNNReal

/-- **A stage whose rational stretches are represented has interior representatives.** -/
theorem stage_pieces {a : Stage} (hg : a.generated) (hi : InjOn a.η {t : ℝ≥0 | (t : ℝ≥0∞) < a.life})
    {F : ℂ → ℂ} {f : SphereMap} (hFc : ContinuousOn F H) (hFi : InjOn F H) (hf : ∀ z ∈ H, f (pt z) = pt (F z))
    {codes : ℕ → OpenPath}
    (hrep : ∀ (T r v : ℚ) (n : ℕ), ∀ B ∈ countableBasis ℂ, 0 < qn T → qn T < qn r → qn r < qn v →
      (qn v : ℝ≥0∞) < a.life → (∀ s : ℚ, (s : ℝ) ∈ Icc (qn T : ℝ) (qn v) → 1 / ((n : ℝ) + 1) ≤ (tr a s).im) →
      a.η (qn r) ∈ B → ∃ i m, RepW (pt '' (F '' (B ∩ H)))
        ((cut a (qn r) (qn v)).map (atInfinity F)) (codes i m)) :
    a.interiorPieces f codes := by
  intro r u v hru huv hv hH O hO
  have hη : Continuous a.η := N4_3Start.eta_continuous hg
  have hα : Continuous (tr a) := hη.comp continuous_real_toNNReal
  have htr : ∀ t : ℝ≥0, tr a t = a.η t := fun t => by unfold tr; rw [Real.toNNReal_coe]
  have hru' : (r : ℝ) < u := NNReal.coe_lt_coe.2 hru
  have huv' : (u : ℝ) < v := NNReal.coe_lt_coe.2 huv
  obtain ⟨v', hv1, hv2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hv
  have hvv : (v : ℝ) < v' := NNReal.coe_lt_coe.2 (ENNReal.coe_lt_coe.1 hv1)
  have hi' : InjOn (tr a) (Icc 0 (v' : ℝ)) := fun x hx y hy hxy => by
    have h4 : ∀ z ∈ Icc (0 : ℝ) v', ((z.toNNReal : ℝ≥0) : ℝ≥0∞) < a.life := fun z hz =>
      lt_of_le_of_lt (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hz.2)) hv2
    have h5 := hi (h4 x hx) (h4 y hy) hxy
    rwa [Real.toNNReal_eq_toNNReal_iff hx.1 hy.1] at h5
  have hH' : ∀ x ∈ Icc (r : ℝ) v, tr a x ∈ H := fun x hx =>
    hH ⟨x.toNNReal, ⟨NNReal.le_toNNReal_of_coe_le hx.1, Real.toNNReal_le_iff_le_coe.2 hx.2⟩, rfl⟩
  -- the later end
  have o1 : IsOpen (tr a ⁻¹' H) := QuantumZipper.isOpen_H.preimage hα
  obtain ⟨ε, hε, h1⟩ := Metric.isOpen_iff.1 o1 v (hH' v ⟨(hru'.trans huv').le, le_rfl⟩)
  obtain ⟨v₁, hvv1, hv1m⟩ := exists_rat_btwn (show (v : ℝ) < min (v + ε) v' from lt_min (by linarith) hvv)
  have hv1ε := hv1m.trans_le (min_le_left _ _)
  have hv1v' := hv1m.trans_le (min_le_right _ _)
  -- the start
  obtain ⟨ε', hε', h2⟩ := Metric.isOpen_iff.1 (isOpen_interior.preimage hα) (r : ℝ)
    (show tr a r ∈ interior O by rw [htr]; exact mem_interior_iff_mem_nhds.2 hO)
  obtain ⟨r₁, hr1, hr1m⟩ := exists_rat_btwn (show (r : ℝ) < min (r + ε') u from lt_min (by linarith) hru')
  have hr1ε := hr1m.trans_le (min_le_left _ _)
  have hr1u := hr1m.trans_le (min_le_right _ _)
  obtain ⟨T, hrT, hTr⟩ := exists_rat_btwn hr1
  have hr0 : (0 : ℝ) ≤ r := r.coe_nonneg
  have qT : ((qn T : ℝ≥0) : ℝ) = T := Real.coe_toNNReal _ (hr0.trans hrT.le)
  have qr : ((qn r₁ : ℝ≥0) : ℝ) = r₁ := Real.coe_toNNReal _ (hr0.trans hr1.le)
  have qv : ((qn v₁ : ℝ≥0) : ℝ) = v₁ := Real.coe_toNNReal _ (v.coe_nonneg.trans hvv1.le)
  have hall : ∀ x ∈ Icc (r : ℝ) v₁, tr a x ∈ H := fun x hx => by
    rcases le_total x v with h | h
    · exact hH' x ⟨hx.1, h⟩
    · refine h1 (show x ∈ ball (v : ℝ) ε from ?_)
      rw [Real.ball_eq_Ioo]; exact ⟨by linarith, by linarith [hx.2]⟩
  -- the lower bound
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ x ∈ Icc (T : ℝ) v₁, 1 / ((n : ℝ) + 1) ≤ (tr a x).im := by
    obtain ⟨x₀, hx₀, h3⟩ := (isCompact_Icc (a := (T : ℝ)) (b := v₁)).exists_isMinOn
      ⟨T, le_rfl, by linarith⟩ (Complex.continuous_im.comp hα).continuousOn
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < (tr a x₀).im from hall x₀ ⟨hrT.le.trans hx₀.1, hx₀.2⟩)
    exact ⟨n, fun x hx => hn.le.trans (h3 hx)⟩
  -- the neighbourhood
  have hr1v : (r₁ : ℝ) < v₁ := hr1u.trans (huv'.trans hvv1)
  have o2 : IsOpen (interior O ∩ (tr a '' Icc (u : ℝ) v₁)ᶜ) :=
    isOpen_interior.inter (isCompact_Icc.image hα).isClosed.isOpen_compl
  have h4 : tr a r₁ ∈ interior O ∩ (tr a '' Icc (u : ℝ) v₁)ᶜ := by
    refine ⟨h2 (show (r₁ : ℝ) ∈ ball (r : ℝ) ε' from ?_), ?_⟩
    · rw [Real.ball_eq_Ioo]; exact ⟨by linarith, by linarith⟩
    · rintro ⟨x, hx, hxe⟩
      have h5 := hi' ⟨u.coe_nonneg.trans hx.1, hx.2.trans hv1v'.le⟩ ⟨hr0.trans hr1.le, (hr1v.trans hv1v').le⟩ hxe
      linarith [hx.1]
  obtain ⟨B, hB, hrB, hBsub⟩ := (isBasis_countableBasis ℂ).exists_subset_of_mem_open h4 o2
  have c1 : 0 < qn T := NNReal.coe_pos.1 (by rw [qT]; linarith)
  have c2 : qn T < qn r₁ := NNReal.coe_lt_coe.1 (by rw [qT, qr]; exact hTr)
  have c3 : qn r₁ < qn v₁ := NNReal.coe_lt_coe.1 (by rw [qr, qv]; exact hr1v)
  have c4 : (qn v₁ : ℝ≥0∞) < a.life := lt_of_le_of_lt
    (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hv1v'.le)) hv2
  obtain ⟨i, m, hR⟩ := hrep T r₁ v₁ n B hB c1 c2 c3 c4 (fun s hs => hn s (by rwa [qT, qv] at hs)) hrB
  rw [cut_eq hg hi (c1.trans c2) c3 c4, qr, qv] at hR
  obtain ⟨s, s1, s2, d, d1, d2, d3, d4⟩ := pieces_of_rep hη (hr0.trans hr1.le) huv'.le hvv1.le hr1v
    (hi'.mono (Icc_subset_Icc_right hv1v'.le)) (fun x hx => hall x ⟨hr1.le.trans hx.1, hx.2⟩) hFc hFi hf
    (hBsub.trans (inter_subset_left.trans interior_subset)) (fun x hx h => (hBsub h).2 ⟨x, hx, rfl⟩) hR
  refine ⟨i, m, s.toNNReal, ⟨?_, ?_⟩, d, d1, d2, d3, ?_⟩
  · exact Real.lt_toNNReal_iff_coe_lt.2 (hr1.trans s1)
  · exact (Real.toNNReal_lt_iff_lt_coe (hr0.trans (hr1.trans s1).le)).2 s2
  · rwa [Real.toNNReal_coe] at d4

end IGBlueprint.Lib.N43_1Fin
