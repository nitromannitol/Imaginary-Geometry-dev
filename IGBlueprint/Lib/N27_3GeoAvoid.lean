import IGBlueprint.Lib.N27_3GeoStage
import IGBlueprint.Lib.N27_3GeoLive
import IGBlueprint.Lib.N5_2
import IGBlueprint.Lib.N5_2EntryAvoid
import IGBlueprint.Lib.N5_4GraphLaw
import IGBlueprint.Lib.N4_6ForwardMarks
import IGBlueprint.Lib.N4_6TipClass
import IGBlueprint.Lib.N15_1Markov
import IGBlueprint.Lib.N61_1B
import InteractingSLE.Spec.Supplement.SB2VrVis
import InteractingSLE.Spec.Supplement.SB2VoCol

/-! The receiver ray of node 27.3 misses every real point other than its own
start, in particular the start of the other ray. Above the critical weight this is
boundary avoidance; at or below it, a first visit would collide the driver with all
force points up to the point, and the restarted word would not be ready. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N27_3

open IGBlueprint IGBlueprint.Lib InteractingSLE N42_1GeomCarrier
open InteractingSLE.MartChar.RealFlow (rightImg)

/-- A time of the stage is a point of its path. -/
theorem tip_mem_path_trace {a : Stage} (hg : a.generated) {τ : ℝ≥0}
    (hτ : (τ : ℝ≥0∞) ≤ a.life) : pt (a.η τ) ∈ a.path.trace := by
  have hr : N5_2.Regular a.η a.life :=
    ⟨(N4_3Start.eta_continuous hg).continuousOn, hg.2.2.2⟩
  rw [path_eq_completedTrace_gen hg, N5_2.completedTrace_eq,
    N5_2.trace_ofFun (N5_2.continuousOn_ctFun hr)]
  have h1 : (0 : ℝ) ≤ τ := τ.coe_nonneg
  have h2 : (0 : ℝ) < 1 + τ := by linarith
  have h3 : (τ : ℝ) / (1 + τ) < 1 := by
    rw [div_lt_one h2]
    linarith
  refine ⟨(τ : ℝ) / (1 + τ), ⟨by positivity, h3.le⟩, ?_⟩
  have h4 : (τ : ℝ) / (1 + τ) / (1 - (τ : ℝ) / (1 + τ)) = τ := by
    have h5 : (1 : ℝ) - (τ : ℝ) / (1 + τ) = 1 / (1 + τ) := by
      field_simp
      ring
    rw [h5]
    field_simp
  simp only [N5_2.ctFun, if_pos h3, h4, Real.toNNReal_coe, min_eq_right hτ, ENNReal.toNNReal_coe]

/-- A first visit to a positive real point is impossible if the total weight of the
force points up to it is at most `-2`. -/
theorem no_first_visit_right {k : ℝ} {w : Word} {a : Stage} (h : Good k (w, a)) {p : ℝ}
    (hp : 0 < p) (hw : w.cum .right p ≤ -2) (hxR : ∀ j, 0 ≤ w.xR j) {τ : ℝ≥0}
    (hτ : (τ : ℝ≥0∞) < a.life) (hτ0 : (0 : ℝ) < τ) (hτp : a.η τ = (p : ℂ))
    (hmin : ∀ r : ℝ≥0, r < τ → a.η r ≠ (p : ℂ)) : False := by
  obtain ⟨hreg, -, ⟨β, hP⟩, -, -, -⟩ := good_spec h
  have hgen : a.generated := hreg.2.1
  have hWc : Continuous a.W := hreg.1.1
  obtain ⟨T, hT, hTL⟩ := exists_real_btwn_of_lt hτ
  have hη := hgen.1.isLoewnerTraceLT hTL
  have hU : Continuous (frozenDrive a.W T) :=
    continuous_frozenDrive_of_lt hWc.continuousOn hTL
  have hU0 : frozenDrive a.W T 0 = 0 := by
    rw [frozenDrive_zero (τ.coe_nonneg.trans hT.le)]
    exact hP.1
  have hvis := Theorem14.SB.Vr.rightImg_eq_iff_at_first_visit_pt (η := fun s => a.η s.toNNReal) hU hU0 hη
    hτ0 hT hp (by rw [Real.toNNReal_coe]; exact hτp) (fun r hr => by
      refine hmin r.toNNReal ?_
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal r hr.1]
      exact hr.2)
  have hEq : EqOn (frozenDrive a.W T) a.toDrive.realDriver (Icc 0 (τ : ℝ)) := fun r hr =>
    frozenDrive_eq ⟨hr.1, hr.2.trans hT.le⟩
  have hR := (N4_6ForwardMarks.force_images_actual hWc hP hτ).1
  have hWτ : frozenDrive a.W T τ = a.W τ := by
    rw [frozenDrive_eq ⟨τ.coe_nonneg, hT.le⟩, Real.toNNReal_coe]
  have hiff : ∀ j, a.toDrive.right w j τ = a.W τ ↔ w.xR j ≤ p := by
    intro j
    have e : rightImg (frozenDrive a.W T) (w.xR j) τ =
        rightImg a.toDrive.realDriver (w.xR j) τ :=
      InteractingSLE.Sec7.Lemma71B.rightImg_congr (w' := a.toDrive.realDriver)
        (show Continuous a.toDrive.realDriver from hWc.comp continuous_real_toNNReal)
        τ.coe_nonneg hEq _
    rw [hR j, ← e, ← hWτ]
    exact hvis _
  have hready := N15_1M.ready_reword_of_path (a := a) (w := w) hP hτ
  have hc : (a.reword w τ).cum .right 0 = w.cum .right p := by
    rw [N4_6TipClass.cum_right_open]
    change _ = ∑ j : Fin w.right.length, if |w.xR j| ≤ p then w.ρR j else 0
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hiff j, abs_of_nonneg (hxR j)]
  refine hready.2 (Or.inr ?_)
  change (∑ i ∈ Finset.univ.filter (fun i => (a.reword w τ).xR i = 0), (a.reword w τ).ρR i) ≤ -2
  rw [N61_1.sum_filter_right, hc]
  exact hw

/-- The left mirror of `no_first_visit_right`. -/
theorem no_first_visit_left {k : ℝ} {w : Word} {a : Stage} (h : Good k (w, a)) {p : ℝ}
    (hp : 0 < p) (hw : w.cum .left p ≤ -2) (hxL : ∀ i, w.xL i ≤ 0) {τ : ℝ≥0}
    (hτ : (τ : ℝ≥0∞) < a.life) (hτ0 : (0 : ℝ) < τ) (hτp : a.η τ = ((-p : ℝ) : ℂ))
    (hmin : ∀ r : ℝ≥0, r < τ → a.η r ≠ ((-p : ℝ) : ℂ)) : False := by
  obtain ⟨hreg, -, ⟨β, hP⟩, -, -, -⟩ := good_spec h
  have hgen : a.generated := hreg.2.1
  have hWc : Continuous a.W := hreg.1.1
  obtain ⟨T, hT, hTL⟩ := exists_real_btwn_of_lt hτ
  have hη := Theorem14.SB.Vo.isLoewnerTraceLT_reflect (hgen.1.isLoewnerTraceLT hTL)
  have hU : Continuous (frozenDrive a.W T) :=
    continuous_frozenDrive_of_lt hWc.continuousOn hTL
  have hU0 : frozenDrive a.W T 0 = 0 := by
    rw [frozenDrive_zero (τ.coe_nonneg.trans hT.le)]
    exact hP.1
  have href : ∀ z : ℂ, LP.reflectC z = (p : ℂ) ↔ z = ((-p : ℝ) : ℂ) := by
    intro z
    constructor
    · intro hz
      have h1 := congrArg LP.reflectC hz
      rw [LP.reflectC_reflectC] at h1
      rw [h1]
      simp [LP.reflectC]
    · intro hz
      rw [hz]
      simp [LP.reflectC]
  have hvis := Theorem14.SB.Vr.rightImg_eq_iff_at_first_visit_pt
    (η := fun s => LP.reflectC (a.η s.toNNReal)) hU.neg (by simp [hU0]) hη
    hτ0 hT hp ((href _).2 (by rw [Real.toNNReal_coe]; exact hτp)) (fun r hr hc => by
      refine hmin r.toNNReal ?_ ((href _).1 hc)
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal r hr.1]
      exact hr.2)
  have hEq : EqOn (-frozenDrive a.W T) (-a.toDrive.realDriver) (Icc 0 (τ : ℝ)) := fun r hr =>
    congrArg Neg.neg (frozenDrive_eq ⟨hr.1, hr.2.trans hT.le⟩)
  have hL := (N4_6ForwardMarks.force_images_actual hWc hP hτ).2
  have hWτ : (-frozenDrive a.W T) τ = -a.W τ := by
    change -frozenDrive a.W T τ = -a.W τ
    rw [frozenDrive_eq ⟨τ.coe_nonneg, hT.le⟩, Real.toNNReal_coe]
  have hiff : ∀ i, a.toDrive.left w i τ = a.W τ ↔ -w.xL i ≤ p := by
    intro i
    have hc : rightImg (-a.toDrive.realDriver) (-w.xL i) τ =
        rightImg (-frozenDrive a.W T) (-w.xL i) τ :=
      (InteractingSLE.Sec7.Lemma71B.rightImg_congr
        (hWc.comp continuous_real_toNNReal).neg τ.coe_nonneg hEq _).symm
    have h1 := hvis (-w.xL i)
    rw [hWτ] at h1
    rw [hL i, hc, neg_eq_iff_eq_neg]
    exact h1
  have hready := N15_1M.ready_reword_of_path (a := a) (w := w) hP hτ
  have hc : (a.reword w τ).cum .left 0 = w.cum .left p := by
    rw [N4_6TipClass.cum_left_open]
    change _ = ∑ i : Fin w.left.length, if |w.xL i| ≤ p then w.ρL i else 0
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hiff i, abs_of_nonpos (hxL i)]
  refine hready.2 (Or.inl ?_)
  change (∑ i ∈ Finset.univ.filter (fun i => (a.reword w τ).xL i = 0), (a.reword w τ).ρL i) ≤ -2
  rw [N61_1.sum_filter_left, hc]
  exact hw

/-- A visit of a nonzero real point has a first one. -/
theorem exists_first_visit {a : Stage} (hg : a.generated) (h0 : a.η 0 = 0) {z : ℂ} (hz : z ≠ 0)
    {τ : ℝ≥0} (hτ : a.η τ = z) :
    ∃ σ : ℝ≥0, σ ≤ τ ∧ (0 : ℝ) < σ ∧ a.η σ = z ∧ ∀ r : ℝ≥0, r < σ → a.η r ≠ z := by
  let S : Set ℝ≥0 := {r | r ≤ τ ∧ a.η r = z}
  have hS : IsClosed S :=
    (isClosed_le continuous_id continuous_const).inter
      (isClosed_eq (N4_3Start.eta_continuous hg) continuous_const)
  have hne : S.Nonempty := ⟨τ, le_rfl, hτ⟩
  have hm : sInf S ∈ S := hS.csInf_mem hne (OrderBot.bddBelow S)
  refine ⟨sInf S, hm.1, ?_, hm.2, fun r hr hrz => ?_⟩
  · have : sInf S ≠ 0 := fun h => hz (by rw [← hm.2, h, h0])
    exact_mod_cast pos_iff_ne_zero.2 this
  · exact (not_le.2 hr) (csInf_le (OrderBot.bddBelow S) ⟨hr.le.trans hm.1, hrz⟩)

/-- The receiver ray never meets a real point other than its start. -/
theorem ae_receiver_misses {k : ℝ} (hk : flowing k) (g : GatePair) (hg : g.valid k) {X : ℝ}
    (hX : X ≠ 0) :
    ∀ᵐ h ∂g.steps.law, ∀ τ : ℝ≥0, (τ : ℝ≥0∞) < (recStage k g h).life →
      (recStage k g h).η τ ≠ (X : ℂ) := by
  have hready : (recWord k g).ready := N27_4.freeAt_word_ready hk.1 hg.1 hg.2.2.1
  have hw : (recWord k g).ordered := hready.1
  have hjR : ∃ j : Fin (recWord k g).right.length, (recWord k g).xR j = 0 :=
    ⟨⟨0, by simp [recWord, Steps.word, flowLineNR]⟩, by
      simp [recWord, Steps.word, Word.xR, flowLineXR] <;> rfl⟩
  have hjL : ∃ i : Fin (recWord k g).left.length, (recWord k g).xL i = 0 :=
    ⟨⟨0, by simp [recWord, Steps.word, flowLineNL]⟩, by
      simp [recWord, Steps.word, Word.xL, flowLineXL] <;> rfl⟩
  -- Above the critical weight, the point is avoided by the chord.
  have havoid : ∀ c : ℝ, (∀ᵐ d ∂chordal k (recWord k g), realPt c ∉ d.trace) →
      ∀ᵐ h ∂g.steps.law, ∀ τ : ℝ≥0, (τ : ℝ≥0∞) < (recStage k g h).life →
        (recStage k g h).η τ ≠ (c : ℂ) := by
    intro c hc
    have hlaw := N5_4.hasLawOn_graphPath hk.1 hw
    have h1 : ∀ᵐ f ∂(recWord k g).field k, realPt c ∉ (graphPath k (recWord k g) f).trace := by
      rw [← hlaw.2] at hc
      exact ae_of_ae_map hlaw.1 hc
    have h3 := N42_1WordField.word_flow_field_law hg.1 hk.1 g.x g.α
    change g.steps.law.map (InteractingSLE.Exist.flowField g.x (g.α * chi k)) =
      (recWord k g).field k at h3
    rw [← h3] at h1
    have hT : Measurable (InteractingSLE.Exist.flowField g.x (g.α * chi k)) :=
      InteractingSLE.Exist.measurable_flowField g.x _
    filter_upwards [ae_of_ae_map hT.aemeasurable h1, ae_recStage_good hk g hg] with h hh hgood
    intro τ hτ he
    have e : startField k g.x g.α h = InteractingSLE.Exist.flowField g.x (g.α * chi k) h :=
      N42_1Translation.pullAdd_translate g.x (g.α * chi k) h
    apply hh
    rw [← e, ← hgood.2]
    have hgen : (recStage k g h).generated := (good_spec hgood.1).1.2.1
    have hm := tip_mem_path_trace hgen hτ.le
    rw [he] at hm
    exact hm
  have h0 : ∀ a : Stage, a.generated → a.η 0 = 0 := fun a ha => ha.1.1
  rcases lt_or_gt_of_ne hX with hneg | hpos
  · obtain ⟨p, hp, rfl⟩ : ∃ p : ℝ, 0 < p ∧ X = -p := ⟨-X, neg_pos.2 hneg, (neg_neg X).symm⟩
    by_cases hc : crit k < (recWord k g).cum .left p
    · obtain ⟨i, hi⟩ := hjL
      exact havoid _ (N5_2.ae_chordal_avoid_left_mark hk hw hp ⟨i, by rw [hi, neg_zero]; exact hp⟩ hc)
    · have hle : (recWord k g).cum .left p ≤ -2 := by
        have : crit k < -2 := by
          have := hk.2
          unfold crit
          linarith
        linarith [not_lt.1 hc]
      filter_upwards [ae_recStage_good hk g hg] with h hgood
      intro τ hτ he
      have hgen : (recStage k g h).generated := (good_spec hgood.1).1.2.1
      obtain ⟨σ, hσ, hσ0, hσz, hmin⟩ := exists_first_visit hgen (h0 _ hgen)
        (z := ((-p : ℝ) : ℂ)) (by exact_mod_cast hX) he
      exact no_first_visit_left hgood.1 hp hle (fun i => hw.2.1 i)
        (lt_of_le_of_lt (ENNReal.coe_le_coe.2 hσ) hτ) hσ0 hσz hmin
  · by_cases hc : crit k < (recWord k g).cum .right X
    · obtain ⟨j, hj⟩ := hjR
      exact havoid _ (N5_2.ae_chordal_avoid_right_mark hk hw hpos ⟨j, by rw [hj]; exact hpos⟩ hc)
    · have hle : (recWord k g).cum .right X ≤ -2 := by
        have : crit k < -2 := by
          have := hk.2
          unfold crit
          linarith
        linarith [not_lt.1 hc]
      filter_upwards [ae_recStage_good hk g hg] with h hgood
      intro τ hτ he
      have hgen : (recStage k g h).generated := (good_spec hgood.1).1.2.1
      obtain ⟨σ, hσ, hσ0, hσz, hmin⟩ := exists_first_visit hgen (h0 _ hgen)
        (z := (X : ℂ)) (by exact_mod_cast hX) he
      exact no_first_visit_right hgood.1 hpos hle (fun j => hw.2.2.2 j)
        (lt_of_le_of_lt (ENNReal.coe_le_coe.2 hσ) hτ) hσ0 hσz hmin

end IGBlueprint.Lib.N27_3
