import IGBlueprint.Lib.N65_1FinArmPik
import IGBlueprint.Lib.N65_1FinPok
import IGBlueprint.Lib.N65_3FinCvp
import IGBlueprint.Lib.N39_2FinMeas
import IGBlueprint.Lib.N63_5FinPrd

/-!
# Node 65.1, `ArmStep`: the event of one window

`cw k h₀` has the constant height `h₀`; `cw_law`: the sample of its line from a real point. `Win` is the window condition of `Tie.pick` with rational tests,
`Hit` is its conclusion. `event_null`: that `Win` implies `Hit` is a null measurable event.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric Complex
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N65_1Fin.ArmS

open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.Lib.N62_6Fin (hdat)

variable {k h₀ : ℝ}

/-- The word of the constant height `h₀`. -/
def cw (k h₀ : ℝ) : Word := .adjacent (-1 - h₀ / lam k) (h₀ / lam k - 1)

theorem cw_cum (s : Side) {r : ℝ} (hr : 0 ≤ r) : (cw k h₀).cum s r = s.sign * (h₀ / lam k) - 1 := by
  cases s
  · have := side_self (s := .left) (q := -1 - h₀ / lam k) (m := h₀ / lam k - 1) hr
    rw [show (cw k h₀).cum .left r = _ from this]; simp [Side.sign]; ring
  · have := side_opp (s := .left) (q := -1 - h₀ / lam k) (m := h₀ / lam k - 1) hr
    rw [show (cw k h₀).cum .right r = _ from this]; simp [Side.sign]

theorem cw_legal (hk : 0 < k) (hh : |h₀| < lam k) : (cw k h₀).legal := by
  have hl := N4_3.lam_pos hk
  have h1 : |h₀ / lam k| < 1 := by rw [abs_div, abs_of_pos hl]; exact (div_lt_one hl).2 hh
  rw [abs_lt] at h1
  exact N7_1.legal_adj (by linarith [h1.2]) (by linarith [h1.1])

theorem cw_flat (hk : 0 < k) {y : ℝ} (hy : y ≠ 0) : y ∉ (cw k h₀).marks ∧ (cw k h₀).heights k y = h₀ := by
  have hl := N4_3.lam_pos hk
  constructor
  · intro h
    rcases (N7_1H.mem_marks _ _).1 h with h | ⟨m, hm, h⟩ | ⟨m, hm, h⟩
    · exact hy h
    · rw [show (cw k h₀).left = [(0, -1 - h₀ / lam k)] from rfl, List.mem_singleton] at hm
      subst hm; exact hy h.symm
    · rw [show (cw k h₀).right = [(0, h₀ / lam k - 1)] from rfl, List.mem_singleton] at hm
      subst hm; exact hy h.symm
  · unfold cw
    rw [N15_5Fin.heights_adjacent k _ _ hy]
    split_ifs <;> field_simp <;> ring

/-- **The line of a constant height from a real point is a sample.** -/
theorem cw_law (hk : flowing k) {U : Set (Word × (Curve × HField))} (hU : MarkSet k U) (hh : |h₀| < lam k) (x : ℝ) :
    ∀ᵐ h ∂(StepConstant h₀).law, ∃ β, (cw k h₀, (β, moveField hWin (x:ℂ) 0 h)) ∈ U := by
  set b := StepConstant h₀ with hbdef
  have hl := N4_3.lam_pos hk.1
  have hb : b.valid := N64_3Fin.const_valid h₀
  have hP : IsProbabilityMeasure b.law := N42_1Fin.prob_law hk hb
  have hgff := N27_4Fin.gff_law hb
  have hc : ∀ s r, 0 ≤ r → (b.word k x 0).cum s r = (cw k h₀).cum s r := fun s r hr => by
    have h1 := N5_2Fin.cum_out hk.1 hb x 0 s hr
    have h3 : N5_2Fin.outL b.value s (s.sign * r + x) = h₀ := by
      cases s
      · exact N5_2Fin.limL_eq (Eventually.of_forall fun _ => rfl)
      · exact N5_2Fin.limR_eq (Eventually.of_forall fun _ => rfl)
    rw [h3, zero_mul, add_zero] at h1
    rw [cw_cum s hr]
    have h2 : lam k ≠ 0 := hl.ne'
    have h4 : s.sign * s.sign = 1 := by cases s <;> norm_num [Side.sign]
    have h5 : (lam k) * (1 + (b.word k x 0).cum s r) = s.sign * h₀ := by rw [← h1, ← mul_assoc, ← mul_assoc, h4, one_mul]
    field_simp
    linarith
  have hleg : (b.word k x 0).legal := ⟨N5_2.word_ordered _ _ _ _, fun s r hr => by rw [hc s r hr]; exact (cw_legal hk.1 hh).2 s r hr⟩
  have hpp : paired k (b.word k x 0) = paired k (cw k h₀) := N27_4Fin.paired_eq_of_cum ⟨hk.1, hk.2.le⟩ hleg (cw_legal hk.1 hh) hc
  obtain ⟨Δ, ξ, hG⟩ := N7_1L.exists_isFlowLine_pos hk.1 hb (x := x) (θ := 0) hgff
  have h1 := (N27_4Fin.path_line hk (N5_2.ready_of_legal hleg) hG).1
  have h2 := hU.car.2.2 _ (N5_2.ready_of_legal (cw_legal hk.1 hh))
  rw [← hpp, ← h1.2] at h2
  filter_upwards [ae_of_ae_map h1.1 h2] with h h3
  rw [move_eq] at h3; exact ⟨_, h3⟩

/-- The window condition, with rational tests. -/
structure Win (k : ℝ) (v : Word) (Ψ : SphereMap) (c : Curve) (ξ h₀ x₁ r q p₀ p p' : ℝ) : Prop where
  flat : Flat k v x₁ (4*r) h₀
  box : ∀ a b : ℚ, (0:ℝ) ≤ b → ‖((a:ℝ) + (b:ℝ)*I : ℂ) - x₁‖ < 4*r → Ψ (pt ((a:ℝ) + (b:ℝ)*I)) ∈ pt '' hdat ξ q
  real : ∀ a : ℚ, |(a:ℝ) - x₁| < 4*r → (value (Ψ (realPt a))).im = 0
  near : (c.part p₀ p').trace ⊆ pt '' hdat x₁ r
  lo : ∃ y : ℝ, y ≤ ξ ∧ realPt y ∈ ((c.part p₀ p).map Ψ).trace
  hi : ∃ y : ℝ, ξ ≤ y ∧ realPt y ∈ ((c.part p₀ p).map Ψ).trace

/-- The conclusion: a piece `Z` of the chord is a piece of the line from `ξ` in the field `h`. -/
def Hit (k h₀ e q : ℝ) (U : Set (Word × (Curve × HField))) (Z : Curve) (h : HField) (ξ : ℝ) : Prop :=
  ∃ β : Curve, ∃ S ∈ Icc (0:ℝ) 1, (cw k h₀, (β, moveField hWin (ξ:ℂ) 0 (shift h e))) ∈ U ∧ (β.part 0 S).trace ⊆ pt '' hdat 0 q ∧
    Z.subarc ((β.part 0 S).map (translate ξ))

section
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]

theorem flat_meas (k x R h₀ : ℝ) : MeasurableSet {v : Word | Flat k v x R h₀} := by
  have e : {v : Word | Flat k v x R h₀} = {v | 0 < R ∧ R ≤ |(0:ℝ) - x|} ∩ ((⋂ s : Side, ⋂ i : ℕ, ({v | i < (v.atSide s).length}ᶜ ∪
      {v | R ≤ |(N30_2Rec.entry (v.atSide s) i).1 - x|})) ∩ ⋂ a : ℚ, {v | |(a:ℝ) - x| < R → v.heights k a = h₀}) := by
    ext v
    simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq, mem_union, mem_compl_iff]
    constructor
    · intro h
      refine ⟨⟨h.1, not_lt.1 fun h1 => (h.2 0 h1).1 ((N7_1H.mem_marks v 0).2 (.inl rfl))⟩, fun s i => ?_, fun a ha => (h.2 a ha).2⟩
      by_cases hi : i < (v.atSide s).length
      · refine .inr (not_lt.1 fun h1 => (h.2 _ h1).1 ((N7_1H.mem_marks v _).2 (.inr ?_)))
        have h2 := N42_1Fin.mem_iff_entry.2 ⟨i, hi, rfl⟩
        cases s
        · exact .inl ⟨_, h2, rfl⟩
        · exact .inr ⟨_, h2, rfl⟩
      · exact .inl hi
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      have hm : ∀ y : ℝ, |y - x| < R → y ∉ v.marks := fun y hy hyy => by
        have key : ∀ s : Side, ∀ m ∈ v.atSide s, m.1 = y → False := fun s m hm e => by
          obtain ⟨i, hi, he⟩ := N42_1Fin.mem_iff_entry.1 hm
          rcases h3 s i with h5 | h5
          · exact h5 hi
          · rw [he, e] at h5; exact absurd hy (not_lt.2 h5)
        rcases (N7_1H.mem_marks v y).1 hyy with h | ⟨m, hm, h⟩ | ⟨m, hm, h⟩
        · subst h; exact absurd hy (not_lt.2 h2)
        · exact key .left m hm h
        · exact key .right m hm h
      refine ⟨h1, fun y hy => ⟨hm y hy, ?_⟩⟩
      have h5 := N42_1Fin.heights_near k v (hm y hy)
      have h6 : ∀ᶠ z in 𝓝 y, |z - x| < R := by
        have h7 : Continuous fun z : ℝ => |z - x| := by fun_prop
        exact h7.continuousAt.eventually_lt_const hy
      obtain ⟨O, hO, hOo, hOy⟩ := _root_.mem_nhds_iff.1 (h5.and h6)
      obtain ⟨a, ha⟩ := Rat.denseRange_cast.exists_mem_open hOo ⟨y, hOy⟩
      obtain ⟨ha1, ha2⟩ := hO ha
      rw [← ha1]; exact h4 a ha2
  rw [e]
  refine (MeasurableSet.const _).inter ((MeasurableSet.iInter fun s => MeasurableSet.iInter fun i => ?_).inter (MeasurableSet.iInter fun a => ?_))
  · have h1 := N42_1Fin.measurable_atSide (V := fun v : Word => v) measurable_id s
    refine (measurableSet_lt measurable_const (N42_1Fin.measurable_length.comp h1)).compl.union (measurableSet_le measurable_const ?_)
    exact ((measurable_fst.comp (N42_1Fin.measurable_getD h1 i)).sub_const x).abs
  · by_cases ha : |(a:ℝ) - x| < R
    · simp only [ha, true_implies]
      exact measurableSet_eq_fun (N42_1Fin.measurable_heights (V := fun v : Word => v) measurable_id k measurable_const) measurable_const
    · simp only [ha, false_implies]; exact MeasurableSet.univ

theorem hdat_meas (q : ℝ) : MeasurableSet {z : Sph × ℝ | z.1 ∈ pt '' hdat z.2 q} := by
  have e : {z : Sph × ℝ | z.1 ∈ pt '' hdat z.2 q} = {z | z.1 = pole}ᶜ ∩ ({z | 0 ≤ (value z.1).im} ∩ {z | ‖value z.1 - z.2‖ ≤ q}) := by
    ext ⟨z, ξ⟩
    constructor
    · rintro ⟨u, hu, rfl⟩; exact ⟨OnePoint.coe_ne_infty _, hu.1, hu.2⟩
    · rintro ⟨h1, h2, h3⟩
      induction z using OnePoint.rec with
      | infty => exact absurd rfl h1
      | coe z => exact ⟨z, ⟨h2, h3⟩, rfl⟩
  have hv : Measurable fun z : Sph × ℝ => value z.1 := N1_1.measurable_value.comp measurable_fst
  rw [e]
  refine (isClosed_singleton.measurableSet.preimage measurable_fst).compl.inter ((measurableSet_le measurable_const (Complex.measurable_im.comp hv)).inter
    (measurableSet_le (hv.sub (Complex.measurable_ofReal.comp measurable_snd)).norm measurable_const))

theorem hdat_closed (x r : ℝ) : IsClosed (pt '' hdat x r) := by
  have h1 : IsCompact (hdat x r) := by
    have : hdat x r = {z : ℂ | 0 ≤ z.im} ∩ closedBall (x:ℂ) r := by ext z; simp [hdat, dist_eq_norm]
    rw [this]
    exact (isCompact_closedBall _ _).inter_left (isClosed_le continuous_const continuous_im)
  exact (h1.image OnePoint.continuous_coe).isClosed

section
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel
attribute [-instance] curveTopology

theorem in_meas (x r : ℝ) : MeasurableSet {c : Curve | c.trace ⊆ pt '' hdat x r} := (N17_2Chart.isClosed_traceIn (hdat_closed x r)).measurableSet

end

theorem pre_null {X : Type} [MeasurableSpace X] [StandardBorelSpace X] {F : Ω → X} (hF : AEMeasurable F P) {Y : Type} [MeasurableSpace Y] [StandardBorelSpace Y]
    {R : Set (X × Y)} (hR : MeasurableSet R) : NullMeasurableSet {ω | ∃ y, (F ω, y) ∈ R} P :=
  N63_5Fin.null_pre hF (N27_1Fin.proj_null (N47_2Fin.Pie.stdAe_id (P.map F)) hR)

/-- The two contacts are a measurable event. -/
theorem touch_null (σ : Side) {Z : Ω → Curve} {ξ : Ω → ℝ} (hZ : AEMeasurable Z P) (hξ : AEMeasurable ξ P) :
    NullMeasurableSet {ω | ∃ y : ℝ, σ.sign * (y - ξ ω) ≤ 0 ∧ realPt y ∈ (Z ω).trace} P := by
  refine pre_null (hZ.prodMk hξ) (R := {z : (Curve × ℝ) × ℝ | σ.sign * (z.2 - z.1.2) ≤ 0 ∧ realPt z.2 ∈ z.1.1.trace}) ?_
  refine (measurableSet_le (measurable_const.mul (measurable_snd.sub measurable_fst.snd)) measurable_const).inter ?_
  refine N10_9Fin.measurableSet_on.preimage (?_ : Measurable fun z : (Curve × ℝ) × ℝ => (realPt z.2, z.1.1))
  exact (OnePoint.continuous_coe.measurable.comp (Complex.measurable_ofReal.comp measurable_snd)).prodMk measurable_fst.fst

theorem hit_null {U : Set (Word × (Curve × HField))} (hU : MeasurableSet U) (e q : ℝ) {Z : Ω → Curve} {h : Ω → HField} {ξ : Ω → ℝ} (hZ : AEMeasurable Z P)
    (hh : AEMeasurable h P) (hξ : AEMeasurable ξ P) : NullMeasurableSet {ω | Hit k h₀ e q U (Z ω) (h ω) (ξ ω)} P := by
  have hsb : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hM : AEMeasurable (fun ω => moveField hWin (ξ ω:ℂ) 0 (shift (h ω) e)) P := by
    have h1 := N42_1Fin.meas_translate hξ ((N14_1.measurable_shift_c e).comp_aemeasurable hh)
    refine h1.congr (Eventually.of_forall fun ω => ?_)
    exact (by unfold moveField; rfl : pullAdd hWin (fun z => z + ((ξ ω:ℝ):ℂ)) (fun _ => 0) (shift (h ω) e) = moveField hWin (ξ ω:ℂ) 0 (shift (h ω) e))
  have h2 := pre_null (hZ.prodMk (hM.prodMk hξ)) (R := {z : (Curve × (HField × ℝ)) × (Curve × (ℝ × (ℝ × ℝ))) | z.2.2.1 ∈ Icc (0:ℝ) 1 ∧
    (cw k h₀, (z.2.1, z.1.2.1)) ∈ U ∧ (z.2.1.part 0 z.2.2.1).trace ⊆ pt '' hdat 0 q ∧ (0 ≤ z.2.2.2.1 ∧ z.2.2.2.1 ≤ z.2.2.2.2 ∧ z.2.2.2.2 ≤ 1) ∧
      ((z.2.1.part 0 z.2.2.1).map (translate (z.1.2.2:ℂ))).part z.2.2.2.1 z.2.2.2.2 = z.1.1}) ?_
  · convert h2 using 1
    ext ω
    constructor
    · rintro ⟨β, S, hS, h3, h4, a, ha, b, hb, h5⟩
      exact ⟨(β, S, a, b), hS, h3, h4, ⟨ha.1, hb.1, hb.2⟩, h5⟩
    · rintro ⟨⟨β, S, a, b⟩, hS, h3, h4, ⟨h6, h7, h8⟩, h5⟩
      exact ⟨β, S, hS, h3, h4, a, ⟨h6, h7.trans h8⟩, b, ⟨h7, h8⟩, h5⟩
  · have c1 : Measurable fun z : (Curve × (HField × ℝ)) × (Curve × (ℝ × (ℝ × ℝ))) => z.2.1 := by fun_prop
    have c2 : Measurable fun z : (Curve × (HField × ℝ)) × (Curve × (ℝ × (ℝ × ℝ))) => z.2.2.1 := by fun_prop
    have c3 : Measurable fun z : (Curve × (HField × ℝ)) × (Curve × (ℝ × (ℝ × ℝ))) => z.2.2.2.1 := by fun_prop
    have c4 : Measurable fun z : (Curve × (HField × ℝ)) × (Curve × (ℝ × (ℝ × ℝ))) => z.2.2.2.2 := by fun_prop
    have c5 : Measurable fun z : (Curve × (HField × ℝ)) × (Curve × (ℝ × (ℝ × ℝ))) => z.1.2.2 := by fun_prop
    have c6 : Measurable fun z : (Curve × (HField × ℝ)) × (Curve × (ℝ × (ℝ × ℝ))) => z.1.2.1 := by fun_prop
    have c7 : Measurable fun z : (Curve × (HField × ℝ)) × (Curve × (ℝ × (ℝ × ℝ))) => z.1.1 := by fun_prop
    have p1 : Measurable fun z : (Curve × (HField × ℝ)) × (Curve × (ℝ × (ℝ × ℝ))) => z.2.1.part 0 z.2.2.1 :=
      CurveMeas.measurable_part.comp (c1.prodMk (measurable_const.prodMk c2))
    have p2 : Measurable fun z : (Curve × (HField × ℝ)) × (Curve × (ℝ × (ℝ × ℝ))) => (z.2.1.part 0 z.2.2.1).map (translate (z.1.2.2:ℂ)) :=
      N39_2Fin.measurable_map_tr.comp ((Complex.measurable_ofReal.comp c5).prodMk p1)
    refine (c2 measurableSet_Icc).inter ((hU.preimage (measurable_const.prodMk (c1.prodMk c6))).inter ((?_ : MeasurableSet _).inter
      (((measurableSet_le measurable_const c3).inter ((measurableSet_le c3 c4).inter (measurableSet_le c4 measurable_const))).inter
        (measurableSet_eq_fun (CurveMeas.measurable_part.comp (p2.prodMk (c3.prodMk c4))) c7))))
    exact (in_meas 0 q).preimage p1

/-- **The event of one window is null measurable.** -/
theorem event_null {U : Set (Word × (Curve × HField))} (hU : MeasurableSet U) {V : Ω → Word} {Ψ : Ω → SphereMap} {c : Ω → Curve} {h : Ω → HField} {ξ : Ω → ℝ}
    {x₁ r e q p₀ p p' : ℝ} (hV : AEMeasurable V P) (hΨ : ∀ z ∈ closure half, AEMeasurable (fun ω => Ψ ω z) P) (hc : AEMeasurable c P)
    (hZ : AEMeasurable (fun ω => ((c ω).part p₀ p).map (Ψ ω)) P) (hZ' : AEMeasurable (fun ω => ((c ω).part p p').map (Ψ ω)) P)
    (hh : AEMeasurable h P) (hξ : AEMeasurable ξ P) :
    NullMeasurableSet {ω | Win k (V ω) (Ψ ω) (c ω) (ξ ω) h₀ x₁ r q p₀ p p' → Hit k h₀ e q U (((c ω).part p p').map (Ψ ω)) (h ω) (ξ ω)} P := by
  have hW : NullMeasurableSet {ω | Win k (V ω) (Ψ ω) (c ω) (ξ ω) h₀ x₁ r q p₀ p p'} P := by
    have e1 : {ω | Win k (V ω) (Ψ ω) (c ω) (ξ ω) h₀ x₁ r q p₀ p p'} = {ω | Flat k (V ω) x₁ (4*r) h₀} ∩
        ((⋂ a : ℚ, ⋂ b : ℚ, {ω | (0:ℝ) ≤ b → ‖((a:ℝ) + (b:ℝ)*I : ℂ) - x₁‖ < 4*r → Ψ ω (pt ((a:ℝ) + (b:ℝ)*I)) ∈ pt '' hdat (ξ ω) q}) ∩
        ((⋂ a : ℚ, {ω | |(a:ℝ) - x₁| < 4*r → (value (Ψ ω (realPt a))).im = 0}) ∩ ({ω | ((c ω).part p₀ p').trace ⊆ pt '' hdat x₁ r} ∩
        ({ω | ∃ y : ℝ, Side.right.sign * (y - ξ ω) ≤ 0 ∧ realPt y ∈ (((c ω).part p₀ p).map (Ψ ω)).trace} ∩
          {ω | ∃ y : ℝ, Side.left.sign * (y - ξ ω) ≤ 0 ∧ realPt y ∈ (((c ω).part p₀ p).map (Ψ ω)).trace})))) := by
      ext ω
      simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq, Side.sign, one_mul, neg_mul, sub_nonpos, neg_nonpos, sub_nonneg]
      exact ⟨fun H => ⟨H.flat, H.box, H.real, H.near, H.lo, H.hi⟩, fun ⟨a1, a2, a3, a4, a5, a6⟩ => ⟨a1, a2, a3, a4, a5, a6⟩⟩
    rw [e1]
    refine (hV.nullMeasurableSet_preimage (flat_meas k x₁ (4*r) h₀)).inter ((NullMeasurableSet.iInter fun a => NullMeasurableSet.iInter fun b => ?_).inter
      ((NullMeasurableSet.iInter fun a => ?_).inter (NullMeasurableSet.inter ?_ ((touch_null .right hZ hξ).inter (touch_null .left hZ hξ)))))
    · by_cases h1 : (0:ℝ) ≤ b ∧ ‖((a:ℝ) + (b:ℝ)*I : ℂ) - x₁‖ < 4*r
      · simp only [h1.1, h1.2, true_implies]
        exact ((hΨ _ (N4_5.pt_mem_closure_half (by simpa using h1.1))).prodMk hξ).nullMeasurableSet_preimage (hdat_meas q)
      · convert (MeasurableSet.univ (α := Ω)).nullMeasurableSet using 1
        exact eq_univ_of_forall fun ω h2 h3 => absurd ⟨h2, h3⟩ h1
    · by_cases h1 : |(a:ℝ) - x₁| < 4*r
      · simp only [h1, true_implies]
        exact ((Complex.measurable_im.comp N1_1.measurable_value).comp_aemeasurable (hΨ _ (N4_5.pt_mem_closure_half (by simp)))).nullMeasurableSet_preimage
          (measurableSet_singleton 0)
      · convert (MeasurableSet.univ (α := Ω)).nullMeasurableSet using 1
        exact eq_univ_of_forall fun ω h2 => absurd h2 h1
    · have h0 : Measurable fun c : Curve => c.part p₀ p' := CurveMeas.measurable_part.comp (measurable_id.prodMk measurable_const : Measurable fun c : Curve => (c, p₀, p'))
      exact (h0.comp_aemeasurable hc).nullMeasurableSet_preimage (in_meas x₁ r)
  have := hW.compl.union (hit_null (k := k) (h₀ := h₀) hU e q hZ' hh hξ)
  convert this using 1
  ext ω
  simp only [mem_union, mem_compl_iff, mem_ofPred_eq, imp_iff_not_or]

end

end IGBlueprint.Lib.N65_1Fin.ArmS
