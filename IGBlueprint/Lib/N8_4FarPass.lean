import IGBlueprint.Lib.N8_4FarFire
import IGBlueprint.Lib.N8_4DownLimit
import IGBlueprint.Lib.N8_1_FireValue
import IGBlueprint.Lib.N8_1_LiftFire
import IGBlueprint.Lib.N8_1_LiftWalk
import IGBlueprint.Lib.N8_1_WalkRay
import IGBlueprint.Lib.N8_1_WalkLine
import IGBlueprint.Lib.N8_1_FiniteTravel
import IGBlueprint.Lib.N8_1_MatchInProbability
import IGBlueprint.Lib.N8_1_MarginalTests
import IGBlueprint.Lib.N2_3Code

/-!
# Node 8.4: the pass with one far mark is continuous

Induction on the number of moves of the pass. A firing keeps the far mark far, since the far stage
follows the near one far out; a walk step keeps it far since the walk moves by a bounded amount.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N8_4

open IGBlueprint IGBlueprint.Lib InteractingSLE LQGMetric N7_3Base N7_3Geometry N8_2PassPrem
open IGBlueprint.Lib.N8_1StageAlign N8_2Up N8_2CodeCont N42_1RecordOperations

attribute [-instance] IGBlueprint.curveTopology
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable

/-- Convergence of all passes with one far mark from cursors with fewer than `N` sites on the
ray: the far pass takes one move more than the near one. -/
def FarAt (k : ℝ) (φ : Curve → ℝ) (N : ℕ) : Prop :=
  ∀ (p : CodedCursor) (q : ℕ → CodedCursor) (L : ℕ → ℝ), Travels k .right p q →
    -2 < p.2.1.total .right → Tendsto L atTop atTop → sepSiteCount .right p.2.1 < N →
    Tendsto (fun n => passValue k .right (N + 1) (arcTest φ) (farCur (L n) (q n))) atTop
      (𝓝 (passValue k .right N (arcTest φ) p))

/-- A near stage with a finite life: the far stage fires the far cursor of the near step. -/
theorem far_live {k : ℝ} (hk : ordinary k) {p : CodedCursor} {q : ℕ → CodedCursor}
    {L ε : ℕ → ℝ} (h : Travels k .right p q) (ht : -2 < p.2.1.total .right)
    (hL : Tendsto L atTop atTop) {a : Stage} (ha : FireOK k .right p.2.1 a)
    (hpos : 0 < a.life) (hfin : a.life ≠ ⊤) {b c : ℕ → Stage}
    (hb : ∀ j, FireOK k .right (q j).2.1 (b j))
    (hc : ∀ j, FireOK k .right (farRight (q j).2.1 (L j) (farWeight (q j).2.1)) (c j))
    (he : Tendsto ε atTop (𝓝 0)) (hal : ∀ j, AlignAt p.2.1 (q j).2.1 (ε j) a (b j))
    (hag : ∀ j, AgreeWithin (q j).2.1 (2 * Real.sqrt (L j)) (b j) (c j))
    {φ : Curve → ℝ} {N : ℕ} (IH : FarAt k φ N)
    (hsep : sepSiteCount .right p.2.1 < N + 1) :
    Tendsto (fun j => passValue k .right (N + 1) (arcTest φ)
        (afterFire (farCur (L j) (q j)) (c j)))
      atTop (𝓝 (passValue k .right N (arcTest φ) (afterFire p a))) := by
  set Ta : ℝ≥0 := a.life.toNNReal with hTadef
  have hTa : (Ta : ℝ≥0∞) = a.life := ENNReal.coe_toNNReal hfin
  obtain ⟨Ca, hCa⟩ : ∃ C : ℝ, ∀ t ∈ Icc (0 : ℝ≥0) Ta, ‖a.η t‖ ≤ C :=
    isCompact_Icc.exists_bound_of_continuousOn (N2_5.continuous_eta_of_generated ha.1).continuousOn
  have hCa0 : 0 ≤ Ca := (norm_nonneg _).trans (hCa 0 ⟨le_rfl, bot_le⟩)
  have hsmall : ∀ᶠ j in atTop, |ε j| ≤ 1 := by
    have := he.abs
    rw [abs_zero] at this
    exact (this.eventually (Iio_mem_nhds zero_lt_one)).mono fun j hj => hj.le
  have hbig : ∀ᶠ j in atTop, Ca ≤ Real.sqrt (L j) :=
    (Real.tendsto_sqrt_atTop.comp hL).eventually_ge_atTop Ca
  -- the far cursor after the far stage
  set L' : ℕ → ℝ := fun j => (c j).V .right (q j).2.1.right.length (b j).life.toNNReal -
    (c j).W (b j).life.toNNReal with hL'def
  have hstep : ∀ᶠ j in atTop,
      afterFire (farCur (L j) (q j)) (c j) = farCur (L' j) (afterFire (q j) (b j)) ∧
      L j - 2 * |a.W Ta| ≤ L' j := by
    filter_upwards [hsmall, hbig, hL.eventually_ge_atTop 0] with j h1 h2 hL0
    obtain ⟨d, hd0, hd1, -, hlife, hpath, -⟩ := hal j
    have hd2 : (d : ℝ) ≤ 2 := by
      have h3 := (abs_le.1 (hd1.trans ((le_abs_self _).trans h1))).2
      linarith
    have hbfin : (b j).life ≠ ⊤ := by
      rw [hlife]
      exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) hfin
    have hbT : (b j).life.toNNReal = d ^ 2 * Ta := by
      rw [hlife, ENNReal.toNNReal_mul, ENNReal.toNNReal_pow, ENNReal.toNNReal_coe, ← hTadef]
    have hR : ∀ u : ℝ≥0, (u : ℝ≥0∞) ≤ (b j).life → ‖(b j).η u‖ ≤ 2 * Real.sqrt (L j) := by
      intro u hu
      have hd2ne : (d : ℝ≥0) ^ 2 ≠ 0 := pow_ne_zero 2 hd0.ne'
      set t : ℝ≥0 := u / d ^ 2 with htdef
      have hut : d ^ 2 * t = u := by
        rw [htdef, mul_div_cancel₀ _ hd2ne]
      have htT : t ≤ Ta := by
        rw [← ENNReal.coe_toNNReal hbfin, hbT, ENNReal.coe_le_coe] at hu
        rw [htdef, div_le_iff₀ (pow_pos hd0 2), mul_comm]
        exact hu
      have htl : (t : ℝ≥0∞) ≤ a.life := hTa ▸ ENNReal.coe_le_coe.2 htT
      rw [← hut, (hpath t htl).1, norm_mul, Complex.norm_real, Real.norm_of_nonneg d.coe_nonneg]
      exact mul_le_mul hd2 ((hCa t ⟨bot_le, htT⟩).trans h2) (norm_nonneg _) zero_le_two
    have hwb : ∀ s i, i < ((q j).2.1.atSide s).length →
        i < ((farRight (q j).2.1 (L j) (farWeight (q j).2.1)).atSide s).length := by
      intro s i hi
      cases s
      · exact hi
      · change i < ((q j).2.1.right ++ [(L j, farWeight (q j).2.1)]).length
        rw [List.length_append]
        exact Nat.lt_add_right _ hi
    have hF := follows_of_agree (hb j) (hc j) hbfin (hag j) hR hwb
    refine ⟨afterFire_farCur (hb j) (hc j) hbfin hF, ?_⟩
    have hcfin : (c j).life ≠ ⊤ := by rw [hF.life]; exact hbfin
    have hcT : (c j).life.toNNReal = (b j).life.toNNReal := by rw [hF.life]
    have hlen : (q j).2.1.right.length <
        (farRight (q j).2.1 (L j) (farWeight (q j).2.1)).right.length := by
      change _ < ((q j).2.1.right ++ [(L j, farWeight (q j).2.1)]).length
      rw [List.length_append]
      exact Nat.lt_succ_self _
    have hcl := (hc j).2.2.2.2.2.2.1 (c j).life.toNNReal (ENNReal.coe_toNNReal hcfin)
    have hV := hcl.2.2.2.2 ⟨_, hlen⟩
    have hxR : (farRight (q j).2.1 (L j) (farWeight (q j).2.1)).xR ⟨_, hlen⟩ = L j := by
      change (((q j).2.1.right ++ [(L j, farWeight (q j).2.1)]).get
        ⟨(q j).2.1.right.length, hlen⟩).1 = L j
      simp
    have hdr : Continuous (c j).toDrive.realDriver :=
      (hc j).2.1.comp continuous_real_toNNReal
    have hdr0 : (c j).toDrive.realDriver 0 = 0 := by
      change (c j).W (Real.toNNReal 0) = 0
      rw [Real.toNNReal_zero]
      exact (hc j).2.2.1
    have hle := N8_3.le_rightImg hdr hdr0 hL0 (t := ((b j).life.toNNReal : ℝ)) (NNReal.coe_nonneg _)
    have hVeq : (c j).V .right (q j).2.1.right.length (b j).life.toNNReal =
        MartChar.RealFlow.rightImg (c j).toDrive.realDriver (L j)
          ((b j).life.toNNReal : ℝ) := by
      rw [← hcT, ← hxR]
      exact hV
    have hW : (c j).W (b j).life.toNNReal = d * a.W Ta := by
      rw [show (c j).W = (b j).W from hF.drive, hbT]
      exact (hpath Ta hTa.le).2
    have hWle : (d : ℝ) * a.W Ta ≤ 2 * |a.W Ta| :=
      (mul_le_mul_of_nonneg_left (le_abs_self _) d.coe_nonneg).trans
        (mul_le_mul_of_nonneg_right hd2 (abs_nonneg _))
    simp only [hL'def]
    rw [hVeq, hW]
    linarith
  obtain ⟨M, hM⟩ := FiniteTravel hk h ha hb hpos hfin he hal
  have h1 : (afterFire p a).2.1 = a.reword p.2.1 Ta := by
    unfold afterFire
    rw [if_neg hfin]
    exact N42_1WordReads.rewordC_eq ha.2.2.2.2.2.2.2.2 _
  have htot : -2 < (afterFire p a).2.1.total .right := by
    rw [h1, N6_3.total_reword]
    exact ht
  have hsep' : sepSiteCount .right (afterFire p a).2.1 < N := by
    rw [h1]
    exact (ha.2.2.2.2.2.2.1 Ta hTa).2.1.trans_le (Nat.lt_succ_iff.1 hsep)
  have hL' : Tendsto L' atTop atTop := by
    refine tendsto_atTop_mono' atTop (hstep.mono fun j hj => hj.2) ?_
    exact tendsto_atTop_add_const_right _ _ hL
  have hlim := IH _ _ (fun n => L' (n + M)) hM htot (hL'.comp (tendsto_add_atTop_nat M)) hsep' 
  refine (tendsto_add_atTop_iff_nat M).1 (hlim.congr' ?_)
  filter_upwards [(tendsto_add_atTop_nat M).eventually hstep] with n hn
  rw [hn.1]

/-- One firing of the pass with one far mark. -/
theorem far_fire {k : ℝ} (hk : ordinary k) {p : CodedCursor} {q : ℕ → CodedCursor}
    {L : ℕ → ℝ} (h : Travels k .right p q) (ht : -2 < p.2.1.total .right)
    (hr : p.2.1.ready) (hL : Tendsto L atTop atTop) (hb : ∀ n, Beyond (q n).2.1 (L n))
    {φ : Curve → ℝ} (hφ : Continuous φ) {C : ℝ} (hC : 0 ≤ C) (hbd : ∀ x, |φ x| ≤ C)
    {N : ℕ} (IH : FarAt k φ N) (hsep : sepSiteCount .right p.2.1 < N + 1) :
    Tendsto (fun n => passValue k .right (N + 2) (arcTest φ) (farCur (L n) (q n))) atTop
      (𝓝 (passValue k .right (N + 1) (arcTest φ) p)) := by
  have hf : Measurable (arcTest φ) := measurable_arcTest hφ
  have hfb : ∀ p, |arcTest φ p| ≤ C := fun p => hbd _
  have hV := PassValueMeas hk .right N hf hC hfb
  have hV1 := PassValueMeas hk .right (N + 1) hf hC hfb
  obtain ⟨J, ε, B, hε, hB, hmarg, hloss⟩ := far_coupling hk h ht hr hL hb
  obtain ⟨hready, -, -⟩ := pass_cases (k := k) h.good h.goods h.moving
  have hqr : ∀ n, (q n).2.1.ready := fun n => (hready n).2 hr
  set w : ℕ → Word := fun n => (q n).2.1 with hwdef
  set far : ℕ → Word := fun n => farRight (w n) (L n) (farWeight (w n)) with hfardef
  have hfargood : ∀ n, PassWordOK k .right (far n) := fun n => good_farRight (h.goods n) (hb n)
  have hfarr : ∀ n, (far n).ready := fun n =>
    (ready_farRight_iff (fun x hx => (beyond_right (hb n) x hx).le) (beyond_pos (hb n))).2 (hqr n)
  set μ : Measure Stage := stageLaw k p.2.1 with hμdef
  haveI : IsProbabilityMeasure μ :=
    StageLaw.isProbabilityMeasure_of_isStageLaw (N2_6.isStageLaw_stageLaw hk.1 h.good.1)
  set ν : ℕ → Measure (Stage × Stage) := fun n => (J n).map Prod.snd with hνdef
  have hcp : ∀ n, Coupling (J n) μ (ν n) := fun n => ⟨(hmarg n).1, rfl⟩
  have hν1 : ∀ n, (ν n).map Prod.fst = stageLaw k (w n) := fun n => by
    simp only [hνdef]
    rw [Measure.map_map measurable_fst measurable_snd]
    exact (hmarg n).2.1
  have hν2 : ∀ n, (ν n).map Prod.snd = stageLaw k (far n) := fun n => by
    simp only [hνdef]
    rw [Measure.map_map measurable_snd measurable_snd]
    exact (hmarg n).2.2
  -- the facts that hold almost surely under the marginals
  set X1 : ℕ → Stage → Prop := fun n a => FireOK k .right (w n) a with hX1
  set X2 : ℕ → Stage → Prop := fun n a => FireOK k .right (far n) a ∧ 0 < a.life ∧
    a ∈ N4_6Gen.Gen ∧ a ∈ N2_8Transfer.G8 with hX2
  have hae1 : ∀ n, ∀ᵐ y ∂ν n, X1 n y.1 := fun n => by
    have h1 : ∀ᵐ a ∂(ν n).map Prod.fst, X1 n a := by
      rw [hν1 n]
      exact (FireLaw hk (h.goods n) (hqr n)).2
    exact ae_of_ae_map measurable_fst.aemeasurable h1
  have hae2 : ∀ n, ∀ᵐ y ∂ν n, X2 n y.2 := fun n => by
    have h1 : ∀ᵐ a ∂(ν n).map Prod.snd, X2 n a := by
      rw [hν2 n]
      filter_upwards [(FireLaw hk (hfargood n) (hfarr n)).2,
        N6_2Assembly.ae_life_pos hk (hfarr n), N8_2Arc.ae_gen_stageLaw hk.1 (hfargood n).1,
        ae_G8 hk (hfarr n)] with a h1 h2 h3 h4
      exact ⟨h1, h2, h3, h4⟩
    exact ae_of_ae_map measurable_snd.aemeasurable h1
  set f : Stage → ℝ := fun a => passValue k .right N (arcTest φ) (afterFire p a) with hfdef
  set g : ℕ → Stage × Stage → ℝ := fun n y =>
    passValue k .right (N + 1) (arcTest φ) (afterFire (farCur (L n) (q n)) y.2) with hgdef
  have hfm : Measurable f := hV.2.1.comp (CursorMoves k .right p).1
  have hgm : ∀ n, Measurable (g n) := fun n =>
    hV1.2.1.comp ((CursorMoves k .right _).1.comp measurable_snd)
  set R : ℕ → Stage → Stage × Stage → Prop := fun n a y =>
    AlignAt p.2.1 (w n) (ε n) a y.1 ∧ AgreeWithin (w n) (2 * Real.sqrt (L n)) y.1 y.2 ∧
      (a.life = ⊤ → CutR (B n) (L n) a y.2) ∧ X1 n y.1 ∧ X2 n y.2 with hRdef
  have hRloss : Tendsto (fun n => J n {p | ¬ R n p.1 p.2}) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hloss
      (fun n => bot_le) (fun n => ?_)
    have h0 : ∀ᵐ x ∂J n, X1 n x.2.1 ∧ X2 n x.2.2 := by
      have h1 := (hae1 n).and (hae2 n)
      exact ae_of_ae_map measurable_snd.aemeasurable h1
    refine measure_mono_ae ?_
    filter_upwards [h0] with x hx hnot
    change ¬ _ at hnot ⊢
    intro hc'
    exact hnot ⟨hc'.1, hc'.2.1, hc'.2.2, hx.1, hx.2⟩
  have hseq : ∀ᵐ a ∂μ, ∀ (m : ℕ → ℕ), Tendsto m atTop atTop → ∀ y : ℕ → Stage × Stage,
      (∀ j, R (m j) a (y j)) → Tendsto (fun j => g (m j) (y j)) atTop (𝓝 (f a)) := by
    filter_upwards [(FireLaw hk h.good hr).2, N6_2Assembly.ae_life_pos hk hr] with a ha hpos
    intro m hm y hR
    have h' := TravelSub h hm
    have hLm : Tendsto (fun j => L (m j)) atTop atTop := hL.comp hm
    by_cases htop : a.life = ⊤
    · have hdone : (afterFire p a).2.2.1 = true := by
        unfold afterFire
        rw [if_pos htop]
      have h1 : f a = passValue k .right (N + 1) (arcTest φ) (afterFire p a) := by
        simp only [hfdef]
        rw [hV.2.2.2.1 _ hdone, hV1.2.2.2.1 _ hdone]
      rw [h1]
      exact far_done hk h' (fun j => hb (m j)) hLm (hB.comp hm) ha htop
        (c := fun j => (y j).2) (fun j => (hR j).2.2.2.2.1) (fun j => (hR j).2.2.2.2.2.1)
        (fun j => (hR j).2.2.2.2.2.2.1) (fun j => (hR j).2.2.2.2.2.2.2)
        (fun j => (hR j).2.2.1 htop) hφ hC hbd (N + 1)
    · exact far_live hk h' ht hLm ha hpos htop (b := fun j => (y j).1) (c := fun j => (y j).2)
        (fun j => (hR j).2.2.2.1) (fun j => (hR j).2.2.2.2.1) (hε.comp hm) (fun j => (hR j).1)
        (fun j => (hR j).2.1) IH hsep
  haveI : Nonempty N2_3.StageCode := ⟨N2_3.code (N2_3.decode default)⟩
  haveI := N2_3.standardBorelSpace_stageCode
  have hMIP : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n => J n {p | δ ≤ |g n p.2 - f p.1|}) atTop (𝓝 0) := by
    intro δ hδ
    refine MatchInProbability (Z := N2_3.StageCode × N2_3.StageCode) hcp
      (encode := fun y => (N2_3.code y.1, N2_3.code y.2))
      (read := fun z => (N2_3.decode z.1, N2_3.decode z.2))
      ((N2_3.measurable_code.comp measurable_fst).prodMk
        (N2_3.measurable_code.comp measurable_snd))
      ((N2_3.measurable_decode.comp measurable_fst).prodMk
        (N2_3.measurable_decode.comp measurable_snd))
      (fun n => ?_) hfm hgm (R := R) hRloss hseq hδ
    have h1 : ∀ᵐ y ∂ν n, N2_3.decode (N2_3.code y.1) = y.1 := by
      have h1 : ∀ᵐ a ∂(ν n).map Prod.fst, N2_3.decode (N2_3.code a) = a := by
        rw [hν1 n]
        exact StrongMarkov.ae_decode_stage hk.1 (h.goods n).1
      exact ae_of_ae_map measurable_fst.aemeasurable h1
    have h2 : ∀ᵐ y ∂ν n, N2_3.decode (N2_3.code y.2) = y.2 := by
      have h2 : ∀ᵐ a ∂(ν n).map Prod.snd, N2_3.decode (N2_3.code a) = a := by
        rw [hν2 n]
        exact StrongMarkov.ae_decode_stage hk.1 (hfargood n).1
      exact ae_of_ae_map measurable_snd.aemeasurable h2
    filter_upwards [h1, h2] with y h1 h2
    exact Prod.ext h1 h2
  have hlim := MarginalTests hcp hfm hgm hC (fun a => hV.2.2.1 _) (fun n y => hV1.2.2.1 _) hMIP
  have hp : passValue k .right (N + 1) (arcTest φ) p = ∫ a, f a ∂μ :=
    FireValue hk h.good h.live hr N hf hC hfb
  have hq : ∀ n, passValue k .right (N + 2) (arcTest φ) (farCur (L n) (q n)) =
      ∫ y, g n y ∂ν n := by
    intro n
    have hm1 : Measurable fun a => passValue k .right (N + 1) (arcTest φ)
        (afterFire (farCur (L n) (q n)) a) := hV1.2.1.comp (CursorMoves k .right _).1
    rw [FireValue (p := farCur (L n) (q n)) hk (hfargood n) (h.lives n) (hfarr n) (N + 1) hf hC
      hfb]
    change ∫ a, _ ∂stageLaw k (far n) = _
    rw [← hν2 n, integral_map measurable_snd.aemeasurable hm1.aestronglyMeasurable]
  rw [hp]
  exact hlim.congr fun n => (hq n).symm

/-- The marks of nearby words stay inside any radius that grows. -/
theorem eventually_beyond {w : Word} {v : ℕ → Word} (hm : PassMoving w v) {L : ℕ → ℝ}
    (hL : Tendsto L atTop atTop) : ∀ᶠ n in atTop, Beyond (v n) (L n) := by
  have hpos : ∀ s : Side, ∀ᶠ n in atTop, ∀ i ∈ Finset.range (w.atSide s).length,
      |N8_2PassPrem.pos (v n) s i| < L n := by
    intro s
    rw [eventually_all_finset]
    intro i _
    have h1 := (hm.2.2.1 s i).abs
    filter_upwards [h1.eventually (Iio_mem_nhds (lt_add_one _)),
      hL.eventually_ge_atTop (|N8_2PassPrem.pos w s i| + 1)] with n h2 h3
    exact lt_of_lt_of_le h2 h3
  filter_upwards [hpos .left, hpos .right, hL.eventually_gt_atTop 0] with n hl hr h0 x hx
  have hside : ∀ s : Side, (∀ i ∈ Finset.range (w.atSide s).length,
      |N8_2PassPrem.pos (v n) s i| < L n) → ∀ q ∈ (v n).atSide s, |q.1| < L n := by
    intro s hs q hq
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hq
    have hlen : ((v n).atSide s).length = (w.atSide s).length := by
      simpa using congrArg List.length (hm.1 n s)
    have h2 := hs i (Finset.mem_range.2 (hlen ▸ hi))
    unfold N8_2PassPrem.pos at h2
    rwa [List.getD_eq_getElem _ _ hi] at h2
  rcases mem_marks_iff.1 hx with rfl | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
  · simpa using h0
  · exact hside .left hl q hq
  · exact hside .right hr q hq

/-- The total weight on a side is the same for moving words. -/
theorem total_moving {w : Word} {v : ℕ → Word} (hm : PassMoving w v) (n : ℕ) (s : Side) :
    (v n).total s = w.total s := by
  have h : ∀ u : Word, u.total s = ((u.atSide s).map Prod.snd).sum := fun u => by
    rw [N8_2Totals.total_eq']
  rw [h, h, hm.1 n s]

/-- Passes with one far mark converge, by induction on the number of sites. -/
theorem farAt {k : ℝ} (hk : ordinary k) {φ : Curve → ℝ} (hφ : Continuous φ) {C : ℝ}
    (hC : 0 ≤ C) (hbd : ∀ x, |φ x| ≤ C) (N : ℕ) : FarAt k φ N := by
  induction N with
  | zero => exact fun p q L _ _ _ h => absurd h (Nat.not_lt_zero _)
  | succ N IH =>
    intro p q L h ht hL hsep
    have hf : Measurable (arcTest φ) := measurable_arcTest hφ
    have hfb : ∀ p, |arcTest φ p| ≤ C := fun p => hbd _
    obtain ⟨hready, hempty, -⟩ := pass_cases (k := k) h.good h.goods h.moving
    obtain ⟨M0, hM0⟩ := eventually_atTop.1 (eventually_beyond h.moving hL)
    by_cases hr : p.2.1.ready
    · refine (tendsto_add_atTop_iff_nat M0).1 ?_
      exact far_fire hk (TravelSub h (tendsto_add_atTop_nat M0)) ht hr
        (hL.comp (tendsto_add_atTop_nat M0)) (fun n => hM0 _ (Nat.le_add_left _ _)) hφ hC hbd IH
        hsep
    have hqr : ∀ n, ¬(q n).2.1.ready := fun n hn => hr ((hready n).1 hn)
    have hfarr : ∀ n, M0 ≤ n → ¬(farCur (L n) (q n)).2.1.ready := fun n hn h1 =>
      hqr n ((ready_farRight_iff (fun x hx => (beyond_right (hM0 n hn) x hx).le)
        (beyond_pos (hM0 n hn))).1 h1)
    by_cases he : p.2.1.sites .right ∩ Side.right.ray = ∅
    · have hlim := ValueLimit hk h (N + 1) hφ hC hbd
      refine hlim.congr' ?_
      filter_upwards [eventually_ge_atTop M0] with n hn
      refine (value_far_ray hk ⟨h.goods n, ?_, h.lives n, beyond_pos (hM0 n hn),
        beyond_right (hM0 n hn)⟩ (hqr n) (hfarr n hn) ((hempty n).2 he) (h.tips n) hφ hC hbd
        N N).symm
      rw [total_moving h.moving n]
      exact ht
    · have hne : (p.2.1.sites .right ∩ Side.right.ray).Nonempty := Set.nonempty_iff_ne_empty.2 he
      have hqne : ∀ n, ((q n).2.1.sites .right ∩ Side.right.ray).Nonempty := fun n =>
        Set.nonempty_iff_ne_empty.2 fun h1 => he ((hempty n).1 h1)
      obtain ⟨M, hM⟩ := WalkLine h hk hr hne
      have hco := N7_3Base.connect_ok hk h.good hr hne
      have hword : (afterWalk k .right p).2.1 =
          p.2.1.atNewRoot k (connectX .right p.2.1) := by
        unfold afterWalk
        rw [if_neg he]
        exact N42_1UpdateExact.root_eq h.good.1 k _
      have htot : -2 < (afterWalk k .right p).2.1.total .right := by
        rw [hword, N8_2Totals.total_atNewRoot hk.1 h.good.1]
        exact ht
      have hsep' : sepSiteCount .right (afterWalk k .right p).2.1 < N := by
        rw [hword]
        exact lt_of_lt_of_le hco.2 (Nat.lt_succ_iff.1 hsep)
      -- the walk step is bounded: a site of the limit stays a site of the nearby words
      obtain ⟨x0, ⟨β, hx0⟩, hx0r⟩ := hne
      have hx0p : 0 < x0 := by simpa [Side.ray, Side.sign] using hx0r
      obtain ⟨i, hi, hxi⟩ := List.mem_iff_getElem.1 (show (x0, β) ∈ p.2.1.atSide .right from hx0)
      have hposi : N8_2PassPrem.pos p.2.1 .right i = x0 := by
        unfold N8_2PassPrem.pos
        rw [List.getD_eq_getElem _ _ hi, hxi]
      have hbound : ∀ᶠ n in atTop, connectX .right (q n).2.1 ≤ x0 + 1 := by
        have h1 := h.moving.2.2.1 .right i
        rw [hposi] at h1
        filter_upwards [h1.eventually (Ioo_mem_nhds hx0p (lt_add_one x0))] with n hn
        have hlen : ((q n).2.1.atSide .right).length = (p.2.1.atSide .right).length := by
          simpa using congrArg List.length (h.moving.1 n .right)
        have hin : i < ((q n).2.1.atSide .right).length := hlen ▸ hi
        have hmem : N8_2PassPrem.pos (q n).2.1 .right i ∈
            (q n).2.1.sites .right ∩ Side.right.ray := by
          refine ⟨⟨(((q n).2.1.atSide .right)[i]).2, ?_⟩, ?_⟩
          · unfold N8_2PassPrem.pos
            rw [List.getD_eq_getElem _ _ hin]
            exact List.getElem_mem hin
          · simpa [Side.ray, Side.sign] using hn.1
        have hle : sInf (abs '' ((q n).2.1.sites .right ∩ Side.right.ray)) ≤
            |N8_2PassPrem.pos (q n).2.1 .right i| :=
          csInf_le ⟨0, fun y ⟨z, _, hz⟩ => hz ▸ abs_nonneg z⟩ ⟨_, hmem, rfl⟩
        unfold connectX
        rw [show Side.right.sign = 1 from rfl, one_mul]
        exact hle.trans (by rw [abs_of_pos hn.1]; exact hn.2.le)
      set L' : ℕ → ℝ := fun n => L n - connectX .right (q n).2.1 with hL'def
      have hL' : Tendsto L' atTop atTop := by
        refine tendsto_atTop_mono' atTop (f₁ := fun n => L n - (x0 + 1)) ?_ ?_
        · filter_upwards [hbound] with n hn
          simp only [hL'def]
          linarith
        · simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-(x0 + 1)) hL
      have hlim := IH _ _ (fun n => L' (n + M)) hM htot (hL'.comp (tendsto_add_atTop_nat M)) hsep'
      have hp : passValue k .right (N + 1) (arcTest φ) p =
          passValue k .right N (arcTest φ) (afterWalk k .right p) :=
        WalkValue hk h.good h.live hr N hf hC hfb
      rw [hp]
      refine (tendsto_add_atTop_iff_nat M).1 (hlim.congr' ?_)
      filter_upwards [(tendsto_add_atTop_nat M).eventually (eventually_ge_atTop M0)] with n hn
      have hb := hM0 _ hn
      have hgf : PassWordOK k .right (farCur (L (n + M)) (q (n + M))).2.1 :=
        good_farRight (h.goods _) hb
      have hstep := afterWalk_far hk (p := q (n + M)) (h.goods _).1
        (by rw [total_moving h.moving]; exact ht) (beyond_pos hb) (beyond_right hb) (hqne _)
      rw [show N + 1 + 1 = (N + 1) + 1 from rfl,
        WalkValue (p := farCur (L (n + M)) (q (n + M))) hk hgf (h.lives _) (hfarr _ hn) (N + 1) hf
          hC hfb, hstep]

end IGBlueprint.Lib.N8_4
