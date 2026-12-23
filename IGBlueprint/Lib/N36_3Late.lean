import IGBlueprint.S36CLEData
import IGBlueprint.S35Targets
import IGBlueprint.Lib.N35_3Transfer
import IGBlueprint.Lib.N21_1DiskImageAC
import IGBlueprint.Lib.N21_1PairGlobalRadial
import IGBlueprint.Lib.BesselAe

/-!
# Node 36.3: the opening gap of a CLE branch at time zero

For `4 < K < 8` the gap between the driver and the force point of a branch of the usual tree
starts at zero, returns to zero at arbitrarily small times and is not identically zero near time
zero (comparison with a Bessel process of dimension below two).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology InteractingSLE InteractingSLE.Bessel
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N36_3

/-- The opening gap of a radial path of the usual tree. -/
def openGap (r : Radial) (t : ℝ≥0) : ℝ := r.W t + fullTurn - r.V 2 t

/-- The gap starts at zero, is zero and positive at arbitrarily small positive times. -/
def EarlyGap (r : Radial) : Prop :=
  Continuous (openGap r) ∧ openGap r 0 = 0 ∧
    (∀ δ : ℝ, 0 < δ → ∃ t : ℝ≥0, 0 < t ∧ (t : ℝ) < δ ∧ openGap r t = 0) ∧
    ∀ δ : ℝ, 0 < δ → ∃ t : ℝ≥0, 0 < t ∧ (t : ℝ) < δ ∧ 0 < openGap r t

/-- `EarlyGap` read on rational times. -/
def EarlyGapQ (r : Radial) : Prop :=
  (Continuous r.W ∧ ∀ i, Continuous (r.V i)) ∧ openGap r 0 = 0 ∧
    (∀ n : ℕ, ∃ m : ℕ, ∀ k : ℕ, ∃ q : ℚ, (1/(m+1) : ℝ) ≤ q ∧ (q:ℝ) ≤ 1/(n+1) ∧
      |openGap r (q:ℝ).toNNReal| ≤ 1/(k+1)) ∧
    ∀ n : ℕ, ∃ q : ℚ, 0 < (q:ℝ) ∧ (q:ℝ) < 1/(n+1) ∧ 0 < openGap r (q:ℝ).toNNReal

theorem measurableSet_earlyGapQ :
    MeasurableSet {r : Radial | r.life = ⊤ → EarlyGapQ r} := by
  have hco : Measurable fun r : Radial =>
      (r.W, r.V, r.life, decide (Continuous r.W ∧ ∀ i, Continuous (r.V i))) :=
    comap_measurable _
  have hW : ∀ t, Measurable fun r : Radial => r.W t :=
    fun t => (measurable_pi_apply t).comp hco.fst
  have hV : ∀ t, Measurable fun r : Radial => r.V 2 t := fun t =>
    (measurable_pi_apply t).comp ((measurable_pi_apply 2).comp hco.snd.fst)
  have hg : ∀ t, Measurable fun r : Radial => openGap r t := fun t =>
    ((hW t).add_const _).sub (hV t)
  have hC : MeasurableSet {r : Radial | Continuous r.W ∧ ∀ i, Continuous (r.V i)} := by
    have h := hco.snd.snd.snd (measurableSet_singleton true)
    convert h using 1
    ext r
    simp
  have hL : MeasurableSet {r : Radial | r.life = ⊤} :=
    hco.snd.snd.fst (measurableSet_singleton ⊤)
  refine hL.imp (hC.inter ((measurableSet_eq_fun (hg 0) measurable_const).inter
    (MeasurableSet.inter ?_ ?_)))
  · refine measurableSet_setOf.2 (Measurable.forall fun n => Measurable.exists fun m =>
      Measurable.forall fun k => Measurable.exists fun q => ?_)
    exact measurable_const.and (measurable_const.and
      (measurableSet_setOf.1 (measurableSet_le (hg _).abs measurable_const)))
  · refine measurableSet_setOf.2 (Measurable.forall fun n => Measurable.exists fun q => ?_)
    exact measurable_const.and (measurable_const.and
      (measurableSet_setOf.1 (measurableSet_lt measurable_const (hg _))))

theorem earlyGap_of_rat {r : Radial} (h : EarlyGapQ r) : EarlyGap r := by
  obtain ⟨hC, h0, hz, hn⟩ := h
  have hc : Continuous (openGap r) := (hC.1.add continuous_const).sub (hC.2 2)
  have hcr : Continuous fun s : ℝ => openGap r s.toNNReal := hc.comp continuous_real_toNNReal
  refine ⟨hc, h0, fun δ hδ => ?_, fun δ hδ => ?_⟩
  · obtain ⟨n, hnδ⟩ := exists_nat_one_div_lt hδ
    obtain ⟨m, hm⟩ := hz n
    set I := Icc (1/(m+1) : ℝ) (1/(n+1)) with hI
    have hne : I.Nonempty := by
      obtain ⟨q, h1, h2, -⟩ := hm 0
      exact ⟨q, h1, h2⟩
    obtain ⟨s, hs, hmin⟩ := isCompact_Icc.exists_isMinOn hne hcr.abs.continuousOn
    have hzero : openGap r s.toNNReal = 0 := by
      refine abs_nonpos_iff.1 (le_of_forall_pos_lt_add fun ε hε => ?_)
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      obtain ⟨q, h1, h2, h3⟩ := hm k
      rw [zero_add]
      exact ((isMinOn_iff.1 hmin q ⟨h1, h2⟩).trans h3).trans_lt hk
    have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs.1
    exact ⟨s.toNNReal, Real.toNNReal_pos.2 hs0,
      by rw [Real.coe_toNNReal s hs0.le]; exact hs.2.trans_lt hnδ, hzero⟩
  · obtain ⟨n, hnδ⟩ := exists_nat_one_div_lt hδ
    obtain ⟨q, h1, h2, h3⟩ := hn n
    exact ⟨(q:ℝ).toNNReal, Real.toNNReal_pos.2 h1,
      by rw [Real.coe_toNNReal _ h1.le]; exact h2.trans hnδ, h3⟩

theorem earlyGapQ_of {r : Radial} (hC : Continuous r.W ∧ ∀ i, Continuous (r.V i))
    (h : EarlyGap r) : EarlyGapQ r := by
  obtain ⟨hc, h0, hz, hn⟩ := h
  have hcr : Continuous fun s : ℝ => openGap r s.toNNReal := hc.comp continuous_real_toNNReal
  refine ⟨hC, h0, fun n => ?_, fun n => ?_⟩
  · obtain ⟨t, ht0, htn, htz⟩ := hz (1/(n+1)) (by positivity)
    have ht0' : (0:ℝ) < t := ht0
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt ht0'
    refine ⟨m, fun k => ?_⟩
    have hopen : IsOpen (Ioo (1/(m+1) : ℝ) (1/(n+1)) ∩
        {s : ℝ | |openGap r s.toNNReal| < 1/(k+1)}) :=
      isOpen_Ioo.inter (isOpen_lt hcr.abs continuous_const)
    have hmem : (t:ℝ) ∈ Ioo (1/(m+1) : ℝ) (1/(n+1)) ∩
        {s : ℝ | |openGap r s.toNNReal| < 1/(k+1)} := by
      refine ⟨⟨hm, htn⟩, ?_⟩
      show |openGap r (t:ℝ).toNNReal| < 1/(k+1)
      rw [Real.toNNReal_coe, htz, abs_zero]
      positivity
    obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open hopen ⟨_, hmem⟩
    exact ⟨q, hq.1.1.le, hq.1.2.le, le_of_lt hq.2⟩
  · obtain ⟨t, ht0, htn, htz⟩ := hn (1/(n+1)) (by positivity)
    have hopen : IsOpen (Ioo (0 : ℝ) (1/(n+1)) ∩ {s : ℝ | 0 < openGap r s.toNNReal}) :=
      isOpen_Ioo.inter (isOpen_lt continuous_const hcr)
    have hmem : (t:ℝ) ∈ Ioo (0 : ℝ) (1/(n+1)) ∩ {s : ℝ | 0 < openGap r s.toNNReal} :=
      ⟨⟨ht0, htn⟩, by
        show 0 < openGap r (t:ℝ).toNNReal
        rwa [Real.toNNReal_coe]⟩
    obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open hopen ⟨_, hmem⟩
    exact ⟨q, hq.1.1, hq.1.2, hq.2⟩

theorem cot_reflect_late (x : ℝ) : Real.cot ((2*π-x)/2) = -Real.cot (x/2) := by
  have h : (2*π-x)/2 = π - x/2 := by ring
  rw [h, Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.cos_pi_sub, Real.sin_pi_sub,
    neg_div]

/-- The circular word of a branch of the usual tree. -/
def cleCircle (K l : ℝ) : CircleWord :=
  ⟨l, [(l,0,0), (fullTurn,0,0), (l+fullTurn,K-6,0), (l+fullTurn,0,0)]⟩

theorem circular_cle (K : ℝ) (u : ℂ) :
    (cleWord K).circular K u = cleCircle K (2*u.arg) := by
  have hl : (cleWord K).total .left = K-6 := by
    show ∑ i : Fin 1, ([((0:ℝ), K-6)].get i).2 = K-6
    rw [Fin.sum_univ_one]
    rfl
  have hr : (cleWord K).total .right = 0 := by
    show ∑ i : Fin 0, (([] : List (ℝ × ℝ)).get i).2 = 0
    rw [Fin.sum_univ_zero]
  have hb : (cleWord K).balance K = 0 := by
    rw [Word.balance, hl, hr]
    ring
  have e1 : (cleWord K).left = [(0, K-6)] := rfl
  have e2 : (cleWord K).right = [] := rfl
  simp [Word.circular, cleCircle, hb, e1, e2]

theorem cot_half_le {y : ℝ} (hy : y ∈ Ioo 0 (2*π)) : Real.cot (y/2) ≤ 2/y := by
  have h1 : 0 < y/2 := by linarith [hy.1]
  have h2 : y/2 < π := by linarith [hy.2]
  have e : (2:ℝ)/y = (y/2)⁻¹ := by rw [inv_div]
  have hs : 0 < Real.sin (y/2) := Real.sin_pos_of_pos_of_lt_pi h1 h2
  rw [e, Real.cot_eq_cos_div_sin]
  by_cases h : y/2 < π/2
  · have hc : 0 < Real.cos (y/2) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h⟩
    have ht := Real.lt_tan h1 h
    rw [Real.tan_eq_sin_div_cos] at ht
    rw [← inv_div]
    exact (inv_anti₀ h1 ht.le)
  · have hc : Real.cos (y/2) ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le (not_lt.1 h) (by linarith [Real.pi_pos])
    exact (div_nonpos_of_nonpos_of_nonneg hc hs.le).trans (inv_nonneg.2 h1.le)

/-- Under the radial law of a branch of the usual tree the gap has the early behaviour. -/
theorem radial_earlyGapQ {K : ℝ} (hK4 : 4 < K) (hK8 : K < 8) (l : ℝ)
    (ha : (cleCircle K l).ordered) :
    ∀ᵐ r ∂radial K (0/Real.sqrt K) (cleCircle K l), r.life = ⊤ → EarlyGapQ r ∧ r.W 0 = l := by
  have hK0 : 0 < K := by linarith
  obtain ⟨e, F, X, B, hsde, hlaw⟩ := Classical.epsilon_spec
    (N21_1Pair.exists_radialLaw_all (μ := 0/Real.sqrt K) hK0 ha)
  change HasLawOn e.law X (radial K (0/Real.sqrt K) (cleCircle K l)) at hlaw
  rw [← hlaw.2]
  have hmeas : MeasurableSet {r : Radial | r.life = ⊤ → EarlyGapQ r ∧ r.W 0 = l} := by
    have hco : Measurable fun r : Radial =>
        (r.W, r.V, r.life, decide (Continuous r.W ∧ ∀ i, Continuous (r.V i))) :=
      comap_measurable _
    have e : {r : Radial | r.life = ⊤ → EarlyGapQ r ∧ r.W 0 = l} =
        {r : Radial | r.life = ⊤ → EarlyGapQ r} ∩ {r : Radial | r.life = ⊤ → r.W 0 = l} := by
      ext r
      exact imp_and
    rw [e]
    exact measurableSet_earlyGapQ.inter
      ((hco.snd.snd.fst (measurableSet_singleton ⊤)).imp
        (((measurable_pi_apply 0).comp hco.fst) (measurableSet_singleton l)))
  refine (ae_map_iff hlaw.1 hmeas).2 ?_
  obtain ⟨hprob, -, hB, -, hsol⟩ := hsde
  haveI := hprob
  have hBp : IsPreBrownianReal B e.law := hB.1.toIsPreBrownianReal
  have hBm : ∀ t, Measurable (B t) := fun t => (hB.2.1 t).mono (F.le t) le_rfl
  set c : ℝ := (K-4)/K with hc
  have hc0 : 0 < c := div_pos (by linarith) hK0
  have hc2 : c < 1/2 := by
    rw [hc, div_lt_iff₀ hK0]
    linarith
  filter_upwards [hsol, hB.1.cont, BesselAe.ae_zero_early_ae hBp hB.1.cont hBm hc0 hc2,
    hBp.eval_zero_ae_eq_zero] with ω hs hBc hbes hB0 hlife
  set r := X ω with hr
  set a := cleCircle K l with haa
  set i2 : a.Idx := ⟨2, by simp [haa, cleCircle]⟩ with hi2
  have hcont : Continuous r.W ∧ ∀ i, Continuous (r.V i) := ⟨hs.1.1, hs.1.2.1⟩
  have hle : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ r.life := fun t => by rw [hlife]; exact le_top
  have hgap : ∀ t, r.gap a i2 t = 2*π - openGap r t := fun t => by
    have h1 : a.offset i2 = 0 := by
      show 2*π*(((0 : ℤ)) : ℝ) = 0
      simp
    have h2 : i2.val = 2 := rfl
    simp only [Radial.gap, h1, h2, openGap, fullTurn]
    ring
  have hV : ∀ t, r.V 2 t = l + fullTurn + cotInt (r.gap a i2) t := fun t =>
    ((hs.2 t (hle t)).2.2.1 i2).2
  have hsum : ∀ t, (∑ i : a.Idx, a.ρ i * cotInt (r.gap a i) t) =
      (K-6) * cotInt (r.gap a i2) t := fun t => by
    rw [Finset.sum_eq_single i2]
    · rfl
    · intro i _ hi
      have hρ : a.ρ i = 0 := by
        have h4 : ∀ j : Fin 4, j.val ≠ 2 →
            ([(l,0,0), (fullTurn,0,0), (l+fullTurn,K-6,0),
              (l+fullTurn,0,(0:ℤ))].get j).2.1 = 0 := by
          intro j hj
          fin_cases j <;> first | rfl | exact absurd rfl hj
        exact h4 i fun h => hi (Fin.ext h)
      rw [hρ, zero_mul]
    · exact fun h => absurd (Finset.mem_univ _) h
  have hW : ∀ t : ℝ≥0, r.W t = l + Real.sqrt K * B t ω -
      (K-6) * cotInt (r.gap a i2) t / 2 := fun t => by
    have h := (hs.2 t (hle t)).2.2.2
    rw [hsum t] at h
    rw [h]
    simp [haa, cleCircle]
  have hIcot : ∀ t : ℝ≥0, cotInt (r.gap a i2) t =
      -∫ u in (0 : ℝ)..t, Real.cot (openGap r u.toNNReal/2) := fun t => by
    rw [cotInt, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun u _ => ?_
    beta_reduce
    rw [hgap, cot_reflect_late]
  have hY : ∀ t : ℝ≥0, openGap r t = Real.sqrt K * B t ω +
      (K-4)/2 * ∫ u in (0 : ℝ)..t, Real.cot (openGap r u.toNNReal/2) := fun t => by
    show r.W t + fullTurn - r.V 2 t = _
    rw [hW, hV, hIcot]
    ring
  have hy0 : openGap r 0 = 0 := by
    rw [hY 0, hB0]
    simp
  have hyc : Continuous (openGap r) := (hcont.1.add continuous_const).sub (hcont.2 2)
  have hae : ∀ t : ℝ≥0, ∀ᵐ u ∂volume.restrict (Icc 0 (t:ℝ)),
      openGap r u.toNNReal ∈ Ioo 0 (2*π) := fun t => by
    filter_upwards [((hs.2 t (hle t)).2.2.1 i2).1.1] with u hu
    rw [hgap] at hu
    exact ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hbound : ∀ t : ℝ≥0, 0 ≤ openGap r t := fun t => by
    have h := (hs.2 t (hle t)).1.2
    have h2 : (2 : ℕ) < (r.atCut a t).data.length := by
      simp [Radial.atCut, haa, cleCircle]
    have h3 := (h ⟨2, h2⟩).2
    have e : (r.atCut a t).gap ⟨2, h2⟩ = r.gap a i2 t := by
      simp [CircleWord.gap, CircleWord.v, CircleWord.offset, CircleWord.turns, Radial.atCut,
        Radial.gap, haa, cleCircle, hi2]
    rw [e, hgap] at h3
    linarith
  have hW0 : r.W 0 = l := by
    rw [hW 0, hB0]
    simp [cotInt]
  refine ⟨earlyGapQ_of hcont ⟨hyc, hy0, fun δ hδ => ?_, fun δ hδ => ?_⟩, hW0⟩
  · obtain ⟨Z, hZ, hz⟩ := hbes
    obtain ⟨t, ht0, htδ, htz⟩ := hz δ hδ
    refine ⟨t, ht0, htδ, ?_⟩
    have hsq : 0 < Real.sqrt K := Real.sqrt_pos.2 hK0
    have hss : Real.sqrt K * Real.sqrt K = K := Real.mul_self_sqrt hK0.le
    set f : ℝ → ℝ := fun s => (K-4)/(2*Real.sqrt K) * Real.cot (openGap r s.toNNReal/2) with hf
    have hint : IntervalIntegrable f volume 0 t := by
      have h := N21_1Pair.radial_cot_intervalIntegrable hs (hle t) i2
      refine (h.const_mul (-((K-4)/(2*Real.sqrt K)))).congr fun u _ => ?_
      simp only [hf, hgap, cot_reflect_late]
      ring
    have h0 := BesselDom.eq_zero_of_local (T := t) (X := Z) (b := fun s => B s ω)
      (G := fun s => openGap r s / Real.sqrt K) (f := f) (c := c) (x := 0) hc0.le hZ
      ((hyc.comp continuous_real_toNNReal).div_const _).continuousOn hint ?_ ?_
      (fun s _ => div_nonneg (hbound s) hsq.le) le_rfl htz
    · exact (div_eq_zero_iff.1 h0).resolve_right hsq.ne'
    · filter_upwards [(ae_restrict_iff' measurableSet_Icc).1 (hae t)] with s hsI hsm hpos
      have hy := hsI hsm
      have h1 := cot_half_le hy
      have hcoef : 0 ≤ (K-4)/(2*Real.sqrt K) := div_nonneg (by linarith) (by positivity)
      refine (mul_le_mul_of_nonneg_left h1 hcoef).trans_eq ?_
      have hy' : openGap r s.toNNReal ≠ 0 := hy.1.ne'
      rw [hc]
      field_simp
      rw [Real.sq_sqrt hK0.le]
      try ring
    · intro s _
      show openGap r s / Real.sqrt K = 0 + B s ω + ∫ u in (0 : ℝ)..s, f u
      rw [hY s, hf, intervalIntegral.integral_const_mul, zero_add]
      have hsq' := hsq.ne'
      field_simp
      try rw [Real.sq_sqrt hK0.le]
  · set t : ℝ≥0 := (δ/2).toNNReal with ht
    have htr : (t:ℝ) = δ/2 := Real.coe_toNNReal _ (by linarith)
    have hsub : Ioo (0:ℝ) t ⊆ Icc 0 (t:ℝ) := Ioo_subset_Icc_self
    have hne : (ae (volume.restrict (Ioo (0:ℝ) t))).NeBot := by
      rw [ae_neBot, Ne, Measure.restrict_eq_zero, Real.volume_Ioo, ENNReal.ofReal_eq_zero]
      rw [htr]
      linarith
    obtain ⟨u, hu, huI⟩ := ((ae_restrict_of_ae_restrict_of_subset hsub (hae t)).and
      (ae_restrict_mem measurableSet_Ioo)).exists
    refine ⟨u.toNNReal, Real.toNNReal_pos.2 huI.1, ?_, hu.1⟩
    rw [Real.coe_toNNReal u huI.1.le]
    have := huI.2
    rw [htr] at this
    linarith

/-- **A branch of the usual tree and its opening gap at time zero.** -/
theorem cle_earlyGap (h35 : type_of% @IGBlueprint.n35_3) {K : ℝ} (hK4 : 4 < K) (hK8 : K < 8)
    (hw : (cleWord K).branching K) {u : ℂ} (hu : u ∈ H) (U : Region) (x y : Sph) (f : SphereMap)
    (hf : StripChart f U x y) :
    ∀ᵐ h ∂(cleWord K).field K, let r := radialTarget K (cleWord K) u h
      r.life = ⊤ ∧ r.valid ∧ Tendsto r.tip atTop (𝓝 0) ∧ Continuous r.W ∧ r.W 0 = 2*u.arg ∧
        EarlyGap r := by
  have hK0 : 0 < K := by linarith
  have h1 := ((h35 K (cleWord K) hK4 hw U x y f hf).2.1 u hu).1
  obtain ⟨hlegal, -, -, -, hlaw, hgood⟩ := h1
  have hrad := radial_earlyGapQ hK4 hK8 (2*u.arg) (circular_cle K u ▸ hlegal.1)
  rw [← circular_cle K u, ← N35_3.diskK_fst K hK0 _ hlegal ((cleWord K).diskConstant K u)] at hrad
  have h2 := ae_of_ae_map measurable_fst.aemeasurable hrad
  rw [← hlaw.2] at h2
  filter_upwards [ae_of_ae_map hlaw.1 h2, hgood] with h hh hg
  obtain ⟨hQ, hW0⟩ := hh hg.1
  exact ⟨hg.1, hg.2.1, hg.2.2, hQ.1.1, hW0, earlyGap_of_rat hQ⟩

end IGBlueprint.Lib.N36_3
