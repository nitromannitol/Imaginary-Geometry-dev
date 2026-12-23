import IGBlueprint.Lib.N54_1FinThird
import IGBlueprint.Lib.N6_2Germ
import IGBlueprint.Lib.N43_3FinChoHit
import IGBlueprint.Lib.N1_2Mark

/-!
# Node 54.1: the contacts seen from the pocket

`touch`: step 2. The third line of `exists_third` touches the first bank at all small scales. At these points also the
first line touches it, so the added chord in the pocket of the first line visits the contacts of this line.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real ENNReal

namespace IGBlueprint.Lib.N54_1Fin

open IGBlueprint IGBlueprint.Lib.N27_4Fin IGBlueprint.Lib.N5_3Fin IGBlueprint.Lib.N7_3Fin

theorem side_opp_sign (e : Side) : e.opp.sign = -e.sign := by cases e <;> simp [Side.opp, Side.sign]

theorem trace_closed (X : Curve) : IsClosed X.trace :=
  (isCompact_Icc.image_of_continuousOn (N1_2.continuousOn_run X)).isClosed

theorem isOpen_ptBall (z : ℂ) (r : ℝ) : IsOpen (pt '' ball z r) := OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball

/-- A closed set of the sphere which misses the origin misses a disc. -/
theorem miss_ball {S : Set Sph} (hS : IsClosed S) (h : pt 0 ∉ S) : ∃ δ > 0, ∀ z ∈ ball (0 : ℂ) δ, pt z ∉ S := by
  have h1 : IsOpen (pt ⁻¹' Sᶜ) := hS.isOpen_compl.preimage OnePoint.continuous_coe
  obtain ⟨δ, hδ, h2⟩ := Metric.isOpen_iff.1 h1 0 h
  exact ⟨δ, hδ, fun z hz => h2 hz⟩

/-- A simple curve comes near its start only near the time zero. -/
theorem near_start {X : Curve} (hX : X.Simple) (h0 : X.run 0 = pt 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t ∈ unitInterval, X.run t ∈ pt '' ball 0 δ → X.run '' Icc 0 t ⊆ pt '' ball 0 ε := by
  have hc := N1_2.continuousOn_run X
  have m0 : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have h1 : ∀ᶠ s in 𝓝[unitInterval] 0, X.run s ∈ pt '' ball 0 ε :=
    (hc 0 m0).eventually ((isOpen_ptBall 0 ε).mem_nhds (by rw [h0]; exact ⟨0, mem_ball_self hε, rfl⟩))
  obtain ⟨η, hη, h2⟩ := Metric.mem_nhdsWithin_iff.1 h1
  have hK : IsClosed (X.run '' (Icc (0 : ℝ) 1 ∩ Ici η)) :=
    ((isCompact_Icc.inter_right isClosed_Ici).image_of_continuousOn (hc.mono inter_subset_left)).isClosed
  obtain ⟨δ, hδ, h3⟩ := miss_ball hK (by
    rintro ⟨s, ⟨hs, hs'⟩, h4⟩
    have h5 := hX hs m0 (h4.trans h0.symm)
    rw [h5] at hs'
    exact absurd hs' (not_le.2 hη))
  refine ⟨δ, hδ, ?_⟩
  rintro t ht ⟨z, hz, h4⟩ _ ⟨s, hs, rfl⟩
  have h5 : t < η := by
    by_contra h6
    exact h3 z hz ⟨t, ⟨ht, not_lt.1 h6⟩, h4.symm⟩
  exact h2 ⟨by rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_nonneg hs.1]; linarith [hs.2], hs.1, hs.2.trans ht.2⟩

/-- The curve visits points of `E` arbitrarily close to the origin. -/
def Meets0 (E : Set ℝ) (X : Curve) : Prop := ∀ ε > 0, ∃ x ∈ E, |x| < ε ∧ realPt x ∈ X.trace

theorem dense_of_meets {X : Curve} {E : Set ℝ} (hX : Good X) (hE : (0 : ℝ) ∉ E) (h : Meets0 E X) :
    ∀ ε > 0, ∃ t ∈ Ioo (0 : ℝ) 1, (X.part 0 t).trace ⊆ pt '' ball 0 ε ∧ ∃ x ∈ E, X.run t = realPt x := by
  intro ε hε
  have h0 : X.run 0 = pt 0 := hX.2.1
  obtain ⟨δ, hδ, h1⟩ := near_start hX.1 h0 hε
  obtain ⟨x, hx, hxδ, t, ht, h2⟩ := h δ hδ
  have hx0 : x ≠ 0 := fun h3 => hE (h3 ▸ hx)
  refine ⟨t, ⟨lt_of_le_of_ne ht.1 fun h3 => ?_, lt_of_le_of_ne ht.2 fun h3 => ?_⟩, ?_, x, hx, h2⟩
  · rw [← h3, h0] at h2
    exact hx0 (by exact_mod_cast (OnePoint.coe_injective h2.symm : ((x : ℝ) : ℂ) = 0))
  · rw [h3, show X.run 1 = pole from hX.2.2.1] at h2
    exact OnePoint.infty_ne_coe _ h2
  · rw [N15_1.trace_part _ le_rfl ht.1 ht.2]
    refine h1 t ht ⟨x, ?_, h2.symm⟩
    rwa [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]

/-- The contacts of `c` with the first bank, in the pocket of `c`. -/
def seen (e : Side) (c : Curve) : Set ℝ := {x | x ∈ e.opp.ray ∧ ∃ y ∈ e.opp.ray, markCoord e c x = (y : ℂ)}

/-- **The contacts of the third line are contacts of the first one.** -/
theorem meets_seen {e : Side} {c Y : Curve} (hc : c ∈ Clear e) (hm : ∀ x ∈ e.ray, realPt x ∉ c.trace) (hY : Pasted c Y e)
    (hh : ∀ ε : ℝ, 0 < ε → ∃ t ∈ Ioo (0 : ℝ) (min 1 ε), Y.run t ∈ e.opp.physicalRay) :
    Good (markPath e (c, Y)) ∧ Meets0 (seen e c) (markPath e (c, Y)) := by
  obtain ⟨p, hp, hs, -, hF⟩ := clear_pocket hc
  have hYg : Good Y := ⟨hY.2.1, hY.1⟩
  have hPM := pocket_map hc hm
  rw [markPath_eq hYg hp hs hF hY]
  have hX := branch_good hY hp hs
  refine ⟨hX, fun ε hε => ?_⟩
  obtain ⟨he0, he1⟩ := pocket_ends hc.1 hp hs hm
  have hz0 : p.chart (pt 0) = pt 0 := (chart_zero hp).trans he0
  have hz1 : p.chart pole = pole := (chart_pole hp).trans he1
  -- the chart is small only near the origin
  have hK : IsClosed (p.chart '' (closure half ∩ (pt '' ball 0 ε)ᶜ)) :=
    ((isClosed_closure.isCompact.inter_right (isOpen_ptBall 0 ε).isClosed_compl).image_of_continuousOn
      ((chart_cont hp).mono inter_subset_left)).isClosed
  have m0 : pt 0 ∈ closure half := pt_bar (show (0 : ℝ) ≤ (0 : ℂ).im from le_rfl)
  obtain ⟨η, hη, h1⟩ := miss_ball hK (by
    rintro ⟨w, ⟨hw, hw'⟩, h2⟩
    have h3 := hp.2.2.2.2.1.2 hw m0 (h2.trans hz0.symm)
    exact hw' (h3 ▸ ⟨0, mem_ball_self hε, rfl⟩))
  -- an early contact
  have h2 : ∀ᶠ s in 𝓝[unitInterval] 0, Y.run s ∈ pt '' ball 0 η :=
    ((N1_2.continuousOn_run Y) 0 ⟨le_rfl, zero_le_one⟩).eventually
      ((isOpen_ptBall 0 η).mem_nhds (by rw [show Y.run 0 = pt 0 from hYg.2.1]; exact ⟨0, mem_ball_self hη, rfl⟩))
  obtain ⟨κ, hκ, h3⟩ := Metric.mem_nhdsWithin_iff.1 h2
  obtain ⟨t, ht, y, hy, h4⟩ := hh κ hκ
  have htI : t ∈ unitInterval := ⟨ht.1.le, (ht.2.trans_le (min_le_left _ _)).le⟩
  have h5 : Y.run t ∈ pt '' ball 0 η := h3 ⟨by
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos ht.1]; exact ht.2.trans_le (min_le_right _ _), htI⟩
  -- it comes from the branch
  have h6 : Y.run t ∈ p.chart '' (p.branch Y).trace := by
    obtain ⟨⟨k1, k2, k3⟩, -⟩ := hY.2.2.2.1 p hp hs
    rw [branch_run hY hp hs]
    obtain ⟨q1, q2⟩ := N17_2Step.firstTime_spec k1
    obtain ⟨q3, q4⟩ := N17_2Step.firstTime_spec k2
    have r1 : Y.firstTime {p.entry} = 0 := hYg.1 q1 ⟨le_rfl, zero_le_one⟩ (q2.trans (hz0.trans hYg.2.1.symm))
    have r2 : Y.firstTime {p.exit} = 1 := hYg.1 q3 ⟨zero_le_one, le_rfl⟩ (q4.trans (hz1.trans hYg.2.2.1.symm))
    refine ⟨t, ?_, rfl⟩
    show t ∈ Icc (Y.firstTime {p.entry}) (Y.firstTime {p.exit})
    rw [r1, r2]; exact htI
  obtain ⟨w, hw, h7⟩ := h6
  have hwb : w ∈ closure half := hX.2.2.2 hw
  obtain ⟨z, hz, rfl⟩ : w ∈ pt '' ball 0 ε := by
    by_contra h8
    obtain ⟨u, hu, h9⟩ := h5
    exact h1 u hu (h9 ▸ ⟨w, ⟨hwb, h8⟩, h7⟩)
  have hzb : z ∈ QuantumZipper.Hbar := N1_1.mem_closure_half hwb
  have h8 : markCoord e c z = (y : ℂ) := by
    rw [markCoord_eq hF hzb]
    show value (p.chart (pt z)) = _
    rw [h7, ← h4]; rfl
  have h9 : z = ((z.re : ℝ) : ℂ) := by
    refine Complex.ext rfl ?_
    rw [Complex.ofReal_im]
    by_contra h10
    have h11 : 0 < (markCoord e c z).im := hPM.plate.up (lt_of_le_of_ne (show 0 ≤ z.im from hzb) (Ne.symm h10))
    rw [h8, Complex.ofReal_im] at h11
    exact lt_irrefl _ h11
  refine ⟨z.re, ⟨?_, y, hy, by rw [← h9]; exact h8⟩, ?_, ?_⟩
  · rcases neg_or_pos e z.re with h10 | ⟨u, hu, h10⟩ | ⟨u, hu, h10⟩
    · exfalso
      rw [h9, h10, Complex.ofReal_zero, hPM.zero] at h8
      exact ray_ne hy (by exact_mod_cast h8.symm)
    · exfalso
      obtain ⟨v, hv, h11⟩ := hPM.base u hu
      rw [h9, h10, h11] at h8
      have h12 : e.sign * v = y := by exact_mod_cast h8
      have h13 : 0 < e.opp.sign * y := hy
      rw [← h12, side_opp_sign, neg_mul, ← mul_assoc, side_sq, one_mul] at h13
      linarith
    · show 0 < e.opp.sign * z.re
      rw [h10, side_opp_sign, neg_mul_neg, ← mul_assoc, side_sq, one_mul]
      exact hu
  · rw [← Real.norm_eq_abs, ← Complex.norm_real, ← h9]
    exact mem_ball_zero_iff.1 hz
  · show pt _ ∈ _
    rw [← h9]; exact hw

/-- **A contact over a compact interval is a measurable event.** -/
theorem measurable_contact {g : Curve → ℝ → ℝ} (hg : ∀ u, Measurable fun c => g c u) (σ α β : ℝ) (hαβ : α < β) :
    ∃ M : Set (Curve × Curve), MeasurableSet M ∧ ∀ c, ContinuousOn (g c) (Icc α β) →
      ∀ X, (c, X) ∈ M ↔ ∃ u ∈ Icc α β, g c u ≤ 0 ∧ realPt (σ * u) ∈ X.trace := by
  let D : ℚ → ℕ → Set Curve := fun q k => {X | (X.trace ∩ pt '' closedBall ((σ * q : ℝ) : ℂ) (1 / (k + 1))).Nonempty}
  have hD : ∀ q k, MeasurableSet (D q k) := fun q k =>
    N43_3Fin.Cho.measurableSet_meets ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed
  refine ⟨⋂ k : ℕ, ⋃ q : ℚ, ⋃ (_ : (q : ℝ) ∈ Icc α β), {p | g p.1 q < 1 / (k + 1)} ∩ {p | p.2 ∈ D q k}, ?_, fun c hc X => ⟨fun h => ?_, ?_⟩⟩
  · refine MeasurableSet.iInter fun k => MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun _ => ?_
    exact (measurableSet_lt ((hg q).comp measurable_fst) measurable_const).inter (measurable_snd (hD q k))
  · have h1 : ∀ k : ℕ, ∃ q : ℚ, (q : ℝ) ∈ Icc α β ∧ g c q < 1 / (k + 1) ∧ X ∈ D q k := fun k => by
      have h2 := mem_iInter.1 h k
      simp only [mem_iUnion] at h2
      obtain ⟨q, hq, h3, h4⟩ := h2
      exact ⟨q, hq, h3, h4⟩
    choose q hq h2 h3 using h1
    obtain ⟨u, hu, φ, hφ, h4⟩ := isCompact_Icc.tendsto_subseq hq
    have h5 : Tendsto (fun k => (1 : ℝ) / ((φ k : ℕ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
    refine ⟨u, hu, ?_, ?_⟩
    · have h6 : Tendsto (fun k => g c (q (φ k))) atTop (𝓝 (g c u)) :=
        (hc u hu).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h4, Eventually.of_forall fun k => hq _⟩)
      exact le_of_tendsto_of_tendsto h6 h5 (Eventually.of_forall fun k => (h2 (φ k)).le)
    · choose w hw z hz h7 using h3
      have h8 : Tendsto (fun k => z (φ k)) atTop (𝓝 ((σ * u : ℝ) : ℂ)) := by
        have h9 : Tendsto (fun k => ((σ * (q (φ k)) : ℝ) : ℂ)) atTop (𝓝 ((σ * u : ℝ) : ℂ)) :=
          (Complex.continuous_ofReal.tendsto _).comp (h4.const_mul σ)
        refine tendsto_of_tendsto_of_dist h9 (squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) h5)
        rw [dist_comm]; exact mem_closedBall.1 (hz (φ k))
      refine (trace_closed X).mem_of_tendsto ((OnePoint.continuous_coe.tendsto _).comp h8) (Eventually.of_forall fun k => ?_)
      show pt (z (φ k)) ∈ _
      rw [h7]; exact hw _
  · rintro ⟨u, hu, h1, h2⟩
    refine mem_iInter.2 fun k => ?_
    have hk : (0 : ℝ) < 1 / (k + 1) := by positivity
    have h3 : ∀ᶠ y in 𝓝[Icc α β] u, g c y < 1 / (k + 1) ∧ |σ * y - σ * u| < 1 / (k + 1) := by
      refine ((hc u hu).eventually (gt_mem_nhds (h1.trans_lt hk))).and (mem_nhdsWithin_of_mem_nhds ?_)
      have h4 : Tendsto (fun y => |σ * y - σ * u|) (𝓝 u) (𝓝 |σ * u - σ * u|) := by
        have : Continuous fun y => |σ * y - σ * u| := by fun_prop
        exact this.tendsto u
      rw [sub_self, abs_zero] at h4
      exact h4.eventually (gt_mem_nhds hk)
    obtain ⟨U, hU, huU, h5⟩ := mem_nhdsWithin.1 h3
    have h6 : (U ∩ Ioo α β).Nonempty := by
      have h7 : u ∈ closure (Ioo α β) := by rw [closure_Ioo hαβ.ne]; exact hu
      exact mem_closure_iff.1 h7 U hU huU
    obtain ⟨y, hy, q, rfl⟩ := Rat.denseRange_cast.inter_open_nonempty _ (hU.inter isOpen_Ioo) h6
    have hq : (q : ℝ) ∈ Icc α β := Ioo_subset_Icc_self hy.2
    obtain ⟨h7, h8⟩ := h5 ⟨hy.1, hq⟩
    refine mem_iUnion.2 ⟨q, mem_iUnion.2 ⟨hq, h7, _, h2, _, ?_, rfl⟩⟩
    rw [mem_closedBall, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    exact h8.le

/-- **Step 2.** -/
theorem touch {k b : ℝ} (hk : flowing k) (hb : 0 < b) : Touch k b := by
  intro e m hm hmu
  have hk' : ordinary k := ⟨hk.1, hk.2.le⟩
  have h0 : 0 < b / lam k := div_pos hb (div_pos Real.pi_pos (Real.sqrt_pos.2 hk.1))
  have hu : b / lam k < 2 := by unfold avoid at hmu; linarith [hk.2]
  obtain ⟨P, B, C, F, hP, hB, hC, hCd⟩ := exists_third hk hb hu hm e
  have hl := added_legal hk hb hu e
  have hl3 := third_legal hk hb hu hm e
  have law : ∀ {w : Word} {X : HField → Curve}, HasLawOn P X (chordal k w) → ∀ {p : Curve → Prop},
      (∀ᵐ c ∂chordal k w, p c) → ∀ᵐ ω ∂P, p (X ω) := fun hX p hp => by
    rw [← hX.2] at hp; exact ae_of_ae_map hX.1 hp
  have hone : ∀ᵐ c ∂chordal k (Word.one e.opp 0 m), c ∈ Clear e ∧ ∀ x ∈ e.ray, realPt x ∉ c.trace :=
    ae_miss_side hk (one_legal hm) e fun r _ => by
      have := one_cum_opp (s := e.opp) (m := m) (r := r)
      rw [N1_1.opp_opp] at this
      exact this.ge
  have fB := law hB hone
  have fC := law hC (ae_ready hk' hl3 e)
  have fH := law hC (N6_2Germ.n6_2_full k _ e.opp hk' (N5_2.ready_of_legal hl3)
    (by rw [(third_cum k b m e le_rfl).2]; exact hmu))
  obtain ⟨mX, hprod, hpaste⟩ := pocket_two hk hb hu (fun r hr => (third_cum k b m e hr).1) hCd
    (fB.mono fun _ h => h.1) (fC.mono fun _ h => h.1)
  -- the events
  set σ := e.opp.sign with hσ
  let g : ℕ → Curve → ℝ → ℝ := fun j c u =>
    max (markCoord e c ((σ * u : ℝ) : ℂ)).im (1 / (j + 1) - σ * (markCoord e c ((σ * u : ℝ) : ℂ)).re)
  have hg : ∀ j u, Measurable fun c => g j c u := fun j u =>
    (Complex.measurable_im.comp (meas_mark_coord e _)).max
      (measurable_const.sub ((Complex.measurable_re.comp (meas_mark_coord e _)).const_mul σ))
  have hαβ : ∀ n j : ℕ, (1 : ℝ) / (n + 1) / (j + 2) < 1 / (n + 1) := fun n j =>
    div_lt_self (by positivity) (by have : (0 : ℝ) ≤ j := Nat.cast_nonneg j; linarith)
  choose M hM hMs using fun n j : ℕ => measurable_contact (hg j) σ _ _ (hαβ n j)
  have hcont : ∀ {c : Curve}, (c ∈ Clear e ∧ ∀ x ∈ e.ray, realPt x ∉ c.trace) → ∀ (j : ℕ) (S : Set ℝ), ContinuousOn (g j c) S :=
    fun {c} hc j S => by
      have h1 : Continuous fun u : ℝ => markCoord e c ((σ * u : ℝ) : ℂ) :=
        (pocket_map hc.1 hc.2).plate.cont.comp_continuous (by fun_prop) fun u => by
          show (0 : ℝ) ≤ _
          rw [Complex.ofReal_im]
      exact ((Complex.continuous_im.comp h1).max
        (continuous_const.sub (continuous_const.mul (Complex.continuous_re.comp h1)))).continuousOn
  have hσσ : σ * σ = 1 := side_sq _
  have hσa : ∀ u, |σ * u| = |u| := side_abs _
  have h1 : ∀ᵐ ω ∂P, ∀ n, ∃ j, (B ω, markPath e (B ω, C ω)) ∈ M n j := by
    filter_upwards [fB, fH, hpaste] with ω a1 a2 a3 n
    obtain ⟨x, ⟨hx, y, hy, hxy⟩, hxn, hxt⟩ := (meets_seen a1.1 a1.2 a3 a2).2 (1 / (n + 1)) (by positivity)
    have hx' : 0 < σ * x := hx
    have hy' : 0 < σ * y := hy
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt (lt_min hx' hy')
    have e1 : σ * (σ * x) = x := by rw [← mul_assoc, hσσ, one_mul]
    refine ⟨j, (hMs n j _ (hcont a1 j _) _).2 ⟨σ * x, ⟨?_, ?_⟩, ?_, by rw [e1]; exact hxt⟩⟩
    · refine le_trans ?_ (hj.le.trans (min_le_left _ _))
      rw [div_div]
      refine one_div_le_one_div_of_le (by positivity) ?_
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      nlinarith
    · rw [← abs_of_pos hx', hσa]; exact hxn.le
    · show max _ _ ≤ (0 : ℝ)
      rw [e1, hxy]
      refine max_le (by rw [Complex.ofReal_im]) ?_
      rw [Complex.ofReal_re]
      linarith [hj.le.trans (min_le_right (σ * x) (σ * y))]
  have hS : MeasurableSet (⋂ n, ⋃ j, M n j) := MeasurableSet.iInter fun n => MeasurableSet.iUnion fun j => hM n j
  have h2 : ∀ᵐ p ∂P.map (fun ω => (B ω, markPath e (B ω, C ω))), p ∈ ⋂ n, ⋃ j, M n j :=
    (ae_map_iff (hB.1.prodMk mX) hS).2 (h1.mono fun ω h => mem_iInter.2 fun n => mem_iUnion.2 (h n))
  have hpr : SFinite (added k b e) := by
    rw [added_eq, ← N15_6.paired_fst hk.1 hl.1]
    have := N4_5K.isProb_paired hk' (N5_2.ready_of_legal hl)
    have := (Measure.isProbabilityMeasure_map_iff (μ := paired k (addedWord k b e))
      (measurable_fst (α := Curve) (β := HField)).aemeasurable).2 this
    infer_instance
  rw [hprod, hB.2] at h2
  have hgood : ∀ᵐ X ∂added k b e, Good X := (ae_ready hk' hl e).mono fun _ h => h.1
  filter_upwards [Measure.ae_ae_of_ae_prod h2, hone] with c h3 h4
  filter_upwards [h3, hgood] with X h5 h6
  refine dense_of_meets h6 (fun h => ray_ne h.1 rfl) fun ε hε => ?_
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  obtain ⟨j, hj⟩ := mem_iUnion.1 (mem_iInter.1 h5 n)
  obtain ⟨u, hu, h7, h8⟩ := (hMs n j c (hcont h4 j _) X).1 hj
  have hu0 : 0 < u := lt_of_lt_of_le (by positivity) hu.1
  have h9 := (le_max_left _ _).trans h7
  have h10 := (le_max_right _ _).trans h7
  have hmaps := (pocket_map h4.1 h4.2).plate.maps (show ((σ * u : ℝ) : ℂ) ∈ QuantumZipper.Hbar from by
    show (0 : ℝ) ≤ _; rw [Complex.ofReal_im])
  have h11 : (markCoord e c ((σ * u : ℝ) : ℂ)).im = 0 := le_antisymm h9 hmaps
  refine ⟨σ * u, ⟨?_, (markCoord e c ((σ * u : ℝ) : ℂ)).re, ?_, Complex.ext (Complex.ofReal_re _).symm (by
    rw [h11, Complex.ofReal_im])⟩, ?_, h8⟩
  · show 0 < σ * (σ * u)
    rw [← mul_assoc, hσσ, one_mul]; exact hu0
  · show 0 < σ * _
    have : (0 : ℝ) < 1 / (j + 1) := by positivity
    linarith
  · rw [hσa, abs_of_pos hu0]; exact hu.2.trans_lt hn

end IGBlueprint.Lib.N54_1Fin
