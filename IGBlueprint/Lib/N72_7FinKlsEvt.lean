import IGBlueprint.Lib.N72_7FinKfa
import IGBlueprint.Lib.N72_5FinTpi
import IGBlueprint.Lib.N61_2FinHit

/-!
# Node 72.7, `LandStep`: a bad landing near the closing of the gap is a null event

`Bad e q n`: after the time `q` the gap is near its end value `endv e` during `1 / (n + 6)`, it closes there at a time `σ`, and the tip of the time `σ`, seen at the time `q`, is not the mark.
`bad_meas`: this event is measurable. `bad_null`: it is a null event at the critical weight, since then a landing beyond the mark is impossible (`LandP`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_7Fin.Kls

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1 (radialCoverTip_exp)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N35_2Fin (visitStop recordStop_visitStop obs_oneGap visitStop_val le_visitStop)
open IGBlueprint.Lib.N49_3Fin (Flow flow_of_mark)
open IGBlueprint.Lib.N61_2Fin (flow_shift null_window right_side left_side)
open IGBlueprint.Lib.N72_5Fin (LandP LandsW FarM land_real markov_null cut_past cut_total)
open IGBlueprint.Lib.N72_7Fin.Kfa (Bas bas_ae)
open IGBlueprint.Lib.RadSew (shiftW)

/-- A family which is continuous in the time, at a random time. -/
theorem eval_aem {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {F : ℝ≥0 → Ω → ℂ} (hF : ∀ t, Measurable (F t)) (hc : ∀ᵐ x ∂P, Continuous fun t => F t x)
    {T : Ω → ℝ≥0} (hT : AEMeasurable T P) : AEMeasurable (fun x => F (T x) x) P := by
  obtain ⟨S, hS, hTS⟩ := hT
  have hg : ∀ n : ℕ, Measurable fun z : Ω × ℕ => F ((z.2 : ℝ≥0) / 2 ^ n) z.1 := fun n => measurable_from_prod_countable_left fun k => hF ((k : ℝ≥0) / 2 ^ n)
  have hk : ∀ n : ℕ, Measurable fun x => (x, ⌊(S x : ℝ) * 2 ^ n⌋₊) := fun n => measurable_id.prodMk (Nat.measurable_floor.comp (hS.coe_nnreal_real.mul_const (2 ^ n)))
  refine aemeasurable_of_tendsto_metrizable_ae (f := fun (n : ℕ) x => F ((⌊(S x : ℝ) * 2 ^ n⌋₊ : ℝ≥0) / 2 ^ n) x) atTop (fun n => ((hg n).comp (hk n)).aemeasurable) ?_
  filter_upwards [hc, hTS] with x h1 h2
  rw [h2]
  have h5 : Tendsto (fun n : ℕ => (2 : ℝ) ^ n) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  have h6 : Tendsto (fun n : ℕ => (⌊(S x : ℝ) * 2 ^ n⌋₊ : ℝ≥0) / 2 ^ n) atTop (𝓝 (S x)) := by
    refine NNReal.tendsto_coe.1 (((tendsto_nat_floor_mul_div_atTop (R := ℝ) (a := S x) (S x).2).comp h5).congr fun n => ?_)
    push_cast; rfl
  exact (h1.tendsto (S x)).comp h6

/-- **The tip at a random time is measurable.** -/
theorem tip_aem {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → Angle} (hY : Measurable Y) (hA : ∀ᵐ x ∂P, AllGen (Y x)) {T : Ω → ℝ≥0} (hT : AEMeasurable T P) :
    AEMeasurable (fun x => radialTip (Y x) (T x)) P := by
  have h3 : ∀ {x}, AllGen (Y x) → ∀ t, N20_1T.tipM t (Y x) = radialTip (Y x) t := fun h1 t => N20_1T.tipM_eq h1.cont (h1.gen0 t)
  refine (eval_aem (F := fun t x => N20_1T.tipM t (Y x)) (fun t => (N20_1T.measurable_tipM t).comp hY) ?_ hT).congr ?_
  · filter_upwards [hA] with x h1
    have : (fun t => N20_1T.tipM t (Y x)) = fun t => Complex.exp (Complex.I * N23_1.radialCoverTip (Y x) t) :=
      funext fun t => (h3 h1 t).trans (radialCoverTip_exp h1.cont (h1.gen0 t)).symm
    rw [this]
    exact Complex.continuous_exp.comp (continuous_const.mul (N23_1Fin.continuous_coverTip h1))
  · filter_upwards [hA] with x h1 using h3 h1 _

/-- The two ends of the gap. -/
def endv : Side → ℝ
  | .right => 0
  | .left => 2 * π

/-- The gaps near an end. -/
def near : Side → Set ℝ
  | .right => Iic (3 * π / 4)
  | .left => Ici (5 * π / 4)

theorem near_closed (e : Side) : IsClosed (near e) := by cases e; exacts [isClosed_Ici, isClosed_Iic]

/-- The time length. -/
def len (n : ℕ) : ℝ≥0 := 1 / ((n : ℝ≥0) + 6)

/-- The first closing after `q`. -/
def clo (e : Side) (q : ℝ≥0) (n : ℕ) (r : Radial) : ℝ≥0 := visitStop Radial.oneGap (endv e) q (q + len n) r

/-- **A bad landing** near the closing. -/
def Bad (e : Side) (q : ℝ≥0) (n : ℕ) : Set Radial := {r | clo e q n r < q + len n} ∩ ({r | r.oneGap q ∈ Ioo 0 (2 * π)} ∩ ({r | ∀ v ≤ len n, |r.W (q + v) - r.W q| ≤ π / 16} ∩
  ({r | ∀ v ≤ len n, r.oneGap (q + v) ∈ near e} ∩ {r | radialTip (shiftW r.W q) (clo e q n r - q) ≠ cis (r.V 0 q)})))

theorem bad_meas {P : Measure Radial} (hP : ∀ᵐ r ∂P, Bas r) (e : Side) (q : ℝ≥0) (n : ℕ) : NullMeasurableSet (Bad e q n) P := by
  have hW : ∀ s : ℝ≥0, Measurable fun r : Radial => r.W s := fun s => (measurable_pi_apply s).comp N20_1T.measurable_W
  have hV : ∀ s : ℝ≥0, Measurable fun r : Radial => r.V 0 s := fun s => (measurable_pi_apply s).comp ((measurable_pi_apply 0).comp N20_1Z.measurable_V)
  have hG : ∀ s : ℝ≥0, Measurable fun r : Radial => r.oneGap s := fun s => (hV s).sub (hW s)
  have hσ : AEMeasurable (clo e q n) P := (recordStop_visitStop obs_oneGap (hP.mono fun r h => (Kfa.force h).cont) (endv e) le_self_add).1
  have hY : Measurable fun r : Radial => shiftW r.W q := measurable_pi_iff.2 fun s => hW (q + s)
  have h1 := tip_aem hY (hP.mono fun r h => N28_1Fin.allGen_shift h.gen q) (hσ.sub_const q)
  have hc : Measurable fun x : ℝ => cis x := by unfold cis; fun_prop
  refine (nullMeasurableSet_lt hσ aemeasurable_const).inter (((hG q) measurableSet_Ioo).nullMeasurableSet.inter (NullMeasurableSet.inter ?_ (NullMeasurableSet.inter ?_ ?_)))
  · exact null_window (f := fun v r => |r.W (q + v) - r.W q|) (fun v => (((hW _).sub (hW _)).abs).aemeasurable)
      (hP.mono fun r h => ((h.gen.cont.comp (continuous_const.add continuous_id)).sub continuous_const).abs) isClosed_Iic (len n)
  · exact null_window (f := fun v r => r.oneGap (q + v)) (fun v => (hG _).aemeasurable) (hP.mono fun r h => (Kfa.force h).cont.comp (continuous_const.add continuous_id))
      (near_closed e) (len n)
  · exact (nullMeasurableSet_eq_fun h1 (hc.comp (hV q)).aemeasurable).compl

theorem one_gapv (w v c : ℝ) (i : (CircleWord.one w v c).Idx) : (CircleWord.one w v c).gap i = v - w := by
  obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) i 0
  show v + 2 * π * ((0 : ℤ) : ℝ) - w = v - w; push_cast; ring

theorem len_le (n : ℕ) : (len n : ℝ) ≤ 1 / 6 := by
  unfold len; push_cast
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])

/-- **One path**: a bad landing is beyond the mark, so the weight is above the critical one. -/
theorem bad_not {K c : ℝ} {r : Radial} (h : Bas r) {e : Side} {q : ℝ≥0} {n : ℕ} (hL : LandP K (r.atCut (.one 0 0 c) q) ∅ (shiftW r.W q)) (hB : r ∈ Bad e q n) : crit K < c := by
  obtain ⟨b1, b2, b3, b4, b5⟩ := hB
  have hp := Real.pi_gt_three
  have hF := Kfa.force h
  set σ := clo e q n r with hσd
  have b1 : σ < q + len n := b1
  have b2 : r.oneGap q ∈ Ioo 0 (2 * π) := b2
  have b5 : radialTip (shiftW r.W q) (σ - q) ≠ cis (r.V 0 q) := b5
  have hqσ : q ≤ σ := le_visitStop le_self_add
  have hval : r.oneGap σ = endv e := visitStop_val hF.cont b1
  have hfst : ∀ s, q ≤ s → s < σ → r.oneGap s ≠ endv e := fun s h1 h2 h3 =>
    absurd ((N35_2Fin.visitStop_le_iff hF.cont (h2.trans b1)).2 ⟨s, ⟨h1, le_rfl⟩, h3⟩) (not_le.2 h2)
  have hne : q ≠ σ := fun e' => by
    rw [← e'] at hval; rw [hval] at b2
    cases e
    · exact lt_irrefl _ b2.2
    · exact lt_irrefl _ b2.1
  have hlt : q < σ := lt_of_le_of_ne hqσ hne
  set τ := σ - q with hτd
  have hτ : 0 < τ := tsub_pos_of_lt hlt
  have hqτ : q + τ = σ := add_tsub_cancel_of_le hqσ
  have hτn : τ ≤ len n := tsub_le_iff_left.2 b1.le
  have hτ1 : (τ : ℝ) ≤ 1 / 6 := (NNReal.coe_le_coe.2 hτn).trans (len_le n)
  have hA : AllGen (shiftW r.W q) := N28_1Fin.allGen_shift h.gen q
  have hVc : Continuous (r.V 0) := h.cset.2 0
  have hflow : Flow (fun x => shiftW r.W q x.toNNReal) (fun x => r.V 0 (q + x.toNNReal)) τ := by
    have h1 := flow_of_mark h.gen.cont hVc (fun t => (h.mark t).1) (fun t => by
      have h2 := (h.mark t).2; have h3 := (h.mark 0).2
      rw [show cotInt r.oneGap 0 = 0 by unfold cotInt; simp, add_zero] at h3
      rw [h3]; exact h2) σ
    have h4 := flow_shift h1 (s := (q : ℝ)) ⟨q.2, NNReal.coe_le_coe.2 hqσ⟩ (w' := fun x => shiftW r.W q x.toNNReal) (x' := fun x => r.V 0 (q + x.toNNReal))
      (fun x hx => by rw [RadSew.toNNReal_add hx.1]; rfl) (fun x hx => by rw [RadSew.toNNReal_add hx.1])
    rwa [show (σ : ℝ) - q = τ by rw [← hqτ, NNReal.coe_add]; ring] at h4
  have e0 : shiftW r.W q 0 = r.W q := by unfold shiftW; rw [add_zero]
  have eτ : shiftW r.W q τ = r.W σ := by unfold shiftW; rw [hqτ]
  have hosc : ∀ v ≤ τ, |shiftW r.W q v - shiftW r.W q 0| ≤ π / 16 := fun v hv => by rw [e0]; exact b3 v (hv.trans hτn)
  have hgq : r.oneGap q = r.V 0 q - r.W q := rfl
  have hbef : ∀ x ∈ Ico (0 : ℝ) τ, r.oneGap (q + x.toNNReal) ≠ endv e := fun x hx => hfst _ le_self_add (by
    rw [← hqτ]; exact add_lt_add_right ((Real.toNNReal_lt_iff_lt_coe hx.1).2 hx.2) q)
  have hbar : (r.atCut (.one 0 0 c) q).w = r.W q := rfl
  have htot : (r.atCut (.one 0 0 c) q).total = c := by rw [cut_total]; exact Fin.sum_univ_one (fun i : Fin 1 => (CircleWord.one 0 0 c).ρ i)
  have hgap : ∀ i, (r.atCut (.one 0 0 c) q).gap i = r.V 0 q - r.W q := by rw [RMk.atCut_one]; exact one_gapv _ _ _
  have hidx : ∃ i, (r.atCut (.one 0 0 c) q).gap i = r.V 0 q - r.W q := by rw [RMk.atCut_one]; exact ⟨(0 : Fin 1), one_gapv _ _ _ _⟩
  rw [hgq] at b2
  cases e with
  | right =>
    have hv0 : r.V 0 σ = r.W σ := by have : r.V 0 σ - r.W σ = 0 := hval; linarith
    obtain ⟨g, ψ, hg1, hψ1, hψ2, htip, hfree, hvis⟩ := right_side hA hτ hτ1 hflow (by rw [Real.toNNReal_coe, hqτ, eτ, hv0])
      (fun x hx => lt_of_le_of_ne (h.rng (q + x.toNNReal)).1 (hbef x hx).symm) (fun x hx => b4 x.toNNReal ((Real.toNNReal_le_iff_le_coe.2 hx.2).trans hτn))
      hosc (by rw [Real.toNNReal_zero, add_zero]; exact b5)
    simp only [Real.toNNReal_zero, add_zero] at hψ1 hvis
    rw [e0] at hψ1 hfree htip hvis
    have h3 := hL τ .right g (r.V 0 q - r.W q) ψ hτ ⟨by linarith [hg1.1], by linarith [hg1.2]⟩ hfree ⟨hidx, fun i => by rw [hgap i], by simpa [Side.sign] using hψ1.trans hψ2⟩
      ⟨by simpa [Side.sign] using hψ1.le, by simpa [Side.sign] using hψ2, ⟨by linarith [b2.1], by linarith [hg1.2]⟩, htip,
        fun _ => ⟨r.V 0 q - r.W q, by simpa [Side.sign] using hψ1, fun v hv φ hφ h1 h2 => by
          simp only [Side.sign, one_mul] at h1 ⊢
          exact hvis v hv φ ⟨hφ.1, h1⟩ h2⟩⟩
    rw [htot] at h3
    exact (h3.2 hψ1.ne).1
  | left =>
    have hv0 : r.V 0 σ = r.W σ + 2 * π := by have : r.V 0 σ - r.W σ = 2 * π := hval; linarith
    obtain ⟨g, ψ, hg1, hψ1, hψ2, htip, hfree, hvis⟩ := left_side hA hτ hτ1 hflow (by rw [Real.toNNReal_coe, hqτ, eτ, hv0])
      (fun x hx => lt_of_le_of_ne (h.rng (q + x.toNNReal)).2 (hbef x hx)) (fun x hx => b4 x.toNNReal ((Real.toNNReal_le_iff_le_coe.2 hx.2).trans hτn))
      hosc (by rw [Real.toNNReal_zero, add_zero]; exact b5)
    simp only [Real.toNNReal_zero, add_zero] at hψ1 hvis
    rw [e0] at hψ1 hfree htip hvis
    have h3 := hL τ .left g (r.V 0 q - r.W q) ψ hτ ⟨by linarith [hg1.1], by linarith [hg1.2]⟩ hfree
      ⟨hidx, fun i => by rw [hgap i], by simp only [Side.sign]; linarith⟩
      ⟨by simp only [Side.sign]; linarith, by simp only [Side.sign]; linarith, ⟨by linarith [hg1.1], by linarith [b2.2]⟩, htip,
        fun _ => ⟨r.V 0 q - r.W q, by simp only [Side.sign]; linarith, fun v hv φ hφ h1 h2 => by
          simp only [Side.sign, neg_mul, one_mul, neg_lt_neg_iff, neg_le_neg_iff] at h1 ⊢
          exact hvis v hv φ ⟨h1, hφ.2⟩ h2⟩⟩
    rw [htot] at h3
    exact (h3.2 hψ1.ne').1

/-- **No bad landing** at the critical weight. -/
theorem bad_null {K μ : ℝ} (hK : 4 < K) (e : Side) (q : ℝ≥0) (n : ℕ) : ∀ᵐ r ∂radial K μ (.one 0 0 (crit K)), r ∉ Bad e q n := by
  have hK0 : 0 < K := by linarith
  have hc : -2 < crit K := by unfold crit; linarith
  have hl : (CircleWord.one 0 0 (crit K)).legal := by
    have := N35_2Fin.one_legal (w := 0) (x := 0) ⟨le_rfl, Real.two_pi_pos.le⟩ hc
    rwa [add_zero] at this
  obtain ⟨ε, he, hcl⟩ := N35_2Fin.exists_cls hl
  have hB := bas_ae (μ := μ) hK0 hc
  refine markov_null hK0 he hcl q (bad_meas hB e q n) hB fun J r₀ hJ hleg hpast hm hlaw hA => ?_
  have h1 := land_real hK hleg (N := ∅) (by simp [circleNull]) hm hlaw (hA.mono fun c hc => hc.gen.cont.comp (continuous_const.add continuous_id))
  filter_upwards [h1, hA, hpast] with c h2 h3 h4 hb
  rw [← (cut_past h4 _).1] at h2
  exact lt_irrefl _ (bad_not h3 h2 hb)

end IGBlueprint.Lib.N72_7Fin.Kls
