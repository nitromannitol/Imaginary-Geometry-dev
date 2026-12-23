import IGBlueprint.Lib.N36_3ProbeChange
import IGBlueprint.Lib.N36_3Origin
import IGBlueprint.Lib.N36_3Symm
import IGBlueprint.Lib.N36_3Scale
import IGBlueprint.Lib.N36_3Dilate
import IGBlueprint.Lib.N36_3GapField
import IGBlueprint.Lib.N15_6
import IGBlueprint.Lib.N4_5ZT

/-! Turns of the branch to `2ⁿ i`, of either sense, which end far out, happen for infinitely many
`n`: the event has positive probability by the symmetry of the two ends of the gap, and it is
invariant under the dilation by `2`, which is mixing. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N36_3

open IGBlueprint IGBlueprint.Lib
open InteractingSLE InteractingSLE.Sec7.Lemma725RefFull InteractingSLE.Sec7.Dilation

local instance : MeasurableSpace C(ℝ≥0, ℂ) := borel _
local instance : BorelSpace C(ℝ≥0, ℂ) := ⟨rfl⟩
local instance : MeasurableSpace C(ℝ≥0, ℝ) := borel _
local instance : BorelSpace C(ℝ≥0, ℝ) := ⟨rfl⟩
local instance : PolishSpace C(ℝ≥0, ℂ) := polishC _ _
local instance : PolishSpace C(ℝ≥0, ℝ) := polishC _ _

/-- The codes of the branches, jointly measurable in the target and the field. -/
theorem exists_codes {K : ℝ} (hK : 4 < K) :
    ∃ Φ : QuantumZipper.H × HField → Code, Measurable Φ ∧
      ∀ (u : QuantumZipper.H) (h : HField), (radialTarget K .bare u.1 h).life = ⊤ →
        (radialTarget K .bare u.1 h).valid → radialTarget K .bare u.1 h ∈ gapSet →
        Codes K h u.1 (Φ (u, h)) := by
  have hK0 : 0 < K := by linarith
  have hbm := measurable_branch_bare K hK0
  obtain ⟨Φt, hΦtm, hΦt⟩ := exists_measurable_path (E := ℂ)
    (fun p : QuantumZipper.H × HField => fun s =>
      N20_1T.tipM s (radialTarget K .bare p.1.1 p.2).W)
    (fun s => (N20_1T.measurable_tipM s).comp (N20_1T.measurable_W.comp hbm))
  obtain ⟨Φg, hΦgm, hΦg⟩ := exists_measurable_path (E := ℝ)
    (fun p : QuantumZipper.H × HField => fun s => gapAt (radialTarget K .bare p.1.1 p.2) 1 s)
    (fun s => ((((measurable_pi_apply _).comp N20_1T.measurable_W).add measurable_const).sub
      (RadTransfer.measurable_V 1 _)).comp hbm)
  refine ⟨fun p => (p.1, Φt p, Φg p), measurable_fst.prodMk (hΦtm.prodMk hΦgm),
    fun u h hl hv hg => ?_⟩
  set r := radialTarget K .bare u.1 h with hr
  have htip : (fun s => N20_1T.tipM s r.W) = r.tip := by
    funext s
    exact N20_1T.tipM_eq hg.1.1 (hv.2 s (by rw [hl]; exact ENNReal.coe_lt_top))
  refine ⟨rfl, ?_, hΦg (u, h) (gap_regular hg).1, (gap_regular hg).2⟩
  show ⇑(Φt (u, h)) = r.tip
  have h1 := hΦt (u, h) (show Continuous (fun s => N20_1T.tipM s r.W) from
    htip ▸ continuous_tip hl hv)
  exact h1.trans htip

/-- The point `2ⁿ i`. -/
def upI (n : ℕ) : ℂ := (((2 : ℝ) ^ n : ℝ) : ℂ) * Complex.I

theorem upI_im (n : ℕ) : (upI n).im = 2 ^ n := by
  rw [upI, Complex.im_ofReal_mul, Complex.I_im, mul_one]

theorem upI_mem (n : ℕ) : upI n ∈ QuantumZipper.H := by
  show 0 < (upI n).im
  rw [upI_im]; positivity

theorem upI_zero : upI 0 = Complex.I := by simp [upI]

theorem upI_half (n : ℕ) : upI (n + 1) / 2 = upI n := by
  unfold upI; push_cast; ring

theorem norm_upI (n : ℕ) : ‖upI n‖ = 2 ^ n := by
  rw [upI, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]

/-- The branch to `u` has a first gap end, on the side `α`, which is farther than `r`. -/
def FarAt (K : ℝ) (u : ℂ) (r α : ℝ) (h : HField) : Prop :=
  ∃ τ : ℝ≥0, (∀ s < τ, gapAt (radialTarget K .bare u h) 1 s ∈ Ioo 0 fullTurn) ∧
    gapAt (radialTarget K .bare u h) 1 τ = α ∧
    r * ‖1 - (radialTarget K .bare u h).tip τ‖ <
      ‖u - (radialTarget K .bare u h).tip τ * star u‖

theorem farAt_dilate (K : ℝ) (n : ℕ) (r α : ℝ) (h : HField) :
    FarAt K (upI (n + 1)) (2 * r) α (dilField (two_pos : (0 : ℝ) < 2) h) ↔
      FarAt K (upI n) r α h := by
  unfold FarAt
  rw [radialTarget_dilate K (upI_mem (n + 1)) h, upI_half]
  have e : ∀ a : ℂ, ‖upI (n + 1) - a * star (upI (n + 1))‖ =
      2 * ‖upI n - a * star (upI n)‖ := by
    intro a
    have h1 : upI (n + 1) = 2 * upI n := by rw [← upI_half n]; ring
    have h2 : star (2 : ℂ) = 2 := by simp
    rw [h1, star_mul', h2, show 2 * upI n - a * (2 * star (upI n)) =
      2 * (upI n - a * star (upI n)) by ring, norm_mul,
      show ‖(2 : ℂ)‖ = 2 by simp]
  refine exists_congr fun τ => and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [e, mul_assoc]
  constructor <;> intro h1 <;> linarith

theorem exists_rat_between_nn {a b : ℝ≥0} (h : a < b) :
    ∃ r : ℚ, a < (r : ℝ).toNNReal ∧ (r : ℝ).toNNReal < b := by
  obtain ⟨r, h1, h2⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 h)
  exact ⟨r, Real.lt_toNNReal_iff_coe_lt.2 h1,
    (Real.toNNReal_lt_iff_lt_coe (a.coe_nonneg.trans h1.le)).2 h2⟩

/-- Rational times up to `q` are dense in `[0, q]`. -/
theorem exists_rat_le_mem (q : ℚ) {x : ℝ≥0} (hx : x ≤ (q : ℝ).toNNReal) {U : Set ℝ≥0}
    (hU : U ∈ 𝓝 x) : ∃ p : ℚ, (p : ℝ).toNNReal ≤ (q : ℝ).toNNReal ∧ (p : ℝ).toNNReal ∈ U := by
  rcases hx.eq_or_lt with h1 | h1
  · exact ⟨q, le_rfl, h1 ▸ mem_of_mem_nhds hU⟩
  obtain ⟨V, hVU, hVo, hxV⟩ := _root_.mem_nhds_iff.1 hU
  have h2 := denseRange_ratNN.open_subset_closure_inter (hVo.inter isOpen_Iio)
    (show x ∈ V ∩ Iio (q : ℝ).toNNReal from ⟨hxV, h1⟩)
  obtain ⟨_, ⟨hy, p, rfl⟩⟩ := closure_nonempty_iff.1 ⟨x, h2⟩
  exact ⟨p, hy.2.le, hVU hy.1⟩

theorem forall_lt_mem_Ioo_iff {g : ℝ≥0 → ℝ} (hg : Continuous g) (L : ℝ) (τ : ℝ≥0) :
    (∀ s < τ, g s ∈ Ioo 0 L) ↔ ∀ q : ℚ, (q : ℝ).toNNReal < τ → ∃ k : ℕ, ∀ p : ℚ,
      (p : ℝ).toNNReal ≤ (q : ℝ).toNNReal →
        g (p : ℝ).toNNReal ∈ Icc (1 / ((k : ℝ) + 1)) (L - 1 / ((k : ℝ) + 1)) := by
  constructor
  · intro h q hq
    have hne : (Icc 0 (q : ℝ).toNNReal).Nonempty := nonempty_Icc.2 zero_le
    obtain ⟨a, ha, hmin⟩ := isCompact_Icc.exists_isMinOn hne hg.continuousOn
    obtain ⟨b, hb, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hg.continuousOn
    have h1 := (h a (ha.2.trans_lt hq)).1
    have h2 := (h b (hb.2.trans_lt hq)).2
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (lt_min h1 (sub_pos.2 h2))
    refine ⟨k, fun p hp => ?_⟩
    have hp' : (p : ℝ).toNNReal ∈ Icc 0 (q : ℝ).toNNReal := ⟨zero_le, hp⟩
    have h3 : g a ≤ g (p : ℝ).toNNReal := hmin hp'
    have h4 : g (p : ℝ).toNNReal ≤ g b := hmax hp'
    have h5 := hk.trans_le (min_le_left _ _)
    have h6 := hk.trans_le (min_le_right _ _)
    exact ⟨by linarith, by linarith⟩
  · intro h s hs
    obtain ⟨q, hsq, hqτ⟩ := exists_rat_between_nn hs
    obtain ⟨k, hk⟩ := h q hqτ
    have hk0 : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have h1 : g s ∈ Icc (1 / ((k : ℝ) + 1)) (L - 1 / ((k : ℝ) + 1)) := by
      by_contra hc
      have hU : g ⁻¹' (Icc (1 / ((k : ℝ) + 1)) (L - 1 / ((k : ℝ) + 1)))ᶜ ∈ 𝓝 s :=
        hg.continuousAt.preimage_mem_nhds (isClosed_Icc.isOpen_compl.mem_nhds hc)
      obtain ⟨p, hp, hpU⟩ := exists_rat_le_mem q hsq.le hU
      exact hpU (hk p hp)
    exact ⟨hk0.trans_le h1.1, h1.2.trans_lt (by linarith)⟩

theorem nullMeasurable_farAt {K : ℝ} (hK : 4 < K) {u : ℂ} (hu : u ∈ QuantumZipper.H)
    (r α : ℝ) : NullMeasurableSet {h | FarAt K u r α h} (Word.bare.field K) := by
  have hK0 : 0 < K := by linarith
  have : IsProbabilityMeasure (Word.bare.field K) :=
    N7_3Base.isProbabilityMeasure_word_field hK0 _
  have : PolishSpace IGBlueprint.H := isOpenH.polishSpace
  obtain ⟨Φ, hΦm, hΦ⟩ := exists_codes hK
  set G : Set (Code × ℝ≥0) := {x | (∀ s < x.2, x.1.2.2 s ∈ Ioo 0 fullTurn) ∧
    x.1.2.2 x.2 = α ∧
    r * ‖1 - x.1.2.1 x.2‖ < ‖(x.1.1 : ℂ) - x.1.2.1 x.2 * star (x.1.1 : ℂ)‖} with hG
  have hev (p : ℚ) : Measurable fun x : Code × ℝ≥0 => x.1.2.2 (p : ℝ).toNNReal :=
    (continuous_eval_const (p : ℝ).toNNReal).measurable.comp measurable_fst.snd.snd
  have h1 : MeasurableSet {x : Code × ℝ≥0 | ∀ s < x.2, x.1.2.2 s ∈ Ioo 0 fullTurn} := by
    have e : {x : Code × ℝ≥0 | ∀ s < x.2, x.1.2.2 s ∈ Ioo 0 fullTurn} =
        {x | ∀ q : ℚ, (q : ℝ).toNNReal < x.2 → ∃ k : ℕ, ∀ p : ℚ,
          (p : ℝ).toNNReal ≤ (q : ℝ).toNNReal → x.1.2.2 (p : ℝ).toNNReal ∈
            Icc (1 / ((k : ℝ) + 1)) (fullTurn - 1 / ((k : ℝ) + 1))} := by
      ext x
      exact forall_lt_mem_Ioo_iff x.1.2.2.continuous _ _
    rw [e]
    refine measurableSet_setOf.2 (Measurable.forall fun q => Measurable.imp ?_
      (Measurable.exists fun k => Measurable.forall fun p => Measurable.imp measurable_const
        (measurableSet_setOf.1 (measurableSet_Icc.preimage (hev p)))))
    exact measurableSet_setOf.1 (measurableSet_lt measurable_const measurable_snd)
  have hev1 : Continuous fun x : Code × ℝ≥0 => x.1.2.2 x.2 :=
    continuous_eval.comp ((continuous_snd.comp (continuous_snd.comp continuous_fst)).prodMk
      continuous_snd)
  have hev2 : Continuous fun x : Code × ℝ≥0 => x.1.2.1 x.2 :=
    continuous_eval.comp ((continuous_fst.comp (continuous_snd.comp continuous_fst)).prodMk
      continuous_snd)
  have hu1 : Continuous fun x : Code × ℝ≥0 => (x.1.1 : ℂ) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
  have h3 : IsOpen {x : Code × ℝ≥0 | r * ‖1 - x.1.2.1 x.2‖ <
      ‖(x.1.1 : ℂ) - x.1.2.1 x.2 * star (x.1.1 : ℂ)‖} :=
    isOpen_lt (continuous_const.mul (continuous_const.sub hev2).norm)
      (hu1.sub (hev2.mul (continuous_star.comp hu1))).norm
  have hGm : MeasurableSet G :=
    h1.inter ((isClosed_eq hev1 continuous_const).measurableSet.inter h3.measurableSet)
  have hA : AnalyticSet (Prod.fst '' G) := hGm.analyticSet.image_of_continuous continuous_fst
  set Ψ : HField → Code := fun h => Φ (⟨u, hu⟩, h) with hΨ
  have hΨm : Measurable Ψ := hΦm.comp (measurable_const.prodMk measurable_id)
  have h2 : NullMeasurableSet (Ψ ⁻¹' (Prod.fst '' G)) (Word.bare.field K) :=
    (nullMeasurableSet_of_analytic ((Word.bare.field K).map Ψ) hA).preimage
      ⟨hΨm, Measure.AbsolutelyContinuous.rfl⟩
  refine h2.congr (Filter.eventuallyEq_set.2 ?_)
  filter_upwards [ae_code_bare hK hu] with h hh
  obtain ⟨e1, e2, e3, -⟩ : Codes K h u (Ψ h) := hΦ ⟨u, hu⟩ h hh.1 hh.2.1 hh.2.2
  have key : ∀ τ, (Ψ h, τ) ∈ G ↔
      (∀ s < τ, gapAt (radialTarget K .bare u h) 1 s ∈ Ioo 0 fullTurn) ∧
      gapAt (radialTarget K .bare u h) 1 τ = α ∧
      r * ‖1 - (radialTarget K .bare u h).tip τ‖ <
        ‖u - (radialTarget K .bare u h).tip τ * star u‖ := by
    intro τ
    simp only [hG, mem_setOf_eq, e1, e2, e3]
  constructor
  · rintro ⟨⟨c, τ⟩, hx, hc⟩
    obtain rfl : c = Ψ h := hc
    exact ⟨τ, (key τ).1 hx⟩
  · rintro ⟨τ, hτ⟩
    exact ⟨(Ψ h, τ), (key τ).2 hτ, rfl⟩

/-! ### The first gap end of a path -/

theorem first_end {g : ℝ≥0 → ℝ} (hg : Continuous g) (hr : ∀ s, g s ∈ Icc 0 fullTurn)
    {α : ℝ} (hα : α = 0 ∨ α = fullTurn) {s : ℝ≥0} (hs : g s = α)
    (hno : ∀ x ≤ s, g x ≠ fullTurn - α) :
    ∃ τ : ℝ≥0, (∀ x < τ, g x ∈ Ioo 0 fullTurn) ∧ g τ = α := by
  set Z : Set ℝ≥0 := {x | g x = 0 ∨ g x = fullTurn} with hZ
  have hZc : IsClosed Z :=
    (isClosed_eq hg continuous_const).union (isClosed_eq hg continuous_const)
  have hsZ : s ∈ Z := by
    rcases hα with h | h
    exacts [Or.inl (hs.trans h), Or.inr (hs.trans h)]
  have hτ : sInf Z ∈ Z := hZc.csInf_mem ⟨s, hsZ⟩ (OrderBot.bddBelow Z)
  have hτs : sInf Z ≤ s := csInf_le (OrderBot.bddBelow Z) hsZ
  refine ⟨sInf Z, fun x hx => ?_, ?_⟩
  · have hxZ : x ∉ Z := notMem_of_lt_csInf hx (OrderBot.bddBelow Z)
    exact ⟨lt_of_le_of_ne (hr x).1 fun e => hxZ (Or.inl e.symm),
      lt_of_le_of_ne (hr x).2 fun e => hxZ (Or.inr e)⟩
  · have h1 := hno _ hτs
    rcases hτ with h | h <;> rcases hα with h' | h'
    · rw [h, h']
    · exact absurd (by rw [h, h', sub_self]) h1
    · exact absurd (by rw [h, h', sub_zero]) h1
    · rw [h, h']

/-- The path comes to `β` before it comes to the other end. -/
def HitAt (g : ℝ≥0 → ℝ) (β : ℝ) (q : ℚ) : Prop :=
  ∀ k : ℕ, ∃ p : ℚ, (p : ℝ).toNNReal ≤ (q : ℝ).toNNReal ∧
    |g (p : ℝ).toNNReal - β| < 1 / ((k : ℝ) + 1)

def endSet (α : ℝ) : Set (ℝ≥0 → ℝ) := {g | ∃ q : ℚ, HitAt g α q ∧ ¬HitAt g (fullTurn - α) q}

theorem measurableSet_endSet (α : ℝ) : MeasurableSet (endSet α) := by
  have h1 (β : ℝ) (q : ℚ) : Measurable fun g : ℝ≥0 → ℝ => HitAt g β q := by
    refine Measurable.forall fun k => Measurable.exists fun p => Measurable.and measurable_const ?_
    have h : Measurable fun g : ℝ≥0 → ℝ => |g (p : ℝ).toNNReal - β| := by
      have := ((measurable_pi_apply (p : ℝ).toNNReal).sub
        (measurable_const (a := β)) : Measurable fun g : ℝ≥0 → ℝ => g (p : ℝ).toNNReal - β)
      exact continuous_abs.measurable.comp this
    exact measurableSet_setOf.1 (measurableSet_lt h measurable_const)
  exact measurableSet_setOf.2 (Measurable.exists fun q => (h1 _ q).and (h1 _ q).not)

theorem preimage_endSet (α : ℝ) :
    (fun (g : ℝ≥0 → ℝ) t => fullTurn - g t) ⁻¹' endSet α = endSet (fullTurn - α) := by
  have h1 (g : ℝ≥0 → ℝ) (β : ℝ) (q : ℚ) :
      HitAt (fun t => fullTurn - g t) β q ↔ HitAt g (fullTurn - β) q := by
    have e (x : ℝ) : |fullTurn - x - β| = |x - (fullTurn - β)| := by
      rw [abs_sub_comm]; congr 1; ring
    unfold HitAt
    simp only [e]
  ext g
  simp only [endSet, mem_preimage, mem_setOf_eq, h1, sub_sub_cancel]

theorem hitAt_iff {g : ℝ≥0 → ℝ} (hg : Continuous g) (β : ℝ) (q : ℚ) :
    HitAt g β q ↔ ∃ x ≤ (q : ℝ).toNNReal, g x = β := by
  constructor
  · intro h
    obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn
      (nonempty_Icc.2 (zero_le : (0 : ℝ≥0) ≤ (q : ℝ).toNNReal))
      (show ContinuousOn (fun x => |g x - β|) _ from
        (hg.sub continuous_const).abs.continuousOn)
    refine ⟨x, hx.2, ?_⟩
    by_contra hc
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (abs_pos.2 (sub_ne_zero.2 hc))
    obtain ⟨p, hp, hpk⟩ := h k
    have : |g x - β| ≤ |g (p : ℝ).toNNReal - β| := hmin ⟨zero_le, hp⟩
    linarith
  · rintro ⟨x, hx, hxβ⟩ k
    have hU : {y | |g y - β| < 1 / ((k : ℝ) + 1)} ∈ 𝓝 x := by
      refine ((hg.sub continuous_const).abs.continuousAt).preimage_mem_nhds (Iio_mem_nhds ?_)
      show |g x - β| < _
      rw [hxβ, sub_self, abs_zero]; positivity
    exact exists_rat_le_mem q hx hU

theorem end_of_mem_endSet {g : ℝ≥0 → ℝ} (hg : Continuous g) (hr : ∀ s, g s ∈ Icc 0 fullTurn)
    {α : ℝ} (hα : α = 0 ∨ α = fullTurn) (h : g ∈ endSet α) :
    ∃ τ : ℝ≥0, (∀ x < τ, g x ∈ Ioo 0 fullTurn) ∧ g τ = α := by
  obtain ⟨q, h1, h2⟩ := h
  obtain ⟨s, hs, hsα⟩ := (hitAt_iff hg _ _).1 h1
  exact first_end hg hr hα hsα fun x hx hc =>
    h2 ((hitAt_iff hg _ _).2 ⟨x, hx.trans hs, hc⟩)

theorem mem_endSet_of_end {g : ℝ≥0 → ℝ} (hg : Continuous g) {α : ℝ}
    (hα : α = 0 ∨ α = fullTurn) {τ : ℝ≥0} (hint : ∀ x < τ, g x ∈ Ioo 0 fullTurn)
    (hτ : g τ = α) : g ∈ endSet α := by
  have h2π : (0 : ℝ) < fullTurn := by unfold fullTurn; positivity
  have hne : g τ ≠ fullTurn - α := by
    rw [hτ]; rcases hα with h | h <;> rw [h] <;> intro e <;> linarith
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
    (hg.continuousAt.preimage_mem_nhds (isClosed_singleton.isOpen_compl.mem_nhds hne))
  obtain ⟨q, hτq, hqε⟩ := exists_rat_between_nn
    (show τ < τ + ε.toNNReal from lt_add_of_pos_right _ (Real.toNNReal_pos.2 hε))
  refine ⟨q, (hitAt_iff hg _ _).2 ⟨τ, hτq.le, hτ⟩, fun hc => ?_⟩
  obtain ⟨x, hx, hxα⟩ := (hitAt_iff hg _ _).1 hc
  rcases lt_or_ge x τ with h | h
  · have h1 := hint x h
    rw [hxα] at h1
    rcases hα with h' | h' <;> rw [h'] at h1
    · exact absurd h1.2 (by rw [sub_zero]; exact lt_irrefl _)
    · exact absurd h1.1 (by rw [sub_self]; exact lt_irrefl _)
  · refine hball (y := x) ?_ hxα
    have h2 : (x : ℝ) < τ + ε := by
      have := NNReal.coe_lt_coe.2 (hx.trans_lt hqε)
      rwa [NNReal.coe_add, Real.coe_toNNReal _ hε.le] at this
    have h3 := NNReal.coe_le_coe.2 h
    rw [NNReal.dist_eq, abs_of_nonneg (by linarith)]
    linarith

end IGBlueprint.Lib.N36_3
