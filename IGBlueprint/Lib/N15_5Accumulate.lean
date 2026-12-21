import IGBlueprint.Lib.N15_3Hit
import IGBlueprint.Lib.N15_3Ret
import IGBlueprint.Lib.N15_4HitEvent
import IGBlueprint.Lib.N6_2Germ
import IGBlueprint.Lib.N2_8
import IGBlueprint.Lib.N3_2

/-!
# Node 15.5: positive real contact accumulation when the right weight is below `avoid k`

For `flowing k`, `-2 < a`, and `-2 < b < avoid k`, almost every sample of `adjLaw k a b` has
a positive real contact `v > 0` that is an accumulation point of `c.realTrace`.

Proof: insert a passive right mark `(1, 0)` at `x = 1`. By `RLCJ.ae_swallowed_twoSeed`, `1` is
swallowed at a finite positive time `t₀`, which is the first meeting of the passive mark with
the driver (`N15_3H.contact_at`, `firstMeet_eq`) and satisfies `η t₀ = y₀` for some real
`y₀ ≥ 1`. At `t₀`, the restarted word has right seed weight `b < avoid k`, so by
`N15_3Meet.ae_rpath_meet` and `N6_2Germ.n6_2_full` the restarted path visits `Side.right.physicalRay`
at arbitrarily small positive times `s → 0⁺`. By `extendFrom_shift_tip`, `IsFilling`, and
injectivity of `η`, each such visit maps to a real visit `η (t₀ + s) ≠ η t₀` converging to `y₀`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N15_5

open IGBlueprint IGBlueprint.Lib.N3_2 IGBlueprint.Lib.StageMarkov
  IGBlueprint.Lib.N15_3Meet IGBlueprint.Lib.N15_3H IGBlueprint.Lib.N15_3Ret
open QuantumZipper (fwdMap fwdMapInv fwdHull)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

/-! ### Measurability of positive real contact accumulation and early right contacts -/

def HasPosRealAccum (c : Curve) : Prop :=
  ∃ v : ℝ, 0 < v ∧ v ∈ c.realTrace ∧
    ∀ ε : ℝ, 0 < ε → ∃ w ∈ c.realTrace, w ≠ v ∧ |w - v| < ε

/-- Hitting a compact real interval `[a, b]` is a measurable curve event. -/
theorem measurableSet_hits_Icc (a b : ℝ) :
    MeasurableSet {c : Curve | ∃ x ∈ Icc a b, x ∈ c.realTrace} := by
  have hK : IsClosed (realPt '' Icc a b) :=
    (isCompact_Icc.image (OnePoint.continuous_coe.comp Complex.continuous_ofReal)).isClosed
  have heq : {c : Curve | ∃ x ∈ Icc a b, x ∈ c.realTrace} =
      {c : Curve | ∃ t ∈ unitInterval, c.run t ∈ realPt '' Icc a b ∧ c.run '' Icc 0 t ⊆ univ} := by
    ext c
    simp only [mem_setOf_eq, subset_univ, and_true, Curve.realTrace, mem_preimage, Curve.trace,
      mem_image]
    constructor
    · rintro ⟨x, hx, t, ht, hct⟩; exact ⟨t, ht, x, hx, hct.symm⟩
    · rintro ⟨t, ht, x, hx, hct⟩; exact ⟨x, hx, t, ht, hct.symm⟩
  rw [heq]
  exact N15_4.measurable_hit_prefix hK isClosed_univ

/-- Hitting a compact real interval `[a, b]` during a time window `[u₁, u₂]` is measurable. -/
theorem measurableSet_hits_Icc_window {u₁ u₂ : ℝ} (h0 : 0 ≤ u₁) (h12 : u₁ ≤ u₂) (h2 : u₂ ≤ 1)
    (a b : ℝ) :
    MeasurableSet {c : Curve | ∃ u ∈ Icc u₁ u₂, c.run u ∈ realPt '' Icc a b} := by
  have hm : Measurable (fun c : Curve => c.part u₁ u₂) :=
    N17_2Step.measurable_part measurable_const measurable_const
  have heq : {c : Curve | ∃ u ∈ Icc u₁ u₂, c.run u ∈ realPt '' Icc a b} =
      (fun c : Curve => c.part u₁ u₂) ⁻¹' {d : Curve | ∃ x ∈ Icc a b, x ∈ d.realTrace} := by
    ext c
    simp only [mem_setOf_eq, mem_preimage, Curve.realTrace,
      N15_1.trace_part c h0 h12 h2, mem_image]
    constructor
    · rintro ⟨u, hu, x, hx, hcu⟩; exact ⟨x, hx, u, hu, hcu.symm⟩
    · rintro ⟨x, hx, u, hu, hcu⟩; exact ⟨u, hu, x, hx, hcu.symm⟩
  rw [heq]
  exact hm (measurableSet_hits_Icc a b)

/-- The `n6_2` early-right-contact event is measurable. -/
theorem measurableSet_early_right :
    MeasurableSet {c : Curve | ∀ ε : ℝ, 0 < ε →
      ∃ u ∈ Ioo (0 : ℝ) (min 1 ε), c.run u ∈ Side.right.physicalRay} := by
  have heq : {c : Curve | ∀ ε : ℝ, 0 < ε →
      ∃ u ∈ Ioo (0 : ℝ) (min 1 ε), c.run u ∈ Side.right.physicalRay} =
      ⋂ n : ℕ, ⋃ m : ℕ, ⋃ M : ℕ,
        {c : Curve | ∃ u ∈ Icc (1 / ((m : ℝ) + (n : ℝ) + 3)) (1 / ((n : ℝ) + 2)),
          c.run u ∈ realPt '' Icc (1 / ((M : ℝ) + 1)) ((M : ℝ) + 1)} := by
    ext c
    simp only [mem_setOf_eq, mem_iInter, mem_iUnion]
    constructor
    · intro h n
      obtain ⟨u, hu, x, hx, hcu⟩ := h (1 / ((n : ℝ) + 2)) (by positivity)
      have hx0 : 0 < x := by simpa [Side.ray, Side.sign] using hx
      have hu0 : 0 < u := hu.1
      have hu1 : u < 1 / ((n : ℝ) + 2) := hu.2.trans_le (min_le_right _ _)
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hu0
      obtain ⟨M₁, hM₁⟩ := exists_nat_one_div_lt hx0
      obtain ⟨M₂, hM₂⟩ := exists_nat_gt x
      refine ⟨m, max M₁ M₂, u, ⟨?_, hu1.le⟩, x, ⟨?_, ?_⟩, hcu⟩
      · have hle : (1 : ℝ) / ((m : ℝ) + (n : ℝ) + 3) ≤ 1 / ((m : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        exact hle.trans hm.le
      · have hle : (1 : ℝ) / ((max M₁ M₂ : ℕ) + 1 : ℝ) ≤ 1 / ((M₁ : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity)
            (by exact_mod_cast Nat.add_le_add_right (le_max_left M₁ M₂) 1)
        exact hle.trans hM₁.le
      · have hle : (M₂ : ℝ) ≤ (max M₁ M₂ : ℕ) := by exact_mod_cast le_max_right M₁ M₂
        linarith
    · intro h ε hε
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      obtain ⟨m, M, u, hu, x, hx, hcu⟩ := h n
      have hpos : (0 : ℝ) < 1 / ((m : ℝ) + (n : ℝ) + 3) := by positivity
      have hlt1 : (1 : ℝ) / ((n : ℝ) + 2) < 1 := by
        rw [div_lt_one (by positivity)]; linarith
      have hltε : (1 : ℝ) / ((n : ℝ) + 2) < ε :=
        (one_div_lt_one_div_of_lt (by positivity) (by linarith)).trans hn
      refine ⟨u, ⟨hpos.trans_le hu.1, lt_min (hu.2.trans_lt hlt1) (hu.2.trans_lt hltε)⟩,
        x, ?_, hcu⟩
      show 0 < Side.right.sign * x
      simp only [Side.sign, one_mul]
      exact lt_of_lt_of_le (by positivity) hx.1
  rw [heq]
  refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun M => ?_
  refine measurableSet_hits_Icc_window (by positivity) ?_ ?_ _ _
  · exact one_div_le_one_div_of_le (by positivity) (by linarith)
  · rw [div_le_one (by positivity)]; linarith

/-- `HasPosRealAccum` is Borel measurable, via compact Bolzano-Weierstrass characterization. -/
theorem measurableSet_hasPosRealAccum : MeasurableSet {c : Curve | HasPosRealAccum c} := by
  have heq : {c : Curve | HasPosRealAccum c} =
      ⋃ m : ℕ, ⋃ M : ℕ, ⋂ N : ℕ,
        ⋃ p₁ : ℚ, ⋃ q₁ : ℚ, ⋃ p₂ : ℚ, ⋃ q₂ : ℚ,
          ⋃ (_ : (1 / ((m : ℝ) + 1) ≤ (p₁ : ℝ)) ∧ ((p₁ : ℝ) < q₁) ∧ ((q₁ : ℝ) < p₂) ∧
            ((p₂ : ℝ) < q₂) ∧ ((q₂ : ℝ) ≤ (M : ℝ) + 1) ∧
            ((q₂ : ℝ) - p₁ < 1 / ((N : ℝ) + 1))),
            ({c : Curve | ∃ x ∈ Icc (p₁ : ℝ) q₁, x ∈ c.realTrace} ∩
              {c : Curve | ∃ y ∈ Icc (p₂ : ℝ) q₂, y ∈ c.realTrace}) := by
    ext c
    simp only [mem_setOf_eq, mem_iUnion, mem_iInter, mem_inter_iff, exists_prop]
    constructor
    · rintro ⟨v, hv0, hv, hacc⟩
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hv0
      obtain ⟨M, hM⟩ := exists_nat_gt v
      refine ⟨m, M, fun N => ?_⟩
      set δ : ℝ := min (1 / (4 * ((N : ℝ) + 1))) (min (v - 1 / ((m : ℝ) + 1)) ((M : ℝ) + 1 - v))
      have hδ : 0 < δ := lt_min (by positivity) (lt_min (by linarith) (by linarith))
      obtain ⟨w, hw, hwne, hwv⟩ := hacc δ hδ
      set a := min v w
      set b := max v w
      have hab : a < b := by
        rcases lt_or_gt_of_ne hwne with h | h
        · simp [a, b, min_eq_right h.le, max_eq_left h.le, h]
        · simp [a, b, min_eq_left h.le, max_eq_right h.le, h]
      have ha_mem : a ∈ c.realTrace := by
        dsimp only [a]
        rcases min_cases v w with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> assumption
      have hb_mem : b ∈ c.realTrace := by
        dsimp only [b]
        rcases max_cases v w with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> assumption
      have ha_lo : 1 / ((m : ℝ) + 1) < a := by
        have h1 : δ ≤ v - 1 / ((m : ℝ) + 1) :=
          (min_le_right _ _).trans (min_le_left _ _)
        have h2 : |w - v| < δ := hwv
        have h3 := (abs_lt.1 h2).1
        exact lt_min hm (by linarith)
      have hb_hi : b < (M : ℝ) + 1 := by
        have h1 : δ ≤ (M : ℝ) + 1 - v :=
          (min_le_right _ _).trans (min_le_right _ _)
        have h2 := (abs_lt.1 hwv).2
        exact max_lt (by linarith) (by linarith)
      have hba : b - a < 1 / (4 * ((N : ℝ) + 1)) := by
        have h1 : b - a = |w - v| := by
          rcases le_total v w with h | h
          · simp [a, b, min_eq_left h, max_eq_right h, abs_of_nonneg (sub_nonneg.2 h)]
          · simp [a, b, min_eq_right h, max_eq_left h, abs_of_nonpos (sub_nonpos.2 h)]
        exact h1 ▸ hwv.trans_le (min_le_left _ _)
      have hgap : (0 : ℝ) < 1 / (4 * ((N : ℝ) + 1)) := by positivity
      obtain ⟨p₁, hp₁1, hp₁2⟩ := exists_rat_btwn (show max (1 / ((m : ℝ) + 1)) (a - 1 / (4 * ((N : ℝ) + 1))) < a from
        max_lt ha_lo (by linarith))
      obtain ⟨q₁, hq₁1, hq₁2⟩ := exists_rat_btwn (show a < (a + b) / 2 from by linarith)
      obtain ⟨p₂, hp₂1, hp₂2⟩ := exists_rat_btwn (show (a + b) / 2 < b from by linarith)
      obtain ⟨q₂, hq₂1, hq₂2⟩ := exists_rat_btwn (show b < min ((M : ℝ) + 1) (b + 1 / (4 * ((N : ℝ) + 1))) from
        lt_min hb_hi (by linarith))
      refine ⟨p₁, q₁, p₂, q₂, ⟨(le_max_left _ _).trans hp₁1.le,
        hp₁2.trans hq₁1, hq₁2.trans hp₂1, hp₂2.trans hq₂1,
        hq₂2.le.trans (min_le_left _ _), ?_⟩,
        ⟨a, ⟨hp₁2.le, hq₁1.le⟩, ha_mem⟩, ⟨b, ⟨hp₂2.le, hq₂1.le⟩, hb_mem⟩⟩
      have h1 : a - 1 / (4 * ((N : ℝ) + 1)) < p₁ := (le_max_right _ _).trans_lt hp₁1
      have h2 : (q₂ : ℝ) < b + 1 / (4 * ((N : ℝ) + 1)) := hq₂2.trans_le (min_le_right _ _)
      have h3 : (1 : ℝ) / (4 * ((N : ℝ) + 1)) * 3 < 1 / ((N : ℝ) + 1) := by
        have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
        field_simp
        linarith
      linarith
    · rintro ⟨m, M, h⟩
      choose p₁ q₁ p₂ q₂ hcond hx hy using h
      choose x hxI hxR using hx
      choose y hyI hyR using hy
      have hx_mem : ∀ N, x N ∈ Icc (1 / ((m : ℝ) + 1)) ((M : ℝ) + 1) := fun N =>
        ⟨(hcond N).1.trans (hxI N).1,
          (hxI N).2.trans ((hcond N).2.2.1.le.trans ((hcond N).2.2.2.1.le.trans (hcond N).2.2.2.2.1))⟩
      obtain ⟨v, hvK, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq hx_mem
      have hcl : IsClosed c.realTrace :=
        (N9_8.isClosed_trace c).preimage N61_1.continuous_realPt
      have hvR : v ∈ c.realTrace :=
        hcl.mem_of_tendsto hlim (Eventually.of_forall fun n => hxR (φ n))
      have hv0 : 0 < v := lt_of_lt_of_le (by positivity) hvK.1
      have hdiff : ∀ N, 0 < y N - x N ∧ y N - x N < 1 / ((N : ℝ) + 1) := fun N =>
        ⟨by linarith [(hxI N).2, (hcond N).2.2.1, (hyI N).1],
          by linarith [(hxI N).1, (hyI N).2, (hcond N).2.2.2.2.2]⟩
      have hlim_y : Tendsto (fun n => y (φ n)) atTop (𝓝 v) := by
        have hd0 : Tendsto (fun n => y (φ n) - x (φ n)) atTop (𝓝 0) := by
          refine squeeze_zero (fun n => (hdiff (φ n)).1.le) (fun n => (hdiff (φ n)).2.le) ?_
          exact tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
        simpa using hlim.add hd0
      refine ⟨v, hv0, hvR, fun ε hε => ?_⟩
      obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 hlim ε hε
      obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1 hlim_y ε hε
      set n := max N₁ N₂
      have hn1 := hN₁ n (le_max_left _ _)
      have hn2 := hN₂ n (le_max_right _ _)
      by_cases hxv : x (φ n) = v
      · refine ⟨y (φ n), hyR (φ n), ?_, by simpa [Real.dist_eq] using hn2⟩
        intro hyv
        linarith [(hdiff (φ n)).1]
      · exact ⟨x (φ n), hxR (φ n), hxv, by simpa [Real.dist_eq] using hn1⟩
  rw [heq]
  refine MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun M =>
    MeasurableSet.iInter fun N => MeasurableSet.iUnion fun p₁ =>
      MeasurableSet.iUnion fun q₁ => MeasurableSet.iUnion fun p₂ =>
        MeasurableSet.iUnion fun q₂ => MeasurableSet.iUnion fun _ =>
          (measurableSet_hits_Icc _ _).inter (measurableSet_hits_Icc _ _)

/-! ### Pathwise accumulation from restarting at the swallowing time of `1` -/

/-- At the swallowing time `t₀` of `1 > 0`, the trace sits on `[1, ∞)`. -/
theorem visit_at_swallow_one {a : Stage} (hW : Continuous a.W) (hw0 : a.W 0 = 0)
    (hg : a.generated) (hl : a.life = ⊤) {t0 : ℝ≥0} (hsw : a.toDrive.swallows 1 t0) :
    ∃ y : ℝ, 1 ≤ y ∧ a.η t0 = (y : ℂ) := by
  have hγ : InteractingSLE.IsGeneratingTrace a.W ⊤ a.η := by
    have h := hg.1; rwa [hl] at h
  obtain ⟨s, hs, y, hy1, hηs⟩ :=
    InteractingSLE.CfNoReturn.exists_visit_of_isSwallowedBy hγ hW hw0 one_pos hsw.2.2.1
  rcases hs.lt_or_eq with hlt | rfl
  · exfalso
    obtain ⟨s₀, hs₀, -, -, hswy⟩ :=
      N15_3.first_visit_swallows hW hw0 hg hl (by linarith) hηs
    have hexp1 : a.toDrive.exposed 1 s₀ := hsw.2.2.2 s₀ (hs₀.trans_lt hlt)
    obtain ⟨u, hu⟩ := hexp1
    have hW0 : a.toDrive.realDriver 0 = 0 := by
      show a.W (0 : ℝ).toNNReal = 0; rw [Real.toNNReal_zero, hw0]
    have hA1 : InteractingSLE.MartChar.RealFlow.Alive a.toDrive.realDriver 1 s₀ :=
      N2_6.alive_of_isForwardSol s₀.2 (by rw [hW0]; exact one_pos) hu
    have hAy : InteractingSLE.MartChar.RealFlow.Alive a.toDrive.realDriver y s₀ :=
      hA1.of_le (hW.comp continuous_real_toNNReal) hy1 s₀.2
    exact hswy.2.2.1 (N2_6.isForwardSol_of_alive hAy)
  · exact ⟨y, hy1, hηs⟩

/-- If `η₀ s = r` is real for `s > 0` and `a.η` is injective, then `a.η (t₀ + s)` is real. -/
theorem im_eq_zero_of_shift_real {a : Stage} (hW : Continuous a.W) (hw0 : a.W 0 = 0)
    (hg : a.generated) (hl : a.life = ⊤) (hinj : Function.Injective a.η)
    {t0 s : ℝ≥0} (ht0 : 0 < t0) (hs : 0 < s) {r : ℝ}
    (hr : InteractingSLE.loewnerTip (QuantumZipper.RS.shiftDrive a.toDrive.realDriver t0) s = (r : ℂ)) :
    (a.η (t0 + s)).im = 0 := by
  set Wr := a.toDrive.realDriver
  have hcW : Continuous Wr := hW.comp continuous_real_toNNReal
  have hW0 : Wr 0 = 0 := by show a.W (0 : ℝ).toNNReal = 0; rw [Real.toNNReal_zero, hw0]
  have hγ : InteractingSLE.IsGeneratingTrace a.W ⊤ a.η := by
    have h := hg.1; rwa [hl] at h
  have hLT : InteractingSLE.IsLoewnerTrace Wr (fun u : ℝ => a.η u.toNNReal) :=
    InteractingSLE.isLoewnerTrace_of_isGeneratingTrace hγ
  obtain ⟨-, hshift, -⟩ := hLT.extendFrom_shift_tip hcW hW0 t0.2 s.2
  have hy_eq : extendFrom QuantumZipper.H (fwdMapInv Wr t0) (r : ℂ) = a.η (t0 + s) := by
    rw [← hr]
    refine hshift.trans ?_
    show a.η ((t0 : ℝ) + s).toNNReal = _
    rw [← NNReal.coe_add, Real.toNNReal_coe]
  set y := a.η (t0 + s)
  have hlim : Tendsto (fwdMapInv Wr t0) (𝓝[QuantumZipper.H] (r : ℂ)) (𝓝 y) := by
    obtain ⟨L, hL⟩ := hLT.hasBdryLimits hcW hW0 t0.2 (r : ℂ) (by simp [QuantumZipper.Hbar])
    have hrc : (r : ℂ) ∈ closure QuantumZipper.H := by rw [InteractingSLE.closure_H]; simp [QuantumZipper.Hbar]
    have hLy : L = y := (extendFrom_eq hrc hL).symm.trans hy_eq
    exact hLy ▸ hL
  haveI : (𝓝[QuantumZipper.H] (r : ℂ)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 (by rw [InteractingSLE.closure_H]; simp [QuantumZipper.Hbar])
  -- `y ∈ closure (H \ fwdHull Wr t0)`
  have hy_cl : y ∈ closure (QuantumZipper.H \ fwdHull Wr t0) :=
    mem_closure_of_tendsto hlim (eventually_nhdsWithin_of_forall fun z hz =>
      QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull hcW hW0 t0.2 hz)
  -- `y ∉ H \ fwdHull Wr t0`
  have hy_not_ext : y ∉ QuantumZipper.H \ fwdHull Wr t0 := by
    intro hyext
    have hopen : IsOpen (QuantumZipper.H \ fwdHull Wr t0) :=
      (InteractingSLE.isHPHull_fwdHull hcW t0.2).isOpen
    have hcont : ContinuousAt (fwdMap Wr t0) y :=
      (QuantumZipper.FwdHolo.differentiableOn_fwdMap hcW t0.2).continuousOn.continuousAt
        (hopen.mem_nhds hyext)
    have h1 : Tendsto (fun z => fwdMap Wr t0 (fwdMapInv Wr t0 z))
        (𝓝[QuantumZipper.H] (r : ℂ)) (𝓝 (fwdMap Wr t0 y)) :=
      hcont.tendsto.comp hlim
    have h2 : Tendsto (fun z => fwdMap Wr t0 (fwdMapInv Wr t0 z))
        (𝓝[QuantumZipper.H] (r : ℂ)) (𝓝 (r : ℂ)) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).congr'
        (eventually_nhdsWithin_of_forall fun z hz =>
          (QuantumZipper.RS.fwdMap_fwdMapInv hcW hW0 t0.2 hz).symm)
    have heq : fwdMap Wr t0 y = (r : ℂ) := tendsto_nhds_unique h1 h2
    have him : 0 < (fwdMap Wr t0 y).im := QuantumZipper.FwdHolo.mapsTo_fwdMap hcW t0.2 hyext
    rw [heq] at him
    simp at him
  -- `y ∉ H` since `H \ fwdHull Wr t0` is a connected component of `H \ a.η[0, t0]`
  have hy_not_H : y ∉ QuantumZipper.H := by
    intro hyH
    have hy_not_S : y ∉ a.η '' Icc 0 t0 := by
      rintro ⟨u, hu, he⟩
      have hu' : u = t0 + s := hinj he
      have : (t0 : ℝ) + s ≤ t0 := by exact_mod_cast hu' ▸ hu.2
      have hs0 : (0 : ℝ) < s := hs
      linarith
    have hηc : Continuous a.η := N2_5.continuous_eta_of_generated hg
    have hSc : IsClosed (a.η '' Icc 0 t0) := (isCompact_Icc.image hηc).isClosed
    have hopen : IsOpen (QuantumZipper.H \ (a.η '' Icc 0 t0)) :=
      QuantumZipper.isOpen_H.sdiff hSc
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen y ⟨hyH, hy_not_S⟩
    obtain ⟨z, hzE, hzB⟩ := Metric.mem_closure_iff.1 hy_cl δ hδ
    have hfill : InteractingSLE.IsFilling (fwdHull Wr t0) (a.η '' Icc 0 t0) :=
      (N15_3P.tip_stage hW hw0 hg hl t0).1
    obtain ⟨⟨z0, -, hcc⟩, -⟩ := hfill
    have hcon : IsPreconnected (ball y δ) := (convex_ball y δ).isPreconnected
    have hzcc : z ∈ connectedComponentIn (QuantumZipper.H \ (a.η '' Icc 0 t0)) z0 := hcc ▸ hzE
    have hsub : ball y δ ⊆ connectedComponentIn (QuantumZipper.H \ (a.η '' Icc 0 t0)) z0 := by
      rw [connectedComponentIn_eq hzcc]
      exact hcon.subset_connectedComponentIn (by rwa [mem_ball, dist_comm]) hball
    exact hy_not_ext (hcc.symm ▸ hsub (mem_ball_self hδ))
  have him_le : y.im ≤ 0 := not_lt.1 hy_not_H
  have him_ge : 0 ≤ y.im := hg.2.1 (t0 + s) (by rw [hl]; exact le_top)
  exact le_antisymm him_le him_ge

/-- Deterministic transfer: early right contacts of `rpath w t0 a` produce a positive real
accumulation point of `Curve.ofRaw (PathMeasurable.raw a)`. -/
theorem accum_of_rpath_early {w : Word} {a : Stage} (hW : Continuous a.W)
    (hV : ∀ s i, Continuous (a.V s i)) (hw0 : a.W 0 = 0) (hg : a.generated) (hl : a.life = ⊤)
    (hinj : Function.Injective a.η) {t0 : ℝ≥0} (ht0 : 0 < t0)
    (hsw : a.toDrive.swallows 1 t0)
    (hearly : ∀ ε : ℝ, 0 < ε →
      ∃ u ∈ Ioo (0 : ℝ) (min 1 ε), (rpath w t0 a).run u ∈ Side.right.physicalRay) :
    HasPosRealAccum (Curve.ofRaw (PathMeasurable.raw a)) := by
  obtain ⟨y0, hy0, hηt0⟩ := visit_at_swallow_one hW hw0 hg hl hsw
  set Wr := a.toDrive.realDriver
  have hcW : Continuous Wr := hW.comp continuous_real_toNNReal
  have hW0 : Wr 0 = 0 := by show a.W (0 : ℝ).toNNReal = 0; rw [Real.toNNReal_zero, hw0]
  have hγ : InteractingSLE.IsGeneratingTrace a.W ⊤ a.η := by
    have h := hg.1; rwa [hl] at h
  have hLT : InteractingSLE.IsLoewnerTrace Wr (fun u : ℝ => a.η u.toNNReal) :=
    InteractingSLE.isLoewnerTrace_of_isGeneratingTrace hγ
  have hηc : Continuous a.η := N2_5.continuous_eta_of_generated hg
  set η₀ : ℝ≥0 → ℂ := fun s => InteractingSLE.loewnerTip (QuantumZipper.RS.shiftDrive Wr t0) s
  have hη00 : η₀ 0 = 0 := (N15_3.gen_shift hW hw0 hg hl t0).1.1
  obtain ⟨p, hrp, hp⟩ := rpath_raw (w := w) (t := t0) hW hV hw0 hg hl
  have hpT : ∀ s : ℝ≥0, p (rawT s) = pt (η₀ s) := fun s => hp s _
  have hp0 : p 0 = pt 0 := by rw [← rawT_zero, hpT, hη00]
  have hgood := PathMeasurable.good_of_generated hg
  -- Helper: every `a.η t = (x : ℂ)` gives `x ∈ (Curve.ofRaw (PathMeasurable.raw a)).realTrace`
  have mem_realTrace : ∀ (t : ℝ≥0) (x : ℝ), a.η t = (x : ℂ) →
      x ∈ (Curve.ofRaw (PathMeasurable.raw a)).realTrace := by
    intro t x hηt
    change realPt x ∈ (Curve.ofRaw (PathMeasurable.raw a)).trace
    rw [N15_3G1Cut.trace_ofRaw]
    refine ⟨rawT t, ?_⟩
    rw [PathMeasurable.raw_apply, if_pos hgood]
    have ht1 : ((rawT t : unitInterval) : ℝ) < 1 := by
      show (t : ℝ) / (1 + t) < 1; rw [div_lt_one (by positivity)]; linarith [t.2]
    have hq : ((rawT t : unitInterval) : ℝ) / (1 - (rawT t : unitInterval)) = t := by
      show ((t : ℝ) / (1 + t)) / (1 - (t : ℝ) / (1 + t)) = t
      have h1 : (1 : ℝ) + t ≠ 0 := by positivity
      field_simp [h1]; ring
    show (if ((rawT t : unitInterval) : ℝ) < 1 then
      pt (a.η (((rawT t : unitInterval) : ℝ) / (1 - (rawT t : unitInterval))).toNNReal)
      else _) = realPt x
    rw [if_pos ht1, hq, Real.toNNReal_coe, hηt]
    rfl
  refine ⟨y0, by linarith, mem_realTrace t0 y0 hηt0, fun ε hε => ?_⟩
  obtain ⟨δ, hδ, hδ_cont⟩ := Metric.continuousAt_iff.1 (hηc.continuousAt (x := t0)) ε hε
  set δN : ℝ≥0 := (δ / 2).toNNReal
  have hδN : 0 < δN := Real.toNNReal_pos.2 (half_pos hδ)
  -- `p` is nonconstant on `[0, rawT δN]`, so `clock p (rawT δN) > 0`
  have hclock_pos : 0 < Curve.clock p (rawT δN) := by
    obtain ⟨v, hv, hvK⟩ := hLT.exists_mem_diff hcW hW0 t0.2
      (show (t0 : ℝ) < ((t0 + δN : ℝ≥0) : ℝ) by rw [NNReal.coe_add]; linarith [NNReal.coe_pos.2 hδN])
    have hv1 : (t0 : ℝ) < v := hv.1
    set s' : ℝ≥0 := (v - t0).toNNReal
    have hs'_le : s' ≤ δN := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by linarith)]
      have hv2 : v ≤ (t0 : ℝ) + δN := by simpa using hv.2
      linarith
    have hs'v : t0 + s' = v.toNNReal := by
      rw [← NNReal.coe_inj, NNReal.coe_add, Real.coe_toNNReal _ (by linarith),
        Real.coe_toNNReal _ (by linarith [t0.2])]
      ring
    have hηs'_ne : η₀ s' ≠ 0 := by
      intro h0
      obtain ⟨-, hsh, -⟩ := hLT.extendFrom_shift_tip hcW hW0 t0.2 s'.2
      have hsh0 : extendFrom QuantumZipper.H (fwdMapInv Wr t0) (η₀ 0) = a.η ((t0 : ℝ) + (0 : ℝ≥0)).toNNReal :=
        (hLT.extendFrom_shift_tip hcW hW0 t0.2 (0 : ℝ≥0).2).2.1
      rw [hη00] at hsh0
      have e1 : a.η (t0 + s') = a.η t0 := by
        have h1 : extendFrom QuantumZipper.H (fwdMapInv Wr t0) (η₀ s') = a.η (t0 + s') := by
          refine hsh.trans ?_
          show a.η ((t0 : ℝ) + s').toNNReal = _
          rw [← NNReal.coe_add, Real.toNNReal_coe]
        have h2 : extendFrom QuantumZipper.H (fwdMapInv Wr t0) 0 = a.η t0 := by
          refine hsh0.trans ?_
          show a.η ((t0 : ℝ) + 0).toNNReal = _
          rw [add_zero, Real.toNNReal_coe]
        rw [h0] at h1
        exact h1.symm.trans h2
      rw [hs'v, hηt0] at e1
      have him : 0 < (a.η v.toNNReal).im := hvK.1.1
      rw [e1] at him
      simp at him
    have hne : p (rawT s') ≠ p 0 := by
      rw [hpT, hp0]
      exact fun h => hηs'_ne (OnePoint.coe_injective h)
    have hc' : 0 < Curve.clock p (rawT s') := by
      rcases (N4_3Rep.clock_nonneg p (rawT s')).lt_or_eq with h | h
      · exact h
      · exact absurd (N4_3Rep.eq_of_clock_eq p unitInterval.nonneg'
          (by rw [N4_3Rep.clock_zero]; exact h)).symm hne
    exact hc'.trans_le (N4_3Rep.clock_mono p (rawT_mono hs'_le))
  have hL : 0 < Curve.clock p 1 := hclock_pos.trans_le (N4_3Rep.clock_mono p unitInterval.le_one')
  set ε₀ : ℝ := (N4_3Rep.Phi p (rawT δN) : ℝ)
  have hε₀ : 0 < ε₀ := by
    rw [show ε₀ = Curve.clock p (rawT δN) / Curve.clock p 1 from N4_3Rep.Phi_coe p hL (rawT δN)]
    exact div_pos hclock_pos hL
  obtain ⟨u, hu, r, hr, hru⟩ := hearly ε₀ hε₀
  have huI : u ∈ unitInterval := ⟨hu.1.le, hu.2.le.trans (min_le_left _ _)⟩
  obtain ⟨w, hw⟩ := N4_3Rep.Phi_surj p hL ⟨u, huI⟩
  have hpw : p w = realPt r := by
    rw [hrp, N15_3P.run_ofRaw_eq hL huI hw] at hru
    exact hru.symm
  have hw_lt : w < rawT δN := by
    by_contra hge
    have hle : N4_3Rep.Phi p (rawT δN) ≤ N4_3Rep.Phi p w := N4_3Rep.Phi_mono p (not_lt.1 hge)
    have hle' : ε₀ ≤ u := by
      have := Subtype.coe_le_coe.2 hle
      rwa [hw] at this
    exact not_le.2 (hu.2.trans_le (min_le_right _ _)) hle'
  have hw1 : (w : ℝ) < 1 := (Subtype.coe_lt_coe.2 hw_lt).trans (by
    show (δN : ℝ) / (1 + δN) < 1
    rw [div_lt_one (by positivity)]; linarith [δN.2])
  set s : ℝ≥0 := ((w : ℝ) / (1 - w)).toNNReal
  have hw_eq : rawT s = w := by
    apply Subtype.ext
    show (s : ℝ) / (1 + s) = w
    have h0 : 0 ≤ (w : ℝ) / (1 - w) := div_nonneg w.2.1 (sub_pos.2 hw1).le
    rw [Real.coe_toNNReal _ h0]
    have hne : (1 : ℝ) - w ≠ 0 := (sub_pos.2 hw1).ne'
    field_simp [hne]; ring
  have hs_lt : s < δN := by
    by_contra hge
    have h1 := rawT_mono (not_lt.1 hge)
    rw [hw_eq] at h1
    exact not_le.2 hw_lt h1
  have hr_pos : 0 < r := by simpa [Side.ray, Side.sign] using hr
  have hη₀s : η₀ s = (r : ℂ) := by
    have h1 : pt (η₀ s) = realPt r := by rw [← hpT, hw_eq, hpw]
    exact OnePoint.coe_injective h1
  have hs_pos : 0 < s := by
    refine lt_of_le_of_ne bot_le fun h => ?_
    rw [← h, hη00] at hη₀s
    exact hr_pos.ne (by exact_mod_cast hη₀s)
  have him0 : (a.η (t0 + s)).im = 0 := im_eq_zero_of_shift_real hW hw0 hg hl hinj ht0 hs_pos hη₀s
  have hre_eq : a.η (t0 + s) = ((a.η (t0 + s)).re : ℂ) := Complex.ext rfl (by simp [him0])
  refine ⟨(a.η (t0 + s)).re, mem_realTrace (t0 + s) _ hre_eq, ?_, ?_⟩
  · intro heq
    have h1 : a.η (t0 + s) = a.η t0 := by rw [hre_eq, heq, hηt0]
    have h2 : t0 + s = t0 := hinj h1
    have h3 : (s : ℝ) = 0 := by
      have := congrArg (fun x : ℝ≥0 => (x : ℝ)) h2
      rw [NNReal.coe_add] at this
      linarith
    exact (NNReal.coe_pos.2 hs_pos).ne' h3
  · have hdist : dist (t0 + s) t0 < δ := by
      rw [NNReal.dist_eq, NNReal.coe_add, add_sub_cancel_left, abs_of_pos (NNReal.coe_pos.2 hs_pos)]
      have h1 : (s : ℝ) < δN := hs_lt
      have h2 : (δN : ℝ) = δ / 2 := Real.coe_toNNReal _ (half_pos hδ).le
      linarith
    have h1 := hδ_cont hdist
    rw [dist_eq_norm, hre_eq, hηt0, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h1
    exact h1

/-! ### Main theorem: almost sure positive real accumulation -/

theorem ae_pos_real_accum {k a b : ℝ} (hk : flowing k) (ha : -2 < a)
    (hb : -2 < b) (hba : b < avoid k) :
    ∀ᵐ c ∂adjLaw k a b, HasPosRealAccum c := by
  let w : Word := Word.adjacent a b
  have hw : w.ordered := ordered_adj a b
  let w₂ : Word := N15_3.insR w 1 1
  have h1len : 1 ≤ w.right.length := le_rfl
  have hlo : ∀ i : Fin w.right.length, (i : ℕ) < 1 → w.xR i ≤ 1 := fun i hi => by
    have hi0 : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.1 hi)
    subst hi0
    show (0 : ℝ) ≤ 1; norm_num
  have hhi : ∀ i : Fin w.right.length, 1 ≤ (i : ℕ) → 1 ≤ w.xR i := fun i hi => by
    have := i.2; change (i : ℕ) < 1 at this; omega
  have hw₂ : w₂.ordered := N15_3.ordered_insR hw h1len zero_le_one hlo hhi
  have hch : chordal k w₂ = adjLaw k a b := N15_3.chordal_insR hk.1 hw h1len zero_le_one hlo hhi
  rw [← hch]
  obtain ⟨e, X, hR, -, -⟩ := Classical.epsilon_spec (StageLaw.exists_isStageLaw hk.1 hw₂)
  have hpm : Measurable fun ω => Curve.ofRaw (PathMeasurable.raw (X ω)) :=
    PathMeasurable.measurable_path'.comp hR.1
  rw [N6_3.chordal_eq_raw hk.1 hw₂ hR,
    ae_map_iff hpm.aemeasurable measurableSet_hasPosRealAccum]
  obtain ⟨hXm, ⟨F, Bm, hEv⟩, hae⟩ := hR
  haveI := hEv.1
  -- Drop the passive mark at `1` to get a two-seed evolution with the same driver `W`
  have hlenR : w.right.length + 1 = w₂.right.length := N15_3.len_insR h1len 1
  let eL : Fin 1 ↪o Fin w₂.left.length := OrderIso.refl _ |>.toOrderEmbedding
  let eR : Fin 1 ↪o Fin w₂.right.length := N15_3.skip 1 hlenR
  have hEv2 : InteractingSLE.IsIntegratedSLEEvolution k
      InteractingSLE.LP.twoSeedXL InteractingSLE.LP.twoSeedXR (fun _ => a) (fun _ => b)
      e.law F (fun t ω => (X ω).W t)
      (fun i t ω => (X ω).toDrive.left w₂ (eL i) t)
      (fun j t ω => (X ω).toDrive.right w₂ (eR j) t) Bm (fun ω => (X ω).life) := by
    refine N1_1.evo_congr (xL' := InteractingSLE.LP.twoSeedXL) (xR' := InteractingSLE.LP.twoSeedXR)
      (ρL' := fun _ => a) (ρR' := fun _ => b) ?_ ?_ ?_ ?_ (hEv.2.compEmb eL eR ?_ ?_)
    · funext i; fin_cases i; rfl
    · funext j; fin_cases j; rfl
    · funext i; fin_cases i; rfl
    · funext j; fin_cases j; rfl
    · intro i hi; exact absurd ⟨i, rfl⟩ hi
    · intro j hj
      have hj1 := N15_3.range_skip h1len 1 j hj
      have hje : j = ⟨1, by rw [← hlenR]; omega⟩ := Fin.ext hj1
      show (w₂.right.get j).2 = 0
      rw [hje, N15_3.get_insR_self h1len]
  have hlife : ∀ᵐ ω ∂e.law, (X ω).life = ⊤ :=
    InteractingSLE.Sec2.Assembly2.ae_lifetime_eq_top_twoSeed hk.1 hEv2 ha hb
  have hswal : ∀ᵐ ω ∂e.law, ∃ T : ℝ≥0,
      InteractingSLE.ZhanGT4.IsSwallowedBy (fun s => (X ω).W s.toNNReal) 1 T := by
    filter_upwards [InteractingSLE.RLCJ.ae_swallowed_twoSeed hk.1 ha hb hba hEv2] with ω h
    exact h 1 one_pos
  have hinj : ∀ᵐ ω ∂e.law, InjOn (X ω).η {t : ℝ≥0 | (t : ℝ≥0∞) ≤ (X ω).life} :=
    N2_8.ae_inj_of_runs hk.1 hk.2 hw₂ ⟨hXm, ⟨F, Bm, hEv⟩, hae⟩
  let j0 : Fin w₂.right.length := ⟨1, by rw [← hlenR]; omega⟩
  have hj0 : w₂.xR j0 = 1 := N15_3.xR_ins_self h1len 1
  -- Collect good pathwise swallow & meet data
  have hgood : ∀ᵐ ω ∂e.law, ∃ t0 : ℝ≥0, 0 < t0 ∧ (X ω).toDrive.swallows 1 t0 ∧
      meetT w₂ j0 X ω = t0 ∧ ((X ω).reword w₂ t0).cum .right 0 < avoid k ∧
      (X ω).generated ∧ (X ω).toDrive.frozen w₂ ∧ (X ω).W 0 = 0 ∧ (X ω).life = ⊤ ∧
      Function.Injective (X ω).η := by
    filter_upwards [hae, hEv.2.2.2.2.2, hlife, hswal, hinj] with ω hfg hp hl ⟨T, hT⟩ hi
    obtain ⟨hfr, hg⟩ := hfg
    have hW : Continuous (X ω).W := hfr.1
    have hWc : Continuous fun s : ℝ => (X ω).W s.toNNReal := hW.comp continuous_real_toNNReal
    have hW0 : (fun s : ℝ => (X ω).W s.toNNReal) 0 = 0 := by
      show (X ω).W (0 : ℝ).toNNReal = 0
      rw [Real.toNNReal_zero]
      exact hp.1
    obtain ⟨σ, ⟨hσ0, _⟩, hσ⟩ :=
      InteractingSLE.exists_realSwallowAt hWc hW0 one_pos T.2 hT
    set t0 : ℝ≥0 := σ.toNNReal
    have ht0_coe : (t0 : ℝ) = σ := Real.coe_toNNReal _ hσ0.le
    have ht0_pos : 0 < t0 := by rw [← NNReal.coe_pos, ht0_coe]; exact hσ0
    have ht0_lt : (t0 : ℝ≥0∞) < (X ω).life := by rw [hl]; exact ENNReal.coe_lt_top
    have hsw : (X ω).toDrive.swallows 1 t0 := by
      refine ⟨ht0_pos.ne', ht0_lt.le, ?_, ?_⟩
      · intro hex; exact hσ.2.2 (ht0_coe ▸ hex)
      · intro v hv
        exact hσ.2.1 v ⟨v.2, by rw [← ht0_coe]; exact hv⟩
    obtain ⟨hc0, hb0⟩ := contact_at hp hW (hfr.2.1 .right j0) (by rw [hj0]; exact one_pos)
      ht0_lt (by rw [hj0]; exact hsw)
    have hmeet : meetT w₂ j0 X ω = t0 := firstMeet_eq ht0_lt hc0.le hb0
    have hR0 : ∀ j, (X ω).W t0 ≤ (X ω).toDrive.right w₂ j t0 := fun j =>
      hp.2.2.2.2.2.2.2.2.1 t0 ht0_lt j
    have hmono : Monotone fun j => (X ω).toDrive.right w₂ j t0 :=
      hp.2.2.2.2.2.2.2.2.2.1 t0 ht0_lt
    have hcum_r : ((X ω).reword w₂ t0).cum .right 0 = b := by
      rw [N15_3.cum_reword_right (X ω) w₂ t0 hR0 0]
      have hc0_r : (X ω).toDrive.right w₂ j0 t0 = (X ω).W t0 := hc0
      have h0eq : (X ω).toDrive.right w₂ ⟨0, by rw [← hlenR]; omega⟩ t0 = (X ω).W t0 := by
        have h1 := hR0 ⟨0, by rw [← hlenR]; omega⟩
        have h2 := hmono (show (⟨0, by rw [← hlenR]; omega⟩ : Fin w₂.right.length) ≤ j0 from by
          simp [j0])
        linarith [hc0_r]
      have hlen2 : w₂.right.length = 2 := by rw [← hlenR]; rfl
      rw [← Fin.sum_congr' (fun j => if (X ω).toDrive.right w₂ j t0 - (X ω).W t0 ≤ 0 then w₂.ρR j else 0) hlen2.symm,
        Fin.sum_univ_two]
      have hρ0 : w₂.ρR (Fin.cast hlen2.symm 0) = b := rfl
      have hρ1 : w₂.ρR (Fin.cast hlen2.symm 1) = 0 := rfl
      have hc0' : (X ω).toDrive.right w₂ (Fin.cast hlen2.symm 0) t0 - (X ω).W t0 = 0 := by
        change (X ω).toDrive.right w₂ ⟨0, _⟩ t0 - (X ω).W t0 = 0
        rw [h0eq, sub_self]
      have hc1' : (X ω).toDrive.right w₂ (Fin.cast hlen2.symm 1) t0 - (X ω).W t0 = 0 := by
        change (X ω).toDrive.right w₂ j0 t0 - (X ω).W t0 = 0
        rw [hc0_r, sub_self]
      rw [hc0', hc1', if_pos le_rfl, if_pos le_rfl, hρ0, hρ1, add_zero]
    have hinj' : Function.Injective (X ω).η := fun u v huv =>
      hi (show (u : ℝ≥0∞) ≤ (X ω).life by rw [hl]; exact le_top)
        (show (v : ℝ≥0∞) ≤ (X ω).life by rw [hl]; exact le_top) huv
    exact ⟨t0, ht0_pos, hsw, hmeet, hcum_r.symm ▸ hba, hg, hfr, hp.1, hl, hinj'⟩
  have hM := ae_rpath_meet hk.1 ⟨hXm, ⟨F, Bm, hEv⟩, hae⟩ j0 (fun w' => w'.cum .right 0 < avoid k)
    measurableSet_early_right
    (fun w' hw' hq => N6_2Germ.n6_2_full k w' .right ⟨hk.1, hk.2.le⟩ hw' hq)
    (by
      filter_upwards [hgood] with ω h t0 ht0 _ _
      obtain ⟨t1, -, -, hmeet, hq, -⟩ := h
      have : t1 = t0 := by exact_mod_cast hmeet.symm.trans ht0
      rw [← this]
      exact hq)
  filter_upwards [hgood, hM] with ω h hm
  obtain ⟨t0, ht0, hsw, hmeet, -, hg, hfr, hw0, hl, hinj'⟩ := h
  have hlt : (t0 : ℝ≥0∞) < (X ω).life := by rw [hl]; exact ENNReal.coe_lt_top
  exact accum_of_rpath_early hfr.1 hfr.2.1 hw0 hg hl hinj' ht0 hsw (hm t0 hmeet ht0 hlt)

end IGBlueprint.Lib.N15_5
