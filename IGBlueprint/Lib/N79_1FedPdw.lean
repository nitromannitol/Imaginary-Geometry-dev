import IGBlueprint.Lib.N79_1FedPdwCod
import IGBlueprint.Lib.N79_1FedRwe
import IGBlueprint.Lib.N25_6WindowReadMeas

/-!
# `LateMeas` of node 79.1

One door `d` is fixed. `LateQ`: the clauses of `LatePlus` for the measurable reference line `G` and the families of paths `F`, `F'` of the past. The constant read in the door is one of
countably many values, so it may be fixed. "The path stays on the trail during `[a, b]`" is an event up to null sets for rational `a`, `b` (`stay_null`); with these events the clauses at
the time `t` are Borel conditions on the code and `t` (`before_rat`, `after_rat`), and `LateQ` is one projection over `t` (`lateQ_null`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N79_1FedPdw

open IGBlueprint IGBlueprint.QLines IGBlueprint.Lib.N79_1Fed IGBlueprint.Lib.N79_1FedPsd IGBlueprint.Lib.N79_1FedBev IGBlueprint.Lib.N79_1FedPtd
open IGBlueprint.AnnularCut (halfDisc)
open IGBlueprint.Lib.N79_1Edge (rot continuous_rot injective_rot)
open IGBlueprint.Lib.N79_1FedRwf (flatLine_meas chr chr_eq)
open IGBlueprint.Lib.N24_2Fin (pc pd measurable_pd stdAe_std)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable N22_1Fin.fldStd
attribute [-instance] curveTopology

local instance : BorelSpace Sph := ⟨rfl⟩

variable {q v : ℝ} {d : Door} {K K' : Set ℂ} {o ρ : ℝ} {c ε : ℚ}

/-- `b` is in `S` and near `t` before it: rational times. -/
theorem before_rat {S : Set ℝ} {t : ℝ} : (∃ u, 0 ≤ u ∧ u < t ∧ ∀ v ∈ Icc u t, v ∈ S) ↔
    t ∈ S ∧ ∃ a : ℚ, 0 ≤ (a : ℝ) ∧ (a : ℝ) < t ∧ ∀ b : ℚ, (b : ℝ) < t → ∀ v ∈ Icc (a : ℝ) b, v ∈ S := by
  constructor
  · rintro ⟨u, h0, h1, h⟩
    obtain ⟨a, h2, h3⟩ := exists_rat_btwn h1
    exact ⟨h t ⟨h1.le, le_rfl⟩, a, h0.trans h2.le, h3, fun b hb v hv => h v ⟨h2.le.trans hv.1, hv.2.trans hb.le⟩⟩
  · rintro ⟨h0, a, h1, h2, h⟩
    refine ⟨a, h1, h2, fun v hv => ?_⟩
    rcases hv.2.eq_or_lt with e | e
    · exact e ▸ h0
    · obtain ⟨b, h3, h4⟩ := exists_rat_btwn e
      exact h b h4 v ⟨hv.1, h3.le⟩

theorem after_rat {S : Set ℝ} {t : ℝ} : (∃ w, t < w ∧ w < 1 ∧ ∀ v ∈ Icc t w, v ∈ S) ↔
    t ∈ S ∧ ∃ b : ℚ, t < b ∧ (b : ℝ) < 1 ∧ ∀ a : ℚ, t < a → ∀ v ∈ Icc (a : ℝ) b, v ∈ S := by
  constructor
  · rintro ⟨w, h1, h2, h⟩
    obtain ⟨b, h3, h4⟩ := exists_rat_btwn h1
    exact ⟨h t ⟨le_rfl, h1.le⟩, b, h3, h4.trans h2, fun a ha v hv => h v ⟨ha.le.trans hv.1, hv.2.trans h4.le⟩⟩
  · rintro ⟨h0, b, h1, h2, h⟩
    refine ⟨b, h1, h2, fun v hv => ?_⟩
    rcases hv.1.eq_or_lt with e | e
    · exact e ▸ h0
    · obtain ⟨a, h3, h4⟩ := exists_rat_btwn e
      exact h a h3 v ⟨h4.le, hv.2⟩

theorem half_points (c ε : ℚ) : points (halfDisc (c : ℝ) (ε : ℝ)) = {ζ : ℂ | 0 < ζ.im ∧ ‖ζ + ((c : ℝ) : ℂ)‖ < (ε : ℝ)} :=
  ((isOpen_lt continuous_const Complex.continuous_im).inter
    (isOpen_lt (f := fun ζ : ℂ => ‖ζ + ((c : ℝ) : ℂ)‖) (by fun_prop) continuous_const)).interior_eq

/-- The field of the half disc of the edge, read in the door. -/
theorem read_half (hd : d.On K o ρ) (hb : |o + c| + ρ < ε) (χ : ℝ) : Measurable (d.read χ : Fld (halfDisc (c : ℝ) (ε : ℝ)) → Fld (halfDisc d.c d.ε)) := by
  have hε : (0 : ℝ) < d.ε := by exact_mod_cast hd.pos
  have hsub : points (halfDisc (d.c : ℝ) (d.ε : ℝ)) ⊆ upS d.c d.ε := fun ζ h => by
    rw [half_points] at h; exact ⟨h.1, h.2.trans (by linarith)⟩
  have hdiff := hd.diff
  have hl := hd.lift
  rw [up_points] at hdiff hl
  refine N25_6.measurable_pullAdd_window (hdiff.mono hsub) (hd.inj.mono fun ζ h => up_low (hsub h)) (fun ζ h => ?_) (continuousOn_const.mul (hl.1.mono hsub))
  obtain ⟨-, h1, h2⟩ := hd.room ζ (up_low (hsub h)) (hsub h).1
  rw [half_points]
  refine ⟨h1, ?_⟩
  have h3 : d.Θ ζ + ((c : ℝ) : ℂ) = (d.Θ ζ - o) + ((o + c : ℝ) : ℂ) := by push_cast; ring
  have h4 := norm_add_le (d.Θ ζ - o) ((o + c : ℝ) : ℂ)
  rw [← h3, Complex.norm_real, Real.norm_eq_abs] at h4
  linarith

variable {Ω : Type} [MeasurableSpace Ω]

theorem ms_ex {ι : Type} [Countable ι] {P : ι → Ω → Prop} (h : ∀ i, MeasurableSet {ω | P i ω}) : MeasurableSet {ω | ∃ i, P i ω} := by
  rw [ofPred_exists]; exact .iUnion h

theorem ms_all {ι : Type} [Countable ι] {P : ι → Ω → Prop} (h : ∀ i, MeasurableSet {ω | P i ω}) : MeasurableSet {ω | ∀ i, P i ω} := by
  rw [ofPred_forall]; exact .iInter h

/-- To be on the turned trail is an event. -/
theorem trail_half (hq : flowing q) (hd : d.On K o ρ) {y : ℚ} (hy : d.Fine q v y) {g : Ω → Fld (halfDisc d.c d.ε)} (hg : Measurable g) {w : Ω → Sph} (hw : Measurable w) :
    MeasurableSet {ω | w ω ∈ rot '' d.trail q v y (g ω)} := by
  have hC : Measurable fun ω => flatLine q v d.c d.ε y (g ω) := (flatLine_meas hq hy).comp hg
  have hc : Continuous fun ζ : lowS d.c d.ε => d.Θ ζ := hd.cont.comp_continuous continuous_subtype_val fun ζ => ζ.2
  have hσ : SigmaCompactSpace (lowS d.c d.ε) := sigmaCompactSpace_of_locallyCompact_secondCountable
  have h : MeasurableSet {ω | ∃ ζ : lowS d.c d.ε, trd id (flatLine q v d.c d.ε y (g ω)) (pt ζ) + dist (w ω) (rot (pt (d.Θ ζ))) = 0} := by
    refine ex_zero (fun ω ζ => add_nonneg (trd_nonneg _ _ _) dist_nonneg) (fun ω => ?_) fun ζ => ?_
    · exact ((trd_cont _ _).comp (pt_cont.comp continuous_subtype_val)).add (continuous_const.dist (continuous_rot.comp (pt_cont.comp hc)))
    · exact (trd_meas continuous_id hC measurable_const).add (hw.dist measurable_const)
  convert h using 1
  ext ω
  constructor
  · rintro ⟨_, ⟨ζ, h1, h2, rfl⟩, h3⟩
    refine ⟨⟨ζ, h1⟩, ?_⟩
    have a : trd id (flatLine q v d.c d.ε y (g ω)) (pt ζ) = 0 := (trd_zero continuous_id).2 (by rw [image_id]; exact h2)
    have b : dist (w ω) (rot (pt (d.Θ ζ))) = 0 := dist_eq_zero.2 h3.symm
    show _ + _ = _
    rw [a, b, add_zero]
  · rintro ⟨ζ, h1⟩
    obtain ⟨a, b⟩ := (add_eq_zero_iff_of_nonneg (trd_nonneg _ _ _) dist_nonneg).1 h1
    have a := (trd_zero continuous_id).1 a
    rw [image_id] at a
    exact ⟨_, ⟨ζ, ζ.2, a, rfl⟩, (dist_eq_zero.1 b).symm⟩

/-- For a door at one wall, only `wall` and a part of `room` depend on the wall. -/
theorem on_split (hd : d.On K o ρ) : d.On K' o ρ ↔ (∀ y : {y : ℝ // |y + d.c| < 2 * (d.ε : ℝ)}, d.Θ (y : ℝ) ∈ K') ∧ ∀ ζ : {ζ : lowS d.c d.ε // 0 < (ζ : ℂ).im}, d.Θ ζ ∉ K' :=
  ⟨fun h => ⟨fun y => h.wall y y.2, fun ζ => (h.room ζ ζ.1.2 ζ.2).1⟩,
    fun h => ⟨hd.pos, hd.cont, hd.inj, hd.diff, hd.lift, fun y hy => h.1 ⟨y, hy⟩, fun ζ h1 h2 => ⟨h.2 ⟨⟨ζ, h1⟩, h2⟩, (hd.room ζ h1 h2).2⟩⟩⟩

theorem at_rot (hd : d.On K o ρ) {C : Curve} {t : ℝ} : d.At rot C t ↔ AtQ hd.pos rot (chr hd) C t := by
  have hi : Function.Injective (chr hd) := fun ζ ζ' e => Subtype.ext (hd.inj ζ.2 ζ'.2 e)
  rw [← at_iff hd.pos continuous_rot injective_rot hi]
  exact ⟨fun h => at_congr (d := d) (d' := drs (chr hd) 0) rfl rfl hd.pos (chr_eq hd) h,
    fun h => at_congr (d := drs (chr hd) 0) (d' := d) rfl rfl hd.pos (fun ζ hζ => (chr_eq hd hζ).symm) h⟩

instance vals_countable (q ρ : ℝ) : Countable (TurnVals q ρ) := by
  have h : TurnVals q ρ ⊆ range fun i : Fin 4 × ℤ × ℤ => N79_1Fed.Taf.vals q ρ i.1 + i.2.1 * (lam q * (2 + ρ)) - i.2.2 * (2 * π * chi q) := by
    rintro _ ⟨_, ⟨i, j, rfl⟩, n, rfl⟩
    exact ⟨(i, j, n), rfl⟩
  exact ((countable_range _).mono h).to_subtype

/-- `LatePlus` for the measurable data. -/
def LateQ (p : PairParameters) (I : AnnularCut) (F F' : Fm) (G : Radial → Curve) (V : (c ε : ℚ) → Fld (halfDisc c ε) → ℝ) (c ε : ℚ) (κ : ℝ) (s b : ℚ≥0) (k : ℤ) (o ρ : ℝ)
    (d : Door) (z : Cod) : Prop :=
  d.On (wq F k o ρ z) o ρ → (∀ ζ ∈ d.low, 0 < ζ.im → ∀ j : ℤ, ¬ InP F z (N79_1FedPsd.lift j (d.Θ ζ))) → Short κ s b (pd z).1 → ∀ t ∈ Ioo (0:ℝ) 1,
    ¬ InP F z ((G (pd z).1).run t) → InP F' z ((G (pd z).1).run t) → d.At rot (G (pd z).1) t →
      let g := d.read (chi p.q) (readHalf p I c ε (pd z).2)
      V d.c d.ε g ∈ TurnVals p.q p.ρ ∧ ∀ y : ℚ, d.Fine p.q (V d.c d.ε g) y →
        (∃ u, 0 ≤ u ∧ u < t ∧ ∀ v ∈ Icc u t, (G (pd z).1).run v ∈ rot '' d.trail p.q (V d.c d.ε g) y g) →
          ∃ w, t < w ∧ w < 1 ∧ ∀ v ∈ Icc t w, (G (pd z).1).run v ∈ rot '' d.trail p.q (V d.c d.ε g) y g

variable {p : PairParameters} {I : AnnularCut} {F F' : Fm} {G : Radial → Curve} {V : (c ε : ℚ) → Fld (halfDisc c ε) → ℝ}

/-- **For a single door the good set is an event.** -/
theorem lateQ_null (hp : p.good) (hI : I.marked) (ht : TipRead I) (hG : Measurable G) (hV : Reader V) (hε : 2 * (ε : ℝ) < min π I.modulus) (hb : |o + c| + ρ < ε)
    (κ : ℝ) (s b : ℚ≥0) (k : ℤ) (d : Door) (μ : Measure Cod) [IsFiniteMeasure μ] : NullMeasurableSet {z | LateQ p I F F' G V c ε κ s b k o ρ d z} μ := by
  by_cases hne : ∃ z₀, d.On (wq F k o ρ z₀) o ρ
  swap
  · have : {z | LateQ p I F F' G V c ε κ s b k o ρ d z} = univ := eq_univ_of_forall fun z h1 => absurd ⟨z, h1⟩ hne
    rw [this]; exact nullMeasurableSet_univ
  obtain ⟨z₀, hd⟩ := hne
  have mg : Measurable fun z : Cod => d.read (chi p.q) (readHalf p I c ε (pd z).2) :=
    (read_half hd hb _).comp ((readHalf_meas (p := p) (c := c) hI ht hε).comp (measurable_snd.comp measurable_pd))
  have mA : Measurable fun z : Cod => G (pd z).1 := hG.comp (measurable_fst.comp measurable_pd)
  -- the clauses without the time
  have n1 : NullMeasurableSet {z | d.On (wq F k o ρ z) o ρ} μ := by
    simp only [on_split hd]
    have mr : Continuous fun y : {y : ℝ // |y + d.c| < 2 * (d.ε : ℝ)} => d.Θ (y : ℝ) :=
      hd.cont.comp_continuous (Complex.continuous_ofReal.comp continuous_subtype_val) fun y => real_low y.2
    have ms : Continuous fun ζ : {ζ : lowS d.c d.ε // 0 < (ζ : ℂ).im} => d.Θ ζ :=
      hd.cont.comp_continuous (continuous_subtype_val.comp continuous_subtype_val) fun ζ => ζ.1.2
    have b1 : StandardBorelSpace {y : ℝ // |y + d.c| < 2 * (d.ε : ℝ)} :=
      (measurableSet_lt (f := fun y : ℝ => |y + d.c|) (by fun_prop) measurable_const).standardBorel
    have b2 : StandardBorelSpace (lowS d.c d.ε) := (measurableSet_le measurable_const Complex.measurable_im |>.inter
      (measurableSet_lt (f := fun ζ : ℂ => ‖ζ + ((d.c : ℝ) : ℂ)‖) (by fun_prop) measurable_const) : MeasurableSet (lowS d.c d.ε)).standardBorel
    have b3 : StandardBorelSpace {ζ : lowS d.c d.ε // 0 < (ζ : ℂ).im} :=
      (measurableSet_lt measurable_const (Complex.measurable_im.comp measurable_subtype_coe)).standardBorel
    refine NullMeasurableSet.inter ?_ ?_
    · exact N27_1Fin.forall_null (stdAe_std μ) ((measurable_fst.prodMk (mr.measurable.comp measurable_snd)) (wq_meas F k o ρ))
    · exact N27_1Fin.forall_null (stdAe_std μ) ((measurable_fst.prodMk (ms.measurable.comp measurable_snd)) (wq_meas F k o ρ)).compl
  have n2 : NullMeasurableSet {z | ∀ ζ ∈ d.low, 0 < ζ.im → ∀ j : ℤ, ¬ InP F z (N79_1FedPsd.lift j (d.Θ ζ))} μ := by
    have mc : Continuous fun ζ : lowS d.c d.ε => d.Θ ζ := hd.cont.comp_continuous continuous_subtype_val fun ζ => ζ.2
    have b2 : StandardBorelSpace (lowS d.c d.ε) := (measurableSet_le measurable_const Complex.measurable_im |>.inter
      (measurableSet_lt (f := fun ζ : ℂ => ‖ζ + ((d.c : ℝ) : ℂ)‖) (by fun_prop) measurable_const) : MeasurableSet (lowS d.c d.ε)).standardBorel
    have hR : MeasurableSet {q : Cod × lowS d.c d.ε | 0 < (q.2 : ℂ).im → ∀ j : ℤ, ¬ InP F q.1 (N79_1FedPsd.lift j (d.Θ q.2))} := by
      refine MeasurableSet.imp (measurableSet_lt measurable_const (Complex.measurable_im.comp (measurable_subtype_coe.comp measurable_snd))) ?_
      simp only [ofPred_forall]
      exact .iInter fun j => (inP_meas measurable_fst ((lift_cont j).measurable.comp (mc.measurable.comp measurable_snd))).compl
    refine (N27_1Fin.forall_null (stdAe_std μ) hR).congr (.of_forall fun z => propext ?_)
    exact ⟨fun h ζ h1 h2 => h ⟨ζ, h1⟩ h2, fun h ζ h2 => h ζ ζ.2 h2⟩
  have n3 : MeasurableSet {z : Cod | Short κ s b (pd z).1} := Short_meas.preimage measurable_pd
  -- the path on the trail
  have mM : ∀ i : (val : TurnVals p.q p.ρ) × {y : ℚ // d.Fine p.q val y},
      MeasurableSet {q : Cod × ℝ | (G (pd q.1).1).run q.2 ∈ rot '' d.trail p.q i.1 i.2 (d.read (chi p.q) (readHalf p I c ε (pd q.1).2))} := fun i =>
    trail_half hp.1 hd i.2.2 (mg.comp measurable_fst) (run_meas (mA.comp measurable_fst) measurable_snd)
  have hE : ∀ i : ((val : TurnVals p.q p.ρ) × {y : ℚ // d.Fine p.q val y}) × ℚ × ℚ, ∃ E : Set Cod, MeasurableSet E ∧ ∀ᵐ z ∂μ,
      ((∀ v ∈ Icc (i.2.1 : ℝ) i.2.2, (G (pd z).1).run v ∈ rot '' d.trail p.q i.1.1 i.1.2 (d.read (chi p.q) (readHalf p I c ε (pd z).2))) ↔ z ∈ E) := fun i => by
    have h0 : MeasurableSet {q : Cod × ℝ | q.2 ∈ Icc (i.2.1 : ℝ) i.2.2 →
        (G (pd q.1).1).run q.2 ∈ rot '' d.trail p.q i.1.1 i.1.2 (d.read (chi p.q) (readHalf p I c ε (pd q.1).2))} :=
      MeasurableSet.imp (measurable_snd measurableSet_Icc) (mM i.1)
    obtain ⟨E, -, h1, h2⟩ := (N27_1Fin.forall_null (stdAe_std μ) h0).exists_measurable_subset_ae_eq
    exact ⟨E, h1, h2.mem_iff.mono fun z hz => hz.symm⟩
  choose E mE hE using hE
  have mV : ∀ val : TurnVals p.q p.ρ, MeasurableSet {z : Cod | V d.c d.ε (d.read (chi p.q) (readHalf p I c ε (pd z).2)) = val} := fun val =>
    measurableSet_eq_fun ((hV d.c d.ε hd.pos).1.comp mg) measurable_const
  -- the clauses at the time `t`
  have hR : MeasurableSet {q : Cod × ℝ | q.2 ∈ Ioo (0:ℝ) 1 → ¬ InP F q.1 ((G (pd q.1).1).run q.2) → InP F' q.1 ((G (pd q.1).1).run q.2) →
      AtQ hd.pos rot (chr hd) (G (pd q.1).1) q.2 → ∃ val : TurnVals p.q p.ρ, V d.c d.ε (d.read (chi p.q) (readHalf p I c ε (pd q.1).2)) = val ∧ ∀ y : {y : ℚ // d.Fine p.q val y},
        ((G (pd q.1).1).run q.2 ∈ rot '' d.trail p.q val y (d.read (chi p.q) (readHalf p I c ε (pd q.1).2)) ∧
          ∃ a : ℚ, 0 ≤ (a : ℝ) ∧ (a : ℝ) < q.2 ∧ ∀ b : ℚ, (b : ℝ) < q.2 → q.1 ∈ E (⟨val, y⟩, a, b)) →
        ((G (pd q.1).1).run q.2 ∈ rot '' d.trail p.q val y (d.read (chi p.q) (readHalf p I c ε (pd q.1).2)) ∧
          ∃ b : ℚ, q.2 < b ∧ (b : ℝ) < 1 ∧ ∀ a : ℚ, q.2 < a → q.1 ∈ E (⟨val, y⟩, a, b))} := by
    have mr := run_meas (mA.comp measurable_fst) (measurable_snd (α := Cod) (β := ℝ))
    refine MeasurableSet.imp (measurable_snd measurableSet_Ioo) (MeasurableSet.imp (inP_meas measurable_fst mr).compl (MeasurableSet.imp (inP_meas measurable_fst mr)
      (MeasurableSet.imp (AtQ_meas hd.pos continuous_rot measurable_const (mA.comp measurable_fst) measurable_snd) ?_)))
    refine ms_ex fun val => (measurable_fst (mV val)).inter ?_
    have key : ∀ y : {y : ℚ // d.Fine p.q val y}, MeasurableSet {q : Cod × ℝ |
        ((G (pd q.1).1).run q.2 ∈ rot '' d.trail p.q val y (d.read (chi p.q) (readHalf p I c ε (pd q.1).2)) ∧
          ∃ a : ℚ, 0 ≤ (a : ℝ) ∧ (a : ℝ) < q.2 ∧ ∀ b : ℚ, (b : ℝ) < q.2 → q.1 ∈ E (⟨val, y⟩, a, b)) →
        ((G (pd q.1).1).run q.2 ∈ rot '' d.trail p.q val y (d.read (chi p.q) (readHalf p I c ε (pd q.1).2)) ∧
          ∃ b : ℚ, q.2 < b ∧ (b : ℝ) < 1 ∧ ∀ a : ℚ, q.2 < a → q.1 ∈ E (⟨val, y⟩, a, b))} := fun y => by
      have k1 : ∀ a : ℚ, MeasurableSet {q : Cod × ℝ | ∀ b : ℚ, (b : ℝ) < q.2 → q.1 ∈ E (⟨val, y⟩, a, b)} := fun a => by
        simp only [ofPred_forall (p := fun (b : ℚ) (q : Cod × ℝ) => (b : ℝ) < q.2 → q.1 ∈ E (⟨val, y⟩, a, b))]
        exact .iInter fun b => MeasurableSet.imp (measurableSet_lt measurable_const measurable_snd) (measurable_fst (mE _))
      have k2 : ∀ b : ℚ, MeasurableSet {q : Cod × ℝ | ∀ a : ℚ, q.2 < a → q.1 ∈ E (⟨val, y⟩, a, b)} := fun b => by
        simp only [ofPred_forall (p := fun (a : ℚ) (q : Cod × ℝ) => q.2 < a → q.1 ∈ E (⟨val, y⟩, a, b))]
        exact .iInter fun a => MeasurableSet.imp (measurableSet_lt measurable_snd measurable_const) (measurable_fst (mE _))
      refine MeasurableSet.imp ((mM ⟨val, y⟩).inter ?_) ((mM ⟨val, y⟩).inter ?_)
      · exact ms_ex fun a => (MeasurableSet.const _).inter ((measurableSet_lt measurable_const measurable_snd).inter (k1 a))
      · exact ms_ex fun b => (measurableSet_lt measurable_snd measurable_const).inter ((MeasurableSet.const _).inter (k2 b))
    exact ms_all key
  have n4 := N27_1Fin.forall_null (stdAe_std μ) hR
  have n5 := (n1.compl.union (n2.compl.union (n3.compl.nullMeasurableSet.union n4)))
  refine n5.congr ?_
  filter_upwards [ae_all_iff.2 hE] with z hz
  have hiff : ∀ (t : ℝ) (val : TurnVals p.q p.ρ) (y : {y : ℚ // d.Fine p.q val y}),
      ((∃ u, 0 ≤ u ∧ u < t ∧ ∀ v ∈ Icc u t, (G (pd z).1).run v ∈ rot '' d.trail p.q val y (d.read (chi p.q) (readHalf p I c ε (pd z).2))) ↔
        ((G (pd z).1).run t ∈ rot '' d.trail p.q val y (d.read (chi p.q) (readHalf p I c ε (pd z).2)) ∧
          ∃ a : ℚ, 0 ≤ (a : ℝ) ∧ (a : ℝ) < t ∧ ∀ b : ℚ, (b : ℝ) < t → z ∈ E (⟨val, y⟩, a, b))) ∧
      ((∃ w, t < w ∧ w < 1 ∧ ∀ v ∈ Icc t w, (G (pd z).1).run v ∈ rot '' d.trail p.q val y (d.read (chi p.q) (readHalf p I c ε (pd z).2))) ↔
        ((G (pd z).1).run t ∈ rot '' d.trail p.q val y (d.read (chi p.q) (readHalf p I c ε (pd z).2)) ∧
          ∃ b : ℚ, t < b ∧ (b : ℝ) < 1 ∧ ∀ a : ℚ, t < a → z ∈ E (⟨val, y⟩, a, b))) := fun t val y => by
    simp only [← hz (⟨val, y⟩, _, _)]
    exact ⟨before_rat (S := {v | (G (pd z).1).run v ∈ rot '' d.trail p.q val y (d.read (chi p.q) (readHalf p I c ε (pd z).2))}),
      after_rat (S := {v | (G (pd z).1).run v ∈ rot '' d.trail p.q val y (d.read (chi p.q) (readHalf p I c ε (pd z).2))})⟩
  refine propext ⟨fun H h1 h2 h3 t h4 h5 h6 h7 => ?_, fun H => ?_⟩
  · rcases H with H | H | H | H
    · exact absurd h1 H
    · exact absurd h2 H
    · exact absurd h3 H
    · obtain ⟨val, e, h8⟩ := H t h4 h5 h6 ((at_rot hd).1 h7)
      refine ⟨e ▸ val.2, ?_⟩
      show ∀ y : ℚ, d.Fine p.q (V d.c d.ε (d.read (chi p.q) (readHalf p I c ε (pd z).2))) y → _
      rw [e]
      exact fun y hy hB => (hiff t val ⟨y, hy⟩).2.2 (h8 ⟨y, hy⟩ ((hiff t val ⟨y, hy⟩).1.1 hB))
  · by_cases h1 : d.On (wq F k o ρ z) o ρ
    swap
    · exact .inl h1
    by_cases h2 : ∀ ζ ∈ d.low, 0 < ζ.im → ∀ j : ℤ, ¬ InP F z (N79_1FedPsd.lift j (d.Θ ζ))
    swap
    · exact .inr (.inl h2)
    by_cases h3 : Short κ s b (pd z).1
    swap
    · exact .inr (.inr (.inl h3))
    refine .inr (.inr (.inr fun t h4 h5 h6 h7 => ?_))
    obtain ⟨h8, h9⟩ := H h1 h2 h3 t h4 h5 h6 ((at_rot hd).2 h7)
    exact ⟨⟨_, h8⟩, rfl, fun y hB => (hiff t ⟨_, h8⟩ y).2.1 (h9 y y.2 ((hiff t ⟨_, h8⟩ y).1.2 hB))⟩

/-- **`LatePlus` is an event for each single door.** -/
theorem lateMeas : LateMeas := by
  intro p I hp hI hs ht x hx L hL V hV c ε _ hε _ κ s b k o ρ _ hb
  obtain ⟨hPr, G, hG, -, h1, hF⟩ := data_cod hp hI hs ht hx hL
  obtain ⟨F, h2⟩ := hF s
  obtain ⟨F', h3⟩ := hF (s + b)
  refine ⟨fun d => {z | LateQ p I F F' G V c ε κ s b k o ρ d z}, fun d μ _ => lateQ_null hp hI ht hG hV hε hb κ s b k d μ, ?_⟩
  filter_upwards [h1, h2, h3] with z ⟨hr, hl⟩ a1 a2 d
  have a2 : ∀ w, w ∈ Past I x (pd z).1 ((s : ℝ≥0) + (b : ℝ≥0)) ↔ InP F' z w := fun w => by
    have := a2 w
    rwa [NNRat.cast_add] at this
  show LateQ p I F F' G V c ε κ s b k o ρ d z ↔ _
  unfold LateQ LatePlus
  rw [wq_eq a1]
  constructor
  · intro H b1 b2 b3 A hA t b4 b5 b6 b7
    obtain rfl : A = G (pd z).1 := line_unique hI ht hr.run.gen hA hl
    exact H b1 (fun ζ e1 e2 j e3 => b2 ζ e1 e2 j ((a1 _).2 e3)) b3 t b4 (fun e => b5 ((a1 _).2 e)) ((a2 _).1 b6) b7
  · intro H b1 b2 b3 t b4 b5 b6 b7
    exact H b1 (fun ζ e1 e2 j e3 => b2 ζ e1 e2 j ((a1 _).1 e3)) b3 _ hl t b4 (fun e => b5 ((a1 _).1 e)) ((a2 _).2 b6) b7

end IGBlueprint.Lib.N79_1FedPdw
