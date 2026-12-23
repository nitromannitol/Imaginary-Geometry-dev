import IGBlueprint.Lib.N79_1FedPtcTxt
import IGBlueprint.Lib.N79_1FedPdw

/-!
# Node 79.1, part O1d: `LateMeasS`

The proof of `N79_1FedPdw.lateMeas` with one more clause: the path is not at the time `t` in `foul d k y`, the image of the contacts on the wrong side of the root. This is
the continuous and injective image of a Borel set of the line.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N79_1FedPtc

open IGBlueprint.Lib.N79_1FedPdw IGBlueprint.Lib.N79_1FedPte
open IGBlueprint IGBlueprint.QLines IGBlueprint.Lib.N79_1Fed IGBlueprint.Lib.N79_1FedPsd IGBlueprint.Lib.N79_1FedBev IGBlueprint.Lib.N79_1FedPtd
open IGBlueprint.AnnularCut (halfDisc)
open IGBlueprint.Lib.N79_1Edge (rot continuous_rot injective_rot)
open IGBlueprint.Lib.N79_1FedRwf (flatLine_meas chr chr_eq)
open IGBlueprint.Lib.N24_2Fin (pc pd measurable_pd stdAe_std)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable N22_1Fin.fldStd
attribute [-instance] curveTopology

local instance : BorelSpace Sph := ⟨rfl⟩

variable {d : Door} {K : Set ℂ} {o ρ : ℝ} {c ε : ℚ}

/-- The contacts for which the root `-y` is not on the old side. -/
def foul (d : Door) (k : ℤ) (y : ℚ) : Set Sph := (fun ξ : ℝ => rot (pt (d.Θ ξ))) '' {ξ : ℝ | |ξ + d.c| < d.ε ∧ (k : ℝ) * (ξ + y) ≤ 0}

theorem side_foul {A : Curve} {t : ℝ} {k : ℤ} {y : ℚ} : d.Side rot A t k y ↔ A.run t ∉ foul d k y := by
  constructor
  · rintro h ⟨ξ, ⟨h1, h2⟩, h3⟩
    exact absurd (h ξ h1 h3.symm) (not_lt.2 h2)
  · intro h ξ h1 h3
    by_contra hn
    exact h ⟨ξ, ⟨h1, not_lt.1 hn⟩, h3.symm⟩

theorem foul_meas (hd : d.On K o ρ) (k : ℤ) (y : ℚ) : MeasurableSet (foul d k y) := by
  have hε : (0 : ℝ) < d.ε := by exact_mod_cast hd.pos
  have hl : ∀ ξ : ℝ, |ξ + d.c| < d.ε → (ξ : ℂ) ∈ d.low := fun ξ h => ⟨by simp, by
    rw [← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs]; linarith⟩
  refine MeasurableSet.image_of_continuousOn_injOn ?_ ?_ ?_
  · exact (measurableSet_lt (f := fun ξ : ℝ => |ξ + d.c|) (by fun_prop) measurable_const).inter
      (measurableSet_le (f := fun ξ : ℝ => (k : ℝ) * (ξ + y)) (by fun_prop) measurable_const)
  · exact (continuous_rot.comp OnePoint.continuous_coe).comp_continuousOn (hd.cont.comp Complex.continuous_ofReal.continuousOn fun ξ h => hl ξ h.1)
  · exact fun a ha b hb e => Complex.ofReal_injective (hd.inj (hl a ha.1) (hl b hb.1) (OnePoint.coe_injective (injective_rot e)))

/-- `LatePlusS` for the measurable data. -/
def LateQS (p : PairParameters) (I : AnnularCut) (F F' : Fm) (G : Radial → Curve) (V : (c ε : ℚ) → Fld (halfDisc c ε) → ℝ) (c ε : ℚ) (κ : ℝ) (s b : ℚ≥0) (k : ℤ) (o ρ : ℝ)
    (d : Door) (z : Cod) : Prop :=
  d.On (wq F k o ρ z) o ρ → (∀ ζ ∈ d.low, 0 < ζ.im → ∀ j : ℤ, ¬ InP F z (N79_1FedPsd.lift j (d.Θ ζ))) → Short κ s b (pd z).1 → ∀ t ∈ Ioo (0:ℝ) 1,
    ¬ InP F z ((G (pd z).1).run t) → InP F' z ((G (pd z).1).run t) → d.At rot (G (pd z).1) t →
      let g := d.read (chi p.q) (readHalf p I c ε (pd z).2)
      V d.c d.ε g ∈ TurnVals p.q p.ρ ∧ ∀ y : ℚ, d.Fine p.q (V d.c d.ε g) y → d.Side rot (G (pd z).1) t k y →
        (∃ u, 0 ≤ u ∧ u < t ∧ ∀ v ∈ Icc u t, (G (pd z).1).run v ∈ rot '' d.trail p.q (V d.c d.ε g) y g) →
          ∃ w, t < w ∧ w < 1 ∧ ∀ v ∈ Icc t w, (G (pd z).1).run v ∈ rot '' d.trail p.q (V d.c d.ε g) y g

variable {p : PairParameters} {I : AnnularCut} {F F' : Fm} {G : Radial → Curve} {V : (c ε : ℚ) → Fld (halfDisc c ε) → ℝ}

/-- **For a single door the good set is an event.** -/
theorem lateQS_null (hp : p.good) (hI : I.marked) (ht : TipRead I) (hG : Measurable G) (hV : Reader V) (hε : 2 * (ε : ℝ) < min π I.modulus) (hb : |o + c| + ρ < ε)
    (κ : ℝ) (s b : ℚ≥0) (k : ℤ) (d : Door) (μ : Measure Cod) [IsFiniteMeasure μ] : NullMeasurableSet {z | LateQS p I F F' G V c ε κ s b k o ρ d z} μ := by
  by_cases hne : ∃ z₀, d.On (wq F k o ρ z₀) o ρ
  swap
  · have : {z | LateQS p I F F' G V c ε κ s b k o ρ d z} = univ := eq_univ_of_forall fun z h1 => absurd ⟨z, h1⟩ hne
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
      AtQ hd.pos rot (chr hd) (G (pd q.1).1) q.2 → ∃ val : TurnVals p.q p.ρ, V d.c d.ε (d.read (chi p.q) (readHalf p I c ε (pd q.1).2)) = val ∧ ∀ y : {y : ℚ // d.Fine p.q val y}, (G (pd q.1).1).run q.2 ∉ foul d k y →
        ((G (pd q.1).1).run q.2 ∈ rot '' d.trail p.q val y (d.read (chi p.q) (readHalf p I c ε (pd q.1).2)) ∧
          ∃ a : ℚ, 0 ≤ (a : ℝ) ∧ (a : ℝ) < q.2 ∧ ∀ b : ℚ, (b : ℝ) < q.2 → q.1 ∈ E (⟨val, y⟩, a, b)) →
        ((G (pd q.1).1).run q.2 ∈ rot '' d.trail p.q val y (d.read (chi p.q) (readHalf p I c ε (pd q.1).2)) ∧
          ∃ b : ℚ, q.2 < b ∧ (b : ℝ) < 1 ∧ ∀ a : ℚ, q.2 < a → q.1 ∈ E (⟨val, y⟩, a, b))} := by
    have mr := run_meas (mA.comp measurable_fst) (measurable_snd (α := Cod) (β := ℝ))
    refine MeasurableSet.imp (measurable_snd measurableSet_Ioo) (MeasurableSet.imp (inP_meas measurable_fst mr).compl (MeasurableSet.imp (inP_meas measurable_fst mr)
      (MeasurableSet.imp (AtQ_meas hd.pos continuous_rot measurable_const (mA.comp measurable_fst) measurable_snd) ?_)))
    refine ms_ex fun val => (measurable_fst (mV val)).inter ?_
    have key : ∀ y : {y : ℚ // d.Fine p.q val y}, MeasurableSet {q : Cod × ℝ | (G (pd q.1).1).run q.2 ∉ foul d k y →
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
      refine MeasurableSet.imp (mr (foul_meas hd k y)).compl (MeasurableSet.imp ((mM ⟨val, y⟩).inter ?_) ((mM ⟨val, y⟩).inter ?_))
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
      exact fun y hy hS hB => (hiff t val ⟨y, hy⟩).2.2 (h8 ⟨y, hy⟩ (side_foul.1 hS) ((hiff t val ⟨y, hy⟩).1.1 hB))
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
    exact ⟨⟨_, h8⟩, rfl, fun y hS hB => (hiff t ⟨_, h8⟩ y).2.1 (h9 y y.2 (side_foul.2 hS) ((hiff t ⟨_, h8⟩ y).1.2 hB))⟩

/-- **`LatePlusS` is an event for each single door.** -/
theorem lateMeasS : LateMeasS := by
  intro p I hp hI hs ht x hx L hL V hV c ε _ hε _ κ s b k o ρ _ hb
  obtain ⟨hPr, G, hG, -, h1, hF⟩ := data_cod hp hI hs ht hx hL
  obtain ⟨F, h2⟩ := hF s
  obtain ⟨F', h3⟩ := hF (s + b)
  refine ⟨fun d => {z | LateQS p I F F' G V c ε κ s b k o ρ d z}, fun d μ _ => lateQS_null hp hI ht hG hV hε hb κ s b k d μ, ?_⟩
  filter_upwards [h1, h2, h3] with z ⟨hr, hl⟩ a1 a2 d
  have a2 : ∀ w, w ∈ Past I x (pd z).1 ((s : ℝ≥0) + (b : ℝ≥0)) ↔ InP F' z w := fun w => by
    have := a2 w
    rwa [NNRat.cast_add] at this
  show LateQS p I F F' G V c ε κ s b k o ρ d z ↔ _
  unfold LateQS LatePlusS
  rw [wq_eq a1]
  constructor
  · intro H b1 b2 b3 A hA t b4 b5 b6 b7
    obtain rfl : A = G (pd z).1 := line_unique hI ht hr.run.gen hA hl
    exact H b1 (fun ζ e1 e2 j e3 => b2 ζ e1 e2 j ((a1 _).2 e3)) b3 t b4 (fun e => b5 ((a1 _).2 e)) ((a2 _).1 b6) b7
  · intro H b1 b2 b3 t b4 b5 b6 b7
    exact H b1 (fun ζ e1 e2 j e3 => b2 ζ e1 e2 j ((a1 _).1 e3)) b3 _ hl t b4 (fun e => b5 ((a1 _).1 e)) ((a2 _).2 b6) b7

end IGBlueprint.Lib.N79_1FedPtc
