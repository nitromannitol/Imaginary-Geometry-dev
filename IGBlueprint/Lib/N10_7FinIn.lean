import IGBlueprint.Lib.N10_7FinIo
import IGBlueprint.Lib.N10_7FinDie
import IGBlueprint.Lib.N10_7FinMod
import IGBlueprint.Lib.N7_3FinLists

/-!
# Node 10.7: pieces toward the tested end

`Gate`: a scale `b` that bounds the marks of a word such that the bank is high up to `e R b`; `bsel`: the
first dyadic scale of this kind. `gate_le`: events of a piece at that scale. `in_low`: a chord rarely comes
low before it leaves the ball in which the bank is high.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_7Fin

open IGBlueprint
open IGBlueprint.Lib.N7_3Fin
open IGBlueprint.Lib.N3_2 (BankDomain BankMap fillChart fill_at fill_cont)
open IGBlueprint.Lib.N8_1Fin (St st fill_bk emb_congr bk)
open IGBlueprint.Lib.N9_3Fin (Cht Rim cursor_facts prob_chordal Near' near_iff measurableSet_near)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

/-- The scales. -/
def bs (n : ℕ) : ℝ := (2 : ℝ) ^ (Equiv.intEquivNat.symm n)

theorem bs_pos (n : ℕ) : 0 < bs n := zpow_pos (by norm_num) _

theorem exists_bs {x : ℝ} (hx : 0 < x) : ∃ n, x ≤ bs n ∧ bs n ≤ 2 * x := by
  obtain ⟨j, h1, h2⟩ := exists_mem_Ioc_zpow hx (y := 2) (by norm_num)
  refine ⟨Equiv.intEquivNat (j + 1), ?_, ?_⟩
  · unfold bs; rw [Equiv.symm_apply_apply]; exact h2
  · unfold bs; rw [Equiv.symm_apply_apply, zpow_add_one₀ (by norm_num)]; linarith

/-- The scale `b` bounds the marks, and the bank is high up to `e R b`. -/
def Gate (s : Side) (R r : ℝ) (f : SphereMap) (w : Word) (b : ℝ) : Prop :=
  (∀ σ, ∀ x ∈ w.sites σ, |x| ≤ b) ∧
    ∀ x ∈ Icc 0 (Real.exp 1 * R * b), f (realPt (s.sign * x)) ∉ lowC r

/-- The first admissible scale. -/
def bsel (s : Side) (R r : ℝ) (f : SphereMap) (w : Word) : ℝ :=
  if h : ∃ n, Gate s R r f w (bs n) then bs (Nat.find h) else 1

theorem bsel_pos (s : Side) (R r : ℝ) (f : SphereMap) (w : Word) : 0 < bsel s R r f w := by
  unfold bsel
  split_ifs
  · exact bs_pos _
  · exact one_pos

theorem bsel_gate {s : Side} {R r : ℝ} {f : SphereMap} {w : Word} (h : ∃ n, Gate s R r f w (bs n)) :
    Gate s R r f w (bsel s R r f w) := by
  unfold bsel
  rw [dite_eq_left h]
  exact Nat.find_spec h

theorem gate_congr {s : Side} {R r : ℝ} {f f' : SphereMap} (h : EqOn f f' (closure half)) (w : Word)
    (b : ℝ) : Gate s R r f w b ↔ Gate s R r f' w b := by
  unfold Gate
  refine and_congr_right fun _ => forall₂_congr fun x _ => ?_
  rw [h (realPt_mem _)]

theorem bsel_congr {s : Side} {R r : ℝ} {f f' : SphereMap} (h : EqOn f f' (closure half)) (w : Word) :
    bsel s R r f w = bsel s R r f' w := by
  have : (fun n => Gate s R r f w (bs n)) = fun n => Gate s R r f' w (bs n) :=
    funext fun n => propext (gate_congr h w _)
  unfold bsel
  simp only [this]

/-- The region inside a semicircle. -/
theorem reg_ball {f : SphereMap} {s : Side} {r t a : ℝ} (ht : Real.exp t ≤ a)
    (h1 : ∀ p ∈ arcAt t, f p ∉ lowC r) (h2 : ∀ x ∈ Icc 0 a, f (realPt (s.sign * x)) ∉ lowC r) :
    Reg f s ((pt '' ball (0 : ℂ) (Real.exp t) \ {pt 0}) ∩ closure half) r where
  isOpen := ⟨_, (OnePoint.isOpenMap_coe _ isOpen_ball).sdiff isClosed_singleton, rfl⟩
  zero := fun h => h.1.2 rfl
  pole := fun h => by
    obtain ⟨⟨z, -, hz⟩, -⟩ := h.1
    exact OnePoint.coe_ne_infty z hz
  high := fun p hp hpc hp' => by
    have hpl : p ∈ lowC (Real.exp t) := (closure_minimal (fun q hq => image_mono ball_subset_closedBall
      hq.1.1) (isClosed_lowC _)) hpc
    obtain ⟨z, hz, rfl⟩ := hpl
    rw [mem_closedBall_zero_iff] at hz
    have ha : 0 ≤ a := (Real.exp_pos t).le.trans ht
    by_cases h0 : z = 0
    · have := h2 0 ⟨le_rfl, ha⟩
      rwa [mul_zero, realPt_zero, ← h0] at this
    rcases hp' with h3 | h3
    · have h4 : ‖z‖ = Real.exp t := by
        by_contra hne
        refine h3 ⟨⟨⟨z, mem_ball_zero_iff.2 (lt_of_le_of_ne hz hne), rfl⟩, fun h => h0 ?_⟩, hp⟩
        exact OnePoint.coe_injective h
      refine h1 _ ⟨hp, fun h => h0 (OnePoint.coe_injective h), OnePoint.coe_ne_infty z, ?_⟩
      show Real.log ‖z‖ = t
      rw [h4, Real.log_exp]
    · obtain ⟨x, hx, e⟩ := h3
      have e1 : z = (x : ℂ) := (OnePoint.coe_injective e).symm
      have hx' : 0 < s.sign * x := by cases s <;> simpa [Side.sign, Side.ray] using hx
      have e2 : s.sign * (s.sign * x) = x := by rw [← mul_assoc, sign_sq, one_mul]
      have := h2 (s.sign * x) ⟨hx'.le, by
        have h5 : s.sign * x ≤ |x| := by
          have := le_abs_self (s.sign * x)
          rwa [abs_mul, show |s.sign| = 1 by cases s <;> simp [Side.sign], one_mul] at this
        rw [e1, Complex.norm_real, Real.norm_eq_abs] at hz
        linarith⟩
      rwa [e2, show realPt x = pt z by rw [e1]; rfl] at this

/-- A chord rarely comes low before it leaves the ball in which the bank is high. -/
theorem in_low {k : ℝ} (hk : ordinary k) {B : ℝ} (hB : 0 ≤ B) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ {w : Word} {s : Side} {f : SphereMap} {b r L : ℝ}, w.ready →
      (∀ z, 0 ≤ z → w.cum s z ≤ B) → (∀ z, 0 ≤ z → avoid k ≤ w.cum s.opp z) → Cht f → 0 < r →
      0 < b → 0 ≤ L → (∀ x ∈ Icc 0 (Real.exp 1 * b), f (realPt (s.sign * x)) ∉ lowC r) →
      (chordal k w).real {c | c.trace ⊆ closure half ∧ ∃ p ∈ c.trace, p ∈ lowC b ∧
        f p ∈ lowC (Real.exp (-L) * r)} ≤ K * Real.exp (-c * L) := by
  obtain ⟨K, c, hK, hc, h⟩ := low_bound hk hB
  set L₀ := Real.pi * eA + 1 with hL₀
  have hL0 : 0 < L₀ := by have := eA_pos; positivity
  refine ⟨(K + 1) * Real.exp (c * L₀), c, by positivity, hc,
    fun {w s f b r L} hw h1 h2 hf hr hb hL hbk => ?_⟩
  have hP := prob_chordal hk hw
  have hE : 0 < Real.exp (-c * L) := Real.exp_pos _
  by_cases hLL : L < L₀
  · refine measureReal_le_one.trans ?_
    rw [mul_assoc, ← Real.exp_add]
    have h3 : 1 ≤ Real.exp (c * L₀ + -c * L) := Real.one_le_exp (by nlinarith)
    nlinarith
  push Not at hLL
  obtain ⟨t, ht, harc⟩ := slice_high hf (s := s) (a := Real.log b) hr (L := L₀) (by linarith)
    (fun x hx => hbk _ ⟨(Real.exp_pos _).le, by
      have h3 := Real.exp_le_exp.2 hx.2.le
      rwa [Real.exp_add, Real.exp_log hb, mul_comm] at h3⟩)
  have ht1 : b < Real.exp t := by
    have := Real.exp_lt_exp.2 ht.1; rwa [Real.exp_log hb] at this
  have ht2 : Real.exp t ≤ Real.exp 1 * b := by
    have h3 := Real.exp_le_exp.2 ht.2.le
    rwa [Real.exp_add, Real.exp_log hb, mul_comm] at h3
  have hr' : Real.exp (-L₀) * r ≤ r := by
    have : Real.exp (-L₀) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    nlinarith
  have hreg : Reg f s ((pt '' ball (0 : ℂ) (Real.exp t) \ {pt 0}) ∩ closure half)
      (Real.exp (-L₀) * r) := reg_ball ht2 harc fun x hx hl => hbk x hx (lowC_mono hr' hl)
  have h4 := h hw h1 h2 hf.zp (by positivity) (L := L - L₀) (by linarith) hreg
  refine le_trans (measureReal_mono ?_) (h4.trans ?_)
  · rintro d ⟨hd, p, hp, hpb, hpl⟩
    refine ⟨p, hp, ⟨⟨?_, fun hp0 => ?_⟩, hd hp⟩, ?_⟩
    · obtain ⟨z, hz, rfl⟩ := hpb
      exact ⟨z, mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hz).trans_lt ht1), rfl⟩
    · have h5 := hbk 0 ⟨le_rfl, by positivity⟩
      rw [mul_zero, realPt_zero] at h5
      rw [show p = pt 0 from hp0] at hpl
      refine h5 (lowC_mono ?_ hpl)
      have : Real.exp (-L) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      nlinarith
    · rw [← mul_assoc, ← Real.exp_add]
      rwa [show -(L - L₀) + -L₀ = -L by ring]
  · have h5 : Real.exp (-c * (L - L₀)) = Real.exp (c * L₀) * Real.exp (-c * L) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h5]
    have h6 : 0 < Real.exp (c * L₀) := Real.exp_pos _
    nlinarith [mul_pos h6 hE]

/-- The first admissible scale has the number `n`. -/
def First (s : Side) (R r : ℝ) (f : SphereMap) (w : Word) (n : ℕ) : Prop :=
  Gate s R r f w (bs n) ∧ ∀ i < n, ¬ Gate s R r f w (bs i)

theorem first_find {s : Side} {R r : ℝ} {f : SphereMap} {w : Word}
    (h : ∃ n, Gate s R r f w (bs n)) :
    First s R r f w (Nat.find h) ∧ bsel s R r f w = bs (Nat.find h) :=
  ⟨⟨Nat.find_spec h, fun _ hi => Nat.find_min h hi⟩, by unfold bsel; rw [dite_eq_left h]⟩

theorem first_congr {s : Side} {R r : ℝ} {f f' : SphereMap} (h : EqOn f f' (closure half)) (w : Word)
    (n : ℕ) : First s R r f w n ↔ First s R r f' w n := by
  unfold First
  rw [gate_congr h]
  refine and_congr_right fun _ => forall₂_congr fun i _ => ?_
  rw [gate_congr h]

theorem first_unique {s : Side} {R r : ℝ} {f : SphereMap} {w : Word} {n m : ℕ}
    (h : First s R r f w n) (h' : First s R r f w m) : n = m := by
  rcases lt_trichotomy n m with h1 | h1 | h1
  · exact absurd h.1 (h'.2 n h1)
  · exact h1
  · exact absurd h'.1 (h.2 m h1)

theorem line_trace {s : Side} {a : ℝ} (ha : 0 < a) :
    (linePiece 0 (s.sign * a)).trace = {p | ∃ x ∈ Icc 0 a, p = realPt (s.sign * x)} := by
  have hs : ∀ y : ℝ, s.sign * (s.sign * y) = y := fun y => by rw [← mul_assoc, sign_sq, one_mul]
  rw [(trav_translate (s := s) (x := s.sign * a) (by rw [hs]; exact ha)).2.2]
  ext p
  constructor
  · rintro ⟨y, ⟨h1, h2⟩, rfl⟩
    rw [hs] at h2
    exact ⟨s.sign * y, ⟨h1, h2⟩, by rw [hs]⟩
  · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
    exact ⟨_, ⟨by rw [hs]; exact h1, by rw [hs, hs]; exact h2⟩, rfl⟩

theorem line_half {s : Side} {a : ℝ} (ha : 0 < a) : (linePiece 0 (s.sign * a)).trace ⊆ closure half := by
  rw [line_trace ha]
  rintro _ ⟨x, -, rfl⟩
  exact realPt_mem _

theorem gate_iff {s : Side} {R r b : ℝ} (hR : 0 < R) (hb : 0 < b) {f g : BankMap}
    (hg : MapsTo (fillChart g) (closure half) (closure half)) {w : Word} :
    Gate s R r (fillChart f ∘ fillChart g) w b ↔ ((∀ p ∈ w.atSide .left, |p.1| ≤ b) ∧
      ∀ p ∈ w.atSide .right, |p.1| ≤ b) ∧
        ¬ Near' f g (lowC r) (linePiece 0 (s.sign * (Real.exp 1 * R * b))) := by
  have ha : 0 < Real.exp 1 * R * b := by positivity
  unfold Gate
  refine and_congr ?_ ?_
  · constructor
    · exact fun h => ⟨fun p hp => h .left p.1 ⟨p.2, hp⟩, fun p hp => h .right p.1 ⟨p.2, hp⟩⟩
    · rintro ⟨h1, h2⟩ σ x ⟨y, hy⟩
      cases σ
      · exact h1 _ hy
      · exact h2 _ hy
  · rw [near_iff hg, line_trace ha]
    constructor
    · rintro h ⟨-, _, ⟨x, hx, rfl⟩, hl⟩
      exact h x hx hl
    · intro h x hx hl
      exact h ⟨by rw [← line_trace ha]; exact line_half ha, _, ⟨x, hx, rfl⟩, hl⟩

variable {Ω X₀ Z : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace X₀]
  [MeasurableSpace Z] [StandardBorelSpace Z]

/-- **Events at the first admissible scale.** -/
theorem gate_le {k : ℝ} (hk : ordinary k) {P : Measure Ω} [IsProbabilityMeasure P] {s : Side}
    {prior : Ω → X₀} {F : Ω → Pass} (hF : Pass.fresh P k prior F) (hFk : ∀ ω, (F ω).k = k)
    (hFs : ∀ ω, (F ω).side = s) {e : X₀ → Z} (he : Measurable e) {φ : Z → BankMap} (hφ : Measurable φ)
    {R r : ℝ} (hR : 0 < R) (m : ℕ) {U : ℕ → Set ((Z × St) × Curve)}
    (hU : ∀ n, MeasurableSet (U n)) {ε : ℝ≥0∞}
    (hae : ∀ᵐ ω ∂P, Regular (F ω) ∧ (F ω).data.valid ∧ (Act (F ω) m → ∀ n,
      Gate s R r (fillChart (φ (e (prior ω))) ∘ ((F ω).cursor m).chart) ((F ω).cursor m).w (bs n) →
      chordal k ((F ω).cursor m).w {c | ((e (prior ω), st ((F ω).cursor m)), c) ∈ U n} ≤ ε)) :
    P {ω | Act (F ω) m ∧ ∃ n, First s R r (fillChart (φ (e (prior ω))) ∘ ((F ω).cursor m).chart)
      ((F ω).cursor m).w n ∧ ((e (prior ω), st ((F ω).cursor m)), pth (F ω) m) ∈ U n} ≤ ε := by
  have hm1 : Measurable fun z : (Z × St) × Curve => φ z.1.1 :=
    hφ.comp (measurable_fst.comp measurable_fst)
  have hm2 : Measurable fun z : (Z × St) × Curve => z.1.2.2.2 :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
  have hw : Measurable fun z : (Z × St) × Curve => z.1.2.2.1 :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
  let G : ℕ → Set ((Z × St) × Curve) := fun n => {z | ((∀ p ∈ z.1.2.2.1.atSide .left, |p.1| ≤ bs n) ∧
      ∀ p ∈ z.1.2.2.1.atSide .right, |p.1| ≤ bs n) ∧
        ¬ Near' (φ z.1.1) z.1.2.2.2 (lowC r) (linePiece 0 (s.sign * (Real.exp 1 * R * bs n)))}
  have hG : ∀ n, MeasurableSet (G n) := by
    intro n
    have hs : ∀ σ, MeasurableSet {z : (Z × St) × Curve | ∀ p ∈ z.1.2.2.1.atSide σ, |p.1| ≤ bs n} := by
      intro σ
      have h1 := measurableSet_forall_mem (measurable_atSide σ) (P := {p | |p.2.1| ≤ bs n})
        (measurableSet_le (measurable_fst.comp measurable_snd).abs measurable_const)
      exact hw h1
    exact ((hs _).inter (hs _)).inter
      (measurableSet_near hm1 hm2 measurable_const (isCompact_lowC r)).compl
  let V : Set ((Z × St) × Curve) := ⋃ n, (G n ∩ ⋂ i ∈ Iio n, (G i)ᶜ) ∩ U n
  have hV : MeasurableSet V := MeasurableSet.iUnion fun n =>
    ((hG n).inter (MeasurableSet.biInter (to_countable _) fun i _ => (hG i).compl)).inter (hU n)
  have hfi : ∀ ω, Emb ((F ω).cursor m).chart → ∀ n (c : Curve),
      ((e (prior ω), st ((F ω).cursor m)), c) ∈ G n ∩ ⋂ i ∈ Iio n, (G i)ᶜ ↔
      First s R r (fillChart (φ (e (prior ω))) ∘ ((F ω).cursor m).chart) ((F ω).cursor m).w n := by
    intro ω c3 n c
    have hfe : EqOn (fillChart (st ((F ω).cursor m)).2.2) ((F ω).cursor m).chart
        (closure half) := fill_bk c3.cont
    have hmaps := (emb_congr c3 hfe).maps
    have hfe' : EqOn (fillChart (φ (e (prior ω))) ∘ ((F ω).cursor m).chart)
        (fillChart (φ (e (prior ω))) ∘ fillChart (st ((F ω).cursor m)).2.2) (closure half) :=
      fun q hq => by show _ = fillChart _ (fillChart _ q); rw [hfe hq]; rfl
    have h1 : ∀ i, ((e (prior ω), st ((F ω).cursor m)), c) ∈ G i ↔
        Gate s R r (fillChart (φ (e (prior ω))) ∘ ((F ω).cursor m).chart) ((F ω).cursor m).w (bs i) :=
      fun i => ((gate_congr hfe' _ _).trans (gate_iff hR (bs_pos i) hmaps)).symm
    simp only [mem_inter_iff, mem_iInter, mem_compl_iff, mem_Iio, h1]
    exact Iff.rfl
  refine le_trans (measure_mono_ae ?_) (piece_le hk hF hFk hFs he hV m ?_)
  · filter_upwards [hae] with ω ⟨a1, a2, a3⟩ ⟨hA, n, h1, h2⟩
    have hT := (st_all (by rw [hFk]; exact hk) a2 a1 m hA.1).1.trav.emb
    exact ⟨hA, mem_iUnion.2 ⟨n, (hfi ω hT n _).2 h1, h2⟩⟩
  · filter_upwards [hae] with ω ⟨a1, a2, a3⟩
    refine ⟨a1, fun hA => ?_⟩
    have hT := (st_all (by rw [hFk]; exact hk) a2 a1 m hA.1).1.trav.emb
    by_cases h : ∃ n, Gate s R r (fillChart (φ (e (prior ω))) ∘ ((F ω).cursor m).chart)
        ((F ω).cursor m).w (bs n)
    · obtain ⟨h1, -⟩ := first_find h
      refine (measure_mono fun c hc => ?_).trans (a3 hA (Nat.find h) h1.1)
      obtain ⟨n, h2, h3⟩ := mem_iUnion.1 hc
      rw [← first_unique ((hfi ω hT n c).1 h2) h1]
      exact h3
    · rw [show {c | ((e (prior ω), st ((F ω).cursor m)), c) ∈ V} = ∅ from
        eq_empty_of_forall_notMem fun c hc => by
          obtain ⟨n, h2, -⟩ := mem_iUnion.1 hc
          exact h ⟨n, ((hfi ω hT n c).1 h2).1⟩, measure_empty]
      exact bot_le

end IGBlueprint.Lib.N10_7Fin
