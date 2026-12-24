import IGBlueprint.Lib.N11_4SqgDefs
import IGBlueprint.Lib.N11_4TfdRoot

/-! # Node 11.4, the gates of a walk: the Borel choice (2), the rails

Whether the rail `x` runs along a strand of a simple arc `c` from `N` to `C`, towards `N`, is a Borel condition on `(c, x)`: each point of the rail lies on
the arc; no two points of it come in the wrong order; the arc does not come to `N` or `C` between two points of it; the last visit of `N` or `C` before the
point `x 0` is one of `N`, and the next one after it is one of `C`. The last two are read off with a rational time between the last visits of the two sets;
the others are existence statements over compact sets. -/

set_option autoImplicit false
open MeasureTheory Set Filter Topology Metric

noncomputable section

namespace IGBlueprint.Lib.N11_4Sql
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4Sqg
open IGBlueprint.Lib.N11_4Tch (dst dst_nonneg dst_cont dst_zero meas_zero)
open IGBlueprint.Lib.N11_4Tfd (meas_all)

local instance : BorelSpace Sph := ⟨rfl⟩
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] IGBlueprint.curveTopology

variable {α : Type} [MeasurableSpace α]

theorem meas_ex {K : Type} [TopologicalSpace K] [CompactSpace K] [SecondCountableTopology K] {P : α → K → Prop} (G : α → K → ℝ)
    (h0 : ∀ a k, 0 ≤ G a k) (hP : ∀ a k, P a k ↔ G a k = 0) (hm : ∀ k, Measurable fun a => G a k) (hc : ∀ a, Continuous (G a)) :
    MeasurableSet {a | ∃ k, P a k} := by
  simp only [hP]
  exact meas_zero h0 hm hc

/-- The excess of `x` over `y`. -/
def ex (x y : ℝ) : ℝ := max (x - y) 0

theorem ex_nonneg (x y : ℝ) : 0 ≤ ex x y := le_max_right _ _
theorem ex_zero {x y : ℝ} : ex x y = 0 ↔ x ≤ y := by unfold ex; rw [max_eq_right_iff, sub_nonpos]
theorem ex_cont {X : Type} [TopologicalSpace X] {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) : Continuous fun x => ex (f x) (g x) :=
  (hf.sub hg).max continuous_const
theorem ex_meas {f g : α → ℝ} (hf : Measurable f) (hg : Measurable g) : Measurable fun x => ex (f x) (g x) := (hf.sub hg).max measurable_const

theorem add_zero_iff {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : x + y = 0 ↔ x = 0 ∧ y = 0 := add_eq_zero_iff_of_nonneg hx hy

abbrev I4 : Type := Icc (-4 : ℝ) 4

/-- The path `x` runs along a strand of `c`, towards `N`. -/
def Rl (N C : Set Sph) (c : Curve) (x : ℝ → Sph) : Prop :=
  ∃ s₀ s₁, Str N C c s₀ s₁ ∧ ∃ α : ℝ → ℝ, StrictAntiOn α (Icc (-4) 4) ∧ MapsTo α (Icc (-4) 4) (Ioo s₀ s₁) ∧ ∀ t ∈ Icc (-4 : ℝ) 4, x t = c.run (α t)

theorem rails_iff {N C : Set Sph} {a b : Curve} {g : ℂ → Sph} : Rails N C a b g ↔ Rl N C a (fun t => g ⟨t, 0⟩) ∧ Rl N C b (fun t => g ⟨t, 1⟩) := by
  constructor
  · rintro ⟨s₀, s₁, t₀, t₁, h1, h2, α, β, a1, a2, a3, b1, b2, b3⟩
    exact ⟨⟨s₀, s₁, h1, α, a1, a2, a3⟩, t₀, t₁, h2, β, b1, b2, b3⟩
  · rintro ⟨⟨s₀, s₁, h1, α, a1, a2, a3⟩, t₀, t₁, h2, β, b1, b2, b3⟩
    exact ⟨s₀, s₁, t₀, t₁, h1, h2, α, β, a1, a2, a3, b1, b2, b3⟩

/-- Between the time `q` and the time of the point `y` the arc comes to `S`; before or after `y`. -/
def Bef (S : Set Sph) (c : Curve) (y : Sph) (q : ℚ) : Prop := ∃ p : unitInterval × unitInterval, (q : ℝ) ≤ p.1 ∧ (p.1 : ℝ) ≤ p.2 ∧ c.run p.1 ∈ S ∧ c.run p.2 = y
def Aft (S : Set Sph) (c : Curve) (y : Sph) (q : ℚ) : Prop := ∃ p : unitInterval × unitInterval, (p.2 : ℝ) ≤ p.1 ∧ (p.1 : ℝ) ≤ q ∧ c.run p.1 ∈ S ∧ c.run p.2 = y

theorem rl_iff {N C : Set Sph} (hN : IsClosed N) (hC : IsClosed C) (hd : Disjoint N C) {c : Curve} (hs : c.Simple) {x : ℝ → Sph} :
    Rl N C c x ↔ (∀ t : I4, ∃ s : unitInterval, c.run s = x t) ∧
      (∀ n : ℕ, ¬ ∃ q : (I4 × I4) × unitInterval × unitInterval, (q.1.1 : ℝ) + 1 / ((n : ℝ) + 1) ≤ q.1.2 ∧ (q.2.1 : ℝ) ≤ q.2.2 ∧
        c.run q.2.1 = x q.1.1 ∧ c.run q.2.2 = x q.1.2) ∧
      (¬ ∃ q : (I4 × I4) × (unitInterval × unitInterval) × unitInterval, (c.run q.2.1.1 = x q.1.1 ∧ c.run q.2.1.2 = x q.1.2) ∧
        ((q.2.1.1 : ℝ) ≤ q.2.2 ∧ (q.2.2 : ℝ) ≤ q.2.1.2) ∧ c.run q.2.2 ∈ N ∪ C) ∧
      (∃ q : ℚ, Bef N c (x 0) q ∧ ¬ Bef C c (x 0) q) ∧ ∃ q : ℚ, Aft C c (x 0) q ∧ ¬ Aft N c (x 0) q := by
  have hrc := N17_2Window.continuous_run c
  have z4 : (0 : ℝ) ∈ Icc (-4 : ℝ) 4 := ⟨by norm_num, by norm_num⟩
  constructor
  · rintro ⟨s₀, s₁, S, α, ha, hm, he⟩
    have i0 : s₀ ∈ unitInterval := ⟨S.lo, S.lt.le.trans S.hi⟩
    have i1 : s₁ ∈ unitInterval := ⟨S.lo.trans S.lt.le, S.hi⟩
    have hI : ∀ t ∈ Icc (-4 : ℝ) 4, α t ∈ unitInterval := fun t ht => ⟨S.lo.trans (hm ht).1.le, (hm ht).2.le.trans S.hi⟩
    have huq : ∀ t ∈ Icc (-4 : ℝ) 4, ∀ s : unitInterval, c.run s = x t → (s : ℝ) = α t := fun t ht s h => hs s.2 (hI t ht) (h.trans (he t ht))
    refine ⟨fun t => ⟨⟨α t, hI t t.2⟩, (he t t.2).symm⟩, ?_, ?_, ?_, ?_⟩
    · rintro n ⟨⟨⟨t, t'⟩, s, s'⟩, k1, k2, k3, k4⟩
      have hp : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have k1' : (t : ℝ) + 1 / ((n : ℝ) + 1) ≤ t' := k1
      have := ha t.2 t'.2 (by linarith)
      rw [← huq t t.2 s k3, ← huq t' t'.2 s' k4] at this
      exact absurd k2 (not_le.2 this)
    · rintro ⟨⟨⟨t, t'⟩, ⟨s, s'⟩, r⟩, ⟨k1, k2⟩, ⟨k3, k4⟩, k5⟩
      exact S.off r ⟨(huq t t.2 s k1 ▸ (hm t.2).1).trans_le k3, k4.trans_lt (huq t' t'.2 s' k2 ▸ (hm t'.2).2)⟩ k5
    · have hU : {r | c.run r ∉ C} ∈ 𝓝 s₀ := (hC.isOpen_compl.preimage hrc).mem_nhds fun h => disjoint_left.1 hd S.inN h
      obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 hU
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show s₀ - ε < s₀ by linarith)
      refine ⟨q, ⟨(⟨s₀, i0⟩, ⟨α 0, hI 0 z4⟩), hq2.le, (hm z4).1.le, S.inN, (he 0 z4).symm⟩, ?_⟩
      rintro ⟨⟨r, s⟩, k1, k2, k3, k4⟩
      have e := huq 0 z4 s k4
      rcases le_or_gt (r : ℝ) s₀ with h | h
      · exact hb (mem_ball.2 (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [show (q : ℝ) ≤ r from k1])) k3
      · exact S.off r ⟨h, (show (r : ℝ) ≤ s from k2).trans_lt (e ▸ (hm z4).2)⟩ (Or.inr k3)
    · have hU : {r | c.run r ∉ N} ∈ 𝓝 s₁ := (hN.isOpen_compl.preimage hrc).mem_nhds fun h => disjoint_left.1 hd h S.inC
      obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 hU
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show s₁ < s₁ + ε by linarith)
      refine ⟨q, ⟨(⟨s₁, i1⟩, ⟨α 0, hI 0 z4⟩), (hm z4).2.le, hq1.le, S.inC, (he 0 z4).symm⟩, ?_⟩
      rintro ⟨⟨r, s⟩, k1, k2, k3, k4⟩
      have e := huq 0 z4 s k4
      rcases le_or_gt s₁ (r : ℝ) with h | h
      · exact hb (mem_ball.2 (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [show (r : ℝ) ≤ q from k2])) k3
      · exact S.off r ⟨(e ▸ (hm z4).1 : s₀ < s).trans_le k1, h⟩ (Or.inl k3)
  · rintro ⟨hA, hE, hD, ⟨q, ⟨⟨r₁, s⟩, a1, a2, a3, a4⟩, a5⟩, q', ⟨⟨r₂, s'⟩, b1, b2, b3, b4⟩, b5⟩
    obtain rfl : s = s' := Subtype.ext (hs s.2 s'.2 (a4.trans b4.symm))
    simp only at a1 a2 a3 a4 b1 b2 b3 b4
    have W0 : IsCompact (Icc 0 (s : ℝ) ∩ c.run ⁻¹' N) := isCompact_Icc.inter_right (hN.preimage hrc)
    obtain ⟨s₀, hs₀, hmax⟩ := W0.exists_isGreatest ⟨r₁, ⟨r₁.2.1, a2⟩, a3⟩
    have W1 : IsCompact (Icc (s : ℝ) 1 ∩ c.run ⁻¹' C) := isCompact_Icc.inter_right (hC.preimage hrc)
    obtain ⟨s₁, hs₁, hmin⟩ := W1.exists_isLeast ⟨r₂, ⟨b1, r₂.2.2⟩, b3⟩
    have i0 : s₀ ∈ unitInterval := ⟨hs₀.1.1, hs₀.1.2.trans s.2.2⟩
    have i1 : s₁ ∈ unitInterval := ⟨s.2.1.trans hs₁.1.1, hs₁.1.2⟩
    have hq0 : (q : ℝ) ≤ s₀ := a1.trans (hmax ⟨⟨r₁.2.1, a2⟩, a3⟩)
    have hq1 : s₁ ≤ q' := (hmin ⟨⟨b1, r₂.2.2⟩, b3⟩).trans b2
    have hlt : s₀ < s₁ := (hs₀.1.2.trans hs₁.1.1).lt_of_ne fun h => disjoint_left.1 hd hs₀.2 (show c.run s₀ ∈ C from h ▸ hs₁.2)
    have S : Str N C c s₀ s₁ := by
      refine ⟨i0.1, hlt, i1.2, hs₀.2, hs₁.2, fun r hr h => ?_⟩
      have hrI : r ∈ unitInterval := ⟨i0.1.trans hr.1.le, hr.2.le.trans i1.2⟩
      rcases le_total r s with h1 | h1
      · rcases h with h | h
        · exact absurd (hmax ⟨⟨hrI.1, h1⟩, h⟩) (not_le.2 hr.1)
        · exact a5 ⟨(⟨r, hrI⟩, s), hq0.trans hr.1.le, h1, h, a4⟩
      · rcases h with h | h
        · exact b5 ⟨(⟨r, hrI⟩, s), h1, hr.2.le.trans hq1, h, a4⟩
        · exact absurd (hmin ⟨⟨h1, hrI.2⟩, h⟩) (not_le.2 hr.2)
    choose β hβ using hA
    set α : ℝ → ℝ := fun t => if ht : t ∈ Icc (-4 : ℝ) 4 then β ⟨t, ht⟩ else 0 with hα
    have ea : ∀ t : I4, α t = β t := fun t => dite_eq_left t.2
    refine ⟨s₀, s₁, S, α, fun t ht t' ht' h => ?_, fun t ht => ?_, fun t ht => ?_⟩
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 h)
      by_contra hc
      rw [not_lt, ea ⟨t, ht⟩, ea ⟨t', ht'⟩] at hc
      exact hE n ⟨⟨⟨⟨t, ht⟩, ⟨t', ht'⟩⟩, β ⟨t, ht⟩, β ⟨t', ht'⟩⟩, by show t + 1 / ((n : ℝ) + 1) ≤ t'; linarith, hc, hβ _, hβ _⟩
    · rw [ea ⟨t, ht⟩]
      constructor
      · by_contra hc
        exact hD ⟨⟨⟨⟨t, ht⟩, ⟨0, z4⟩⟩, ⟨β ⟨t, ht⟩, s⟩, ⟨s₀, i0⟩⟩, ⟨hβ _, a4⟩, ⟨not_lt.1 hc, hs₀.1.2⟩, Or.inl hs₀.2⟩
      · by_contra hc
        exact hD ⟨⟨⟨⟨0, z4⟩, ⟨t, ht⟩⟩, ⟨s, β ⟨t, ht⟩⟩, ⟨s₁, i1⟩⟩, ⟨a4, hβ _⟩, ⟨hs₁.1.1, not_lt.1 hc⟩, Or.inr hs₁.2⟩
    · rw [ea ⟨t, ht⟩]
      exact (hβ ⟨t, ht⟩).symm

section
variable {c : α → Curve} (hc : Measurable c) {S : Set Sph} (hS : IsClosed S) {y : α → Sph} (hy : Measurable y)
include hc hS hy

theorem bef_meas (q : ℚ) : MeasurableSet {a | Bef S (c a) (y a) q} :=
  have cr : ∀ a, Continuous fun s : unitInterval => (c a).run s := fun a => (N17_2Window.continuous_run _).comp continuous_subtype_val
  have hr : ∀ s : unitInterval, Measurable fun a => (c a).run s := N11_4Tch.meas_run hc
  meas_ex (fun a (p : unitInterval × unitInterval) => ex q p.1 + (ex p.1 p.2 + (dst S ((c a).run p.1) + dist ((c a).run p.2) (y a))))
    (fun _ _ => add_nonneg (ex_nonneg _ _) (add_nonneg (ex_nonneg _ _) (add_nonneg (dst_nonneg _ _) dist_nonneg)))
    (fun _ _ => by
      rw [add_zero_iff (ex_nonneg _ _) (add_nonneg (ex_nonneg _ _) (add_nonneg (dst_nonneg _ _) dist_nonneg)),
        add_zero_iff (ex_nonneg _ _) (add_nonneg (dst_nonneg _ _) dist_nonneg), add_zero_iff (dst_nonneg _ _) dist_nonneg, ex_zero, ex_zero, dst_zero hS, dist_eq_zero])
    (fun _ => measurable_const.add (measurable_const.add (((dst_cont S).measurable.comp (hr _)).add ((hr _).dist hy))))
    fun a => (ex_cont continuous_const (continuous_subtype_val.comp continuous_fst)).add ((ex_cont (continuous_subtype_val.comp continuous_fst)
      (continuous_subtype_val.comp continuous_snd)).add (((dst_cont S).comp ((cr a).comp continuous_fst)).add (((cr a).comp continuous_snd).dist continuous_const)))

theorem aft_meas (q : ℚ) : MeasurableSet {a | Aft S (c a) (y a) q} :=
  have cr : ∀ a, Continuous fun s : unitInterval => (c a).run s := fun a => (N17_2Window.continuous_run _).comp continuous_subtype_val
  have hr : ∀ s : unitInterval, Measurable fun a => (c a).run s := N11_4Tch.meas_run hc
  meas_ex (fun a (p : unitInterval × unitInterval) => ex p.2 p.1 + (ex p.1 q + (dst S ((c a).run p.1) + dist ((c a).run p.2) (y a))))
    (fun _ _ => add_nonneg (ex_nonneg _ _) (add_nonneg (ex_nonneg _ _) (add_nonneg (dst_nonneg _ _) dist_nonneg)))
    (fun _ _ => by
      rw [add_zero_iff (ex_nonneg _ _) (add_nonneg (ex_nonneg _ _) (add_nonneg (dst_nonneg _ _) dist_nonneg)),
        add_zero_iff (ex_nonneg _ _) (add_nonneg (dst_nonneg _ _) dist_nonneg), add_zero_iff (dst_nonneg _ _) dist_nonneg, ex_zero, ex_zero, dst_zero hS, dist_eq_zero])
    (fun _ => measurable_const.add (measurable_const.add (((dst_cont S).measurable.comp (hr _)).add ((hr _).dist hy))))
    fun a => (ex_cont (continuous_subtype_val.comp continuous_snd) (continuous_subtype_val.comp continuous_fst)).add ((ex_cont (continuous_subtype_val.comp continuous_fst)
      continuous_const).add (((dst_cont S).comp ((cr a).comp continuous_fst)).add (((cr a).comp continuous_snd).dist continuous_const)))

end

/-- **To run along a strand is a Borel condition.** -/
theorem rl_meas {N C : Set Sph} (hN : IsClosed N) (hC : IsClosed C) (hd : Disjoint N C) {c : α → Curve} (hc : Measurable c) {x : α → ℝ → Sph}
    (hx : ∀ t, Measurable fun a => x a t) (hxc : ∀ a, ContinuousOn (x a) (Icc (-4) 4)) : MeasurableSet {a | (c a).Simple ∧ Rl N C (c a) (x a)} := by
  have m0 : MeasurableSet {a | (c a).Simple} := N4_5I.measurableSet_simple.preimage hc
  have hr : ∀ s : unitInterval, Measurable fun a => (c a).run s := N11_4Tch.meas_run hc
  have cr : ∀ a, Continuous fun s : unitInterval => (c a).run s := fun a => (N17_2Window.continuous_run _).comp continuous_subtype_val
  have cx : ∀ a, Continuous fun t : I4 => x a t := fun a => (hxc a).comp_continuous continuous_subtype_val fun t => t.2
  have m1 : MeasurableSet {a | ∀ t : I4, ∃ s : unitInterval, (c a).run s = x a t} := by
    refine meas_all (fun a => ?_) fun t => ?_
    · exact (isCompact_range (cr a)).isClosed.preimage (cx a)
    · exact meas_ex (fun a (s : unitInterval) => dist ((c a).run s) (x a t)) (fun _ _ => dist_nonneg) (fun _ _ => dist_eq_zero.symm)
        (fun s => (hr s).dist (hx _)) fun a => (cr a).dist continuous_const
  have m2 : ∀ n : ℕ, MeasurableSet {a | ∃ q : (I4 × I4) × unitInterval × unitInterval, (q.1.1 : ℝ) + 1 / ((n : ℝ) + 1) ≤ q.1.2 ∧ (q.2.1 : ℝ) ≤ q.2.2 ∧
      (c a).run q.2.1 = x a q.1.1 ∧ (c a).run q.2.2 = x a q.1.2} := fun n =>
    meas_ex (fun a (q : (I4 × I4) × unitInterval × unitInterval) => ex (q.1.1 + 1 / ((n : ℝ) + 1)) q.1.2 + (ex q.2.1 q.2.2 +
        (dist ((c a).run q.2.1) (x a q.1.1) + dist ((c a).run q.2.2) (x a q.1.2))))
      (fun a q => add_nonneg (ex_nonneg _ _) (add_nonneg (ex_nonneg _ _) (add_nonneg dist_nonneg dist_nonneg)))
      (fun a q => by
        rw [add_zero_iff (ex_nonneg _ _) (add_nonneg (ex_nonneg _ _) (add_nonneg dist_nonneg dist_nonneg)),
          add_zero_iff (ex_nonneg _ _) (add_nonneg dist_nonneg dist_nonneg), add_zero_iff dist_nonneg dist_nonneg, dist_eq_zero, dist_eq_zero, ex_zero, ex_zero])
      (fun q => measurable_const.add (measurable_const.add (((hr _).dist (hx _)).add ((hr _).dist (hx _)))))
      fun a => (ex_cont ((continuous_subtype_val.comp continuous_fst.fst).add continuous_const) (continuous_subtype_val.comp continuous_fst.snd)).add
        ((ex_cont (continuous_subtype_val.comp continuous_snd.fst) (continuous_subtype_val.comp continuous_snd.snd)).add
          ((((cr a).comp continuous_snd.fst).dist ((cx a).comp continuous_fst.fst)).add (((cr a).comp continuous_snd.snd).dist ((cx a).comp continuous_fst.snd))))
  have m3 : MeasurableSet {a | ∃ q : (I4 × I4) × (unitInterval × unitInterval) × unitInterval, ((c a).run q.2.1.1 = x a q.1.1 ∧ (c a).run q.2.1.2 = x a q.1.2) ∧
      ((q.2.1.1 : ℝ) ≤ q.2.2 ∧ (q.2.2 : ℝ) ≤ q.2.1.2) ∧ (c a).run q.2.2 ∈ N ∪ C} :=
    meas_ex (fun a (q : (I4 × I4) × (unitInterval × unitInterval) × unitInterval) => (dist ((c a).run q.2.1.1) (x a q.1.1) + dist ((c a).run q.2.1.2) (x a q.1.2)) +
        ((ex q.2.1.1 q.2.2 + ex q.2.2 q.2.1.2) + dst (N ∪ C) ((c a).run q.2.2)))
      (fun a q => add_nonneg (add_nonneg dist_nonneg dist_nonneg) (add_nonneg (add_nonneg (ex_nonneg _ _) (ex_nonneg _ _)) (dst_nonneg _ _)))
      (fun a q => by
        rw [add_zero_iff (add_nonneg dist_nonneg dist_nonneg) (add_nonneg (add_nonneg (ex_nonneg _ _) (ex_nonneg _ _)) (dst_nonneg _ _)),
          add_zero_iff dist_nonneg dist_nonneg, add_zero_iff (add_nonneg (ex_nonneg _ _) (ex_nonneg _ _)) (dst_nonneg _ _),
          add_zero_iff (ex_nonneg _ _) (ex_nonneg _ _), dist_eq_zero, dist_eq_zero, ex_zero, ex_zero, dst_zero (hN.union hC)])
      (fun q => (((hr _).dist (hx _)).add ((hr _).dist (hx _))).add (measurable_const.add ((dst_cont _).measurable.comp (hr _))))
      fun a => ((((cr a).comp continuous_snd.fst.fst).dist ((cx a).comp continuous_fst.fst)).add (((cr a).comp continuous_snd.fst.snd).dist ((cx a).comp continuous_fst.snd))).add
        (((ex_cont (continuous_subtype_val.comp continuous_snd.fst.fst) (continuous_subtype_val.comp continuous_snd.snd)).add
          (ex_cont (continuous_subtype_val.comp continuous_snd.snd) (continuous_subtype_val.comp continuous_snd.fst.snd))).add ((dst_cont _).comp ((cr a).comp continuous_snd.snd)))
  have m4 : MeasurableSet (⋃ q : ℚ, {a | Bef N (c a) (x a 0) q} ∩ {a | Bef C (c a) (x a 0) q}ᶜ) :=
    .iUnion fun q => (bef_meas hc hN (hx 0) q).inter (bef_meas hc hC (hx 0) q).compl
  have m5 : MeasurableSet (⋃ q : ℚ, {a | Aft C (c a) (x a 0) q} ∩ {a | Aft N (c a) (x a 0) q}ᶜ) :=
    .iUnion fun q => (aft_meas hc hC (hx 0) q).inter (aft_meas hc hN (hx 0) q).compl
  convert m0.inter (m1.inter ((MeasurableSet.iInter fun n => (m2 n).compl).inter (m3.compl.inter (m4.inter m5)))) using 1
  ext a
  rw [mem_inter_iff]
  refine and_congr_right fun h => ?_
  rw [rl_iff hN hC hd h]
  simp only [mem_inter_iff, mem_iInter, mem_iUnion, mem_compl_iff, mem_ofPred_eq]

end IGBlueprint.Lib.N11_4Sql
