import IGBlueprint.Lib.N21_1PairCloseFromBound
import IGBlueprint.Lib.N21_1PairAffineGap

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

/-- A coherent increasing sequence of closed radial segments on a
single sample and a bounded clock. -/
structure DetPrefixChain (q μ : ℝ) (a : CircleWord) (B : Angle) (z : RawState a) (H : ℝ≥0) where
  X : ℕ → Radial
  τ : ℕ → ℝ≥0
  frozen : ∀ n,(X n).frozen a
  cap : ∀ n,τ n ≤ H
  positive : 0 < τ 0
  through : ∀ n,RawThrough q μ a B z (X n) (τ n)
  mono : Monotone τ
  agree : ∀ n m,n ≤ m → ∀ t ≤ τ n,(X n).W t=(X m).W t ∧ ∀ i,(X n).V i t=(X m).V i t

namespace DetPrefixChain

variable {q μ : ℝ} {a : CircleWord} {B : Angle} {z : RawState a} {H : ℝ≥0}
variable (D : DetPrefixChain q μ a B z H)

def clock : ℝ≥0 := sSup (range D.τ)

theorem clock_bdd : BddAbove (range D.τ) := by
  refine ⟨H,fun u hu => ?_⟩
  obtain ⟨n,hn⟩ := hu
  rw [← hn]
  exact D.cap n

theorem le_clock (n : ℕ) : D.τ n ≤ D.clock := le_csSup D.clock_bdd (mem_range_self n)

theorem clock_le : D.clock ≤ H := csSup_le (range_nonempty _) (by
  intro u hu
  obtain ⟨n,hn⟩ := hu
  rw [← hn]
  exact D.cap n)

theorem clock_pos : 0 < D.clock := D.positive.trans_le (D.le_clock 0)

theorem exists_clock_above {t : ℝ≥0} (ht : t < D.clock) : ∃ n,t<D.τ n := by
  obtain ⟨u,hu,hlt⟩ := exists_lt_of_lt_csSup (range_nonempty D.τ) ht
  obtain ⟨n,rfl⟩ := hu
  exact ⟨n,hlt⟩

def index (t : ℝ≥0) : ℕ := if h : ∃ n,t ≤ D.τ n then Classical.choose h else 0

theorem index_le {t : ℝ≥0} (h : ∃ n,t ≤ D.τ n) : t ≤ D.τ (D.index t) := by
  simp only [index,dif_pos h]
  exact Classical.choose_spec h

def openPath : Radial := ⟨fun t => (D.X (D.index t)).W t,
  fun i t => (D.X (D.index t)).V i t,⊤⟩

theorem openPath_agrees (n : ℕ) (t : ℝ≥0) (ht : t ≤ D.τ n) :
    D.openPath.W t=(D.X n).W t ∧ ∀ i,D.openPath.V i t=(D.X n).V i t := by
  let k := D.index t
  have hk : t ≤ D.τ k := D.index_le ⟨n,ht⟩
  rcases le_total k n with h|h
  · exact D.agree k n h t hk
  · have hh := D.agree n k h t ht
    exact ⟨hh.1.symm,fun i => (hh.2 i).symm⟩

theorem openPath_prefix : RawOpen q μ a B z D.openPath D.clock := by
  intro t ht
  obtain ⟨n,hn⟩ := D.exists_clock_above ht
  exact ((D.through n).restrict_prefix hn).congr_on fun u hu =>
    ⟨(D.openPath_agrees n u (hu.trans hn.le)).1.symm,
      fun i => ((D.openPath_agrees n u (hu.trans hn.le)).2 i).symm⟩

theorem openPath_W_continuousAt {t : ℝ≥0} (ht : t < D.clock) : ContinuousAt D.openPath.W t := by
  obtain ⟨n,hn⟩ := D.exists_clock_above ht
  apply (D.frozen n).1.continuousAt.congr_of_eventuallyEq
  filter_upwards [Iio_mem_nhds hn] with u hu
  exact (D.openPath_agrees n u hu.le).1

theorem openPath_V_continuousAt (i : ℕ) {t : ℝ≥0} (ht : t < D.clock) :
    ContinuousAt (D.openPath.V i) t := by
  obtain ⟨n,hn⟩ := D.exists_clock_above ht
  apply ((D.frozen n).2.1 i).continuousAt.congr_of_eventuallyEq
  filter_upwards [Iio_mem_nhds hn] with u hu
  exact (D.openPath_agrees n u hu.le).2 i

theorem openPath_unused (i : ℕ) (hi : a.data.length ≤ i) {t : ℝ≥0} (ht : t < D.clock) :
    D.openPath.V i t=0 := by
  obtain ⟨n,hn⟩ := D.exists_clock_above ht
  rw [(D.openPath_agrees n t hn.le).2 i,(D.frozen n).2.2.1 i hi]

theorem openPath_cot_integrable (i : a.Idx) {t : ℝ≥0} (ht : t < D.clock) :
    IntervalIntegrable (fun r : ℝ => Real.cot (D.openPath.gap a i r.toNNReal/2)) volume 0 t := by
  obtain ⟨n,hn⟩ := D.exists_clock_above ht
  have hI := GapContraction.intervalIntegrable_cot
    (X := (D.X n).gap a i) ((((D.frozen n).2.1 _).add continuous_const).sub (D.frozen n).1)
    (((D.through n) t hn.le).2.2.1 i).1
  apply hI.congr
  intro r hr
  rw [uIoc_of_le (show (0:ℝ) ≤ t from t.2)] at hr
  have hrt := (Real.toNNReal_le_iff_le_coe.2 hr.2).trans hn.le
  change Real.cot ((D.X n).gap a i r.toNNReal/2)=Real.cot (D.openPath.gap a i r.toNNReal/2)
  unfold Radial.gap
  rw [(D.openPath_agrees n _ hrt).1,(D.openPath_agrees n _ hrt).2]

theorem openPath_abs_bound (i : a.Idx) {C : ℝ}
    (hC : ∀ n,(∫ r in (0:ℝ)..D.τ n,|Real.cot ((D.X n).gap a i r.toNNReal/2)|) ≤ C)
    {t : ℝ≥0} (ht : t < D.clock) :
    (∫ r in (0:ℝ)..t,|Real.cot (D.openPath.gap a i r.toNNReal/2)|) ≤ C := by
  obtain ⟨n,hn⟩ := D.exists_clock_above ht
  have he : (∫ r in (0:ℝ)..t,|Real.cot (D.openPath.gap a i r.toNNReal/2)|)=
      ∫ r in (0:ℝ)..t,|Real.cot ((D.X n).gap a i r.toNNReal/2)| := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le (show (0:ℝ) ≤ t from t.2)] at hr
    have hrt := (Real.toNNReal_le_iff_le_coe.2 hr.2).trans hn.le
    change |Real.cot (D.openPath.gap a i r.toNNReal/2)|=|Real.cot ((D.X n).gap a i r.toNNReal/2)|
    unfold Radial.gap
    rw [(D.openPath_agrees n _ hrt).1,(D.openPath_agrees n _ hrt).2]
  rw [he]
  have hI := GapContraction.intervalIntegrable_cot
    (X := (D.X n).gap a i) ((((D.frozen n).2.1 _).add continuous_const).sub (D.frozen n).1)
    (((D.through n) (D.τ n) le_rfl).2.2.1 i).1
  exact (intervalIntegral.integral_mono_interval le_rfl t.2 (NNReal.coe_le_coe.2 hn.le)
    (ae_of_all _ fun _ => abs_nonneg _) hI.abs).trans (hC n)

/-- Continuous closure from a bound on the open path's absolute
cotangent primitives, matching every finite prefix even if the
supremum clock is attained. -/
theorem exists_closed_of_open_bound (hB : Continuous B)
    (hbound : ∀ i : a.Idx, ∃ C : ℝ, ∀ t < D.clock,
      (∫ r in (0:ℝ)..t,|Real.cot (D.openPath.gap a i r.toNNReal/2)|) ≤ C) :
    ∃ X : Radial, X.frozen a ∧ X.life=⊤ ∧ RawThrough q μ a B z X D.clock ∧
      (∀ n t,t ≤ D.τ n → X.W t=(D.X n).W t ∧ ∀ i,X.V i t=(D.X n).V i t) ∧
      (∀ t≥D.clock,X.W t=X.W D.clock ∧ ∀ i,X.V i t=X.V i D.clock) := by
  obtain ⟨X,hXf,hXl,hXt,hEq,hstop⟩ := exists_closed_radial_of_open_bound D.clock_pos D.openPath_prefix hB
    (fun i t ht => D.openPath_cot_integrable i ht) hbound (fun i hi t ht => D.openPath_unused i hi ht)
  refine ⟨X,hXf,hXl,hXt,fun n t ht => ?_,hstop⟩
  rcases lt_or_eq_of_le (ht.trans (D.le_clock n)) with hlt|rfl
  · exact ⟨(hEq t hlt).1.trans (D.openPath_agrees n t ht).1,
      fun i => ((hEq t hlt).2 i).trans ((D.openPath_agrees n t ht).2 i)⟩
  · letI : NeBot (𝓝[<] D.clock) := nhdsLT_neBot_of_exists_lt ⟨0,D.clock_pos⟩
    have hev : ∀ᶠ u in 𝓝[<] D.clock, X.W u=(D.X n).W u ∧ ∀ i,X.V i u=(D.X n).V i u := by
      filter_upwards [self_mem_nhdsWithin (s := Iio D.clock)] with u hu
      have ha := hEq u hu
      have hb := D.openPath_agrees n u (hu.le.trans ht)
      exact ⟨ha.1.trans hb.1,fun i => (ha.2 i).trans (hb.2 i)⟩
    refine ⟨tendsto_nhds_unique_of_eventuallyEq (hXf.1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      ((D.frozen n).1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (hev.mono fun _ hh => hh.1),
      fun i => tendsto_nhds_unique_of_eventuallyEq ((hXf.2.1 i).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (((D.frozen n).2.1 i).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (hev.mono fun _ hh => hh.2 i)⟩

/-- A coherent chain whose absolute cotangent velocities are uniformly
integrable closes continuously through its supremum clock. -/
theorem exists_closed_of_abs_bound (hB : Continuous B)
    (hbound : ∀ i : a.Idx, ∃ C : ℝ, ∀ n,
      (∫ r in (0:ℝ)..D.τ n,|Real.cot ((D.X n).gap a i r.toNNReal/2)|) ≤ C) :
    ∃ X : Radial, X.frozen a ∧ X.life=⊤ ∧ RawThrough q μ a B z X D.clock ∧
      (∀ n t,t ≤ D.τ n → X.W t=(D.X n).W t ∧ ∀ i,X.V i t=(D.X n).V i t) ∧
      (∀ t≥D.clock,X.W t=X.W D.clock ∧ ∀ i,X.V i t=X.V i D.clock) :=
  D.exists_closed_of_open_bound hB (fun i => by
    obtain ⟨C,hC⟩ := hbound i
    exact ⟨C,fun t ht => D.openPath_abs_bound i hC ht⟩)

end DetPrefixChain

end IGBlueprint.Lib.N21_1Pair
