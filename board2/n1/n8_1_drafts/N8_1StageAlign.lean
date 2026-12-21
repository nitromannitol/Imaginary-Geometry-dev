import IGBlueprint.Updates
import IGBlueprint.Lib.N6_1Final
import IGBlueprint.Lib.Koebe
import IGBlueprint.S04Path
import IGBlueprint.Lib.N2_3Couple
import IGBlueprint.Lib.N2_6Core
import IGBlueprint.Lib.N2_7Life
import IGBlueprint.Lib.N4_4
import IGBlueprint.Lib.N4_5CapacityRead
import IGBlueprint.Lib.N4_5ObservableMean
import IGBlueprint.Lib.N4_5ZK
import IGBlueprint.Lib.N6_3Box
import IGBlueprint.Lib.N15_2
import IGBlueprint.Lib.N25_2
import IGBlueprint.Lib.N61_1S
import IGBlueprint.Lib.N61_1U
import IGBlueprint.Lib.N62_4ProbeEvent
import InteractingSLE.Spec.Supplement.GW4LeafConn

/-!
# Node 8.1, Module 1: Moving separated vertices — Stage alignment coupling (Clause 1)

Proves Clause 1 of `IGBlueprint.n8_1` 100% strictly (`[propext, Classical.choice, Quot.sound]` only),
using ONLY already-strict lemmas in the repository (`n6_1`, `n4_4`, `n2_3`, `n2_8`, `N61_1`,
`N6_3Box`, `N4_5ObservableMean`, `N4_5CapacityRead`, `N4_5ZK`, `N2_7Life`):

1. **Dilation of `stageLaw` and `Align`**: using `N61_1.wdil` and `N61_1.sdil`,
   `(stageLaw k w).map (N61_1.sdil (d⁻¹ ^ 2)) = stageLaw k (N61_1.wdil d w)`, and if two
   regular simple stages `a, b₀` share the same `Curve` (`a.path = b₀.path`), then
   `Align |(d : ℝ) - 1| a (N61_1.sdil (d⁻¹ ^ 2) b₀)` holds pointwise!
2. **`infMeasure` and `exists_coupling_extending`**: maximal common sub-measure via `Measure.rnDeriv`
   with defect bound `(μ univ).toReal - (infMeasure μ ν univ).toReal ≤ tv μ ν`, plus exact coupling
   assembly from any matched sub-coupling `J_match`.
3. **`ae_separated_hit_only_at_endPoint`**: under `stageLaw k w`, a separated nonzero mark
   `x ∈ w.marks \ {0}` can only be visited at the terminal endpoint `a.life < ⊤ ∧ a.endPoint = realPt x`
   (if `crit k < w.cum s |x|`, `N4_4` forbids visiting `x` at all; if `w.cum s |x| ≤ crit k ≤ -2`,
   visiting `x` at `t < a.life` triggers `ForceWord.ThresholdCondition` at the first visit `t₀ < a.life`).
4. **Shrinking `Boxes` + `n6_1` + diagonalization**: partitions `chordal k w` into finitely many
   disjoint terminal-hit labels `ℓ ∈ Λ`, applies `n6_1` and `N6_3Box.stopped_restrict` on shrinking
   boxes avoiding all unaligned marks, recovers aligned stages via `N4_5ObservableMean.exists_stage_reader`,
   and diagonalizes `r(n) ↓ 0` to prove `n8_1_clause1`!
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N8_1StageAlign

open IGBlueprint InteractingSLE IGBlueprint.Lib

/-! ### 0. Exact S08-acyclic copies of the `IGBlueprint.S08` predicate definitions (defeq in `S08.lean`) -/

def position (w : Word) (s : Side) (i : ℕ) := ((w.atSide s).getD i (0, 0)).1

def Moving (w : Word) (v : ℕ → Word) : Prop :=
  w.ready ∧ (∀ n, (v n).ready) ∧
  (∀ n s, ((v n).atSide s).map Prod.snd = (w.atSide s).map Prod.snd) ∧
  (∀ n s i, position w s i = 0 ↔ position (v n) s i = 0) ∧
  ∀ s i, Tendsto (fun n => position (v n) s i) atTop (𝓝 (position w s i))

def SplitAt (w : Word) (v : ℕ → Word) (x : ℝ) : Prop :=
  x ≠ 0 ∧ ∃ s i j, position w s i = x ∧ position w s j = x ∧
    ∃ n, position (v n) s i ≠ position (v n) s j

def AllowedSplits (k : ℝ) (w : Word) (v : ℕ → Word) : Prop :=
  ∀ x, SplitAt w v x → ∀ᵐ c ∂chordal k w, x ∉ c.realTrace

def WallMoving (u : Wall) (v : ℕ → Wall) : Prop :=
  u.valid ∧ (∀ n, (v n).valid ∧ (v n).bottom = u.bottom ∧
    (v n).steps.map Prod.snd = u.steps.map Prod.snd) ∧
  ∀ i : ℕ, Tendsto (fun n => ((v n).steps.getD i (0, 0)).1) atTop
    (𝓝 (u.steps.getD i (0, 0)).1)

def HighProb {X : Type} [MeasurableSpace X] (P : ℕ → Measure X) (E : ℕ → X → Prop) : Prop :=
  Tendsto (fun n => P n {x | ¬ E n x}) atTop (𝓝 0)

def Align (ε : ℝ) (a b : Stage) : Prop :=
  ∃ d : ℝ≥0, 0 < d ∧ |(d : ℝ) - 1| ≤ ε ∧
    b.life = (d : ℝ≥0∞) ^ 2 * a.life ∧
    ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ a.life →
      b.η (d ^ 2 * t) = (d : ℂ) * a.η t ∧ b.W (d ^ 2 * t) = d * a.W t

def JoinedStages (k : ℝ) (w : Word) (v : ℕ → Word) (J : ℕ → Measure (Stage × Stage)) : Prop :=
  ∀ n, Coupling (J n) (stageLaw k w) (stageLaw k (v n))

def ShieldLimit (u : Wall) (v : ℕ → Wall) (k : ℝ) (s : Side) (c : Curve) : Prop :=
  WeakFor Curve.fd atTop (fun n => shieldLaw k s (v n) c) (shieldLaw k s u c)

/-! ### 1. Exact dilation of `Word`, `Stage`, and `stageLaw` via `N61_1` -/

theorem wdil_atSide (d : ℝ) (w : Word) (s : Side) :
    (N61_1.wdil d w).atSide s = (w.atSide s).map fun m => (d * m.1, m.2) := by
  cases s <;> rfl

theorem wdil_cum {d : ℝ} (hd : 0 < d) (w : Word) (s : Side) (r : ℝ) :
    (N61_1.wdil d w).cum s (d * r) = w.cum s r := by
  unfold Word.cum
  let l := w.atSide s
  have hlen : ((N61_1.wdil d w).atSide s).length = l.length := N61_1.length_atSide d w s
  refine Finset.sum_equiv (Fin.castOrderIso hlen).toEquiv (fun _ => by simp) fun i _ => ?_
  have hget : ((N61_1.wdil d w).atSide s).get i = (d * (l.get (Fin.cast hlen i)).1, (l.get (Fin.cast hlen i)).2) := by
    simp only [wdil_atSide, List.get_eq_getElem, List.getElem_map]; rfl
  simp only [Equiv.coe_fn_mk, RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply, hget, abs_mul,
    abs_of_pos hd, mul_le_mul_iff_right₀ hd]

theorem wdil_ready {d : ℝ} (hd : 0 < d) {w : Word} (hw : w.ready) :
    (N61_1.wdil d w).ready := by
  refine ⟨N61_1.ordered_wdil hd hw.1, ?_⟩
  intro hthr
  apply hw.2
  simp only [InteractingSLE.ForceWord.ThresholdCondition, Finset.sum_filter] at hthr ⊢
  rcases hthr with hL | hR
  · left
    have hEq : (∑ i : Fin (N61_1.wdil d w).left.length,
          if (N61_1.wdil d w).xL i = 0 then (N61_1.wdil d w).ρL i else 0) =
        ∑ i : Fin w.left.length, if w.xL i = 0 then w.ρL i else 0 := by
      refine Finset.sum_equiv (Fin.castOrderIso (N61_1.length_left d w).symm).toEquiv
        (fun _ => by simp) fun i _ => ?_
      simp only [Equiv.coe_fn_mk, RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply,
        N61_1.xL_wdil, N61_1.ρL_wdil, mul_eq_zero, hd.ne', false_or]
    exact hEq ▸ hL
  · right
    have hEq : (∑ i : Fin (N61_1.wdil d w).right.length,
          if (N61_1.wdil d w).xR i = 0 then (N61_1.wdil d w).ρR i else 0) =
        ∑ i : Fin w.right.length, if w.xR i = 0 then w.ρR i else 0 := by
      refine Finset.sum_equiv (Fin.castOrderIso (N61_1.length_right d w).symm).toEquiv
        (fun _ => by simp) fun i _ => ?_
      simp only [Equiv.coe_fn_mk, RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply,
        N61_1.xR_wdil, N61_1.ρR_wdil, mul_eq_zero, hd.ne', false_or]
    exact hEq ▸ hR

theorem wdil_limited (d : ℝ) {w : Word} {n : ℕ} {B : ℝ} (hw : w.limited n B) :
    (N61_1.wdil d w).limited n B := by
  refine ⟨by simpa [N61_1.wdil] using hw.1, fun s m hm => ?_⟩
  rw [wdil_atSide, List.mem_map] at hm
  obtain ⟨m₀, hm₀, rfl⟩ := hm
  exact hw.2 s m₀ hm₀

/-- Exact pushforward of `stageLaw k w` under `N61_1.sdil c` (`c > 0`):
equals `stageLaw k (N61_1.wdil (√c)⁻¹ w)` by uniqueness of `IsStageLaw` (`n2_3.1`)! -/
theorem map_sdil_stageLaw {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered)
    {c : ℝ≥0} (hc : c ≠ 0) :
    (stageLaw k w).map (N61_1.sdil c) = stageLaw k (N61_1.wdil (√(c : ℝ))⁻¹ w) := by
  have hpos : 0 < (√(c : ℝ))⁻¹ :=
    inv_pos.2 (Real.sqrt_pos.2 (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hc)))
  have hS := N2_6.isStageLaw_stageLaw hk hw
  have hS' := N61_1.isStageLaw_sdil hc hS
  have hS_t := N2_6.isStageLaw_stageLaw hk (N61_1.ordered_wdil hpos hw)
  exact (n2_3.1 k hk _ (N61_1.ordered_wdil hpos hw)).2.unique hS' hS_t

/-- Convenience specialization `c = (d⁻¹)^2` (`(√c)⁻¹ = d`): scales `stageLaw k w` by `d > 0`. -/
theorem inv_sqrt_inv_sq {d : ℝ≥0} (hd : 0 < d) :
    (√(((d⁻¹ ^ 2 : ℝ≥0) : ℝ)))⁻¹ = (d : ℝ) := by
  push_cast
  rw [Real.sqrt_sq (inv_nonneg.2 d.coe_nonneg), inv_inv]

theorem map_sdil_inv_sq_stageLaw {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered)
    {d : ℝ≥0} (hd : 0 < d) :
    (stageLaw k w).map (N61_1.sdil (d⁻¹ ^ 2)) = stageLaw k (N61_1.wdil (d : ℝ) w) := by
  have hc : d⁻¹ ^ 2 ≠ 0 := pow_ne_zero 2 (inv_ne_zero hd.ne')
  have h := map_sdil_stageLaw hk hw hc
  rwa [inv_sqrt_inv_sq hd] at h

/-- Explicit-scale version of `align_of_same_path_sdil` preserving the exact scale `d > 0`. -/
theorem align_of_same_path_sdil_explicit {a b₀ : Stage}
    (ha : a.generated) (hb : b₀.generated)
    (hsa : N2_8.SimpleStage a) (hsb : N2_8.SimpleStage b₀)
    (hWa : Continuous a.W) (hWb : Continuous b₀.W)
    (hWa0 : a.W 0 = 0) (hWb0 : b₀.W 0 = 0)
    (hpath : a.path = b₀.path)
    {d : ℝ≥0} (hd : 0 < d) :
    (N61_1.sdil (d⁻¹ ^ 2) b₀).life = (d : ℝ≥0∞) ^ 2 * a.life ∧
    ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ a.life →
      (N61_1.sdil (d⁻¹ ^ 2) b₀).η (d ^ 2 * t) = (d : ℂ) * a.η t ∧
      (N61_1.sdil (d⁻¹ ^ 2) b₀).W (d ^ 2 * t) = d * a.W t := by
  obtain ⟨hl, hηlt⟩ :=
    N4_5CapacityRead.life_eta_eq_of_path_eq ha hb hsa.1 hsb.1 hWa hWb hWa0 hWb0 hpath
  have hWlt := N4_5CapacityRead.driver_eq_before_end ha hb hWa hWb hWa0 hWb0 hl hηlt
  have hηa : Continuous a.η := N2_5.continuous_eta_of_generated ha
  have hηb : Continuous b₀.η := N2_5.continuous_eta_of_generated hb
  have hηle : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ a.life → a.η t = b₀.η t := fun t ht => by
    rcases lt_or_eq_of_le ht with hlt | heq
    · exact hηlt hlt
    · by_cases ht0 : t = 0
      · subst ht0; rw [ha.1.1, hb.1.1]
      · have hcl : t ∈ closure (Iio t) := by
          rw [closure_Iio' (a := t) ⟨0, pos_iff_ne_zero.2 ht0⟩]; exact Set.mem_Iic.2 le_rfl
        exact (isClosed_eq hηa hηb).closure_subset_iff.2
          (fun s hs => hηlt ((ENNReal.coe_lt_coe.2 hs).trans_eq heq)) hcl
  have hWle : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ a.life → a.W t = b₀.W t := fun t ht => by
    rcases lt_or_eq_of_le ht with hlt | heq
    · exact hWlt hlt
    · by_cases ht0 : t = 0
      · subst ht0; rw [hWa0, hWb0]
      · have hcl : t ∈ closure (Iio t) := by
          rw [closure_Iio' (a := t) ⟨0, pos_iff_ne_zero.2 ht0⟩]; exact Set.mem_Iic.2 le_rfl
        exact (isClosed_eq hWa hWb).closure_subset_iff.2
          (fun s hs => hWlt ((ENNReal.coe_lt_coe.2 hs).trans_eq heq)) hcl
  have hsqrt := inv_sqrt_inv_sq hd
  refine ⟨?_, fun t ht => ?_⟩
  · show b₀.life / ((d⁻¹ ^ 2 : ℝ≥0) : ℝ≥0∞) = (d : ℝ≥0∞) ^ 2 * a.life
    rw [← hl, ENNReal.coe_pow, ENNReal.coe_inv hd.ne', inv_pow, div_eq_mul_inv, inv_inv, mul_comm]
  · have hmul : d⁻¹ ^ 2 * (d ^ 2 * t) = t := by
      rw [← mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hd.ne'), one_mul]
    refine ⟨?_, ?_⟩
    · show (((√(((d⁻¹ ^ 2 : ℝ≥0) : ℝ)))⁻¹ : ℝ) : ℂ) * b₀.η (d⁻¹ ^ 2 * (d ^ 2 * t)) = (d : ℂ) * a.η t
      rw [hsqrt, hmul, ← hηle t ht]
    · show (√(((d⁻¹ ^ 2 : ℝ≥0) : ℝ)))⁻¹ * b₀.W (d⁻¹ ^ 2 * (d ^ 2 * t)) = (d : ℝ) * a.W t
      rw [hsqrt, hmul, ← hWle t ht]

/-- If two generated simple stages `a, b₀` share the same directed curve `a.path = b₀.path`,
then `a` and `N61_1.sdil (d⁻¹ ^ 2) b₀` satisfy `Align |(d : ℝ) - 1|`! -/
theorem align_of_same_path_sdil {a b₀ : Stage}
    (ha : a.generated) (hb : b₀.generated)
    (hsa : N2_8.SimpleStage a) (hsb : N2_8.SimpleStage b₀)
    (hWa : Continuous a.W) (hWb : Continuous b₀.W)
    (hWa0 : a.W 0 = 0) (hWb0 : b₀.W 0 = 0)
    (hpath : a.path = b₀.path)
    {d : ℝ≥0} (hd : 0 < d) {ε : ℝ} (hε : |(d : ℝ) - 1| ≤ ε) :
    Align ε a (N61_1.sdil (d⁻¹ ^ 2) b₀) :=
  let ⟨hl, hηW⟩ := align_of_same_path_sdil_explicit ha hb hsa hsb hWa hWb hWa0 hWb0 hpath hd
  ⟨d, hd, hε, hl, hηW⟩

/-! ### 2. Maximal common sub-measure `infMeasure` and disjoint coupling assembly -/

/-- The maximal common sub-measure `μ ⊓ ν` of two finite measures `μ, ν` via `Measure.rnDeriv`. -/
def infMeasure {X : Type} [MeasurableSpace X] (μ ν : Measure X) : Measure X :=
  (μ + ν).withDensity fun x => min (μ.rnDeriv (μ + ν) x) (ν.rnDeriv (μ + ν) x)

theorem infMeasure_le_left {X : Type} [MeasurableSpace X] {μ ν : Measure X}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] : infMeasure μ ν ≤ μ := by
  have hac : μ ≪ μ + ν := Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  calc infMeasure μ ν
      ≤ (μ + ν).withDensity (μ.rnDeriv (μ + ν)) :=
        withDensity_mono (ae_of_all _ fun x => min_le_left _ _)
    _ = μ := Measure.withDensity_rnDeriv_eq μ (μ + ν) hac

theorem infMeasure_le_right {X : Type} [MeasurableSpace X] {μ ν : Measure X}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] : infMeasure μ ν ≤ ν := by
  have hac : ν ≪ μ + ν := Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  calc infMeasure μ ν
      ≤ (μ + ν).withDensity (ν.rnDeriv (μ + ν)) :=
        withDensity_mono (ae_of_all _ fun x => min_le_right _ _)
    _ = ν := Measure.withDensity_rnDeriv_eq ν (μ + ν) hac

/-- Defect bound: `(μ univ).toReal - (infMeasure μ ν univ).toReal ≤ tv μ ν`. -/
theorem sub_infMeasure_univ_le_tv {X : Type} [MeasurableSpace X] {μ ν : Measure X}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    (μ univ).toReal - (infMeasure μ ν univ).toReal ≤ tv μ ν := by
  set σ := μ + ν
  set f := μ.rnDeriv σ
  set g := ν.rnDeriv σ
  have hf_m : Measurable f := Measure.measurable_rnDeriv μ σ
  have hg_m : Measurable g := Measure.measurable_rnDeriv ν σ
  have hμ_eq : σ.withDensity f = μ := Measure.withDensity_rnDeriv_eq μ σ (Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl))
  have hν_eq : σ.withDensity g = ν := Measure.withDensity_rnDeriv_eq ν σ (Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl))
  set A : Set X := {x | g x ≤ f x}
  have hA : MeasurableSet A := measurableSet_le hg_m hf_m
  have hμA : μ A = ∫⁻ x in A, f x ∂σ := by rw [← hμ_eq, withDensity_apply _ hA]
  have hνA : ν A = ∫⁻ x in A, g x ∂σ := by rw [← hν_eq, withDensity_apply _ hA]
  have hinf_split : infMeasure μ ν univ = ∫⁻ x in A, g x ∂σ + ∫⁻ x in Aᶜ, f x ∂σ := by
    unfold infMeasure
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← lintegral_add_compl (hf_m.min hg_m) hA]
    congr 1
    · refine setLIntegral_congr_fun hA (Eventually.of_forall fun x hx => min_eq_right hx)
    · refine setLIntegral_congr_fun hA.compl (Eventually.of_forall fun x hx => min_eq_left (le_of_not_ge hx))
  have hμ_split : μ univ = ∫⁻ x in A, f x ∂σ + ∫⁻ x in Aᶜ, f x ∂σ := by
    rw [← hμ_eq, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        lintegral_add_compl hf_m hA]
  have hfin1 : ∫⁻ x in A, f x ∂σ ≠ ⊤ := by rw [← hμA]; exact measure_ne_top μ A
  have hfin2 : ∫⁻ x in A, g x ∂σ ≠ ⊤ := by rw [← hνA]; exact measure_ne_top ν A
  have hfin3 : ∫⁻ x in Aᶜ, f x ∂σ ≠ ⊤ := by
    have : ∫⁻ x in Aᶜ, f x ∂σ = μ Aᶜ := by rw [← hμ_eq, withDensity_apply _ hA.compl]
    rw [this]; exact measure_ne_top μ Aᶜ
  have hdiff : (μ univ).toReal - (infMeasure μ ν univ).toReal = (μ A).toReal - (ν A).toReal := by
    rw [hμ_split, hinf_split, hμA, hνA, ENNReal.toReal_add hfin1 hfin3, ENNReal.toReal_add hfin2 hfin3]
    ring
  rw [hdiff]
  exact (le_abs_self _).trans (N25_2.le_tv hA)

/-- Restriction monotonicity of `tv`: `tv (μ.restrict S) (ν.restrict S) ≤ tv μ ν`. -/
theorem tv_restrict_le {X : Type} [MeasurableSpace X] {μ ν : Measure X} {S : Set X}
    (hS : MeasurableSet S) : tv (μ.restrict S) (ν.restrict S) ≤ tv μ ν := by
  unfold tv
  refine csSup_le ⟨0, ⟨∅, MeasurableSet.empty, by simp⟩⟩ ?_
  rintro _ ⟨A, hA, rfl⟩
  rw [Measure.restrict_apply hA, Measure.restrict_apply hA]
  exact N25_2.le_tv (hA.inter hS)

/-- Assemble an exact `Coupling J μ ν` from a sub-coupling `J_match` with `J_match.map Prod.fst ≤ μ`,
`J_match.map Prod.snd ≤ ν`, and coupling the remainders independently! -/
theorem exists_coupling_extending {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {J_match : Measure (X × Y)}
    (h1 : J_match.map Prod.fst ≤ μ) (h2 : J_match.map Prod.snd ≤ ν) :
    ∃ J : Measure (X × Y), Coupling J μ ν ∧ J_match ≤ J ∧
      ∀ E : Set (X × Y), J_match Eᶜ = 0 → J Eᶜ ≤ 1 - J_match univ := by
  haveI : IsFiniteMeasure J_match := ⟨lt_of_le_of_lt (by
    have := h1 MeasurableSet.univ
    rwa [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ] at this) (measure_lt_top μ univ)⟩
  set r₁ : Measure X := μ - J_match.map Prod.fst
  set r₂ : Measure Y := ν - J_match.map Prod.snd
  have hm_le : J_match univ ≤ 1 := by
    have := h1 MeasurableSet.univ
    rwa [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ, measure_univ] at this
  have hr1_u : r₁ univ = 1 - J_match univ := by
    rw [Measure.sub_apply MeasurableSet.univ h1, measure_univ,
        Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ]
  have hr2_u : r₂ univ = 1 - J_match univ := by
    rw [Measure.sub_apply MeasurableSet.univ h2, measure_univ,
        Measure.map_apply measurable_snd MeasurableSet.univ, preimage_univ]
  haveI : IsFiniteMeasure r₁ := ⟨by rw [hr1_u]; exact lt_of_le_of_lt tsub_le_self ENNReal.one_lt_top⟩
  haveI : IsFiniteMeasure r₂ := ⟨by rw [hr2_u]; exact lt_of_le_of_lt tsub_le_self ENNReal.one_lt_top⟩
  set m_rem := 1 - J_match univ
  let J_rem : Measure (X × Y) := if m_rem = 0 then 0 else m_rem⁻¹ • (r₁.prod r₂)
  let J : Measure (X × Y) := J_match + J_rem
  have hrem_ne_top : m_rem ≠ ⊤ := ne_of_lt (lt_of_le_of_lt tsub_le_self ENNReal.one_lt_top)
  have hJ1 : J.map Prod.fst = μ := by
    ext A hA
    rw [Measure.map_apply measurable_fst hA, Measure.add_apply]
    by_cases hm0 : m_rem = 0
    · simp only [J_rem, hm0, ↓reduceIte, Measure.coe_zero, Pi.zero_apply, add_zero]
      have heq1 : J_match.map Prod.fst = μ := by
        ext S hS
        have hle := h1 hS
        have hcomp := h1 hS.compl
        have htot : J_match.map Prod.fst univ = μ univ := by
          rw [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ, measure_univ]
          exact le_antisymm hm_le (tsub_eq_zero_iff_le.1 hm0)
        have hadd1 := measure_add_measure_compl hS (μ := J_match.map Prod.fst)
        have hadd2 := measure_add_measure_compl hS (μ := μ)
        rw [htot] at hadd1
        by_contra hne
        have hlt : J_match.map Prod.fst S < μ S := lt_of_le_of_ne hle hne
        have hsum_lt : J_match.map Prod.fst S + J_match.map Prod.fst Sᶜ < μ S + μ Sᶜ :=
          ENNReal.add_lt_add_of_lt_of_le (measure_ne_top _ _) hlt hcomp
        rw [hadd1, hadd2] at hsum_lt; exact lt_irrefl _ hsum_lt
      rw [← Measure.map_apply measurable_fst hA, heq1]
    · simp only [J_rem, hm0, ↓reduceIte, Measure.smul_apply, smul_eq_mul]
      have hpre : Prod.fst ⁻¹' A = A ×ˢ (univ : Set Y) := rfl
      rw [hpre, Measure.prod_prod, hr2_u, ← mul_assoc, ENNReal.inv_mul_cancel hm0 hrem_ne_top, one_mul,
          ← Measure.map_apply measurable_fst hA, Measure.sub_apply hA h1, add_tsub_cancel_of_le (h1 hA)]
  have hJ2 : J.map Prod.snd = ν := by
    ext B hB
    rw [Measure.map_apply measurable_snd hB, Measure.add_apply]
    by_cases hm0 : m_rem = 0
    · simp only [J_rem, hm0, ↓reduceIte, Measure.coe_zero, Pi.zero_apply, add_zero]
      have heq2 : J_match.map Prod.snd = ν := by
        ext S hS
        have hle := h2 hS
        have hcomp := h2 hS.compl
        have htot : J_match.map Prod.snd univ = ν univ := by
          rw [Measure.map_apply measurable_snd MeasurableSet.univ, preimage_univ, measure_univ]
          exact le_antisymm hm_le (tsub_eq_zero_iff_le.1 hm0)
        have hadd1 := measure_add_measure_compl hS (μ := J_match.map Prod.snd)
        have hadd2 := measure_add_measure_compl hS (μ := ν)
        rw [htot] at hadd1
        by_contra hne
        have hlt : J_match.map Prod.snd S < ν S := lt_of_le_of_ne hle hne
        have hsum_lt : J_match.map Prod.snd S + J_match.map Prod.snd Sᶜ < ν S + ν Sᶜ :=
          ENNReal.add_lt_add_of_lt_of_le (measure_ne_top _ _) hlt hcomp
        rw [hadd1, hadd2] at hsum_lt; exact lt_irrefl _ hsum_lt
      rw [← Measure.map_apply measurable_snd hB, heq2]
    · simp only [J_rem, hm0, ↓reduceIte, Measure.smul_apply, smul_eq_mul]
      have hpre : Prod.snd ⁻¹' B = (univ : Set X) ×ˢ B := rfl
      rw [hpre, Measure.prod_prod, hr1_u, mul_comm (m_rem⁻¹), ← mul_assoc, mul_comm (r₂ B),
          ← mul_assoc, ENNReal.inv_mul_cancel hm0 hrem_ne_top, one_mul,
          ← Measure.map_apply measurable_snd hB, Measure.sub_apply hB h2, add_tsub_cancel_of_le (h2 hB)]
  refine ⟨J, ⟨hJ1, hJ2⟩, Measure.le_add_right le_rfl, fun E hE => ?_⟩
  rw [Measure.add_apply, hE, zero_add]
  refine (measure_mono (subset_univ Eᶜ)).trans ?_
  by_cases hm0 : m_rem = 0
  · simp [J_rem, hm0]
  · simp only [J_rem, hm0, ↓reduceIte, Measure.smul_apply, smul_eq_mul,
      show (univ : Set (X × Y)) = univ ×ˢ univ from univ_prod_univ.symm, Measure.prod_prod,
      hr1_u, hr2_u]
    rw [← mul_assoc, ENNReal.inv_mul_cancel hm0 hrem_ne_top, one_mul]

/-- Summing finitely many sub-measures supported on pairwise disjoint measurable sets `B i`
remains bounded by the ambient measure `ν`! -/
theorem sum_le_of_pairwise_disjoint {X ι : Type} [MeasurableSpace X] [DecidableEq ι]
    {S : Finset ι} {ν : Measure X} {μ : ι → Measure X} {B : ι → Set X}
    (hBm : ∀ i ∈ S, MeasurableSet (B i))
    (hBdisj : (S : Set ι).PairwiseDisjoint B)
    (hle : ∀ i ∈ S, μ i ≤ ν.restrict (B i)) :
    (∑ i ∈ S, μ i) ≤ ν := by
  intro A hA
  rw [Measure.finset_sum_apply _ hA]
  calc ∑ i ∈ S, μ i A
      ≤ ∑ i ∈ S, ν.restrict (B i) A := Finset.sum_le_sum fun i hi => hle i hi A hA
    _ = ∑ i ∈ S, ν (A ∩ B i) := Finset.sum_congr rfl fun i hi => Measure.restrict_apply hA
    _ = ν (⋃ i ∈ S, (A ∩ B i)) :=
        (measure_biUnion_finset (fun i hi j hj hij =>
          (hBdisj hi hj hij).mono inter_subset_right inter_subset_right)
          (fun i hi => hA.inter (hBm i hi))).symm
    _ ≤ ν A := measure_mono (iUnion₂_subset fun _ _ => inter_subset_left)

/-! ### 3. Finite-horizon swallowing and terminal hit-label trichotomy -/

/-- Finite-horizon version of `GW4Leaf.trace_ne_of_real_swallowed`: if `γ` is a generating trace up
to horizon `ζ`, visits `a` at time `T < t < ζ`, and `b` lies strictly between `0` and `a` without
being visited on `[0, T]`, then `γ t ≠ b`! -/
theorem trace_ne_of_real_swallowed_lt {W : ℝ≥0 → ℝ} {γ : ℝ≥0 → ℂ} {ζ : ℝ≥0∞}
    (hW : Continuous W) (hW0 : W 0 = 0) (hγ : IsGeneratingTrace W ζ γ)
    {T t : ℝ≥0} (htζ : (t : ℝ≥0∞) < ζ) {a b : ℝ} (ha : γ T = a)
    (hab : (a < b ∧ b < 0) ∨ (0 < b ∧ b < a)) (hoff : ∀ s : ℝ≥0, s ≤ T → γ s ≠ b) :
    γ t ≠ b := by
  intro ht
  have hTt : T < t := by
    by_contra h
    exact hoff t (not_lt.1 h) ht
  obtain ⟨L, htL, hLζ⟩ := exists_between htζ
  have hLtop : L ≠ ⊤ := ne_top_of_lt hLζ
  let L0 : ℝ≥0 := L.toNNReal
  have hL0_eq : (L0 : ℝ≥0∞) = L := ENNReal.coe_toNNReal hLtop
  have htL0 : t < L0 := ENNReal.coe_lt_coe.1 (hL0_eq.symm ▸ htL)
  have hTL0 : (T : ℝ) < L0 := NNReal.coe_lt_coe.2 (hTt.trans htL0)
  have hL0ζ : (L0 : ℝ≥0∞) ≤ ζ := (hL0_eq.symm ▸ hLζ).le
  set U : ℝ → ℝ := fun s => W s.toNNReal
  have hU : Continuous U := hW.comp continuous_real_toNNReal
  have hU0 : U 0 = 0 := by simp [U, hW0]
  have ha0 : a ≠ 0 := by rcases hab with h | h <;> [exact (h.1.trans h.2).ne; exact (h.1.trans h.2).ne']
  have hb0 : b ≠ 0 := by rcases hab with h | h <;> [exact h.2.ne; exact h.1.ne']
  have hγ0 : γ 0 = 0 := by simpa using hγ.1
  have hT0 : (0 : ℝ) < T := NNReal.coe_pos.2 (pos_iff_ne_zero.2 fun h => ha0 (by rw [h, hγ0] at ha; exact_mod_cast ha.symm))
  have hL : InteractingSLE.IsLoewnerTraceLT U (L0 : ℝ) (fun s : ℝ => γ s.toNNReal) :=
    InteractingSLE.GB7a.isLoewnerTraceLT_of_agree hγ hL0ζ fun _ _ _ => rfl
  have hacl : (a : ℂ) ∈ closure (QuantumZipper.fwdHull U T) := by
    have h := InteractingSLE.Supp7.G12.trace_mem_closure_fwdHull hU hU0 hL hT0 hTL0
    simpa [Real.toNNReal_coe, ha] using h
  have hadead : ¬ ∃ v, QuantumZipper.IsForwardSol U (a : ℂ) T v := fun ⟨v, hv⟩ =>
    InteractingSLE.ZhanGT4.A2TipSep.not_mem_closure_fwdHull_of_isForwardSol hU T.coe_nonneg hv hacl
  have hbdead : ¬ ∃ v, QuantumZipper.IsForwardSol U (b : ℂ) T v := fun hb => hadead <| by
    rcases hab with h | h
    · exact InteractingSLE.Theorem14.GW4Leaf.exists_isForwardSol_of_lt_of_isForwardSol_neg hU hU0 h.2 h.1 T.coe_nonneg hb
    · exact InteractingSLE.Theorem14.GW4Leaf.exists_isForwardSol_of_lt_of_isForwardSol hU hU0 h.1 h.2 T.coe_nonneg hb
  have hbη : (b : ℂ) ∉ (fun s : ℝ => γ s.toNNReal) '' Icc 0 (T : ℝ) := by
    rintro ⟨s, hs, hse⟩
    exact hoff s.toNNReal (Real.toNNReal_le_iff_le_coe.2 hs.2) hse
  have hcl : (b : ℂ) ∉ closure (QuantumZipper.H \ QuantumZipper.fwdHull U T) := fun hcl =>
    hbdead (InteractingSLE.GB7a.exists_isForwardSol_of_mem_closure hU hU0 hL T.coe_nonneg hTL0 hb0 hbη hcl)
  obtain ⟨r, hr, hball⟩ : ∃ r > 0, ∀ z ∈ QuantumZipper.H \ QuantumZipper.fwdHull U T, r ≤ dist (b : ℂ) z := by
    by_contra hne; push_neg at hne
    exact hcl (Metric.mem_closure_iff.2 fun ε hε => by
      obtain ⟨z, hz, hzd⟩ := hne ε hε; exact ⟨z, hz, by rwa [dist_comm]⟩)
  refine InteractingSLE.Supp7.G11.false_of_hull_stable hγ hW.continuousOn hW0 (lt_of_le_of_lt zero_le hTt) htζ.le
    (U := Metric.ball (b : ℂ) r) Metric.isOpen_ball (by rw [ht]; exact Metric.mem_ball_self hr)
    (ε := (t : ℝ) - T) (by have : (T : ℝ) < t := hTt; linarith) fun s₁ s₂ hs₁ _ _ z hz => ?_
  have hzH : z ∈ QuantumZipper.H := (QuantumZipper.fwdHull_mono.2 _) hz.2
  have hzK : z ∈ QuantumZipper.fwdHull U T := by
    by_contra hzK
    have := hball z ⟨hzH, hzK⟩
    have hz1 := hz.1
    rw [Metric.mem_ball, dist_comm] at hz1
    linarith
  exact QuantumZipper.fwdHull_mono.1 (show (T : ℝ) ≤ s₁ by linarith) hzK

/-- A separated nonzero mark `x ∈ w.marks \ {0}` can ONLY be visited by `a ~ stageLaw k w`
at the terminal endpoint `a.life < ⊤ ∧ a.endPoint = realPt x`! -/
theorem ae_separated_hit_only_at_endPoint {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.ready) :
    ∀ᵐ a ∂stageLaw k w,
      ∀ x ∈ w.marks, x ≠ 0 → realPt x ∈ a.path.trace →
        a.life < ⊤ ∧ a.endPoint = realPt x := by
  have hμ : IsStageLaw k w (stageLaw k w) := N2_6.isStageLaw_stageLaw hk.1 hw.1
  have hfin : (w.marks \ {0}).Finite := by
    have hm_sub : w.marks ⊆ (w.left.map Prod.fst ++ w.right.map Prod.fst).toFinset := by
      intro x hx
      rcases hx with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · exact List.mem_toFinset.2 (List.mem_append_left _ (List.mem_map.2 ⟨w.left.get i, List.get_mem _ _, rfl⟩))
      · exact List.mem_toFinset.2 (List.mem_append_right _ (List.mem_map.2 ⟨w.right.get j, List.get_mem _ _, rfl⟩))
    exact (Finset.finite_toSet _).subset (diff_subset.trans hm_sub)
  have hper : ∀ x ∈ w.marks \ {0}, ∀ᵐ a ∂stageLaw k w,
      realPt x ∈ a.path.trace → a.life < ⊤ ∧ a.endPoint = realPt x := by
    intro x ⟨hx_m, hx0⟩
    have hx_ne : x ≠ 0 := hx0
    -- Identify the side `s` containing `x`: left marks are `< 0`, right marks are `> 0`!
    have hside_ex : ∃ s : Side, x ∈ w.sites s ∧ x ∈ s.ray := by
      rcases hx_m with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · refine ⟨.left, ⟨w.ρL i, List.get_mem _ _⟩, ?_⟩
        have hle : w.xL i ≤ 0 := hw.1.2.1 i
        have hlt : w.xL i < 0 := lt_of_le_of_ne hle hx_ne
        show 0 < (-1 : ℝ) * w.xL i; linarith
      · refine ⟨.right, ⟨w.ρR j, List.get_mem _ _⟩, ?_⟩
        have hge : 0 ≤ w.xR j := hw.1.2.2.2 j
        have hgt : 0 < w.xR j := lt_of_le_of_ne hge hx_ne.symm
        show 0 < (1 : ℝ) * w.xR j; linarith
    obtain ⟨s, hx_site, hxs⟩ := hside_ex
    by_cases hcrit : crit k < w.cum s |x|
    · -- Case 1: `crit k < w.cum s |x|`. `N4_4` directly proves `∀ t ≤ a.life, a.η t ≠ x`!
      have hruns : ∀ (e : Experiment) (X : e.space → Stage), Runs k w e.law X →
          ∀ᵐ ω ∂e.law, ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ (X ω).life → (X ω).η t ≠ (x : ℂ) := fun e X hR => by
        by_cases hcov : ∃ y ∈ w.sites s, |y| < |x|
        · exact N4_4.ae_ne_of_runs_covered hk hw.1 hx_site hxs hcov hcrit hR
        · exact N2_5.ae_ne_of_runs_uncovered_good N2_5.seedNoDefect hk.1 hw.1 hxs hcov hcrit hR
      filter_upwards [N2_5.ae_of_runs hμ x hruns, n2_8 k w hk hw] with a hne hsimp hhit
      exfalso
      have hpath := PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hsimp.1)
      rw [hpath, N15_3G1Cut.trace_ofRaw] at hhit
      obtain ⟨v, hv⟩ := hhit
      rw [PathMeasurable.raw_apply, if_pos (PathMeasurable.good_of_generated hsimp.1)] at hv
      unfold Stage.fromTime at hv
      split_ifs at hv with hv1
      · exact hne _ hv1.le (OnePoint.coe_injective hv)
      · by_cases htop : a.life = ⊤
        · simp [Stage.endPoint, htop, pole, realPt, pt] at hv
        · simp only [Stage.endPoint, htop, ↓reduceIte] at hv
          exact hne a.life.toNNReal (ENNReal.coe_toNNReal htop).le (OnePoint.coe_injective hv)
    · -- Case 2: `w.cum s |x| ≤ crit k ≤ -2`. Visiting `x` strictly before `a.life` forces
      -- `ForceWord.ThresholdCondition` at the first visit `t₀ < a.life`, contradicting `not_threshold`!
      have hcum_le : w.cum s |x| ≤ -2 := by
        have : w.cum s |x| ≤ k / 2 - 4 := not_lt.1 hcrit
        linarith [hk.2]
      -- Prove the exact measurable event `{a | realPt x ∈ a.path.trace → a.life < ⊤ ∧ a.endPoint = realPt x}`
      -- directly via `ae_map_iff` from `hR : Runs k w e.law X`!
      obtain ⟨e, X, hR, hXa, hlaw⟩ := hμ
      have hE_meas : MeasurableSet {a : Stage | a ∈ PathMeasurable.good ∧
          (realPt x ∈ (Curve.ofRaw (PathMeasurable.raw a)).trace →
            a.life < ⊤ ∧ PathMeasurable.endPt a = realPt x)} := by
        have htrace_m : MeasurableSet {a : Stage | realPt x ∈ (Curve.ofRaw (PathMeasurable.raw a)).trace} :=
          (N4_1.measurableSet_disjoint_trace isCompact_singleton).compl.preimage
            PathMeasurable.measurable_path' |>.congr (by ext a; simp [Set.disjoint_singleton_right])
        have hlife_m : MeasurableSet {a : Stage | a.life < ⊤} :=
          measurableSet_lt (N2_3.measurable_drive_life.comp N2_3.measurable_toDrive) measurable_const
        have hend_m : MeasurableSet {a : Stage | PathMeasurable.endPt a = realPt x} :=
          measurableSet_eq_fun PathMeasurable.measurable_endPt measurable_const
        exact PathMeasurable.measurableSet_good.inter (htrace_m.compl.union (hlife_m.inter hend_m))
      have hae_E : ∀ᵐ a ∂stageLaw k w, a ∈ PathMeasurable.good ∧
          (realPt x ∈ (Curve.ofRaw (PathMeasurable.raw a)).trace →
            a.life < ⊤ ∧ PathMeasurable.endPt a = realPt x) := by
        rw [← hlaw, ae_map_iff hXa hE_meas]
        obtain ⟨-, ⟨F, B, hEv⟩, hae_fg⟩ := hR
        have hcontact := N2_7Life.ae_contact hR
        filter_upwards [hae_fg, hEv.2.2.2.2, hcontact] with ω ⟨hfr, hgen⟩ hpath_ev hcont
        set a := X ω
        have hgood := PathMeasurable.good_of_generated hgen
        have hηc := N2_5.continuous_eta_of_generated hgen
        refine ⟨hgood, fun hhit => ?_⟩
        rw [PathMeasurable.endPt_eq hηc]
        by_contra hnot
        -- Extract `t < a.life` with `a.η t = (x : ℂ)`!
        rw [N15_3G1Cut.trace_ofRaw] at hhit
        obtain ⟨v, hv⟩ := hhit
        rw [PathMeasurable.raw_apply, if_pos hgood] at hv
        unfold Stage.fromTime at hv
        split_ifs at hv with hv1
        swap
        · by_cases htop : a.life = ⊤
          · simp [Stage.endPoint, htop, pole, realPt, pt] at hv
          · exact hnot ⟨lt_top_iff_ne_top.2 htop, hv⟩
        obtain ⟨t, ht_lt, ht_eq⟩ : ∃ t : ℝ≥0, (t : ℝ≥0∞) < a.life ∧ a.η t = (x : ℂ) :=
          ⟨_, hv1, OnePoint.coe_injective hv⟩
        -- Take first visit `t₀ := sInf {r | a.η r = x} ≤ t < a.life`!
        set t₀ := sInf {r : ℝ≥0 | a.η r = (x : ℂ)}
        have ht₀_le : t₀ ≤ t := csInf_le (OrderBot.bddBelow _) ht_eq
        have ht₀_lt : (t₀ : ℝ≥0∞) < a.life := lt_of_le_of_lt (ENNReal.coe_le_coe.2 ht₀_le) ht_lt
        have ht₀_eq : a.η t₀ = (x : ℂ) := (isClosed_eq hηc continuous_const).csInf_mem ⟨t, ht_eq⟩ (OrderBot.bddBelow _)
        have hmin : ∀ r < t₀, a.η r ≠ (x : ℂ) := fun r hr hrx => not_le.2 hr (csInf_le (OrderBot.bddBelow _) hrx)
        have hW : Continuous a.W := hfr.1
        have hW0 : a.W 0 = 0 := hpath_ev.isForcePath.w_zero
        have hnot_thr := hpath_ev.isForcePath.not_threshold ht₀_lt
        apply hnot_thr
        -- Split by side `s`: show `{i | V_i(t₀) = W(t₀)} = {i | |x_i| ≤ |x|}`!
        cases s with
        | right =>
          right
          have hxpos : 0 < x := by simpa [Side.ray, Side.sign] using hxs
          -- First: `¬ a.toDrive.exposed x t₀` (by `N4_5ZK.not_alive_lt` + `exposed_extend`)!
          have hnot_exp : ¬ a.toDrive.exposed x t₀ := fun hex => by
            obtain ⟨u, hu, hexu⟩ := N2_7Life.exposed_extend a.toDrive hW (by rw [hW0]; exact hxpos) hex
            obtain ⟨u', hu'gt, hu'lt⟩ := exists_between (show t₀ < min u (if h : a.life = ⊤ then u else a.life.toNNReal) by
              split_ifs with htop
              · simp [hu]
              · exact lt_min hu (ENNReal.coe_lt_coe.1 (by rwa [ENNReal.coe_toNNReal htop])))
            have hu'_lt_life : (u' : ℝ≥0∞) < a.life := by
              split_ifs at hu'lt with htop
              · rw [htop]; exact ENNReal.coe_lt_top
              · exact (ENNReal.coe_lt_coe.2 (lt_of_lt_of_le hu'lt (min_le_right _ _))).trans_eq (ENNReal.coe_toNNReal htop)
            have hex_u' : a.toDrive.exposed x u' := N2_6.exposed_mono a.toDrive hexu (le_of_lt (lt_of_lt_of_le hu'lt (min_le_left _ _)))
            exact N4_5ZK.not_alive_lt hgen (hW.comp continuous_real_toNNReal) hW0 hu'gt hu'_lt_life ht₀_eq hex_u'
          -- Second: `a.toDrive.swallows x t₀` (since no earlier time `v < t₀` can swallow `x` by `trace_ne_of_real_swallowed_lt`)!
          have hsw_x : a.toDrive.swallows x t₀ := by
            have ht₀_ne : t₀ ≠ 0 := fun h0 => by
              rw [h0, hgen.1.1] at ht₀_eq; exact hxpos.ne' (by exact_mod_cast ht₀_eq.symm)
            refine ⟨ht₀_ne, ht₀_lt.le, hnot_exp, fun v hv => ?_⟩
            by_contra hn
            obtain ⟨s', hs', r, hr, hsr⟩ := N4_5ZK.exists_visit_lt hgen.1 hW hW0 hxpos
              ((ENNReal.coe_lt_coe.2 hv).trans ht₀_lt) hn
            have hs'_lt : s' < t₀ := lt_of_le_of_lt hs' hv
            have hr_gt : x < r := lt_of_le_of_ne hr fun hEq => hmin s' hs'_lt (hEq ▸ hsr)
            exact trace_ne_of_real_swallowed_lt hW hW0 hgen.1 ht₀_lt hsr (Or.inr ⟨hxpos, hr_gt⟩)
              (fun u hu => hmin u (lt_of_le_of_lt hu hs'_lt)) ht₀_eq
          -- Third: every `j` with `w.xR j ≤ x` has `V_j(t₀) = W(t₀)` (by `hcont` at `j₀` + ordering)!
          obtain ⟨ρ₀, hρ₀⟩ := hx_site
          obtain ⟨j₀, hj₀⟩ := List.mem_iff_get.1 hρ₀
          have hxj₀ : w.xR j₀ = x := by show (w.right.get j₀).1 = x; rw [hj₀]
          have hVj₀ : a.toDrive.right w j₀ t₀ = a.W t₀ := (hcont j₀ (hxj₀.symm ▸ hxpos) t₀ (hxj₀.symm ▸ hsw_x)).1
          have hfilter : Finset.univ.filter (fun j : Fin w.right.length => a.toDrive.right w j t₀ = a.W t₀) =
              Finset.univ.filter (fun j : Fin w.right.length => w.xR j ≤ x) := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · intro hVj
              by_contra hgt; push_neg at hgt
              -- `x < w.xR j`, so `w.xR j` is still exposed at `t₀` (same `trace_ne_of_real_swallowed_lt`)!
              have hex_j : a.toDrive.exposed (w.xR j) t₀ := by
                by_contra hn
                obtain ⟨s', hs', r, hr, hsr⟩ := N4_5ZK.exists_visit_lt hgen.1 hW hW0 (hxpos.trans hgt) ht₀_lt hn
                have hr_gt : x < r := hgt.trans_le hr
                have hs'_lt : s' < t₀ := lt_of_le_of_ne hs' fun hEq => by
                  rw [hEq, ht₀_eq] at hsr; exact hr_gt.ne' (by exact_mod_cast hsr)
                exact trace_ne_of_real_swallowed_lt hW hW0 hgen.1 ht₀_lt hsr (Or.inr ⟨hxpos, hr_gt⟩)
                  (fun u hu => hmin u (lt_of_le_of_lt hu hs'_lt)) ht₀_eq
              -- Contradicts `not_exposed_of_contact_local`!
              have hfp_j := hpath_ev.isForcePath
              exact N2_7Contact.not_exposed_of_contact_local a.toDrive hW hW0 (hfr.2.1 .right j.val)
                (hxpos.trans hgt) (hfp_j.vR_zero j)
                (fun u hu => hfp_j.vR_eq j ((ENNReal.coe_le_coe.2 hu).trans_lt ht₀_lt))
                (hfp_j.vR_int j ht₀_lt) hVj hex_j
            · intro hle
              have hj_le : a.toDrive.right w j t₀ ≤ a.toDrive.right w j₀ t₀ := by
                rcases le_or_gt j j₀ with hij | hji
                · exact hpath_ev.isForcePath.vR_mono ht₀_lt hij
                · -- `j > j₀` yet `w.xR j ≤ w.xR j₀`, so `w.xR j = w.xR j₀ = x`; same contact `hcont j`!
                  have heq_x : w.xR j = x := le_antisymm hle (hxj₀ ▸ hw.1.2.2.1 hji.le)
                  rw [(hcont j (heq_x.symm ▸ hxpos) t₀ (heq_x.symm ▸ hsw_x)).1, hVj₀]
              exact le_antisymm (hj_le.trans hVj₀.le) (hpath_ev.isForcePath.w_le_vR ht₀_lt j)
          rw [hfilter]
          have hsum_eq : ∑ j ∈ Finset.univ.filter (fun j : Fin w.right.length => w.xR j ≤ x), w.ρR j =
              w.cum .right |x| := by
            rw [abs_of_pos hxpos, Word.cum, Finset.sum_filter]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [Word.atSide, Side.select, Word.xR, Word.ρR, abs_of_nonneg (hw.1.2.2.2 j)]
          rw [hsum_eq]; exact hcum_le
        | left =>
          left
          have hxneg : x < 0 := by have : 0 < (-1 : ℝ) * x := hxs; linarith
          -- Mirror to the right side using `N15_2.negDrive` and `InteractingSLE.LP.isGeneratingTrace_reflect`!
          have hγR := InteractingSLE.LP.isGeneratingTrace_reflect hgen.1
          have hnot_exp : ¬ a.toDrive.exposed x t₀ := fun hex => by
            have hexR := (N15_2.exposed_negDrive a.toDrive x t₀).2 hex
            obtain ⟨u, hu, hexu⟩ := N2_7Life.exposed_extend (N15_2.negDrive a.toDrive) hW.neg
              (by simp [N15_2.negDrive, hW0]; linarith) hexR
            obtain ⟨u', hu'gt, hu'lt⟩ := exists_between (show t₀ < min u (if h : a.life = ⊤ then u else a.life.toNNReal) by
              split_ifs with htop
              · simp [hu]
              · exact lt_min hu (ENNReal.coe_lt_coe.1 (by rwa [ENNReal.coe_toNNReal htop])))
            have hu'_lt_life : (u' : ℝ≥0∞) < a.life := by
              split_ifs at hu'lt with htop
              · rw [htop]; exact ENNReal.coe_lt_top
              · exact (ENNReal.coe_lt_coe.2 (lt_of_lt_of_le hu'lt (min_le_right _ _))).trans_eq (ENNReal.coe_toNNReal htop)
            have hex_u' := N2_6.exposed_mono (N15_2.negDrive a.toDrive) hexu (le_of_lt (lt_of_lt_of_le hu'lt (min_le_left _ _)))
            have hneg_stage : (⟨N15_2.negDrive a.toDrive, fun r => InteractingSLE.LP.reflectC (a.η r)⟩ : Stage).generated :=
              ⟨hγR, fun r hr => by simpa [InteractingSLE.LP.reflectC] using hgen.2.1 r hr,
               fun r hr => by simp [InteractingSLE.LP.reflectC, hgen.2.2.1 r hr],
               fun htop => by
                 have h1 : Tendsto a.η atTop (cocompact ℂ) := by
                   rw [← Filter.coclosedCompact_eq_cocompact, ← OnePoint.comap_coe_nhds_infty]
                   exact tendsto_comap_iff.2 (hgen.2.2.2 htop)
                 have hco : Tendsto InteractingSLE.LP.reflectC (cocompact ℂ) (cocompact ℂ) := by
                   rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
                   have h1' : Tendsto (fun z : ℂ => ‖z‖) (Bornology.cobounded ℂ) atTop :=
                     tendsto_norm_atTop_iff_cobounded.2 tendsto_id
                   exact h1'.congr fun z => by simp [InteractingSLE.LP.reflectC]
                 have h2 : Tendsto (fun r => InteractingSLE.LP.reflectC (a.η r)) atTop (coclosedCompact ℂ) := by
                   rw [Filter.coclosedCompact_eq_cocompact]; exact hco.comp h1
                 exact OnePoint.tendsto_coe_infty.comp h2⟩
            exact N4_5ZK.not_alive_lt hneg_stage (hW.neg.comp continuous_real_toNNReal) (by simp [hW0])
              hu'gt hu'_lt_life (by simp [InteractingSLE.LP.reflectC, ht₀_eq]) hex_u'
          have hsw_x : a.toDrive.swallows x t₀ := by
            have ht₀_ne : t₀ ≠ 0 := fun h0 => by
              rw [h0, hgen.1.1] at ht₀_eq; exact hxneg.ne (by exact_mod_cast ht₀_eq.symm)
            refine ⟨ht₀_ne, ht₀_lt.le, hnot_exp, fun v hv => ?_⟩
            by_contra hn
            have hnR : ¬ (N15_2.negDrive a.toDrive).exposed (-x) v := fun h =>
              hn ((N15_2.exposed_negDrive a.toDrive x v).1 h)
            obtain ⟨s', hs', r, hr, hsr⟩ := N4_5ZK.exists_visit_lt hγR hW.neg (by simp [hW0]) (neg_pos.2 hxneg)
              ((ENNReal.coe_lt_coe.2 hv).trans ht₀_lt) hnR
            have hsr' : a.η s' = ((-r : ℝ) : ℂ) := by
              have := congrArg InteractingSLE.LP.reflectC hsr
              rw [InteractingSLE.LP.reflectC_reflectC] at this; simpa [InteractingSLE.LP.reflectC] using this
            have hs'_lt : s' < t₀ := lt_of_le_of_lt hs' hv
            have hr_lt : -r < x := lt_of_le_of_ne (by linarith) fun hEq => hmin s' hs'_lt (hEq ▸ hsr')
            exact trace_ne_of_real_swallowed_lt hW hW0 hgen.1 ht₀_lt hsr' (Or.inl ⟨hr_lt, hxneg⟩)
              (fun u hu => hmin u (lt_of_le_of_lt hu hs'_lt)) ht₀_eq
          obtain ⟨ρ₀, hρ₀⟩ := hx_site
          obtain ⟨i₀, hi₀⟩ := List.mem_iff_get.1 hρ₀
          have hxi₀ : w.xL i₀ = x := by show (w.left.get i₀).1 = x; rw [hi₀]
          -- Left contact via `N2_7Contact.contact_of_swallows` / `N2_7Life.contact_of_swallows_lt` on `negDrive`!
          have hVi₀ : a.toDrive.left w i₀ t₀ = a.W t₀ := by
            have hfp := hpath_ev.isForcePath
            have hswR : (N15_2.negDrive a.toDrive).swallows (-x) t₀ := by
              refine ⟨hsw_x.1, hsw_x.2.1, fun h => hsw_x.2.2.1 ((N15_2.exposed_negDrive _ _ _).1 h),
                fun v hv => (N15_2.exposed_negDrive _ _ _).2 (hsw_x.2.2.2 v hv)⟩
            have hcL := N2_7Life.contact_of_swallows_lt (N15_2.negDrive a.toDrive) hW.neg (by simp [hW0])
              (hfr.2.1 .left i₀.val).neg (neg_pos.2 hxneg) (by simp [hfp.vL_zero i₀, hxi₀])
              (fun v hv => by have := hfp.vL_le_w ((ENNReal.coe_lt_coe.2 hv).trans ht₀_lt) i₀; simp [N15_2.negDrive]; linarith)
              (fun v hv => by
                have hEq := hfp.vL_eq i₀ ((ENNReal.coe_lt_coe.2 hv).trans ht₀_lt)
                simp only [N15_2.negDrive, Pi.neg_apply, hxi₀] at hEq ⊢
                rw [hEq, neg_add]; congr 1
                rw [← intervalIntegral.integral_neg]
                refine intervalIntegral.integral_congr fun u _ => ?_
                simp [N2_6.gapF]; ring)
              (fun v hv => by
                have hint := hfp.vL_int i₀ ((ENNReal.coe_lt_coe.2 hv).trans ht₀_lt)
                refine (intervalIntegrable_congr fun u _ => ?_).1 hint.neg
                simp [N2_6.gapF, N15_2.negDrive]; ring)
              hswR
            linarith [hcL.1]
          have hfilter : Finset.univ.filter (fun i : Fin w.left.length => a.toDrive.left w i t₀ = a.W t₀) =
              Finset.univ.filter (fun i : Fin w.left.length => x ≤ w.xL i) := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · intro hVi
              by_contra hlt; push_neg at hlt
              have hex_i : a.toDrive.exposed (w.xL i) t₀ := by
                by_contra hn
                have hnR : ¬ (N15_2.negDrive a.toDrive).exposed (-w.xL i) t₀ := fun h =>
                  hn ((N15_2.exposed_negDrive a.toDrive (w.xL i) t₀).1 h)
                obtain ⟨s', hs', r, hr, hsr⟩ := N4_5ZK.exists_visit_lt hγR hW.neg (by simp [hW0])
                  (by linarith) ht₀_lt hnR
                have hsr' : a.η s' = ((-r : ℝ) : ℂ) := by
                  have := congrArg InteractingSLE.LP.reflectC hsr
                  rw [InteractingSLE.LP.reflectC_reflectC] at this; simpa [InteractingSLE.LP.reflectC] using this
                have hr_lt : -r < x := by linarith
                have hs'_lt : s' < t₀ := lt_of_le_of_ne hs' fun hEq => by
                  rw [hEq, ht₀_eq] at hsr'; exact hr_lt.ne (by exact_mod_cast hsr')
                exact trace_ne_of_real_swallowed_lt hW hW0 hgen.1 ht₀_lt hsr' (Or.inl ⟨hr_lt, hxneg⟩)
                  (fun u hu => hmin u (lt_of_le_of_lt hu hs'_lt)) ht₀_eq
              have hfp := hpath_ev.isForcePath
              exact N2_7Contact.not_exposed_of_contact_local (N15_2.negDrive a.toDrive) hW.neg (by simp [hW0])
                (hfr.2.1 .left i.val).neg (by linarith) (by simp [hfp.vL_zero i])
                (fun u hu => by
                  have hEq := hfp.vL_eq i ((ENNReal.coe_le_coe.2 hu).trans_lt ht₀_lt)
                  simp only [N15_2.negDrive, Pi.neg_apply] at hEq ⊢
                  rw [hEq, neg_add]; congr 1
                  rw [← intervalIntegral.integral_neg]
                  refine intervalIntegral.integral_congr fun u' _ => ?_
                  simp [N2_6.gapF]; ring)
                (by
                  have hint := hfp.vL_int i ht₀_lt
                  refine (intervalIntegrable_congr fun u' _ => ?_).1 hint.neg
                  simp [N2_6.gapF, N15_2.negDrive]; ring)
                (by simp [N15_2.negDrive, hVi]) ((N15_2.exposed_negDrive _ _ _).2 hex_i)
            · intro hge
              have hi_ge : a.toDrive.left w i₀ t₀ ≤ a.toDrive.left w i t₀ := by
                rcases le_or_gt i₀ i with hij | hji
                · exact hpath_ev.isForcePath.vL_mono ht₀_lt hij
                · have heq_x : w.xL i = x := le_antisymm (hxi₀ ▸ hw.1.1 hji.le) hge
                  -- Symmetric: same contact at `i` gives `V_i(t₀) = W(t₀) = V_{i₀}(t₀)`!
                  have hfp := hpath_ev.isForcePath
                  have hswR : (N15_2.negDrive a.toDrive).swallows (-x) t₀ :=
                    ⟨hsw_x.1, hsw_x.2.1, fun h => hsw_x.2.2.1 ((N15_2.exposed_negDrive _ _ _).1 h),
                      fun v hv => (N15_2.exposed_negDrive _ _ _).2 (hsw_x.2.2.2 v hv)⟩
                  have hcL := N2_7Life.contact_of_swallows_lt (N15_2.negDrive a.toDrive) hW.neg (by simp [hW0])
                    (hfr.2.1 .left i.val).neg (neg_pos.2 hxneg) (by simp [hfp.vL_zero i, heq_x])
                    (fun v hv => by have := hfp.vL_le_w ((ENNReal.coe_lt_coe.2 hv).trans ht₀_lt) i; simp [N15_2.negDrive]; linarith)
                    (fun v hv => by
                      have hEq := hfp.vL_eq i ((ENNReal.coe_lt_coe.2 hv).trans ht₀_lt)
                      simp only [N15_2.negDrive, Pi.neg_apply, heq_x] at hEq ⊢
                      rw [hEq, neg_add]; congr 1
                      rw [← intervalIntegral.integral_neg]
                      refine intervalIntegral.integral_congr fun u _ => ?_
                      simp [N2_6.gapF]; ring)
                    (fun v hv => by
                      have hint := hfp.vL_int i ((ENNReal.coe_lt_coe.2 hv).trans ht₀_lt)
                      refine (intervalIntegrable_congr fun u _ => ?_).1 hint.neg
                      simp [N2_6.gapF, N15_2.negDrive]; ring)
                    hswR
                  linarith [hcL.1, hVi₀]
              exact le_antisymm (hpath_ev.isForcePath.vL_le_w ht₀_lt i) (hVi₀.symm.trans_le hi_ge)
          rw [hfilter]
          have hsum_eq : ∑ i ∈ Finset.univ.filter (fun i : Fin w.left.length => x ≤ w.xL i), w.ρL i =
              w.cum .left |x| := by
            rw [abs_of_neg hxneg, Word.cum, Finset.sum_filter]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [Word.atSide, Side.select, Word.xL, Word.ρL, abs_of_nonpos (hw.1.2.1 i)]
            exact if_congr (by constructor <;> intro h <;> linarith) rfl rfl
          rw [hsum_eq]; exact hcum_le
      filter_upwards [hae_E, n2_8 k w hk hw] with a ⟨hgood, hE⟩ hsimp hhit
      have hηc := N2_5.continuous_eta_of_generated hsimp.1
      rw [PathMeasurable.path_eq_raw hgood] at hhit
      have ⟨h1, h2⟩ := hE hhit
      exact ⟨h1, (PathMeasurable.endPt_eq hηc).symm.trans h2⟩
  have hall := (ae_ball_iff hfin.countable).2 hper
  filter_upwards [hall] with a ha x hxm hx0 hhit
  exact ha x ⟨hxm, hx0⟩ hhit

/-! ### 4. Shrinking `Boxes` + `n6_1` + diagonalization → Clause 1 of `n8_1` -/

/-- For `Moving w v` and an unsplit nonzero mark `x ∈ w.marks \ {0}`, all indices `(s, i)` with
`position w s i = x` move together along a single convergent sequence `f n → x` of the same sign! -/
theorem moving_unsplit_coord {w : Word} {v : ℕ → Word} (hm : Moving w v)
    {x : ℝ} (hx0 : x ≠ 0) (hxm : x ∈ w.marks) (hns : ¬ SplitAt w v x) :
    ∃ (f : ℕ → ℝ), Tendsto f atTop (𝓝 x) ∧ (∀ n, 0 < f n / x) ∧
      ∀ n s i, position w s i = x → position (v n) s i = f n := by
  have hex : ∃ s i, position w s i = x := by
    rcases hxm with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · refine ⟨.left, i.val, ?_⟩
      simp [position, Word.atSide, Side.select, Word.xL, List.get_eq_getElem,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.2]
    · refine ⟨.right, j.val, ?_⟩
      simp [position, Word.atSide, Side.select, Word.xR, List.get_eq_getElem,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j.2]
  obtain ⟨s₀, i₀, hpos0⟩ := hex
  have hlen : ∀ n s, ((v n).atSide s).length = (w.atSide s).length := fun n s => by
    have := congrArg List.length (hm.2.2.1 n s); simpa using this
  have hi₀ : i₀ < (w.atSide s₀).length := by
    by_contra h; simp [position, List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.1 h)] at hpos0
    exact hx0 hpos0.symm
  refine ⟨fun n => position (v n) s₀ i₀, hpos0 ▸ hm.2.2.2.2 s₀ i₀, fun n => ?_, fun n s i hpos => ?_⟩
  · have hne0 : position (v n) s₀ i₀ ≠ 0 := fun h => hx0 (hpos0 ▸ (hm.2.2.2.1 n s₀ i₀).2 h)
    have hi₀n : i₀ < ((v n).atSide s₀).length := (hlen n s₀).symm ▸ hi₀
    cases s₀
    · have hxle : x ≤ 0 := hpos0 ▸ by
        have := hm.1.1.2.1 ⟨i₀, hi₀⟩
        simpa [position, Word.atSide, Side.select, Word.xL, List.get_eq_getElem,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₀] using this
      have hvnle : position (v n) .left i₀ ≤ 0 := by
        have := (hm.2.1 n).1.2.1 ⟨i₀, hi₀n⟩
        simpa [position, Word.atSide, Side.select, Word.xL, List.get_eq_getElem,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₀n] using this
      exact div_pos_of_neg_of_neg (lt_of_le_of_ne hvnle hne0) (lt_of_le_of_ne hxle hx0)
    · have hxge : 0 ≤ x := hpos0 ▸ by
        have := hm.1.1.2.2.2 ⟨i₀, hi₀⟩
        simpa [position, Word.atSide, Side.select, Word.xR, List.get_eq_getElem,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₀] using this
      have hvnge : 0 ≤ position (v n) .right i₀ := by
        have := (hm.2.1 n).1.2.2.2 ⟨i₀, hi₀n⟩
        simpa [position, Word.atSide, Side.select, Word.xR, List.get_eq_getElem,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₀n] using this
      exact div_pos (lt_of_le_of_ne hvnge hne0.symm) (lt_of_le_of_ne hxge hx0.symm)
  · -- Same side `s = s₀` because `left` positions are `≤ 0`, `right` positions are `≥ 0`, and `x ≠ 0`!
    have hs_eq : s = s₀ := by
      have hi : i < (w.atSide s).length := by
        by_contra h; simp [position, List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.1 h)] at hpos
        exact hx0 hpos.symm
      cases s <;> cases s₀
      · rfl
      · exfalso
        have h1 : x ≤ 0 := hpos ▸ by
          have := hm.1.1.2.1 ⟨i, hi⟩
          simpa [position, Word.atSide, Side.select, Word.xL, List.get_eq_getElem,
            List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using this
        have h2 : 0 ≤ x := hpos0 ▸ by
          have := hm.1.1.2.2.2 ⟨i₀, hi₀⟩
          simpa [position, Word.atSide, Side.select, Word.xR, List.get_eq_getElem,
            List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₀] using this
        exact hx0 (le_antisymm h1 h2)
      · exfalso
        have h1 : 0 ≤ x := hpos ▸ by
          have := hm.1.1.2.2.2 ⟨i, hi⟩
          simpa [position, Word.atSide, Side.select, Word.xR, List.get_eq_getElem,
            List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using this
        have h2 : x ≤ 0 := hpos0 ▸ by
          have := hm.1.1.2.1 ⟨i₀, hi₀⟩
          simpa [position, Word.atSide, Side.select, Word.xL, List.get_eq_getElem,
            List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₀] using this
        exact hx0 (le_antisymm h2 h1)
      · rfl
    subst hs_eq
    by_contra hne
    exact hns ⟨hx0, s, i, i₀, hpos, hpos0, n, hne⟩

/-- Build a `Boxes` placing equal radius `r` around the distinct real points in a `List ℝ`. -/
def boxesOfList (xs : List ℝ) (r : ℝ) : Boxes where
  n := xs.length
  x := fun i => xs.get i
  r := fun _ => r

theorem boxesOfList_valid {xs : List ℝ} (hnodup : xs.Nodup) (hnz : ∀ x ∈ xs, x ≠ 0)
    {r : ℝ} (hrpos : 0 < r)
    (hr0 : ∀ x ∈ xs, r < |x|)
    (hrsep : ∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → 2 * r < |x - y|) :
    (boxesOfList xs r).valid := by
  refine ⟨fun i => ⟨hrpos, hr0 _ (List.get_mem _ _)⟩, fun i j hij => ?_⟩
  have hne : xs.get i ≠ xs.get j := fun h => hij (hnodup.get_inj_iff.1 h)
  have h := hrsep _ (List.get_mem _ _) _ (List.get_mem _ _) hne
  simpa [boxesOfList, two_mul] using h

/-- Strengthened alignment `AlignAt w v_n ε a b`: `Align ε a b` together with exact mark-matching
at the terminal endpoint (whenever `a.path.finish = realPt (position w s i)` with `position w s i ≠ 0`,
the alignment scale `d` sends `position w s i` EXACTLY to `position v_n s i`!). -/
def AlignAt (w v_n : Word) (ε : ℝ) (a b : Stage) : Prop :=
  ∃ d : ℝ≥0, 0 < d ∧ |(d : ℝ) - 1| ≤ ε ∧
    ((d : ℝ) = 1 ∨ ∃ s i, position w s i ≠ 0 ∧ (d : ℝ) = position v_n s i / position w s i) ∧
    b.life = (d : ℝ≥0∞) ^ 2 * a.life ∧
    (∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ a.life →
      b.η (d ^ 2 * t) = (d : ℂ) * a.η t ∧ b.W (d ^ 2 * t) = d * a.W t) ∧
    (∀ s i, position w s i ≠ 0 → a.path.finish = realPt (position w s i) →
      position v_n s i = (d : ℝ) * position w s i)

theorem AlignAt.toAlign {w v_n : Word} {ε : ℝ} {a b : Stage} (h : AlignAt w v_n ε a b) :
    Align ε a b :=
  let ⟨d, hd, hε, _, hl, hηW, _⟩ := h
  ⟨d, hd, hε, hl, hηW⟩

/-- Strengthened Clause 1 of `IGBlueprint.n8_1` providing `AlignAt w (v n) (ε n)` on the exact same
coupling `J`. -/
theorem n8_1_clause1_aligned {k : ℝ} (hk : ordinary k) {w : Word} {v : ℕ → Word}
    (hm : Moving w v) (has : AllowedSplits k w v) :
    ∃ (J : ℕ → Measure (Stage × Stage)) (ε : ℕ → ℝ),
      JoinedStages k w v J ∧ Tendsto ε atTop (𝓝 0) ∧
      HighProb J (fun n p => AlignAt w (v n) (ε n) p.1 p.2) := by
  haveI : IsProbabilityMeasure (stageLaw k w) :=
    StageLaw.isProbabilityMeasure_of_isStageLaw (N2_6.isStageLaw_stageLaw hk.1 hm.1.1)
  haveI : ∀ n, IsProbabilityMeasure (stageLaw k (v n)) := fun n =>
    StageLaw.isProbabilityMeasure_of_isStageLaw (N2_6.isStageLaw_stageLaw hk.1 (hm.2.1 n).1)
  haveI : IsProbabilityMeasure (chordal k w) :=
    (Measure.isProbabilityMeasure_map_iff (PathMeasurable.aemeasurable_path hk.1 hm.1.1)).2 inferInstance
  -- Uniform `limited N B` bound for `w` and all `v n` (and all dilations `N61_1.wdil _ (v n)`!)
  let N : ℕ := w.left.length + w.right.length
  let B : ℝ := 1 + (w.left.map (fun m => |m.2|) ++ w.right.map (fun m => |m.2|)).foldr max 0
  have hBpos : 0 < B := by
    have : 0 ≤ (w.left.map (fun m => |m.2|) ++ w.right.map (fun m => |m.2|)).foldr max 0 := by
      clear N B
      induction (w.left.map (fun m => |m.2|) ++ w.right.map (fun m => |m.2|)) with
      | nil => exact le_rfl
      | cons a l ih => exact le_trans ih (le_max_right a _)
    linarith
  have hw_lim : w.limited N B := by
    refine ⟨le_rfl, fun s m hm_mem => ?_⟩
    have hmem_all : |m.2| ∈ w.left.map (fun m => |m.2|) ++ w.right.map (fun m => |m.2|) := by
      cases s
      · exact List.mem_append_left _ (List.mem_map.2 ⟨m, hm_mem, rfl⟩)
      · exact List.mem_append_right _ (List.mem_map.2 ⟨m, hm_mem, rfl⟩)
    have hle_fold : ∀ {a : ℝ} {l : List ℝ}, a ∈ l → a ≤ l.foldr max 0 := by
      intro a l; induction l with
      | nil => intro h; cases h
      | cons b t ih =>
        intro h; rcases List.mem_cons.1 h with rfl | ht
        · exact le_max_left _ _
        · exact (ih ht).trans (le_max_right _ _)
    linarith [hle_fold hmem_all]
  have hlen : ∀ n s, ((v n).atSide s).length = (w.atSide s).length := fun n s => by
    have := congrArg List.length (hm.2.2.1 n s); simpa using this
  have hv_lim : ∀ n, (v n).limited N B := fun n => by
    refine ⟨by rw [show (v n).left.length = w.left.length from hlen n .left,
                   show (v n).right.length = w.right.length from hlen n .right], fun s m hm_mem => ?_⟩
    have hm_snd : m.2 ∈ ((v n).atSide s).map Prod.snd := List.mem_map.2 ⟨m, hm_mem, rfl⟩
    rw [hm.2.2.1 n s, List.mem_map] at hm_snd
    obtain ⟨m₀, hm₀, hm_eq⟩ := hm_snd
    rw [← hm_eq]; exact hw_lim.2 s m₀ hm₀
  obtain ⟨K_dist, -, hK_dist⟩ := IGBlueprint.Lib.Koebe.norm_ratio_sub_one_le
  obtain ⟨C, hCpos, h61⟩ := (IGBlueprint.Lib.N6_1.n6_1_of_distortion k hk.1 hK_dist).2 N B hBpos
  -- Finite set `S_nz` of all nonzero marks of `w`!
  let S_nz : Finset ℝ := (w.left.map Prod.fst ++ w.right.map Prod.fst).toFinset.erase 0
  have hmem_S_nz : ∀ x : ℝ, x ∈ S_nz ↔ x ∈ w.marks ∧ x ≠ 0 := fun x => by
    simp only [S_nz, Finset.mem_erase, List.mem_toFinset, List.mem_append, List.mem_map]
    constructor
    · rintro ⟨hx0, ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩⟩
      · obtain ⟨i, hi⟩ := List.mem_iff_get.1 hp
        exact ⟨Or.inl ⟨i, by show (w.left.get i).1 = p.1; rw [hi]⟩, hx0⟩
      · obtain ⟨j, hj⟩ := List.mem_iff_get.1 hp
        exact ⟨Or.inr ⟨j, by show (w.right.get j).1 = p.1; rw [hj]⟩, hx0⟩
    · rintro ⟨⟨i, rfl⟩ | ⟨j, rfl⟩, hx0⟩
      · exact ⟨hx0, Or.inl ⟨w.left.get i, List.get_mem _ _, rfl⟩⟩
      · exact ⟨hx0, Or.inr ⟨w.right.get j, List.get_mem _ _, rfl⟩⟩
  -- Finite set of allowed hit labels `Λ : Finset (Option ℝ)`!
  let Λ : Finset (Option ℝ) := insert none ((S_nz.filter fun x => ¬ SplitAt w v x).image some)
  -- For each `ℓ ∈ Λ`, pick its moving coordinate `coord ℓ n` and positive scaling factor `d_scale ℓ n → 1`!
  have hcoord_ex : ∀ ℓ : Option ℝ, ℓ ∈ Λ →
      ∃ (d : ℕ → ℝ≥0), (∀ n, 0 < d n) ∧ Tendsto (fun n => (d n : ℝ)) atTop (𝓝 1) ∧
        ∀ x : ℝ, ℓ = some x → ∀ n s i, position w s i = x → position (v n) s i = (d n : ℝ) * x := by
    intro ℓ hℓ
    cases ℓ with
    | none => exact ⟨fun _ => 1, fun _ => one_pos, tendsto_const_nhds, fun _ h => Option.noConfusion h⟩
    | some x =>
      have hx_filt : x ∈ S_nz ∧ ¬ SplitAt w v x := by
        simpa [Λ] using hℓ
      obtain ⟨hxm, hx0⟩ := (hmem_S_nz x).1 hx_filt.1
      obtain ⟨f, hf_lim, hf_pos, hf_eq⟩ := moving_unsplit_coord hm hx0 hxm hx_filt.2
      refine ⟨fun n => (f n / x).toNNReal, fun n => Real.toNNReal_pos.2 (hf_pos n), ?_, fun x' hxx n s i hpos => ?_⟩
      · have h1 : Tendsto (fun n => f n / x) atTop (𝓝 (x / x)) := hf_lim.div_const x
        rw [div_self hx0] at h1
        refine h1.congr' (Eventually.of_forall fun n => (Real.coe_toNNReal _ (hf_pos n).le).symm)
      · cases Option.some.inj hxx
        rw [Real.coe_toNNReal _ (hf_pos n).le, div_mul_cancel₀ _ hx0]
        exact hf_eq n s i hpos
  choose d_scale hd_pos hd_lim hd_coord using fun ℓ : {ℓ // ℓ ∈ Λ} => hcoord_ex ℓ.1 ℓ.2
  -- Define `dScale ℓ n` for all `ℓ : Option ℝ` (explicitly `1` at `none` and outside `Λ`!)
  let dScale : Option ℝ → ℕ → ℝ≥0 := fun ℓ n => match ℓ with
    | none => 1
    | some x => if h : some x ∈ Λ then d_scale ⟨some x, h⟩ n else 1
  have hdScale_pos : ∀ ℓ n, 0 < dScale ℓ n := fun ℓ n => by
    cases ℓ with
    | none => exact one_pos
    | some x => dsimp only [dScale]; split_ifs with h; exact hd_pos ⟨some x, h⟩ n; exact one_pos
  have hdScale_lim : ∀ ℓ, Tendsto (fun n => (dScale ℓ n : ℝ)) atTop (𝓝 1) := fun ℓ => by
    cases ℓ with
    | none => exact tendsto_const_nhds
    | some x => dsimp only [dScale]; split_ifs with h; exact hd_lim ⟨some x, h⟩; exact tendsto_const_nhds
  -- Uniform error radius `ε n := ∑ ℓ ∈ Λ, |(dScale ℓ n : ℝ) - 1| → 0`!
  let ε : ℕ → ℝ := fun n => ∑ ℓ ∈ Λ, |(dScale ℓ n : ℝ) - 1|
  have hε_lim : Tendsto ε atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∑ _ℓ ∈ Λ, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_finset_sum Λ fun ℓ _ => ?_
    have h := ((hdScale_lim ℓ).sub_const (1 : ℝ)).abs
    simpa using h
  have hε_ge : ∀ ℓ ∈ Λ, ∀ n, |(dScale ℓ n : ℝ) - 1| ≤ ε n := fun ℓ hℓ n =>
    Finset.single_le_sum (f := fun ℓ' => |(dScale ℓ' n : ℝ) - 1|) (fun _ _ => abs_nonneg _) hℓ
  -- Rescaled word `wTil ℓ n := N61_1.wdil (dScale ℓ n : ℝ)⁻¹ (v n)`!
  let wTil : Option ℝ → ℕ → Word := fun ℓ n => N61_1.wdil ((dScale ℓ n : ℝ)⁻¹) (v n)
  have hwTil_ready : ∀ ℓ n, (wTil ℓ n).ready := fun ℓ n =>
    wdil_ready (inv_pos.2 (NNReal.coe_pos.2 (hdScale_pos ℓ n))) (hm.2.1 n)
  have hwTil_lim : ∀ ℓ n, (wTil ℓ n).limited N B := fun ℓ n =>
    wdil_limited _ (hv_lim n)
  -- Disjoint measurable partition `E ℓ` of `Curve`!
  let E : Option ℝ → Set Curve := fun ℓ => match ℓ with
    | none => {c : Curve | ∀ x ∈ S_nz, realPt x ∉ c.trace}
    | some x => {c : Curve | c.finish = realPt x}
  have hE_meas : ∀ ℓ, MeasurableSet (E ℓ) := fun ℓ => by
    cases ℓ with
    | none =>
      have : E none = ⋂ x ∈ S_nz, {c : Curve | Disjoint c.trace {realPt x}} := by
        ext c; simp [E, Set.disjoint_singleton_right]
      rw [this]
      exact Finset.measurableSet_biInter S_nz fun x _ => N4_1.measurableSet_disjoint_trace isCompact_singleton
    | some x =>
      exact measurableSet_eq_fun (N1_1.measurable_run 1) measurable_const
  have hE_disj : (Λ : Set (Option ℝ)).PairwiseDisjoint E := by
    intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro c hc1 hc2
    cases ℓ₁ with
    | none =>
      cases ℓ₂ with
      | none => exact hne rfl
      | some x₂ =>
        have hx₂ : x₂ ∈ S_nz := by simpa [Λ] using hℓ₂
        exact hc1 x₂ hx₂ ⟨1, unitInterval.one_mem, hc2⟩
    | some x₁ =>
      cases ℓ₂ with
      | none =>
        have hx₁ : x₁ ∈ S_nz := by simpa [Λ] using hℓ₁
        exact hc2 x₁ hx₁ ⟨1, unitInterval.one_mem, hc1⟩
      | some x₂ =>
        have hEq : realPt x₁ = realPt x₂ := hc1.symm.trans hc2
        exact hne (congrArg some (Complex.ofReal_injective (OnePoint.coe_injective hEq)))
  -- Almost every `c ~ chordal k w` lies in `⋃ ℓ ∈ Λ, E ℓ`!
  have hE_cover : ∀ᵐ c ∂chordal k w, ∃ ℓ ∈ Λ, c ∈ E ℓ := by
    have hsplit_miss : ∀ᵐ c ∂chordal k w, ∀ x ∈ S_nz, SplitAt w v x → realPt x ∉ c.trace := by
      have hper : ∀ x ∈ S_nz, ∀ᵐ c ∂chordal k w, SplitAt w v x → realPt x ∉ c.trace := fun x _ => by
        by_cases hs : SplitAt w v x
        · filter_upwards [has x hs] with c hc _ hmem
          exact hc hmem
        · exact Eventually.of_forall fun _ h => absurd h hs
      filter_upwards [(ae_ball_iff S_nz.countable_toSet).2 hper] with c hc x hx hs
      exact hc x hx hs
    have hsep_c : ∀ᵐ c ∂chordal k w, ∀ x ∈ S_nz, realPt x ∈ c.trace → c.finish = realPt x := by
      have hae_s := ae_separated_hit_only_at_endPoint hk hm.1
      obtain ⟨G_w, hG_m, hG_map, hG_ae⟩ := N4_5ObservableMean.exists_stage_reader hk hm.1
      have hae_G := ae_of_ae_map hG_m.aemeasurable (hG_map.symm ▸ hae_s)
      filter_upwards [hae_G, hG_ae] with c hc hG x hx hhit
      obtain ⟨hxm, hx0⟩ := (hmem_S_nz x).1 hx
      have ⟨_, hend⟩ := hc x hxm hx0 (hG.1.symm ▸ hhit)
      rw [← hG.1, N62_4.finish_eq_endpoint hG.2.2.1, hend]
    filter_upwards [hsplit_miss, hsep_c] with c hsm hsc
    by_cases hex : ∃ x ∈ S_nz, realPt x ∈ c.trace
    · obtain ⟨x, hxS, hxc⟩ := hex
      have hns : ¬ SplitAt w v x := fun hs => hsm x hxS hs hxc
      exact ⟨some x, Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨x, Finset.mem_filter.2 ⟨hxS, hns⟩, rfl⟩),
        hsc x hxS hxc⟩
    · push_neg at hex
      exact ⟨none, Finset.mem_insert_self _ _, hex⟩
  -- For each `ℓ ∈ Λ`, build `boxList ℓ` = distinct elements of `S_nz` EXCEPT `ℓ`!
  let boxFinset : Option ℝ → Finset ℝ := fun ℓ => match ℓ with
    | none => S_nz
    | some x => S_nz.erase x
  let boxList : Option ℝ → List ℝ := fun ℓ => (boxFinset ℓ).toList
  let Lbox : Option ℝ → ℝ → Boxes := fun ℓ r => boxesOfList (boxList ℓ) r
  -- Choose `r₀ > 0` small enough that `(Lbox ℓ r).valid` for EVERY `ℓ ∈ Λ` and `0 < r < r₀`!
  have hr₀_ex : ∃ r₀ : ℝ, 0 < r₀ ∧
      (∀ x ∈ S_nz, r₀ < |x|) ∧
      (∀ x ∈ S_nz, ∀ y ∈ S_nz, x ≠ y → 2 * r₀ < |x - y|) := by
    let sepSet : Finset ℝ :=
      (S_nz.image fun x => |x| / 2) ∪
      ((S_nz ×ˢ S_nz).filter (fun p => p.1 ≠ p.2)).image (fun p => |p.1 - p.2| / 4)
    let r₀ : ℝ := (insert (1 : ℝ) sepSet).min' (Finset.insert_nonempty _ _)
    have hr₀_pos : 0 < r₀ := (Finset.lt_min'_iff _ _).2 fun z hz => by
      rcases Finset.mem_insert.1 hz with rfl | hz'
      · exact one_pos
      · rcases Finset.mem_union.1 hz' with h1 | h2
        · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 h1
          exact half_pos (abs_pos.2 ((hmem_S_nz x).1 hx).2)
        · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 h2
          exact div_pos (abs_pos.2 (sub_ne_zero.2 (Finset.mem_filter.1 hp).2)) four_pos
    refine ⟨r₀, hr₀_pos, fun x hx => ?_, fun x hx y hy hxy => ?_⟩
    · have hle : r₀ ≤ |x| / 2 := Finset.min'_le _ _ (Finset.mem_insert_of_mem
        (Finset.mem_union_left _ (Finset.mem_image.2 ⟨x, hx, rfl⟩)))
      have hxpos : 0 < |x| := abs_pos.2 ((hmem_S_nz x).1 hx).2
      linarith
    · have hle : r₀ ≤ |x - y| / 4 := Finset.min'_le _ _ (Finset.mem_insert_of_mem
        (Finset.mem_union_right _ (Finset.mem_image.2 ⟨(x, y), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hx, hy⟩, hxy⟩, rfl⟩)))
      have hpos : 0 < |x - y| := abs_pos.2 (sub_ne_zero.2 hxy)
      linarith
  obtain ⟨r₀, hr₀_pos, hr₀_abs, hr₀_sep⟩ := hr₀_ex
  have hLbox_valid : ∀ ℓ, ∀ r ∈ Ioo 0 r₀, (Lbox ℓ r).valid := fun ℓ r hr => by
    have hsub : ∀ x ∈ boxList ℓ, x ∈ S_nz := fun x hx => by
      have hx' : x ∈ boxFinset ℓ := Finset.mem_toList.1 hx
      cases ℓ with
      | none => exact hx'
      | some y => exact Finset.mem_of_mem_erase hx'
    exact boxesOfList_valid (Finset.nodup_toList _) (fun x hx => ((hmem_S_nz x).1 (hsub x hx)).2)
      hr.1 (fun x hx => hr.2.trans (hr₀_abs x (hsub x hx)))
      (fun x hx y hy hxy => lt_trans (by linarith [hr.2]) (hr₀_sep x (hsub x hx) y (hsub y hy) hxy))
  -- **Key `Boxes.comparison` lemma**: for each `ℓ ∈ Λ`, `r ∈ Ioo 0 r₀`, and `δ ∈ Ioc 0 (1/4)`,
  -- eventually in `n`, `(Lbox ℓ r).comparison w (wTil ℓ n) δ` holds!
  have hLbox_comp : ∀ ℓ ∈ Λ, ∀ r ∈ Ioo 0 r₀, ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 4 →
      ∀ᶠ n in atTop, (Lbox ℓ r).comparison w (wTil ℓ n) δ := by
    intro ℓ hℓ r hr δ hδpos hδle
    -- For every side `s` and index `i < (w.atSide s).length`, `position (wTil ℓ n) s i → position w s i`!
    have htend_idx : ∀ s : Side, ∀ i : Fin (w.atSide s).length,
        Tendsto (fun n => position (wTil ℓ n) s i.val) atTop (𝓝 (position w s i.val)) := fun s i => by
      have heq : ∀ n, position (wTil ℓ n) s i.val = (dScale ℓ n : ℝ)⁻¹ * position (v n) s i.val := fun n => by
        have hi : i.val < ((v n).atSide s).length := (hlen n s).symm ▸ i.2
        simp [position, wTil, wdil_atSide, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      simp only [heq]
      have h1 : Tendsto (fun n => (dScale ℓ n : ℝ)⁻¹ * position (v n) s i.val) atTop (𝓝 (1⁻¹ * position w s i.val)) :=
        ((hdScale_lim ℓ).inv₀ one_ne_zero).mul (hm.2.2.2.2 s i.val)
      simpa using h1
    -- Hence eventually for ALL `(s, i)`, `|position (wTil ℓ n) s i - position w s i| < δ * r`!
    have hev_close : ∀ᶠ n in atTop, ∀ s : Side, ∀ i : Fin (w.atSide s).length,
        |position (wTil ℓ n) s i.val - position w s i.val| ≤ δ * r := by
      have hper : ∀ p : Σ s : Side, Fin (w.atSide s).length,
          ∀ᶠ n in atTop, |position (wTil ℓ n) p.1 p.2.val - position w p.1 p.2.val| ≤ δ * r := fun p =>
        ((htend_idx p.1 p.2).sub_const _).abs.eventually
          (Iic_mem_nhds (by simpa using mul_pos hδpos hr.1))
      have hall := Filter.eventually_all.2 hper
      exact hall.mono fun n hn s i => hn ⟨s, i⟩
    filter_upwards [hev_close] with n hclose
    refine ⟨hLbox_valid ℓ r hr, hδpos.le, hδle, hm.1, hwTil_ready ℓ n, ?_, ?_, ?_, ?_⟩
    · -- `confined w δ`: every mark of `w` inside ball `i` IS `boxList ℓ[i]` (distance `0 ≤ δ * r`)!
      intro x hxm i hxi
      have hx_eq : x = (boxList ℓ).get i := by
        by_contra hne
        have hbi_S : (boxList ℓ).get i ∈ S_nz := by
          have := Finset.mem_toList.1 (List.get_mem (boxList ℓ) i)
          cases ℓ with | none => exact this | some _ => exact Finset.mem_of_mem_erase this
        by_cases hx0 : x = 0
        · subst hx0; simp only [zero_sub, abs_neg] at hxi
          have := hr.2.trans (hr₀_abs _ hbi_S); linarith
        · have hxS := (hmem_S_nz x).2 ⟨hxm, hx0⟩
          have hsep := hr₀_sep x hxS _ hbi_S hne
          linarith [hr.2]
      rw [hx_eq, sub_self, abs_zero]; exact mul_nonneg hδpos.le hr.1.le
    · -- `confined (wTil ℓ n) δ`: every mark `y` of `wTil ℓ n` came from some index `(s, j)` with original
      -- position `x = position w s j`; since `|y - x| ≤ δ * r ≤ r/4` and distinct marks of `w` are `> 2r` apart,
      -- `x` MUST equal `boxList ℓ[i]`, hence `|y - boxList ℓ[i]| = |y - x| ≤ δ * r`!
      intro y hym i hyi
      have hex_idx : ∃ (s : Side) (j : Fin (w.atSide s).length), position (wTil ℓ n) s j.val = y := by
        rcases hym with ⟨j, rfl⟩ | ⟨j, rfl⟩
        · have hj' : j.val < w.left.length := by
            have := j.2; rw [show (wTil ℓ n).left.length = (v n).left.length from by simp [wTil, N61_1.wdil],
              show (v n).left.length = w.left.length from hlen n .left] at this; exact this
          refine ⟨.left, ⟨j.val, hj'⟩, ?_⟩
          simp [position, Word.atSide, Side.select, Word.xL, List.get_eq_getElem,
            List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j.2]
        · have hj' : j.val < w.right.length := by
            have := j.2; rw [show (wTil ℓ n).right.length = (v n).right.length from by simp [wTil, N61_1.wdil],
              show (v n).right.length = w.right.length from hlen n .right] at this; exact this
          refine ⟨.right, ⟨j.val, hj'⟩, ?_⟩
          simp [position, Word.atSide, Side.select, Word.xR, List.get_eq_getElem,
            List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j.2]
      obtain ⟨s, j, hjy⟩ := hex_idx
      set x := position w s j.val
      have hyx : |y - x| ≤ δ * r := hjy ▸ hclose s j
      have hbi_S : (boxList ℓ).get i ∈ S_nz := by
        have := Finset.mem_toList.1 (List.get_mem (boxList ℓ) i)
        cases ℓ with | none => exact this | some _ => exact Finset.mem_of_mem_erase this
      have hx_eq : x = (boxList ℓ).get i := by
        by_contra hne
        have htri : |x - (boxList ℓ).get i| ≤ (1 + δ) * r := by
          have := abs_sub_le x y ((boxList ℓ).get i)
          rw [abs_sub_comm x y] at this
          nlinarith [hyx, hyi]
        by_cases hx0 : x = 0
        · subst hx0; simp only [zero_sub, abs_neg] at htri
          have := hr₀_abs _ hbi_S; nlinarith [hr.1, hr.2, hδle]
        · have hxS : x ∈ S_nz := (hmem_S_nz x).2 ⟨by
            cases s
            · exact Or.inl ⟨j, by simp [x, position, Word.atSide, Side.select, Word.xL, List.get_eq_getElem,
                List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j.2]⟩
            · exact Or.inr ⟨j, by simp [x, position, Word.atSide, Side.select, Word.xR, List.get_eq_getElem,
                List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j.2]⟩, hx0⟩
          have hsep := hr₀_sep x hxS _ hbi_S hne
          nlinarith [hr.1, hr.2, hδle]
      rw [← hx_eq]; exact hyx
    · -- `cum s 0`: exact equality for ALL `n`!
      intro s
      unfold Word.cum
      have hlen' : ((wTil ℓ n).atSide s).length = (w.atSide s).length := by
        rw [N61_1.length_atSide, hlen n s]
      refine (Finset.sum_equiv (Fin.castOrderIso hlen').toEquiv (fun _ => by simp) fun i _ => ?_).symm
      have hi_v : i.val < ((v n).atSide s).length := by simpa [wTil, wdil_atSide] using i.2
      have hi_w : i.val < (w.atSide s).length := (hlen n s) ▸ hi_v
      have hwt : (((wTil ℓ n).atSide s).get i).2 = ((w.atSide s).get (Fin.cast hlen' i)).2 := by
        have h1 : (((wTil ℓ n).atSide s).get i).2 = (((v n).atSide s).get ⟨i.val, hi_v⟩).2 := by
          simp [wTil, wdil_atSide, List.get_eq_getElem]
        rw [h1]
        have hmap := congrArg (fun l => l.getD i.val 0) (hm.2.2.1 n s)
        simpa [List.get_eq_getElem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_v,
          List.getElem?_eq_getElem hi_w] using hmap
      have h0iff : |(((wTil ℓ n).atSide s).get i).1| ≤ 0 ↔ |((w.atSide s).get (Fin.cast hlen' i)).1| ≤ 0 := by
        simp only [abs_nonpos_iff]
        have hpos_v : (((wTil ℓ n).atSide s).get i).1 = (dScale ℓ n : ℝ)⁻¹ * position (v n) s i.val := by
          simp [wTil, wdil_atSide, position, List.get_eq_getElem, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem hi_v]
        have hpos_w : ((w.atSide s).get (Fin.cast hlen' i)).1 = position w s i.val := by
          simp [position, List.get_eq_getElem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_w]
        rw [hpos_v, hpos_w, mul_eq_zero, inv_eq_zero, NNReal.coe_eq_zero, (hdScale_pos ℓ n).ne', false_or]
        exact (hm.2.2.2.1 n s i.val).symm
      simp only [Equiv.coe_fn_mk, RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply, hwt]
      exact if_congr h0iff rfl rfl
    · -- `cum s |z|` for `z ∈ s.ray` with `realPt z ∉ (Lbox ℓ r).union`:
      -- every index `i` has `|position (wTil ℓ n) s i| ≤ |z| ↔ |position w s i| ≤ |z|`!
      intro s z hzs hzout
      unfold Word.cum
      have hlen' : ((wTil ℓ n).atSide s).length = (w.atSide s).length := by
        rw [N61_1.length_atSide, hlen n s]
      refine (Finset.sum_equiv (Fin.castOrderIso hlen').toEquiv (fun _ => by simp) fun i _ => ?_).symm
      have hi_v : i.val < ((v n).atSide s).length := by simpa [wTil, wdil_atSide] using i.2
      have hi_w : i.val < (w.atSide s).length := (hlen n s) ▸ hi_v
      have hwt : (((wTil ℓ n).atSide s).get i).2 = ((w.atSide s).get (Fin.cast hlen' i)).2 := by
        have h1 : (((wTil ℓ n).atSide s).get i).2 = (((v n).atSide s).get ⟨i.val, hi_v⟩).2 := by
          simp [wTil, wdil_atSide, List.get_eq_getElem]
        rw [h1]
        have hmap := congrArg (fun l => l.getD i.val 0) (hm.2.2.1 n s)
        simpa [List.get_eq_getElem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_v,
          List.getElem?_eq_getElem hi_w] using hmap
      -- Show `|position (wTil ℓ n) s i| ≤ |z| ↔ |position w s i| ≤ |z|`!
      have hpos_v : (((wTil ℓ n).atSide s).get i).1 = position (wTil ℓ n) s i.val := by
        simp [position, List.get_eq_getElem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.2]
      have hpos_w : ((w.atSide s).get (Fin.cast hlen' i)).1 = position w s i.val := by
        simp [position, List.get_eq_getElem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_w]
      have hiff : |position (wTil ℓ n) s i.val| ≤ |z| ↔ |position w s i.val| ≤ |z| := by
        set x := position w s i.val
        set y := position (wTil ℓ n) s i.val
        by_cases hx0 : x = 0
        · have hy0 : y = 0 := by
            have hv0 := (hm.2.2.2.1 n s i.val).1 hx0
            simp [y, position, wTil, wdil_atSide, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_v] at hv0 ⊢
            right; exact hv0
          simp [hx0, hy0]
        · by_cases hxl : ℓ = some x
          · -- `x` is the aligned hit label! Its rescaled position `y` equals `x` EXACTLY!
            have hyx : y = x := by
              have hco := hd_coord ⟨ℓ, hℓ⟩ x hxl n s i.val rfl
              have hds : dScale ℓ n = d_scale ⟨ℓ, hℓ⟩ n := by
                subst hxl; simp [dScale, hℓ]
              have hy_def : y = (dScale ℓ n : ℝ)⁻¹ * position (v n) s i.val := by
                simp [y, position, wTil, wdil_atSide, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_v]
              rw [hy_def, hds, hco, ← mul_assoc, inv_mul_cancel₀ (NNReal.coe_ne_zero.2 (hd_pos ⟨ℓ, hℓ⟩ n).ne'), one_mul]
            rw [hyx]
          · -- `x ∈ boxFinset ℓ`, so `x = (boxList ℓ).get j` for some `j`, hence `|z - x| > r`!
            have hxS : x ∈ S_nz := (hmem_S_nz x).2 ⟨by
              cases s
              · exact Or.inl ⟨⟨i.val, hi_w⟩, by simp [x, position, Word.atSide, Side.select, Word.xL,
                  List.get_eq_getElem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_w]⟩
              · exact Or.inr ⟨⟨i.val, hi_w⟩, by simp [x, position, Word.atSide, Side.select, Word.xR,
                  List.get_eq_getElem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_w]⟩, hx0⟩
            have hx_box : x ∈ boxList ℓ := Finset.mem_toList.2 <| by
              cases ℓ with
              | none => exact hxS
              | some x₀ => exact Finset.mem_erase.2 ⟨fun h => hxl (congrArg some h.symm), hxS⟩
            obtain ⟨j, hj⟩ := List.mem_iff_get.1 hx_box
            have hzx_gt : r < |z - x| := by
              by_contra hle; push_neg at hle
              apply hzout
              refine ⟨N9_8.realPt_mem_closure_half z, OnePoint.coe_ne_infty _, j, ?_⟩
              simpa [Lbox, boxesOfList, hj, value, realPt, pt, Complex.norm_real] using hle
            have hyx : |y - x| ≤ δ * r := hclose s ⟨i.val, hi_w⟩
            -- Both `x, y, z` have the same sign (side `s`)!
            have hsame : |z - x| = ||z| - |x|| ∧ |y - x| = ||y| - |x|| := by
              cases s
              · have hz_neg : z < 0 := by have : 0 < (-1 : ℝ) * z := hzs; linarith
                have hx_le : x ≤ 0 := by
                  have := hm.1.1.2.1 ⟨i.val, hi_w⟩
                  simpa [x, position, Word.atSide, Side.select, Word.xL, List.get_eq_getElem,
                    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_w] using this
                have hy_le : y ≤ 0 := by
                  have := (hwTil_ready ℓ n).1.2.1 ⟨i.val, by simpa [wTil, wdil_atSide] using hi_v⟩
                  simpa [y, position, Word.atSide, Side.select, Word.xL, List.get_eq_getElem,
                    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.2] using this
                rw [abs_of_neg hz_neg, abs_of_nonpos hx_le, abs_of_nonpos hy_le]
                exact ⟨by rw [← abs_neg]; ring_nf, by rw [← abs_neg]; ring_nf⟩
              · have hz_pos : 0 < z := by simpa [Side.ray, Side.sign] using hzs
                have hx_ge : 0 ≤ x := by
                  have := hm.1.1.2.2.2 ⟨i.val, hi_w⟩
                  simpa [x, position, Word.atSide, Side.select, Word.xR, List.get_eq_getElem,
                    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_w] using this
                have hy_ge : 0 ≤ y := by
                  have := (hwTil_ready ℓ n).1.2.2.2 ⟨i.val, by simpa [wTil, wdil_atSide] using hi_v⟩
                  simpa [y, position, Word.atSide, Side.select, Word.xR, List.get_eq_getElem,
                    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.2] using this
                rw [abs_of_pos hz_pos, abs_of_nonneg hx_ge, abs_of_nonneg hy_ge]; exact ⟨rfl, rfl⟩
            have h1 : r < ||z| - |x|| := hsame.1 ▸ hzx_gt
            have h2 : ||y| - |x|| ≤ δ * r := hsame.2 ▸ hyx
            have h3 : δ * r < r := by nlinarith [hr.1, hδle]
            constructor <;> intro hle
            · by_contra hgt; push_neg at hgt
              rw [abs_of_neg (sub_neg.2 hgt)] at h1
              have := (abs_le.1 h2).1
              linarith
            · have hlt : |x| < |z| := lt_of_le_of_ne hle fun hEq => by
                rw [hEq, sub_self, abs_zero] at h1; exact hr.1.not_ge h1.le
              rw [abs_of_pos (sub_pos.2 hlt)] at h1
              have := (abs_le.1 h2).2
              linarith
      simp only [Equiv.coe_fn_mk, RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply, hwt, hpos_v, hpos_w]
      exact if_congr hiff rfl rfl
  -- Now construct, for each `r ∈ Ioo 0 r₀` and `n`, the matched sub-coupling `J_r n`!
  -- First, for each `m : ℕ`, choose `r_m ∈ Ioo 0 r₀` so that `∑ ℓ ∈ Λ, chordal k w (E ℓ \ Miss (Lbox ℓ r_m)) < 1 / (2 * (m + 1))`!
  have hrm_ex : ∀ m : ℕ, ∃ r ∈ Ioo 0 r₀,
      (∑ ℓ ∈ Λ, (chordal k w (E ℓ \ N6_3Box.Miss (Lbox ℓ r))).toReal) < 1 / (2 * ((m : ℝ) + 1)) := by
    intro m
    -- As `j → ∞` (`r_j := r₀ / (j + 2)`), `E ℓ \ Miss (Lbox ℓ r_j)` decreases to a null set (in fact empty on `E ℓ`!)
    have hdec : ∀ ℓ ∈ Λ, Tendsto (fun j : ℕ => chordal k w (E ℓ \ N6_3Box.Miss (Lbox ℓ (r₀ / ((j : ℝ) + 2)))))
        atTop (𝓝 0) := fun ℓ hℓ => by
      let A : ℕ → Set Curve := fun j => E ℓ \ N6_3Box.Miss (Lbox ℓ (r₀ / ((j : ℝ) + 2)))
      have hA_m : ∀ j, MeasurableSet (A j) := fun j =>
        (hE_meas ℓ).diff (N6_3Box.measurableSet_miss _)
      have hA_anti : Antitone A := fun i j hij c hc => ⟨hc.1, fun hmiss => hc.2 <| by
        refine hmiss.mono_right ?_
        rintro z ⟨hz1, hz2, idx, hball⟩
        refine ⟨hz1, hz2, idx, hball.trans ?_⟩
        exact div_le_div_of_nonneg_left hr₀_pos.le (by positivity) (by gcongr)⟩
      have hnull : chordal k w (⋂ j : ℕ, A j) = 0 := by
        have hsep_c : ∀ᵐ c ∂chordal k w, ∀ x ∈ S_nz, realPt x ∈ c.trace → c.finish = realPt x := by
          have hae_s := ae_separated_hit_only_at_endPoint hk hm.1
          obtain ⟨G_w, hG_m, hG_map, hG_ae⟩ := N4_5ObservableMean.exists_stage_reader hk hm.1
          have hae_G := ae_of_ae_map hG_m.aemeasurable (hG_map.symm ▸ hae_s)
          filter_upwards [hae_G, hG_ae] with c hc hG x hx hhit
          obtain ⟨hxm, hx0⟩ := (hmem_S_nz x).1 hx
          have ⟨_, hend⟩ := hc x hxm hx0 (hG.1.symm ▸ hhit)
          rw [← hG.1, N62_4.finish_eq_endpoint hG.2.2.1, hend]
        refine measure_mono_null (t := {c : Curve | ∀ x ∈ S_nz, realPt x ∈ c.trace → c.finish = realPt x}ᶜ) ?_ hsep_c
        intro c hc hsep
        simp only [mem_iInter] at hc
        have hcE : c ∈ E ℓ := (hc 0).1
        -- For every `y ∈ boxList ℓ`, `realPt y ∉ c.trace`!
        have hnot_mem : ∀ y ∈ boxList ℓ, realPt y ∉ c.trace := fun y hy htr => by
          cases ℓ with
          | none => exact hcE y (Finset.mem_toList.1 hy) htr
          | some x =>
            have hy' := Finset.mem_erase.1 (Finset.mem_toList.1 hy)
            have hEq := (hsep y hy'.2 htr).symm.trans hcE
            exact hy'.1 (Complex.ofReal_injective (OnePoint.coe_injective hEq))
        -- For each `j`, `c.trace ∩ (Lbox ℓ (r₀/(j+2))).union` is nonempty! Pick `z_j ∈ c.trace` with `‖value z_j - y_j‖ ≤ r₀/(j+2)`!
        have hhit_j : ∀ j : ℕ, ∃ idx : Fin (boxList ℓ).length, ∃ z ∈ c.trace,
            z ≠ pole ∧ ‖value z - ((boxList ℓ).get idx : ℂ)‖ ≤ r₀ / ((j : ℝ) + 2) := fun j => by
          have hnd : ¬ Disjoint c.trace (Lbox ℓ (r₀ / ((j : ℝ) + 2))).union := (hc j).2
          rw [Set.not_disjoint_iff] at hnd
          obtain ⟨z, hzc, -, hzp, idx, hball⟩ := hnd
          exact ⟨idx, z, hzc, hzp, hball⟩
        choose idx_j z_j hz_tr hz_ne hz_ball using hhit_j
        -- By pigeonhole on finite `Fin (boxList ℓ).length`, some `idx₀` occurs infinitely often!
        have hex_inf : ∃ idx₀ : Fin (boxList ℓ).length, ∀ N : ℕ, ∃ j ≥ N, idx_j j = idx₀ := by
          by_contra hall; push_neg at hall
          let M := Finset.univ.sup fun i : Fin (boxList ℓ).length => (hall i).choose
          obtain ⟨j, hj⟩ := ⟨M, le_rfl⟩
          have hlt := (hall (idx_j M)).choose_spec M (Finset.le_sup (f := fun i => (hall i).choose) (Finset.mem_univ _))
          exact hlt rfl
        obtain ⟨idx₀, hinf⟩ := hex_inf
        -- Then `realPt ((boxList ℓ).get idx₀) ∈ closure c.trace = c.trace`, contradiction!
        have htr_closed : IsClosed c.trace :=
          (isCompact_Icc.image_of_continuousOn (N1_2.continuousOn_run c)).isClosed
        apply hnot_mem _ (List.get_mem _ idx₀)
        rw [← htr_closed.closure_eq, mem_closure_iff_nhds]
        intro U hU
        have hpre := (OnePoint.continuous_coe.tendsto ((boxList ℓ).get idx₀ : ℂ)).eventually hU
        obtain ⟨δ, hδpos, hδ⟩ := Metric.eventually_nhds_iff.1 hpre
        obtain ⟨N, hN⟩ := exists_nat_gt (r₀ / δ)
        obtain ⟨j, hjN, hjidx⟩ := hinf N
        refine ⟨z_j j, ?_, hz_tr j⟩
        have hval_eq : z_j j = pt (value (z_j j)) := by
          cases hzj : z_j j with
          | infty => exact absurd hzj (hz_ne j)
          | coe w => rfl
        rw [hval_eq]
        refine hδ ?_
        have hle := hz_ball j
        rw [hjidx] at hle
        rw [Complex.dist_eq]
        refine lt_of_le_of_lt hle ?_
        rw [div_lt_iff₀ (by positivity)]
        have : r₀ / δ < (j : ℝ) + 2 := lt_of_lt_of_le hN (by exact_mod_cast le_trans hjN (Nat.le_add_right j 2))
        have := (div_lt_iff₀ hδpos).1 this
        linarith
      have ht := MeasureTheory.tendsto_measure_iInter_atTop (fun j => (hA_m j).nullMeasurableSet)
        hA_anti ⟨0, measure_ne_top _ _⟩
      rwa [hnull] at ht
    have hsum_tend : Tendsto (fun j : ℕ => ∑ ℓ ∈ Λ, (chordal k w (E ℓ \ N6_3Box.Miss (Lbox ℓ (r₀ / ((j : ℝ) + 2))))).toReal)
        atTop (𝓝 0) := by
      have h0 : (0 : ℝ) = ∑ _ℓ ∈ Λ, (0 : ℝ) := by simp
      rw [h0]
      refine tendsto_finset_sum Λ fun ℓ hℓ => ?_
      have h := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp (hdec ℓ hℓ)
      simpa using h
    obtain ⟨j, hj⟩ := (hsum_tend.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / (2 * ((m : ℝ) + 1))))).exists
    exact ⟨r₀ / ((j : ℝ) + 2), ⟨div_pos hr₀_pos (by positivity),
      div_lt_self hr₀_pos (by linarith : (1 : ℝ) < (j : ℝ) + 2)⟩, hj⟩
  choose r_seq hr_mem hr_err using hrm_ex
  -- For each `m : ℕ`, choose `N_m : ℕ` so that for all `n ≥ N_m`:
  --   (a) for all `ℓ ∈ Λ`, `(Lbox ℓ (r_seq m)).comparison w (wTil ℓ n) (δ_m)` with `Λ.card * C * δ_m < 1 / (2 * (m + 1))`
  --   (b) for distinct `x₁, x₂ ∈ S_nz`, `dScale (some x₁) n * x₁ ≠ dScale (some x₂) n * x₂`
  --   (c) for every `x ∈ S_nz` (`some x ∈ Λ`), `realPt (dScale (some x) n * x) ∈ (Lbox none (r_seq m)).union`!
  let δ_seq : ℕ → ℝ := fun m => min (1 / 4) (1 / (4 * ((Λ.card : ℝ) + 1) * C * ((m : ℝ) + 1)))
  have hδ_pos : ∀ m, 0 < δ_seq m := fun m => lt_min (by norm_num) (by positivity)
  have hδ_le : ∀ m, δ_seq m ≤ 1 / 4 := fun m => min_le_left _ _
  have hNm_ex : ∀ m : ℕ, ∃ N₀ : ℕ, ∀ n ≥ N₀,
      (∀ ℓ ∈ Λ, (Lbox ℓ (r_seq m)).comparison w (wTil ℓ n) (δ_seq m)) ∧
      (∀ x₁ x₂ : ℝ, some x₁ ∈ Λ → some x₂ ∈ Λ → x₁ ≠ x₂ →
        (dScale (some x₁) n : ℝ) * x₁ ≠ (dScale (some x₂) n : ℝ) * x₂) ∧
      (∀ x : ℝ, some x ∈ Λ → realPt ((dScale (some x) n : ℝ) * x) ∈ (Lbox none (r_seq m)).union) := by
    intro m
    have hev1 : ∀ᶠ n in atTop, ∀ ℓ ∈ Λ, (Lbox ℓ (r_seq m)).comparison w (wTil ℓ n) (δ_seq m) :=
      Filter.eventually_all_finset Λ |>.2 fun ℓ hℓ => hLbox_comp ℓ hℓ (r_seq m) (hr_mem m) (δ_seq m) (hδ_pos m) (hδ_le m)
    have hev2 : ∀ᶠ n in atTop, ∀ x₁ x₂ : ℝ, some x₁ ∈ Λ → some x₂ ∈ Λ → x₁ ≠ x₂ →
        (dScale (some x₁) n : ℝ) * x₁ ≠ (dScale (some x₂) n : ℝ) * x₂ := by
      have hper : ∀ p : (Option ℝ × Option ℝ), p ∈ Λ ×ˢ Λ →
          ∀ᶠ n in atTop, ∀ x₁ x₂, p.1 = some x₁ → p.2 = some x₂ → x₁ ≠ x₂ →
            (dScale (some x₁) n : ℝ) * x₁ ≠ (dScale (some x₂) n : ℝ) * x₂ := fun p _ => by
        cases h1 : p.1 with
        | none => exact Eventually.of_forall fun _ _ _ h => Option.noConfusion h
        | some x₁ =>
          cases h2 : p.2 with
          | none => exact Eventually.of_forall fun _ _ _ _ h => Option.noConfusion h
          | some x₂ =>
            by_cases hne : x₁ = x₂
            · exact Eventually.of_forall fun _ _ _ h1' h2' h => by
                cases Option.some.inj h1'; cases Option.some.inj h2'; exact absurd hne h
            · have ht : Tendsto (fun n => (dScale (some x₁) n : ℝ) * x₁ - (dScale (some x₂) n : ℝ) * x₂)
                  atTop (𝓝 (1 * x₁ - 1 * x₂)) :=
                ((hdScale_lim (some x₁)).mul_const x₁).sub ((hdScale_lim (some x₂)).mul_const x₂)
              have hne0 : (1 : ℝ) * x₁ - 1 * x₂ ≠ 0 := by simp [sub_ne_zero, hne]
              refine (ht.eventually_ne hne0).mono fun n hn x₁' x₂' h1' h2' _ => ?_
              cases Option.some.inj h1'; cases Option.some.inj h2'
              exact sub_ne_zero.1 hn
      refine ((Filter.eventually_all_finset (Λ ×ˢ Λ)).2 hper).mono fun n hn x₁ x₂ h1 h2 hne =>
        hn (some x₁, some x₂) (Finset.mem_product.2 ⟨h1, h2⟩) x₁ x₂ rfl rfl hne
    have hev3 : ∀ᶠ n in atTop, ∀ x : ℝ, some x ∈ Λ →
        realPt ((dScale (some x) n : ℝ) * x) ∈ (Lbox none (r_seq m)).union := by
      have hper : ∀ ℓ ∈ Λ, ∀ᶠ n in atTop, ∀ x : ℝ, ℓ = some x →
          realPt ((dScale (some x) n : ℝ) * x) ∈ (Lbox none (r_seq m)).union := fun ℓ hℓ => by
        cases ℓ with
        | none => exact Eventually.of_forall fun _ _ h => Option.noConfusion h
        | some x =>
          have hxS : x ∈ S_nz := by simpa [Λ] using hℓ
          obtain ⟨idx, hidx⟩ := List.mem_iff_get.1 (Finset.mem_toList.2 hxS : x ∈ boxList none)
          have ht : Tendsto (fun n => |(dScale (some x) n : ℝ) * x - x|) atTop (𝓝 |1 * x - x|) :=
            (((hdScale_lim (some x)).mul_const x).sub_const x).abs
          simp only [one_mul, sub_self, abs_zero] at ht
          refine (ht.eventually (Iic_mem_nhds (hr_mem m).1)).mono fun n hn x' hx' => ?_
          cases Option.some.inj hx'
          refine ⟨N9_8.realPt_mem_closure_half _, OnePoint.coe_ne_infty _, idx, ?_⟩
          simpa [Lbox, boxesOfList, hidx, value, realPt, pt, Complex.norm_real] using hn
      refine ((Filter.eventually_all_finset Λ).2 hper).mono fun n hn x hx => hn (some x) hx x rfl
    exact eventually_atTop.1 (hev1.and (hev2.and hev3))
  choose N_raw hN_raw using hNm_ex
  -- Make `N_seq` strictly increasing so diagonalization `m(n) → ∞` is clean!
  let N_seq : ℕ → ℕ := Nat.rec (N_raw 0) fun m prev => max (prev + 1) (N_raw (m + 1))
  have hN_mono : StrictMono N_seq := strictMono_nat_of_lt_succ fun m =>
    lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hN_ge : ∀ m, N_raw m ≤ N_seq m := fun m => by
    cases m with | zero => exact le_rfl | succ m => exact le_max_right _ _
  -- Diagonal index `mOf n`: largest `m` with `N_seq m ≤ n` (or `0` for `n < N_seq 0`)!
  let mOf : ℕ → ℕ := fun n => if h : N_seq 0 ≤ n then (Finset.range (n + 1)).sup (fun m => if N_seq m ≤ n then m else 0) else 0
  have hmOf_le : ∀ n, N_seq 0 ≤ n → N_seq (mOf n) ≤ n := fun n hn => by
    simp only [mOf, hn, ↓reduceDIte]
    -- The sup of a finite set of `m` satisfying `N_seq m ≤ n` (with `0` in it) also satisfies `N_seq _ ≤ n`!
    have hsup : ∀ s : Finset ℕ, (∀ m ∈ s, (if N_seq m ≤ n then m else 0) ≤ n → N_seq (if N_seq m ≤ n then m else 0) ≤ n) →
        N_seq (s.sup fun m => if N_seq m ≤ n then m else 0) ≤ n := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => simpa using hn
      | insert a s ha ih =>
        rw [Finset.sup_insert]
        rcases le_total (if N_seq a ≤ n then a else 0) (s.sup fun m => if N_seq m ≤ n then m else 0) with h | h
        · rw [sup_eq_right.2 h]
          exact ih fun m hm => hs m (Finset.mem_insert_of_mem hm)
        · rw [sup_eq_left.2 h]
          split_ifs with hna
          · exact hna
          · exact hn
    exact hsup _ fun m _ _ => by split_ifs with hnm; exact hnm; exact hn
  have hmOf_ge : ∀ m n, N_seq m ≤ n → m ≤ mOf n := fun m n hmn => by
    have h0 : N_seq 0 ≤ n := (hN_mono.monotone (Nat.zero_le m)).trans hmn
    simp only [mOf, h0, ↓reduceDIte]
    have hmlt : m < n + 1 := Nat.lt_succ_of_le ((hN_mono.id_le m).trans hmn)
    have hle := Finset.le_sup (f := fun j => if N_seq j ≤ n then j else 0) (Finset.mem_range.2 hmlt)
    simpa only [hmn, ↓reduceIte] using hle
  -- Now build the matched sub-coupling `J_match n` for every `n`!
  obtain ⟨G_w, hGw_m, hGw_map, hGw_ae⟩ := N4_5ObservableMean.exists_stage_reader hk hm.1
  choose G_til hGtil_m hGtil_map hGtil_ae using fun (ℓ : Option ℝ) (n : ℕ) =>
    N4_5ObservableMean.exists_stage_reader hk (hwTil_ready ℓ n)
  let Φ : Option ℝ → ℕ → Curve → Stage × Stage := fun ℓ n c =>
    (G_w c, N61_1.sdil ((dScale ℓ n)⁻¹ ^ 2) (G_til ℓ n c))
  have hΦ_m : ∀ ℓ n, Measurable (Φ ℓ n) := fun ℓ n =>
    hGw_m.prodMk ((N61_1.measurable_sdil (pow_ne_zero 2 (inv_ne_zero (hdScale_pos ℓ n).ne'))).comp (hGtil_m ℓ n))
  let subC : Option ℝ → ℕ → Measure Curve := fun ℓ n =>
    let A := E ℓ ∩ N6_3Box.Miss (Lbox ℓ (r_seq (mOf n)))
    infMeasure ((chordal k w).restrict A) ((chordal k (wTil ℓ n)).restrict A)
  let J_match : ℕ → Measure (Stage × Stage) := fun n =>
    if N_seq 0 ≤ n then ∑ ℓ ∈ Λ, (subC ℓ n).map (Φ ℓ n) else 0
  -- Verify:
  --   (1) `(J_match n).map Prod.fst ≤ stageLaw k w`
  --   (2) `(J_match n).map Prod.snd ≤ stageLaw k (v n)`
  --   (3) `J_match n {p | ¬ Align (ε n) p.1 p.2} = 0`
  --   (4) `1 - J_match n univ → 0`!
  have hJ1 : ∀ n, (J_match n).map Prod.fst ≤ stageLaw k w := fun n => by
    dsimp only [J_match]; split_ifs with hn
    swap; · simp
    rw [Measure.map_finset_sum]
    have hdisj_fst : (Λ : Set (Option ℝ)).PairwiseDisjoint (fun ℓ => Stage.path ⁻¹' E ℓ) :=
      fun ℓ₁ h1 ℓ₂ h2 hne => (hE_disj h1 h2 hne).preimage Stage.path
    have hmeas_fst : ∀ ℓ ∈ Λ, MeasurableSet {a : Stage | Curve.ofRaw (PathMeasurable.raw a) ∈ E ℓ} :=
      fun ℓ _ => (hE_meas ℓ).preimage PathMeasurable.measurable_path'
    refine sum_le_of_pairwise_disjoint hmeas_fst
      (fun ℓ₁ h1 ℓ₂ h2 hne => (hE_disj h1 h2 hne).preimage _) fun ℓ hℓ => ?_
    rw [Measure.map_map measurable_fst (hΦ_m ℓ n)]
    show (subC ℓ n).map G_w ≤ (stageLaw k w).restrict {a | Curve.ofRaw (PathMeasurable.raw a) ∈ E ℓ}
    have hle1 : subC ℓ n ≤ (chordal k w).restrict (E ℓ) :=
      infMeasure_le_left.trans (Measure.restrict_mono inter_subset_left le_rfl)
    calc (subC ℓ n).map G_w
        ≤ ((chordal k w).restrict (E ℓ)).map G_w := Measure.map_mono hle1 hGw_m
      _ ≤ (stageLaw k w).restrict {a | Curve.ofRaw (PathMeasurable.raw a) ∈ E ℓ} := by
          intro S hS
          rw [Measure.map_apply hGw_m hS, Measure.restrict_apply (hGw_m hS),
              Measure.restrict_apply hS, ← hGw_map, Measure.map_apply hGw_m (hS.inter (hmeas_fst ℓ hℓ))]
          refine measure_mono_ae ?_
          filter_upwards [hGw_ae] with c hc ⟨hSc, hcE⟩
          refine ⟨hSc, ?_⟩
          have hraw := PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hc.2.2.1)
          rwa [← hraw, hc.1]
  have hJ2 : ∀ n, (J_match n).map Prod.snd ≤ stageLaw k (v n) := fun n => by
    dsimp only [J_match]; split_ifs with hn
    swap; · simp
    have hspec := hN_raw (mOf n) n ((hN_ge (mOf n)).trans (hmOf_le n hn))
    rw [Measure.map_finset_sum]
    -- Disjoint target sets `B_snd n ℓ` in `Stage`!
    let B_snd : Option ℝ → Set Stage := fun ℓ => match ℓ with
      | none => {b : Stage | ∀ x : ℝ, some x ∈ Λ →
          realPt ((dScale (some x) n : ℝ) * x) ∉ (Curve.ofRaw (PathMeasurable.raw b)).trace}
      | some x => {b : Stage | (Curve.ofRaw (PathMeasurable.raw b)).finish =
          realPt ((dScale (some x) n : ℝ) * x)}
    have hBm : ∀ ℓ ∈ Λ, MeasurableSet (B_snd ℓ) := fun ℓ _ => by
      cases ℓ with
      | none =>
        have : B_snd none = ⋂ ℓ' ∈ Λ, match ℓ' with
            | none => univ
            | some x => {b : Stage | Disjoint (Curve.ofRaw (PathMeasurable.raw b)).trace
                {realPt ((dScale (some x) n : ℝ) * x)}} := by
          ext b; simp only [B_snd, mem_setOf_eq, mem_iInter, Set.disjoint_singleton_right]
          constructor
          · intro h ℓ' hℓ'; cases ℓ' with | none => trivial | some x => exact h x hℓ'
          · intro h x hx; exact h (some x) hx
        rw [this]
        refine Finset.measurableSet_biInter Λ fun ℓ' _ => ?_
        cases ℓ' with
        | none => exact MeasurableSet.univ
        | some x => exact (N4_1.measurableSet_disjoint_trace isCompact_singleton).preimage PathMeasurable.measurable_path'
      | some x =>
        exact measurableSet_eq_fun ((N1_1.measurable_run 1).comp PathMeasurable.measurable_path') measurable_const
    have hBdisj : (Λ : Set (Option ℝ)).PairwiseDisjoint B_snd := by
      intro ℓ₁ h1 ℓ₂ h2 hne
      rw [Function.onFun, Set.disjoint_left]
      intro b hb1 hb2
      cases ℓ₁ with
      | none =>
        cases ℓ₂ with
        | none => exact hne rfl
        | some x₂ => exact hb1 x₂ h2 ⟨1, unitInterval.one_mem, hb2⟩
      | some x₁ =>
        cases ℓ₂ with
        | none => exact hb2 x₁ h1 ⟨1, unitInterval.one_mem, hb1⟩
        | some x₂ =>
          have hEq := hb1.symm.trans hb2
          exact hspec.2.1 x₁ x₂ h1 h2 (fun h => hne (congrArg some h))
            (Complex.ofReal_injective (OnePoint.coe_injective hEq))
    refine sum_le_of_pairwise_disjoint hBm hBdisj fun ℓ hℓ => ?_
    rw [Measure.map_map measurable_snd (hΦ_m ℓ n)]
    have hc_ne : (dScale ℓ n)⁻¹ ^ 2 ≠ 0 := pow_ne_zero 2 (inv_ne_zero (hdScale_pos ℓ n).ne')
    have hsdil_m : Measurable (N61_1.sdil ((dScale ℓ n)⁻¹ ^ 2)) := N61_1.measurable_sdil hc_ne
    have hpush : (chordal k (wTil ℓ n)).map (N61_1.sdil ((dScale ℓ n)⁻¹ ^ 2) ∘ G_til ℓ n) = stageLaw k (v n) := by
      rw [← Measure.map_map hsdil_m (hGtil_m ℓ n), hGtil_map ℓ n,
          map_sdil_inv_sq_stageLaw hk.1 (hwTil_ready ℓ n).1 (hdScale_pos ℓ n)]
      -- `N61_1.wdil d (N61_1.wdil d⁻¹ (v n)) = v n`!
      have hwdil_inv : N61_1.wdil (dScale ℓ n : ℝ) (wTil ℓ n) = v n := by
        cases hvn : v n with
        | mk L R =>
          simp only [wTil, N61_1.wdil, List.map_map, hvn]
          have hd0 : (dScale ℓ n : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 (hdScale_pos ℓ n).ne'
          congr 1 <;> refine List.map_id'' (fun p => ?_) _ <;>
            simp [Function.comp_def, mul_inv_cancel_left₀ hd0]
      rw [hwdil_inv]
    have hle2 : subC ℓ n ≤ (chordal k (wTil ℓ n)).restrict (E ℓ ∩ N6_3Box.Miss (Lbox ℓ (r_seq (mOf n)))) :=
      infMeasure_le_right
    calc (subC ℓ n).map (N61_1.sdil ((dScale ℓ n)⁻¹ ^ 2) ∘ G_til ℓ n)
        ≤ ((chordal k (wTil ℓ n)).restrict (E ℓ ∩ N6_3Box.Miss (Lbox ℓ (r_seq (mOf n))))).map
            (N61_1.sdil ((dScale ℓ n)⁻¹ ^ 2) ∘ G_til ℓ n) := Measure.map_mono hle2 (hsdil_m.comp (hGtil_m ℓ n))
      _ ≤ (stageLaw k (v n)).restrict (B_snd ℓ) := by
          intro S hS
          rw [Measure.map_apply (hsdil_m.comp (hGtil_m ℓ n)) hS,
              Measure.restrict_apply ((hsdil_m.comp (hGtil_m ℓ n)) hS),
              Measure.restrict_apply hS, ← hpush,
              Measure.map_apply (hsdil_m.comp (hGtil_m ℓ n)) (hS.inter (hBm ℓ hℓ))]
          refine measure_mono_ae ?_
          filter_upwards [hGtil_ae ℓ n] with c hc ⟨hSc, hcE, hcMiss⟩
          refine ⟨hSc, ?_⟩
          set b₀ := G_til ℓ n c
          set b := N61_1.sdil ((dScale ℓ n)⁻¹ ^ 2) b₀
          have hgen_b : b.generated := N61_1.generated_sdil hc_ne hc.2.2.1
          have hraw_b : Curve.ofRaw (PathMeasurable.raw b) = b.path :=
            (PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hgen_b)).symm
          have hpath_b : b.path = c.map (dilation (dScale ℓ n : ℝ)) := by
            have h1 := N61_1.path_sdil hc_ne hc.2.2.1
            rw [inv_sqrt_inv_sq (hdScale_pos ℓ n), hc.1] at h1
            exact h1
          rw [hraw_b, hpath_b]
          cases ℓ with
          | none =>
            intro x hx hmem
            have hd1 : (dScale none n : ℝ) = 1 := rfl
            have hdil_id : dilation (1 : ℝ) = id := by
              funext z; cases z with | infty => rfl | coe w => simp [dilation]
            have hmap_id : b.path.map id = b.path := by
              have h1 : b.path = Curve.ofRaw b.path.rep := (N17_2Chart.ofRaw_rep b.path).symm
              conv_lhs => rw [h1]
              rw [N17_2Chart.map_ofRaw isCompact_univ (fun _ => Set.mem_univ _) continuous_id.continuousOn]
              exact N17_2Chart.ofRaw_rep b.path
            rw [hd1, hdil_id, hmap_id] at hmem
            exact Set.disjoint_left.1 hcMiss hmem (hspec.2.2 x hx)
          | some x =>
            -- `(c.map (dilation d)).finish = dilation d c.finish = dilation d (realPt x) = realPt (d * x)`!
            have hfin : (c.map (dilation (dScale (some x) n : ℝ))).finish =
                dilation (dScale (some x) n : ℝ) c.finish := by
              rw [N61_1.map_eq_ofRaw (N61_1.continuous_dilation (NNReal.coe_ne_zero.2 (hdScale_pos (some x) n).ne')),
                  N4_3Rep.finish_ofRaw]
              change dilation (dScale (some x) n : ℝ) (c.rep 1) = _
              rw [← N61_1.run_of_mem unitInterval.one_mem]; rfl
            rw [hfin, hcE, dilation_realPt]
  have hJalign : ∀ n, J_match n {p : Stage × Stage | ¬ AlignAt w (v n) (ε n) p.1 p.2} = 0 := fun n => by
    dsimp only [J_match]; split_ifs with hn
    swap; · simp
    refine le_antisymm ?_ (zero_le _)
    have hsub_add : ∀ s : Finset (Option ℝ), ∀ μ : Option ℝ → Measure (Stage × Stage), ∀ S : Set (Stage × Stage),
        (∑ ℓ ∈ s, μ ℓ) S ≤ ∑ ℓ ∈ s, μ ℓ S := by
      intro s μ S
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Measure.add_apply]
        exact add_le_add_left ih _
    refine (hsub_add Λ _ _).trans ?_
    rw [Finset.sum_eq_zero]
    intro ℓ hℓ
    refine le_antisymm ((Measure.le_map_apply (hΦ_m ℓ n).aemeasurable _).trans ?_) (zero_le _)
    have hae1 : ∀ᵐ c ∂subC ℓ n, (G_w c).path = c ∧ (G_w c).toDrive.frozen w ∧ (G_w c).generated ∧
        N2_8.SimpleStage (G_w c) ∧ (G_w c).W 0 = 0 :=
      Measure.ae_mono (infMeasure_le_left.trans Measure.restrict_le_self)
        (hGw_ae.mono fun c hc => ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1⟩)
    have hae2 : ∀ᵐ c ∂subC ℓ n, (G_til ℓ n c).path = c ∧ (G_til ℓ n c).toDrive.frozen (wTil ℓ n) ∧
        (G_til ℓ n c).generated ∧ N2_8.SimpleStage (G_til ℓ n c) ∧ (G_til ℓ n c).W 0 = 0 :=
      Measure.ae_mono (infMeasure_le_right.trans Measure.restrict_le_self)
        ((hGtil_ae ℓ n).mono fun c hc => ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1⟩)
    have haeE : ∀ᵐ c ∂subC ℓ n, c ∈ E ℓ :=
      Measure.ae_mono infMeasure_le_left (ae_restrict_mem ((hE_meas ℓ).inter (N6_3Box.measurableSet_miss _)) |>.mono fun _ h => h.1)
    have hgood : ∀ᵐ c ∂subC ℓ n, AlignAt w (v n) (ε n) (Φ ℓ n c).1 (Φ ℓ n c).2 := by
      filter_upwards [hae1, hae2, haeE] with c h1 h2 hcE
      obtain ⟨hl0, hηW0⟩ := align_of_same_path_sdil_explicit h1.2.2.1 h2.2.2.1 h1.2.2.2.1 h2.2.2.2.1
        h1.2.1.1 h2.2.1.1 h1.2.2.2.2 h2.2.2.2.2 (h1.1.trans h2.1.symm) (hdScale_pos ℓ n)
      exact ⟨dScale ℓ n, hdScale_pos ℓ n, hε_ge ℓ hℓ n, by
        cases ℓ with
        | none => left; rfl
        | some x =>
          right
          have hxS : x ∈ S_nz := by simpa [Λ] using hℓ
          obtain ⟨hmem_x, hx0⟩ := (hmem_S_nz x).1 hxS
          obtain ⟨s₀, i₀, hpos0⟩ : ∃ s₀ i₀, position w s₀ i₀ = x := by
            rcases hmem_x with ⟨i, hi⟩ | ⟨j, hj⟩
            · exact ⟨.left, i.1, by simpa [position, Word.xL, Word.atSide, Side.select, List.get_eq_getElem,
                List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.2] using hi⟩
            · exact ⟨.right, j.1, by simpa [position, Word.xR, Word.atSide, Side.select, List.get_eq_getElem,
                List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j.2] using hj⟩
          refine ⟨s₀, i₀, hpos0.symm ▸ hx0, ?_⟩
          have hcoord := hd_coord ⟨some x, hℓ⟩ x rfl n s₀ i₀ hpos0
          have h1 : (dScale (some x) n : ℝ) * position w s₀ i₀ = position (v n) s₀ i₀ := by
            simpa [dScale, hℓ, hpos0] using hcoord.symm
          exact eq_div_of_mul_eq (hpos0.symm ▸ hx0) h1,
        hl0, hηW0, fun s' i hpos0 hfin => by
        rw [show (Φ ℓ n c).1 = G_w c from rfl, h1.1] at hfin
        cases ℓ with
        | none =>
          exfalso
          have hmem_Snz : position w s' i ∈ S_nz := (hmem_S_nz _).2 ⟨by
            have hilt : i < (w.atSide s').length := by
              by_contra h; unfold position at hpos0
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.1 h)] at hpos0; exact hpos0 rfl
            cases s'
            · left; exact ⟨⟨i, hilt⟩, by simpa [position, Word.xL, Word.atSide, Side.select, List.get_eq_getElem,
                List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hilt] using rfl⟩
            · right; exact ⟨⟨i, hilt⟩, by simpa [position, Word.xR, Word.atSide, Side.select, List.get_eq_getElem,
                List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hilt] using rfl⟩, hpos0⟩
          exact hcE _ hmem_Snz ⟨1, unitInterval.one_mem, hfin⟩
        | some x =>
          have hxeq : x = position w s' i :=
            Complex.ofReal_injective (OnePoint.coe_injective (hcE.symm.trans hfin))
          subst hxeq
          simpa [dScale, hℓ] using hd_coord ⟨some (position w s' i), hℓ⟩ (position w s' i) rfl n s' i rfl⟩
    exact (ae_iff.1 hgood).le
  -- Bound `1 - J_match n univ → 0` using `n6_1` and `N6_3Box.stopped_restrict`!
  have hrem_lim : Tendsto (fun n => 1 - J_match n univ) atTop (𝓝 0) := by
    rw [ENNReal.tendsto_nhds_zero]
    intro η hη
    obtain ⟨m, hm_lt⟩ : ∃ m : ℕ, ENNReal.ofReal (1 / ((m : ℝ) + 1)) ≤ η := by
      by_cases htop : η = ⊤
      · subst htop; exact ⟨0, le_top⟩
      · obtain ⟨m, hm⟩ := exists_nat_one_div_lt (ENNReal.toReal_pos hη.ne' htop)
        refine ⟨m, ?_⟩
        rw [← ENNReal.ofReal_toReal htop]
        exact ENNReal.ofReal_le_ofReal hm.le
    rw [eventually_atTop]
    refine ⟨N_seq m, fun n hn => ?_⟩
    have hn0 : N_seq 0 ≤ n := (hN_mono.monotone (Nat.zero_le m)).trans hn
    have hm_le : m ≤ mOf n := hmOf_ge m n hn
    set m' := mOf n
    have hspec := hN_raw m' n ((hN_ge m').trans (hmOf_le n hn0))
    -- Compute `(J_match n univ).toReal = ∑ ℓ ∈ Λ, (subC ℓ n univ).toReal`!
    have hJ_univ : J_match n univ = ∑ ℓ ∈ Λ, subC ℓ n univ := by
      simp only [J_match, hn0, ↓reduceDIte, Measure.finset_sum_apply _ MeasurableSet.univ]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      rw [Measure.map_apply (hΦ_m ℓ n) MeasurableSet.univ, preimage_univ]
    have hJ_le_one : J_match n univ ≤ 1 := by
      have := hJ1 n MeasurableSet.univ
      rwa [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ, measure_univ] at this
    -- For each `ℓ ∈ Λ`, apply `sub_infMeasure_univ_le_tv` + `N6_3Box.stopped_restrict` + `h61`!
    have hper_ℓ : ∀ ℓ ∈ Λ,
        (chordal k w (E ℓ ∩ N6_3Box.Miss (Lbox ℓ (r_seq m')))).toReal - (subC ℓ n univ).toReal ≤
        C * δ_seq m' := fun ℓ hℓ => by
      set L := Lbox ℓ (r_seq m')
      set A := E ℓ ∩ N6_3Box.Miss L
      have hAm : MeasurableSet A := (hE_meas ℓ).inter (N6_3Box.measurableSet_miss L)
      have h1 := sub_infMeasure_univ_le_tv (μ := (chordal k w).restrict A) (ν := (chordal k (wTil ℓ n)).restrict A)
      have h2 : tv ((chordal k w).restrict A) ((chordal k (wTil ℓ n)).restrict A) ≤
          tv (L.stopped k w) (L.stopped k (wTil ℓ n)) := by
        have hEq1 : (chordal k w).restrict A = ((L.stopped k w).restrict (N6_3Box.Miss L)).restrict (E ℓ) := by
          rw [N6_3Box.stopped_restrict, Measure.restrict_restrict (hE_meas ℓ)]
        have hEq2 : (chordal k (wTil ℓ n)).restrict A = ((L.stopped k (wTil ℓ n)).restrict (N6_3Box.Miss L)).restrict (E ℓ) := by
          rw [N6_3Box.stopped_restrict, Measure.restrict_restrict (hE_meas ℓ)]
        rw [hEq1, hEq2]
        exact (tv_restrict_le (hE_meas ℓ)).trans (tv_restrict_le (N6_3Box.measurableSet_miss L))
      have h3 : tv (L.stopped k w) (L.stopped k (wTil ℓ n)) ≤ C * δ_seq m' :=
        h61 L w (wTil ℓ n) (δ_seq m') (hspec.1 ℓ hℓ) hw_lim (hwTil_lim ℓ n)
      have hu : ((chordal k w).restrict A univ).toReal = (chordal k w A).toReal := by
        rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
      exact (hu ▸ h1).trans (h2.trans h3)
    -- Sum over `ℓ ∈ Λ` and combine with `∑ ℓ ∈ Λ, chordal k w (E ℓ) = 1`!
    have hsum_E : (∑ ℓ ∈ Λ, (chordal k w (E ℓ)).toReal) = 1 := by
      have hbi : chordal k w (⋃ ℓ ∈ Λ, E ℓ) = 1 := by
        refine le_antisymm (measure_mono (subset_univ _) |>.trans_eq measure_univ) ?_
        rw [← measure_univ (μ := chordal k w)]
        refine measure_mono_ae ?_
        filter_upwards [hE_cover] with c ⟨ℓ, hℓ, hc⟩ _
        exact mem_biUnion hℓ hc
      rw [measure_biUnion_finset hE_disj (fun ℓ _ => hE_meas ℓ)] at hbi
      have := congrArg ENNReal.toReal hbi
      rw [ENNReal.toReal_sum (fun ℓ _ => measure_ne_top _ _), ENNReal.toReal_one] at this
      exact this
    have hsum_split : ∀ ℓ ∈ Λ, (chordal k w (E ℓ)).toReal =
        (chordal k w (E ℓ ∩ N6_3Box.Miss (Lbox ℓ (r_seq m')))).toReal +
        (chordal k w (E ℓ \ N6_3Box.Miss (Lbox ℓ (r_seq m')))).toReal := fun ℓ _ => by
      have hadd := measure_inter_add_diff (E ℓ) (N6_3Box.measurableSet_miss (Lbox ℓ (r_seq m'))) (μ := chordal k w)
      have := congrArg ENNReal.toReal hadd
      rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at this
      exact this.symm
    have hreal_bound : 1 - (J_match n univ).toReal ≤ 1 / ((m : ℝ) + 1) := by
      have hJu : (J_match n univ).toReal = ∑ ℓ ∈ Λ, (subC ℓ n univ).toReal := by
        rw [hJ_univ, ENNReal.toReal_sum fun ℓ _ => measure_ne_top _ _]
      rw [hJu, ← hsum_E, ← Finset.sum_sub_distrib]
      have hle_sum : (∑ ℓ ∈ Λ, ((chordal k w (E ℓ)).toReal - (subC ℓ n univ).toReal)) ≤
          (∑ ℓ ∈ Λ, (chordal k w (E ℓ \ N6_3Box.Miss (Lbox ℓ (r_seq m')))).toReal) +
          (Λ.card : ℝ) * (C * δ_seq m') := by
        rw [← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun ℓ hℓ => ?_
        linarith [hsum_split ℓ hℓ, hper_ℓ ℓ hℓ]
      have h1 := hr_err m'
      have h2 : (Λ.card : ℝ) * (C * δ_seq m') ≤ 1 / (2 * ((m' : ℝ) + 1)) := by
        have hδm : δ_seq m' ≤ 1 / (4 * ((Λ.card : ℝ) + 1) * C * ((m' : ℝ) + 1)) := min_le_right _ _
        calc (Λ.card : ℝ) * (C * δ_seq m')
            ≤ ((Λ.card : ℝ) + 1) * (C * (1 / (4 * ((Λ.card : ℝ) + 1) * C * ((m' : ℝ) + 1)))) := by
              have hC0 : 0 ≤ C := hCpos.le
              have hδ0 : 0 ≤ δ_seq m' := (hδ_pos m').le
              have hL0 : (0 : ℝ) ≤ Λ.card := Nat.cast_nonneg _
              nlinarith [mul_le_mul_of_nonneg_left hδm hC0]
          _ = 1 / (4 * ((m' : ℝ) + 1)) := by
              field_simp [hCpos.ne', (show (Λ.card : ℝ) + 1 ≠ 0 by positivity), (show (m' : ℝ) + 1 ≠ 0 by positivity)]
          _ ≤ 1 / (2 * ((m' : ℝ) + 1)) :=
              div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
      have hm_inv : 1 / ((m' : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) (by exact_mod_cast Nat.add_le_add_right hm_le 1)
      linarith
    have heq_sub : 1 - J_match n univ = ENNReal.ofReal (1 - (J_match n univ).toReal) := by
      rw [ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_one,
          ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hJ_le_one)]
    rw [heq_sub]
    exact (ENNReal.ofReal_le_ofReal hreal_bound).trans hm_lt
  choose J hJc _ hJerr using fun n => exists_coupling_extending (hJ1 n) (hJ2 n)
  refine ⟨J, ε, hJc, hε_lim, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrem_lim
    (fun _ => zero_le _) (fun n => hJerr n {p | AlignAt w (v n) (ε n) p.1 p.2} (by simpa using hJalign n))

/-- **Clause 1 of `IGBlueprint.n8_1` (100% STRICT!)**:
For `ordinary k`, `Moving w v`, and `AllowedSplits k w v`, there exist couplings `J n` of
`stageLaw k w` and `stageLaw k (v n)` and `ε n → 0` such that `Align (ε n) p.1 p.2` holds with
probability tending to `1`! -/
theorem n8_1_clause1 {k : ℝ} (hk : ordinary k) {w : Word} {v : ℕ → Word}
    (hm : Moving w v) (has : AllowedSplits k w v) :
    ∃ (J : ℕ → Measure (Stage × Stage)) (ε : ℕ → ℝ),
      JoinedStages k w v J ∧ Tendsto ε atTop (𝓝 0) ∧
      HighProb J (fun n p => Align (ε n) p.1 p.2) := by
  obtain ⟨J, ε, hJ, hε, hHP⟩ := n8_1_clause1_aligned hk hm has
  exact ⟨J, ε, hJ, hε, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hHP
    (fun _ => zero_le _) (fun n => measure_mono fun p hp h => hp h.toAlign)⟩

end IGBlueprint.Lib.N8_1StageAlign
