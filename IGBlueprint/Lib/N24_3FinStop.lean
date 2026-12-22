import IGBlueprint.Lib.N22_1FinCons
import IGBlueprint.Lib.N22_1FinGreenB
import IGBlueprint.Lib.N24_3FinTilt

/-! # Node 24.3: stops, histories, and Green forms along an increasing sequence of domains

`green_exhaust`: the Green form is continuous along increasing domains. `stop_min`: the minimum of
a time and the exit time is a stop. `min_read`: the minimum of a stop and `t` is read from the
history at `t`. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace
open scoped Real ENNReal RealInnerProductSpace Classical

namespace IGBlueprint.Lib.N24_3Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin LQGMetric QuantumZipper QuantumZipper.K3 LQGMetric.MarkovZB LQGMetric.MarkovNorm

/-- **The Green form is continuous along increasing domains.** -/
theorem green_exhaust {A : Opens ℂ} {An : ℕ → Opens ℂ} (hA : Anch A) (hne : ∀ n, (An n : Set ℂ).Nonempty)
    (hle : ∀ n, An n ≤ A) (hex : ∀ K, IsCompact K → K ⊆ (A : Set ℂ) → ∀ᶠ n in atTop, K ⊆ (An n : Set ℂ)) (φ : TestC) :
    Tendsto (fun n => greenCov (An n) φ φ) atTop (𝓝 (greenCov A φ φ)) := by
  have hneA : (A : Set ℂ).Nonempty := (hne 0).mono (hle 0)
  have hAn : ∀ n, Anch (An n) := fun n => hA.mono (hle n)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨g,hg⟩ := exists_grad_approx hA (rz A φ) (Real.sqrt_pos.2 hε)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hex _ g.2.2.1 g.2.2.2)
  refine ⟨N,fun n hn => ?_⟩
  have h1 := gc_mono hA hneA (hAn n) (hle n) (hne n) φ
  have hgn : g.1 ∈ zeroSpace (An n : Set ℂ) := ⟨g.2.1,g.2.2.1,hN n hn⟩
  have h2 := sq_int_le (hAn n) (hne n) φ ⟨g.1,hgn⟩
  have hE : En (An n) g.1 = En A g.1 := by rw [en_eq_grad hgn,en_eq_grad g.2]
  replace h2 : (∫ z, g.1 z*φ z)^2 ≤ greenCov (An n) φ φ*En A g.1 := by rw [← hE]; exact h2
  have h3 := inner_rz hA hneA φ g
  have h4 := gc_self hA φ
  have h5 := ngl (A := A) g
  have h6 : ‖rz A φ - gradLin A g‖^2 = ‖rz A φ‖^2 - 2*⟪rz A φ,gradLin A g⟫ + ‖gradLin A g‖^2 := norm_sub_sq_real _ _
  have h7 : ‖rz A φ - gradLin A g‖^2 < ε := by
    calc _ < (Real.sqrt ε)^2 := pow_lt_pow_left₀ hg (norm_nonneg _) two_ne_zero
      _ = ε := Real.sq_sqrt hε.le
  rw [h3,h5,← h4] at h6
  have h8 : 0 ≤ greenCov (An n) φ φ := gc_nonneg (hAn n) (hne n) φ
  have h9 : 0 ≤ En A g.1 := en_nonneg _ _
  have h10 : 2*(∫ z, g.1 z*φ z) ≤ greenCov (An n) φ φ + En A g.1 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    nlinarith [sq_nonneg (greenCov (An n) φ φ - En A g.1)]
  rw [Real.dist_eq,abs_sub_lt_iff]
  constructor <;> linarith

variable {U V : Window} {p : Seed} {J : Measure (ExitPair U)}

/-- Reading an event on almost every ray from the history. -/
theorem left_known {e : PlaneRay} (hl : Leaves V e) (s : ℝ) :
    e.exitTime V ≤ s ↔ ∃ u, (e.absolute s).η u ∉ points V := by
  constructor
  · intro h
    refine ⟨e.exitTime V,?_⟩
    show e.η (min s _) ∉ _
    rw [min_eq_right h]; exact hl.1
  · rintro ⟨u,hu⟩
    by_contra hn
    exact hu (hl.2 _ ((min_le_left s u).trans_lt (not_le.1 hn)))

def leftSet (V : Window) : Set PlaneRay := Good ∩ {e | ∃ u, e.η u ∉ points V}

theorem leftSet_meas (V : Window) : MeasurableSet (leftSet V) := by
  have hK : IsClosed (points V)ᶜ := V.isOpen.isClosed_compl
  have he : leftSet V = ⋃ n : ℕ, Good ∩ hits (points V)ᶜ (-n) n := by
    ext e
    have := nonempty_iff (K := (points V)ᶜ) (e := e)
    simp only [mem_iUnion] at this
    simp only [leftSet,mem_iUnion,mem_inter_iff,exists_and_left]
    exact and_congr_right fun _ => this
  rw [he]
  exact MeasurableSet.iUnion fun n => measurableSet_good_hits hK _ _

section
variable [IsFiniteMeasure J] (hJ : ∀ᵐ x ∂J, Adm p V x.1)
include hJ

omit [IsFiniteMeasure J] in
theorem ae_good : ∀ᵐ x ∂J, x.1 ∈ Good := hJ.mono fun _ h => h.good

/-- **The minimum of a time and the exit time is a stop.** -/
theorem stop_min (t : ℝ) : exitStop V J (fun e => min t (e.exitTime V)) := by
  have hg := ae_good hJ
  refine ⟨⟨?_,fun s => known_iff.2 ?_⟩,Eventually.of_forall fun x => min_le_right _ _⟩
  · refine ⟨fun e => min t (onGood (fun e => e.exitTime V) e),measurable_const.min (measurable_onGood (measurable_exitTime V)),?_⟩
    refine ae_map_fst hg (p := fun e => min t (e.exitTime V) = min t (onGood (fun e => e.exitTime V) e)) ?_
    filter_upwards [hg] with x hx
    rw [onGood_eq hx]
  · by_cases hts : t ≤ s
    · exact ⟨univ,MeasurableSet.univ,Eventually.of_forall fun e => ⟨fun _ => mem_univ _,fun _ => (min_le_left _ _).trans hts⟩⟩
    · refine ⟨leftSet V,leftSet_meas V,ae_map_fst hg (p := fun e => e ∈ {e : PlaneRay | min t (e.exitTime V) ≤ s} ↔ e.absolute s ∈ leftSet V) ?_⟩
      filter_upwards [hJ] with x hx
      show min t (x.1.exitTime V) ≤ s ↔ _
      rw [min_le_iff]
      simp only [hts,false_or]
      rw [left_known hx.leaves s]
      exact ⟨fun h => ⟨good_absolute hx.good _,h⟩,fun h => h.2⟩

omit [IsFiniteMeasure J] in
/-- **The minimum of a stop and `t` is read from the history at `t`.** -/
theorem min_read {τ : PlaneRay → ℝ} (hτ : exitStop V J τ) (t : ℝ) :
    ∃ g : PlaneRay → ℝ, Measurable g ∧ ∀ᵐ x ∂J, min (τ x.1) t = g (x.1.absolute t) := by
  have hg := ae_good hJ
  refine known_factor (P := J) (F := fun x : ExitPair U => x.1.absolute t) (M := fun x => min (τ x.1) t) fun B hB => ?_
  have hbor : (inferInstance : MeasurableSpace ℝ) = MeasurableSpace.generateFrom (range Iic) :=
    (BorelSpace.measurable_eq (α := ℝ)).trans (borel_eq_generateFrom_Iic ℝ)
  replace hB : MeasurableSet[MeasurableSpace.generateFrom (range Iic)] B := by rw [← hbor]; exact hB
  induction B, hB using MeasurableSpace.generateFrom_induction with
  | hC B hB _ =>
    obtain ⟨s,rfl⟩ := hB
    by_cases hts : t ≤ s
    · exact ⟨univ,MeasurableSet.univ,Eventually.of_forall fun e => ⟨fun _ => mem_univ _,fun _ => (min_le_right _ _).trans hts⟩⟩
    · obtain ⟨C,hC,h⟩ := known_iff.1 (hτ.1.2 s)
      refine ⟨onGood (fun e => e.absolute s) ⁻¹' C,measurable_onGood (measurable_absolute s) hC,?_⟩
      filter_upwards [ae_fst h,hg] with x h1 h2
      rw [mem_preimage,mem_preimage,onGood_eq (good_absolute h2 t),absolute_absolute x.1 (not_le.1 hts).le,← h1]
      show min _ _ ≤ s ↔ τ x.1 ≤ s
      rw [min_le_iff]; simp [hts]
  | empty => exact ⟨∅,MeasurableSet.empty,Eventually.of_forall fun x => by simp⟩
  | compl B _ ih =>
    obtain ⟨C,hC,h⟩ := ih
    exact ⟨Cᶜ,hC.compl,h.mono fun x hx => not_congr hx⟩
  | iUnion B _ ih =>
    choose C hC h using ih
    refine ⟨⋃ n, C n,MeasurableSet.iUnion hC,?_⟩
    filter_upwards [ae_all_iff.2 h] with x hx
    simp only [preimage_iUnion,mem_iUnion]
    exact exists_congr hx

end

/-- The record at a stop. -/
def rec (τ : PlaneRay → ℝ) (x : ExitPair U) : ℝ × PlaneRay := (τ x.1,x.1.absolute (τ x.1))

theorem abs_frozen {e : PlaneRay} (h : Adm p V e) (t : ℝ) : e.absolute t = e.absolute (min t (e.exitTime V)) := by
  conv_lhs => rw [← h.fixed]
  rw [absolute_absolute_min]

/-- Measurable reading of a history at a readable time. -/
theorem abs_read {g : PlaneRay → ℝ} (hg : Measurable g) : Measurable (onGood fun e => e.absolute (g e)) := by
  refine measurable_onGood ?_
  have hT : ∀ t, Measurable fun e : Good => min (g e.1) t := fun t => (hg.comp measurable_subtype_coe).min measurable_const
  refine measurable_planeRay_of (fun t => ?_) (fun t => ?_) (fun t => ?_) ?_ ?_
  · exact measurable_at_time (u := fun e => e.U) (fun e => e.2.1) measurable_rayU (hT t)
  · exact measurable_at_time (u := fun e => e.X) (fun e => e.2.2.2) measurable_rayX (hT t)
  · exact measurable_at_time (u := fun e => e.η) (fun e => e.2.2.1) measurable_rayη (hT t)
  · have : (fun e : Good => decide (Continuous (e.1.absolute (g e.1)).U ∧ Continuous (e.1.absolute (g e.1)).η)) = fun _ => true :=
      funext fun e => decide_eq_true ⟨(good_absolute e.2 _).1,(good_absolute e.2 _).2.1⟩
    rw [this]; exact measurable_const
  · have : (fun e : Good => decide (Continuous (e.1.absolute (g e.1)).X)) = fun _ => true :=
      funext fun e => decide_eq_true (good_absolute e.2 _).2.2
    rw [this]; exact measurable_const

end IGBlueprint.Lib.N24_3Fin
