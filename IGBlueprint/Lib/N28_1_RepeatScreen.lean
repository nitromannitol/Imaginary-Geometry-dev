import IGBlueprint.Lib.N28_1TipCode
import IGBlueprint.Lib.N20_2Acc

/-! Q011 A. A finite actual repeat and uniform avoidance of the
antipodal original boundary point on a slightly longer horizon. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N28_1RepeatScreen

open N28_1TipCode N20_1 N20_1Z N20_1ForceEvent

/-- Noninjectivity by N together with full avoidance through N+1. -/
def screen (N : ℕ) (d : ℝ) (z : ℂ) : Set Radial :=
  repeatEvent N ∩ {r | ∀ t∈segmentSamples ((N:ℝ≥0)+1), d≤‖tipCode r.W t-z‖}

theorem measurableSet_screen (N : ℕ) (d : ℝ) (z : ℂ) : MeasurableSet (screen N d z) := by
  refine (measurableSet_repeatEvent N).inter ?_
  have he : {r : Radial | ∀ t∈segmentSamples ((N:ℝ≥0)+1), d≤‖tipCode r.W t-z‖}=
      ⋂ t∈segmentSamples ((N:ℝ≥0)+1),{r : Radial | d≤‖tipCode r.W t-z‖} := by ext r;simp
  rw [he]
  refine MeasurableSet.biInter (segmentSamples_countable _) fun t ht=>?_
  have heval : Continuous (fun f : C(ℝ≥0,ℂ)=>f t) :=
    continuous_eval.comp (continuous_id.prodMk continuous_const)
  exact measurableSet_le measurable_const
    ((((heval.measurable.comp measurable_tipCode).comp N20_1T.measurable_W).sub_const z).norm)

theorem screen_iff {r : Radial} {N : ℕ} (hN : 0<N) {d : ℝ} {z : ℂ}
    (hc : (tipCode r.W : ℝ≥0→ℂ)=r.tip) :
    r∈screen N d z ↔ (¬InjOn r.tip (Icc 0 (N:ℝ≥0))) ∧
      ∀ t≤(N:ℝ≥0)+1,d≤‖r.tip t-z‖ := by
  change (¬Function.Injective (segment N r.W) ∧ _) ↔ _
  rw [segment_noninjective_iff (by exact_mod_cast hN),hc]
  constructor
  · intro h
    refine ⟨h.1,?_⟩
    intro t ht
    let C := {u : ℝ≥0 | d≤‖tipCode r.W u-z‖}
    have hclosed : IsClosed C := isClosed_le continuous_const ((tipCode r.W).continuous.sub continuous_const).norm
    have hsub : segmentSamples ((N:ℝ≥0)+1)⊆C := h.2
    have htC := (closure_minimal hsub hclosed) (Iic_subset_closure_segmentSamples _ ht)
    change d≤‖tipCode r.W t-z‖ at htC
    rwa [hc] at htC
  · intro h
    refine ⟨h.1,?_⟩
    intro t ht
    rw [hc]
    exact h.2 t (show t≤(N:ℝ≥0)+1 from (segmentSamples_subset _ ht))

/-- Use probability one of finite repeat and polarity to choose a
finite common integer horizon and one positive avoidance radius. -/
theorem exists_pos_screen {q ρ μ : ℝ} (hq : flowing q) (hρ : -2<ρ) (hρa : ρ<avoid q) :
    ∃ N : ℕ,0<N ∧ ∃ d p,0<d ∧ 0<p ∧
      ∀ w : ℝ,p≤OneRadial q ρ μ w Real.pi (screen N d (cis (w+Real.pi))) := by
  let P := OneRadial q ρ μ 0 Real.pi
  have hx : Real.pi∈Icc (0:ℝ) (2*Real.pi) := ⟨Real.pi_pos.le,by linarith [Real.pi_pos]⟩
  have hpol := N23_1.ae_radial_circle_polar (μ:=μ) (w:=0) hq hρ hx
    (SectorSeparation.cis_mem_circle Real.pi) (by simpa only [zero_add] using (N20_2.cis_ne_cis_add_pi 0).symm)
  let d (m : ℕ) : ℝ := 1/((m:ℝ)+1)
  have hd (m : ℕ) : 0<d m := by dsimp [d];positivity
  let E (n m : ℕ) := screen (n+1) (d m) (cis Real.pi)
  have hall : ∀ᵐ r∂P,r∈⋃ n : ℕ,⋃ m : ℕ,E n m := by
    filter_upwards [N28_1RadialRepeat.ae_finite_repeat (μ:=μ) (w:=0) hq.1 hρ hρa,
      hpol,ae_tipCode_eq (μ:=μ) (w:=0) hq.1 hρ hx] with r ⟨T,hT,hrep⟩ hpol hc
    obtain ⟨n,hn⟩ := exists_nat_gt T
    have hTn : T≤((n+1:ℕ):ℝ≥0) := hn.le.trans (by exact_mod_cast Nat.le_succ n)
    have hrep' : ¬InjOn r.tip (Icc 0 ((n+1:ℕ):ℝ≥0)) :=
      fun h=>hrep (h.mono (Icc_subset_Icc_right hTn))
    let U : ℝ≥0 := ((n+1:ℕ):ℝ≥0)+1
    have hminc : Continuous (fun t : ℝ≥0=>‖tipCode r.W t-cis Real.pi‖) :=
      ((tipCode r.W).continuous.sub continuous_const).norm
    obtain ⟨t,ht,hmin⟩ := (isCompact_Icc (a:=0) (b:=U)).exists_isMinOn
      ⟨0,⟨le_rfl,bot_le⟩⟩ hminc.continuousOn
    have hpos : 0<‖tipCode r.W t-cis Real.pi‖ := by
      rw [hc,norm_pos_iff,sub_ne_zero]
      exact fun h=>hpol ⟨t,h⟩
    obtain ⟨m,hm⟩ := exists_nat_one_div_lt hpos
    refine mem_iUnion.2 ⟨n,mem_iUnion.2 ⟨m, (screen_iff (Nat.succ_pos n) hc).2 ⟨hrep',?_⟩⟩⟩
    intro v hv
    rw [←hc]
    exact (by simpa [d,one_div] using hm.le : d m≤‖tipCode r.W t-cis Real.pi‖).trans
      (hmin ⟨bot_le,hv⟩)
  obtain ⟨n,m,hpos⟩ : ∃ n m,0<P (E n m) := by
    by_contra! hn
    have hz : P (⋃ n : ℕ,⋃ m : ℕ,E n m)=0 := measure_iUnion_null_iff.2 fun n=>
      measure_iUnion_null_iff.2 fun m=>le_antisymm (hn n m) bot_le
    haveI : IsProbabilityMeasure P := N20_1G.prob hρ hx
    have he : (⋃ n : ℕ,⋃ m : ℕ,E n m) =ᵐ[P] (univ : Set Radial) :=
      hall.mono fun r hr=>by simp [hr]
    have hEq := measure_congr he
    rw [hz,measure_univ] at hEq
    exact zero_ne_one hEq
  refine ⟨n+1,Nat.succ_pos n,d m,_,hd m,hpos,fun w=>?_⟩
  exact measure_le_of_rotate hq.1 hρ hx (measurableSet_screen ..) (measurableSet_screen ..)
    (fun r s hrl hrv hrc hsl hsv hsc hw hr=>by
      have hgR (t : ℝ≥0) := hrv.2 t (by rw [hrl];exact ENNReal.coe_lt_top)
      have hgS (t : ℝ≥0) := hsv.2 t (by rw [hsl];exact ENNReal.coe_lt_top)
      have hcR := tipCode_eq hrc (continuousOn_univ.1 (show ContinuousOn r.tip univ by simpa [hrl] using hrv.1)) hgR
      have hcS := tipCode_eq hsc (continuousOn_univ.1 (show ContinuousOn s.tip univ by simpa [hsl] using hsv.1)) hgS
      have hrot (t : ℝ≥0) : s.tip t=cis w*r.tip t := by
        change radialTip s.W t=_
        rw [hw] at hgS ⊢
        exact N20_1.radialTip_rotate hrc (hgR t) w (hgS t)
      obtain ⟨hrep,havoid⟩ := (screen_iff (Nat.succ_pos n) hcR).1 hr
      refine (screen_iff (Nat.succ_pos n) hcS).2 ⟨?_,?_⟩
      · intro hi
        apply hrep
        intro a ha b hb he
        apply hi ha hb
        rw [hrot,hrot,he]
      · intro t ht
        rw [hrot,←cis_mul_cis,←mul_sub,norm_mul,norm_cis,one_mul]
        exact havoid t ht)

end IGBlueprint.Lib.N28_1RepeatScreen

#print axioms IGBlueprint.Lib.N28_1RepeatScreen.screen
#print axioms IGBlueprint.Lib.N28_1RepeatScreen.measurableSet_screen
#print axioms IGBlueprint.Lib.N28_1RepeatScreen.screen_iff
#print axioms IGBlueprint.Lib.N28_1RepeatScreen.exists_pos_screen
