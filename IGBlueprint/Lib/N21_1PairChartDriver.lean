import IGBlueprint.Lib.N21_1PairChartGap
import IGBlueprint.Lib.N21_1PairConditionalRadial

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.ChartPath IGBlueprint.Lib.ChartProc IGBlueprint.Lib.RadialChordalLaw

def clippedRadialTime (R : Radial) (t : ℝ≥0) : ℝ≥0 :=
  (min R.life (t:ℝ≥0∞)).toNNReal

theorem coe_clippedRadialTime (R : Radial) (t : ℝ≥0) :
    (clippedRadialTime R t:ℝ≥0∞)=min R.life (t:ℝ≥0∞) :=
  ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ _))

theorem clippedRadialTime_le (R : Radial) (t : ℝ≥0) : clippedRadialTime R t ≤ t :=
  ENNReal.coe_le_coe.1 ((coe_clippedRadialTime R t).trans_le (min_le_right _ _))

theorem clippedRadialTime_le_life (R : Radial) (t : ℝ≥0) : (clippedRadialTime R t:ℝ≥0∞) ≤ R.life :=
  (coe_clippedRadialTime R t).trans_le (min_le_left _ _)

theorem continuous_clippedRadialTime (R : Radial) : Continuous (clippedRadialTime R) := by
  have he : clippedRadialTime R = Real.toNNReal ∘ radialClock R := by
    funext t
    simp [clippedRadialTime,radialClock]
  rw [he]
  exact continuous_real_toNNReal.comp (continuous_radialClock R)

theorem adapted_clippedRadialTime {Ω : Type} {mΩ : MeasurableSpace Ω}
    {F : Filtration ℝ≥0 mΩ} {X : Ω → Radial} (hX : Adapted F (fun t ω => (X ω).past t)) (t : ℝ≥0) :
    Measurable[F t] (fun ω => clippedRadialTime (X ω) t) := by
  have he : (fun ω => clippedRadialTime (X ω) t)=fun ω => (radialClock (X ω) t).toNNReal := by
    funext ω
    simp [clippedRadialTime,radialClock]
  rw [he]
  exact continuous_real_toNNReal.measurable.comp (measurable_radialClock_adapted hX t)

/-- All finite labelled force terms, stopped at the exact lifetime.
The terminal value itself is retained for use in the deterministic
chart relation, and is immaterial to the time integral. -/
def radialForceStopped (a : CircleWord) (R : Radial) (t : ℝ≥0) : ℝ :=
  if (t:ℝ≥0∞) ≤ R.life then ∑ i : a.Idx,a.ρ i*Real.cot (R.gap a i t/2) else 0

theorem progressive_radialForceStopped {Ω : Type} {mΩ : MeasurableSpace Ω}
    {F : Filtration ℝ≥0 mΩ} (a : CircleWord) {X : Ω → Radial}
    (hX : Adapted F (fun t ω => (X ω).past t))
    (hc : ∀ ω,Continuous (X ω).W ∧ ∀ i,Continuous ((X ω).V i)) :
    IsStronglyProgressive F (fun t ω => radialForceStopped a (X ω) t) := by
  obtain ⟨hW,hV⟩ := radial_adapted_coordinates hX
  have hg (i : a.Idx) : IsStronglyProgressive F (fun t ω => (X ω).gap a i t) :=
    prog_of_cont (fun t => ((hV i.val t).add measurable_const).sub (hW t))
      (fun ω => ((hc ω).2 i.val |>.add continuous_const).sub (hc ω).1)
  intro t
  letI : MeasurableSpace (Set.Iic t × Ω) := Subtype.instMeasurableSpace.prod (F t)
  have hseen : Measurable[F t] (fun ω => seenLife (X ω) t) := (hX t).snd.snd
  have hm : Measurable (fun p : Set.Iic t × Ω => ∑ i : a.Idx,a.ρ i*Real.cot ((X p.2).gap a i p.1/2)) :=
    Finset.measurable_sum _ fun i _ => measurable_const.mul
      (measurable_cot.comp ((hg i t).measurable.div_const 2))
  have hE : MeasurableSet {p : Set.Iic t × Ω | (p.1.val:ℝ≥0∞) ≤ seenLife (X p.2) t} :=
    measurableSet_le (measurable_coe_nnreal_ennreal.comp (measurable_subtype_coe.comp measurable_fst))
      (hseen.comp measurable_snd)
  have he : (fun p : Set.Iic t × Ω => radialForceStopped a (X p.2) p.1)=
      fun p : Set.Iic t × Ω => if (p.1.val:ℝ≥0∞) ≤ seenLife (X p.2) t then
        ∑ i : a.Idx,a.ρ i*Real.cot ((X p.2).gap a i p.1/2) else 0 := by
    funext p
    by_cases h : (X p.2).life ≤ (t:ℝ≥0∞)
    · simp [radialForceStopped,seenLife,h]
    · have hs : (p.1.val:ℝ≥0∞) ≤ (X p.2).life :=
        (ENNReal.coe_le_coe.2 p.1.property).trans (le_of_not_ge h)
      simp [radialForceStopped,seenLife,h,hs]
  rw [he]
  exact (Measurable.ite hE hm measurable_const).stronglyMeasurable

theorem radialForceStopped_integral {q μ : ℝ} {a : CircleWord} {R : Radial} {B : Angle}
    (hR : R.solves q μ a B) (t : ℝ≥0) :
    IntervalIntegrable (fun u : ℝ => radialForceStopped a R u.toNNReal) volume 0 t ∧
      (∫ u in (0:ℝ)..t,radialForceStopped a R u.toNNReal)=
        ∑ i : a.Idx,a.ρ i*cotInt (R.gap a i) (clippedRadialTime R t) := by
  let s := clippedRadialTime R t
  let f := forceSum a.ρ (fun i u => R.gap a i u.toNNReal)
  have hs : s ≤ t := clippedRadialTime_le R t
  have hi (i : a.Idx) : IntervalIntegrable (kg (fun u => R.gap a i u.toNNReal)) volume 0 s :=
    GapContraction.intervalIntegrable_cot (((hR.1.2.1 i.val).add continuous_const).sub hR.1.1)
      (((hR.2 s (clippedRadialTime_le_life R t)).2.2.1 i).1)
  have hf := intervalIntegrable_forceSum a.ρ (fun i u => R.gap a i u.toNNReal) hi
  have he : EqOn (fun u : ℝ => radialForceStopped a R u.toNNReal) ((Iic (s:ℝ)).indicator f)
      (uIcc (0:ℝ) t) := by
    intro u hu
    have hu'' : u∈Icc (0:ℝ) t := by
      simpa only [uIcc_of_le (show 0 ≤ (t:ℝ) from t.2)] using hu
    have hu := hu''
    have hu' : u.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hu.2
    have hc : (u.toNNReal:ℝ≥0∞) ≤ R.life ↔ u ≤ (s:ℝ) := by
      rw [← Real.toNNReal_le_iff_le_coe,← ENNReal.coe_le_coe,coe_clippedRadialTime,le_min_iff]
      simp only [ENNReal.coe_le_coe,hu',and_true]
    change radialForceStopped a R u.toNNReal=(Iic (s:ℝ)).indicator f u
    rw [radialForceStopped]
    by_cases h : u≤(s:ℝ)
    · rw [if_pos (hc.2 h),indicator_of_mem (mem_Iic.2 h)]
      rfl
    · rw [if_neg (mt hc.1 h),indicator_of_notMem (show u∉Iic (s:ℝ) from h)]
  have hfI : IntervalIntegrable ((Iic (s:ℝ)).indicator f) volume 0 t := by
    rw [intervalIntegrable_iff,IntegrableOn,integrable_indicator_iff measurableSet_Iic]
    change Integrable f ((volume.restrict (uIoc (0:ℝ) t)).restrict (Iic (s:ℝ)))
    rw [Measure.restrict_restrict measurableSet_Iic]
    have hset : Iic (s:ℝ) ∩ uIoc (0:ℝ) t=uIoc (0:ℝ) s := by
      rw [uIoc_of_le (show 0 ≤ (t:ℝ) from t.2),uIoc_of_le (show 0 ≤ (s:ℝ) from s.2),Iic_inter_Ioc_of_le (NNReal.coe_le_coe.2 hs)]
    rw [hset]
    exact hf.def'
  refine ⟨(intervalIntegrable_congr (he.mono uIoc_subset_uIcc)).2 hfI,?_⟩
  rw [intervalIntegral.integral_congr he]
  change (∫ u in (0:ℝ)..t,({x : ℝ | x ≤ (s:ℝ)}).indicator f u)=_
  have hI := intervalIntegral.integral_indicator (μ := volume) (f := f) (a₁ := (0:ℝ))
    (a₂ := (s:ℝ)) (a₃ := (t:ℝ)) ⟨s.2,NNReal.coe_le_coe.2 hs⟩
  exact hI.trans (integral_forceSum a.ρ (fun i u => R.gap a i u.toNNReal) hi)

/-- Beyond the radial killing time, extend the driving coordinate by
fresh increments of the same Brownian path and the constant angular
drift. Its restriction through the lifetime is the original driver,
and the extended driver has an integrated equation on every compact
time interval with the singular terms stopped at that lifetime. -/
def continuedRadialDriver {Ω : Type} (q μ : ℝ) (X : Ω → Radial)
    (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  (X ω).W t+Real.sqrt q*(B t ω-B (clippedRadialTime (X ω) t) ω)+
    q*μ*((t:ℝ)-(clippedRadialTime (X ω) t:ℝ))

theorem continuedRadialDriver_eq {Ω : Type} {q μ : ℝ} {X : Ω → Radial}
    {B : ℝ≥0 → Ω → ℝ} {t : ℝ≥0} {ω : Ω} (ht : (t:ℝ≥0∞) ≤ (X ω).life) :
    continuedRadialDriver q μ X B t ω=(X ω).W t := by
  have h : clippedRadialTime (X ω) t=t := by
    apply ENNReal.coe_inj.1
    rw [coe_clippedRadialTime,min_eq_right ht]
  simp [continuedRadialDriver,h]

theorem continuous_continuedRadialDriver {Ω : Type} {q μ : ℝ} {X : Ω → Radial}
    {B : ℝ≥0 → Ω → ℝ} (hX : ∀ ω,Continuous (X ω).W) (hB : ∀ ω,Continuous (B · ω))
    (ω : Ω) : Continuous (continuedRadialDriver q μ X B · ω) := by
  unfold continuedRadialDriver
  exact ((hX ω).add (continuous_const.mul ((hB ω).sub ((hB ω).comp (continuous_clippedRadialTime (X ω)))))).add
    (continuous_const.mul (NNReal.continuous_coe.sub (NNReal.continuous_coe.comp (continuous_clippedRadialTime (X ω)))))

theorem adapted_continuedRadialDriver {Ω : Type} {mΩ : MeasurableSpace Ω}
    {F : Filtration ℝ≥0 mΩ} {q μ : ℝ} {X : Ω → Radial} {B : ℝ≥0 → Ω → ℝ}
    (hX : Adapted F (fun t ω => (X ω).past t)) (hB : Adapted F B) (hBc : ∀ ω,Continuous (B · ω)) :
    StronglyAdapted F (continuedRadialDriver q μ X B) := by
  have hp := prog_of_cont hB hBc
  intro t
  have hc := adapted_clippedRadialTime hX t
  have hBm : Measurable[F t] (fun ω => B (clippedRadialTime (X ω) t) ω) := by
    letI : MeasurableSpace Ω := F t
    exact (hp t).measurable.comp ((Measurable.subtype_mk hc).prodMk measurable_id :
      Measurable (fun ω => (⟨clippedRadialTime (X ω) t,clippedRadialTime_le (X ω) t⟩,ω) : Ω → Set.Iic t × Ω))
  exact (((radial_adapted_coordinates hX).1 t).add (measurable_const.mul ((hB t).sub hBm))).add
    (measurable_const.mul (measurable_const.sub (NNReal.continuous_coe.measurable.comp hc))) |>.stronglyMeasurable

theorem continuedRadialDriver_equation {Ω : Type} {q μ : ℝ} {a : CircleWord}
    {X : Ω → Radial} {B : ℝ≥0 → Ω → ℝ} {ω : Ω} (hX : (X ω).solves q μ a (B · ω))
    (hB₀ : B 0 ω=0) (t : ℝ≥0) :
    continuedRadialDriver q μ X B t ω=continuedRadialDriver q μ X B 0 ω+
      Real.sqrt q*B t ω+q*μ*t-(∫ u in (0:ℝ)..t,radialForceStopped a (X ω) u.toNNReal)/2 := by
  let s := clippedRadialTime (X ω) t
  have hs : (s:ℝ≥0∞) ≤ (X ω).life := clippedRadialTime_le_life _ _
  have hEq : (X ω).W t=(X ω).W s := by
    by_cases h : (t:ℝ≥0∞) ≤ (X ω).life
    · have hs' : s=t := ENNReal.coe_inj.1 (by rw [coe_clippedRadialTime,min_eq_right h])
      rw [hs']
    · have he := hX.1.2.2.2 t (le_of_not_ge h)
      have hs' : s=(X ω).life.toNNReal := by unfold s clippedRadialTime; rw [min_eq_left (le_of_not_ge h)]
      rw [hs']
      exact he.1
  have hw := (hX.2 s hs).2.2.2
  have h0 : (X ω).W 0=a.w := by simpa [hB₀,cotInt] using (hX.2 0 zero_le).2.2.2
  rw [continuedRadialDriver_eq (show ((0:ℝ≥0):ℝ≥0∞) ≤ (X ω).life from zero_le),h0,
    (radialForceStopped_integral hX t).2]
  unfold continuedRadialDriver
  rw [hEq,hw]
  ring

end IGBlueprint.Lib.N21_1Pair
