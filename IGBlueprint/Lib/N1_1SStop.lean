import IGBlueprint.Lib.N1_1Prefix

/-!
# Node 1.1, step 4: the stops `t = T s` of the s-clock (IG.tex 268-272, 302-306)

"Continuous integral clocks on compact positive gap intervals are adapted, so their inverse cuts
and first exits are curve stopping rules." On a measurable set `E` of good driven curves of
infinite capacity lifetime:
* the s-clock at the cut of rational clock length is measurable (`measurable_sclk_cut`): the
  capacity clock is jointly measurable (`measurable_capClock_at`, Carathéodory), and so is the gap
  (`measurable_gapR_joint`);
* `exists_prefix_clock_on`: `exists_prefix_clock` with measurability required only on `E`;
* **`exists_sclk_stop`**: there are measurable prefix functionals `Ψ` whose envelope stops
  `passStop (envL Ψ) ℓ` are valid for all curves, and on `E` cut at the first passage of the
  s-clock of the curve itself at level `ℓ`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N1_1

open IGBlueprint InteractingSLE InteractingSLE.Sec7.Lemma71C InteractingSLE.Sec7.PocketTraversal

local notation "I" => unitInterval

/-- On the empty prefix the capacity clock does not depend on the path. -/
theorem capClock_of_neg (γ : ℝ → ℂ) {a : ℝ} (ha : a < 0) :
    capClock γ a = capClock (fun _ => 0) (-1) := by
  unfold capClock
  rw [Icc_eq_empty (not_le.2 ha), Icc_eq_empty (by norm_num), image_empty, image_empty]

/-- The capacity clock at a measurable time is measurable on a set of driven curves. -/
theorem measurable_capClock_at {E : Set Curve} (hd : ∀ c ∈ E, IsDrivenCurve (cf c)) {a : E → ℝ}
    (ha : Measurable a) : Measurable fun c : E => capClock (cf c.1) (a c) := by
  have hj : Measurable (Function.uncurry fun (v : ℝ) (c : E) => capClock (cf c.1) (max v 0)) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun c => (hd c.1 c.2).continuousOn_capClock.comp_continuous
        (continuous_id.max continuous_const) fun v => le_max_right v 0)
      (fun v => Sec7.PocketMeas.measurable_capClock (γ := fun c : E => cf c.1)
        (fun c => hd c.1 c.2) (fun u _ => (measurable_cf u).comp measurable_subtype_coe)
        (le_max_right v 0))
  have e : (fun c : E => capClock (cf c.1) (a c)) = fun c =>
      if a c < 0 then capClock (fun _ => 0) (-1) else
        Function.uncurry (fun (v : ℝ) (c : E) => capClock (cf c.1) (max v 0)) (a c, c) := by
    funext c
    split_ifs with h
    · exact capClock_of_neg _ h
    · show capClock (cf c.1) (a c) = capClock (cf c.1) (max (a c) 0)
      rw [max_eq_left (not_lt.1 h)]
  rw [e]
  exact Measurable.ite (measurableSet_lt ha measurable_const) measurable_const
    (hj.comp (ha.prodMk measurable_id))

/-- The gap is jointly measurable on a set of driven curves. -/
theorem measurable_gapR_joint {E : Set Curve} (hE : MeasurableSet E)
    (hd : ∀ c ∈ E, IsDrivenCurve (cf c)) (x : ℝ) :
    Measurable fun p : E × ℝ => gapR E x p.1.1 p.2 := by
  have hm : ∀ t : ℝ, Measurable fun c : E => gapR E x c.1 t := fun t => by
    unfold gapR
    exact ((measurable_VE_at hE hd x t.toNNReal).sub
      (measurable_WE_at hE hd t.toNNReal)).comp measurable_subtype_coe
  have hj : Measurable (Function.uncurry fun (t : ℝ) (c : E) => gapR E x c.1 t) :=
    measurable_uncurry_of_continuous_of_measurable (fun c => continuous_gapR E x c.1) hm
  have e : (fun p : E × ℝ => gapR E x p.1.1 p.2) =
      (Function.uncurry fun (t : ℝ) (c : E) => gapR E x c.1 t) ∘ Prod.swap := rfl
  rw [e]
  exact hj.comp measurable_swap

/-- The s-clock at a measurable curve time is measurable on a set of driven curves. -/
theorem measurable_sclk_sub {E : Set Curve} (hE : MeasurableSet E)
    (hd : ∀ c ∈ E, IsDrivenCurve (cf c)) (x : ℝ) {v : E → ℝ} (hv : Measurable v) :
    Measurable fun c : E => sclk E x c.1 (v c) := by
  have hU : Measurable fun c : E => capU c.1 (v c) := by
    show Measurable fun c : E =>
      if v c < 1 then ENNReal.ofReal (capClock (cf c.1) (v c / (1 - v c))) else ⊤
    exact Measurable.ite (measurableSet_lt hv measurable_const)
      (ENNReal.measurable_ofReal.comp (measurable_capClock_at hd (hv.div (measurable_const.sub hv))))
      measurable_const
  have hS : MeasurableSet {p : E × ℝ | p.2 ∈ capSet p.1.1 (v p.1)} :=
    (measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd) (hU.comp measurable_fst))
  have hden : Measurable fun p : E × ℝ => sDen E x p.1.1 p.2 :=
    (ENNReal.measurable_ofReal.comp ((measurable_gapR_joint hE hd x).pow_const 2)).inv
  have hf : Measurable fun p : E × ℝ => (capSet p.1.1 (v p.1)).indicator (sDen E x p.1.1) p.2 := by
    have e : (fun p : E × ℝ => (capSet p.1.1 (v p.1)).indicator (sDen E x p.1.1) p.2) =
        {p : E × ℝ | p.2 ∈ capSet p.1.1 (v p.1)}.indicator fun p => sDen E x p.1.1 p.2 := by
      funext p
      by_cases h : p.2 ∈ capSet p.1.1 (v p.1)
      · rw [indicator_of_mem h,
          indicator_of_mem (show p ∈ {p : E × ℝ | p.2 ∈ capSet p.1.1 (v p.1)} from h)]
      · rw [indicator_of_notMem h,
          indicator_of_notMem (show p ∉ {p : E × ℝ | p.2 ∈ capSet p.1.1 (v p.1)} from h)]
    rw [e]
    exact hden.indicator hS
  have e : (fun c : E => sclk E x c.1 (v c)) =
      fun c => ∫⁻ t, (capSet c.1 (v c)).indicator (sDen E x c.1) t := by
    funext c
    exact (lintegral_indicator (measurableSet_capSet _ _) _).symm
  rw [e]
  exact hf.lintegral_prod_right'

/-- **The s-clock at the cut of rational clock length is measurable on `E`.** -/
theorem measurable_sclk_cut {E : Set Curve} (hE : MeasurableSet E)
    (hd : ∀ c ∈ E, IsDrivenCurve (cf c)) (x : ℝ) (r : ℚ) :
    Measurable (E.indicator fun c => sclk E x c (r / Lc c)) := by
  refine measurable_of_restrict_of_restrict_compl hE ?_ ?_
  · have h := measurable_sclk_sub hE hd x (v := fun c : E => (r : ℝ) / Lc c.1)
      ((measurable_Lc.comp measurable_subtype_coe).const_div _)
    convert h using 1
    funext c
    exact indicator_of_mem c.2 _
  · have he : (Eᶜ).domRestrict (E.indicator fun c => sclk E x c (r / Lc c)) = fun _ => 0 := by
      funext c
      exact indicator_of_notMem c.2 _
    rw [he]
    exact measurable_const

/-- `exists_prefix_clock` with measurability required only on `E`. -/
theorem exists_prefix_clock_on {E : Set Curve} (hE : MeasurableSet E) {F : Curve → ℝ → ℝ≥0∞}
    (hF : ∀ r : ℚ, Measurable (E.indicator fun c => F c (r / Lc c)))
    (hcons : ∀ r : ℚ, 0 ≤ (r : ℝ) → ∀ c ∈ E, ∀ c' ∈ E, (r : ℝ) ≤ Lc c → (r : ℝ) ≤ Lc c' →
      c.part 0 (r / Lc c) = c'.part 0 (r / Lc c') → F c (r / Lc c) = F c' (r / Lc c')) :
    ∃ Ψ : ℚ → Curve → ℝ≥0∞, (∀ r, Measurable (Ψ r)) ∧
      ∀ c ∈ E, ∀ r : ℚ, 0 ≤ (r : ℝ) → (r : ℝ) ≤ Lc c →
        Ψ r (c.part 0 (r / Lc c)) = F c (r / Lc c) := by
  obtain ⟨Ψ, hΨm, hΨ⟩ := exists_prefix_clock (F := fun c u => E.indicator (fun c => F c u) c) hE
    (fun r => by
      show Measurable fun c => E.indicator (fun c' => F c' ((r : ℝ) / Lc c)) c
      have e : (fun c => E.indicator (fun c' => F c' ((r : ℝ) / Lc c)) c) =
          E.indicator fun c => F c (r / Lc c) := by
        funext c
        by_cases hc : c ∈ E
        · rw [indicator_of_mem hc, indicator_of_mem hc]
        · rw [indicator_of_notMem hc, indicator_of_notMem hc]
      rw [e]
      exact hF r)
    (fun r hr c hc c' hc' hrc hrc' h => by
      show E.indicator _ c = E.indicator _ c'
      rw [indicator_of_mem hc, indicator_of_mem hc']
      exact hcons r hr c hc c' hc' hrc hrc' h)
  refine ⟨Ψ, hΨm, fun c hc r hr hrL => ?_⟩
  rw [hΨ c hc r hr hrL]
  exact indicator_of_mem hc _

/-- **The first passages of the s-clock are valid prefix stops.** On `E` the envelope stop at
level `ℓ` cuts at the first curve time where the s-clock of the curve reaches `ℓ`. -/
theorem exists_sclk_stop {E : Set Curve} (hE : MeasurableSet E) (hg : ∀ c ∈ E, GoodD c)
    (x : ℝ) :
    ∃ Ψ : ℚ → Curve → ℝ≥0∞, (∀ ℓ, (passStop (envL Ψ) ℓ).Valid) ∧
      ∀ c ∈ E, ∀ ℓ, passT (envL Ψ) ℓ c = sInf (insert 1 {u | u ∈ I ∧ ℓ ≤ sclk E x c u}) := by
  obtain ⟨Ψ, hΨm, hΨ⟩ := exists_prefix_clock_on hE
    (measurable_sclk_cut hE (fun c hc => (hg c hc).2.1) x)
    (fun r hr c hc c' hc' hrc hrc' h => sclk_of_part hc hc' (hg c hc) (hg c' hc')
      ⟨div_nonneg hr (Lc_nonneg c), (div_le_one (hg c hc).1.Lc_pos).2 hrc⟩
      ⟨div_nonneg hr (Lc_nonneg c'), (div_le_one (hg c' hc').1.Lc_pos).2 hrc'⟩ h)
  refine ⟨Ψ, passStop_envL_valid hΨm, fun c hc ℓ => ?_⟩
  exact passT_envL_eq (hg c hc).1.Lc_pos (hΨ c hc) (sclk_mono (hg c hc).2.1)
    (fun u hu hu0 => sclk_leftCont (hg c hc) hu hu0) ℓ

end IGBlueprint.Lib.N1_1
