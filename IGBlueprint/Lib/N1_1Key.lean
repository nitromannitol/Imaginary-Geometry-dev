import IGBlueprint.Lib.N1_1RestartJoin
import IGBlueprint.Lib.N1_1Link
import IGBlueprint.Lib.N1_1LogInc
import IGBlueprint.Lib.N1_1DilClock
import IGBlueprint.Lib.N1_1SStop

/-!
# Node 1.1, item 3(b): the curve-specific key of the restart identity

* `WE_congr` … `logGap_congr`: the stage read on `E` depends on `E` only through membership.
* `measurable_logGap`: the log-gap at a fixed s-time is measurable.
* `sT_cut_eq`: at the cut of the s-clock stop at level `ℓ`, the s-clock equals `ℓ`.
* `tail_logGap`: along a good pair, the log-gap of the restarted curve is the increment of the
  log-gap of the joined curve.
* **`key_restart`**: the restarted laws give the increment event the mass of the unrestarted event.
* **`mul_logGap`**: the product formula for the log-gap increments at the s-clock stops.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N1_1

open IGBlueprint InteractingSLE InteractingSLE.Sec7.Lemma71C InteractingSLE.Sec7.PocketTraversal

local notation "I" => unitInterval

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

/-! ### The stage depends on the good set only through membership -/

section Congr

variable {E E₂ : Set Curve} {c : Curve} (h : c ∈ E) (h₂ : c ∈ E₂)
include h h₂

theorem WE_congr : WE E c = WE E₂ c := by
  unfold WE
  congr 1
  funext t
  simp only [drvE, indicator_of_mem h, indicator_of_mem h₂]

theorem VE_congr (x : ℝ) : VE E x c = VE E₂ x c := by
  funext t
  unfold VE
  rw [WE_congr h h₂]

theorem gapR_congr (x : ℝ) : gapR E x c = gapR E₂ x c := by
  funext t
  unfold gapR
  rw [WE_congr h h₂, VE_congr h h₂]

theorem sDen_congr (x : ℝ) : sDen E x c = sDen E₂ x c := by
  funext t
  unfold sDen
  rw [gapR_congr h h₂]

theorem sT_congr (x : ℝ) : sT E x c = sT E₂ x c := by
  funext T
  unfold sT
  rw [sDen_congr h h₂]

theorem sInvT_congr (x : ℝ) : sInvT E x c = sInvT E₂ x c := by
  funext σ
  unfold sInvT
  rw [sT_congr h h₂]

theorem logGap_congr (x : ℝ) : logGap E x c = logGap E₂ x c := by
  funext σ
  unfold logGap
  rw [sInvT_congr h h₂, gapR_congr h h₂]

end Congr

/-! ### Measurability of the log-gap -/

section Meas

variable {E : Set Curve} (hE : MeasurableSet E) (hd : ∀ c ∈ E, IsDrivenCurve (cf c)) (x : ℝ)
include hE hd

theorem measurable_gapR_at (t : ℝ) : Measurable fun c => gapR E x c t :=
  (measurable_VE_at hE hd x t.toNNReal).sub (measurable_WE_at hE hd t.toNNReal)

theorem measurable_gapR_pair : Measurable fun p : Curve × ℝ => gapR E x p.1 p.2 := by
  have hj : Measurable (Function.uncurry fun (t : ℝ) (c : Curve) => gapR E x c t) :=
    measurable_uncurry_of_continuous_of_measurable (fun c => continuous_gapR E x c)
      (measurable_gapR_at hE hd x)
  have e : (fun p : Curve × ℝ => gapR E x p.1 p.2) =
      (Function.uncurry fun (t : ℝ) (c : Curve) => gapR E x c t) ∘ Prod.swap := rfl
  rw [e]
  exact hj.comp measurable_swap

theorem measurable_sT_at (T : ℝ) : Measurable fun c => sT E x c T := by
  have hden : Measurable fun p : Curve × ℝ => sDen E x p.1 p.2 :=
    (ENNReal.measurable_ofReal.comp ((measurable_gapR_pair hE hd x).pow_const 2)).inv
  have hf : Measurable ((Prod.snd ⁻¹' Ico (0 : ℝ) T).indicator fun p : Curve × ℝ =>
      sDen E x p.1 p.2) := hden.indicator (measurable_snd measurableSet_Ico)
  have e : (fun c => sT E x c T) = fun c => ∫⁻ t, (Prod.snd ⁻¹' Ico (0 : ℝ) T).indicator
      (fun p : Curve × ℝ => sDen E x p.1 p.2) (c, t) := by
    funext c
    unfold sT
    rw [← lintegral_indicator measurableSet_Ico]
    rfl
  rw [e]
  exact hf.lintegral_prod_right'

theorem measurable_sInvT (σ : ℝ≥0∞) : Measurable fun c => sInvT E x c σ := by
  refine measurable_of_Iio fun r => ?_
  have key : ∀ c, sInvT E x c σ < r ↔ (∃ q : ℚ, (q : ℝ) < r ∧ 0 ≤ (q : ℝ) ∧ σ ≤ sT E x c q) ∨
      (0 < r ∧ ∀ q : ℚ, ¬ (0 ≤ (q : ℝ) ∧ σ ≤ sT E x c q)) := by
    intro c
    set Sc := {T : ℝ | 0 ≤ T ∧ σ ≤ sT E x c T} with hSc
    have hup : ∀ T T', T ∈ Sc → T ≤ T' → T' ∈ Sc := fun T T' hT hle =>
      ⟨hT.1.trans hle, hT.2.trans (sT_mono E x c hle)⟩
    have hbdd : BddBelow Sc := ⟨0, fun _ h => h.1⟩
    show sInf Sc < r ↔ _
    constructor
    · intro hlt
      rcases Sc.eq_empty_or_nonempty with he | hne
      · rw [he, Real.sInf_empty] at hlt
        refine Or.inr ⟨hlt, fun q hq => ?_⟩
        have : (q : ℝ) ∈ Sc := hq
        rw [he] at this
        exact this
      · obtain ⟨T, hT, hTr⟩ := exists_lt_of_csInf_lt hne hlt
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hTr
        exact Or.inl ⟨q, hq2, hup T q hT hq1.le⟩
    · rintro (⟨q, hqr, hq⟩ | ⟨hr, hno⟩)
      · exact lt_of_le_of_lt (csInf_le hbdd hq) hqr
      · have he : Sc = ∅ := by
          refine eq_empty_of_forall_notMem fun T hT => hno (⌈T⌉₊ : ℚ) ?_
          have h1 : T ≤ ((⌈T⌉₊ : ℚ) : ℝ) := by
            rw [Rat.cast_natCast]; exact Nat.le_ceil T
          exact hup T _ hT h1
        rw [he, Real.sInf_empty]
        exact hr
  have e : (fun c => sInvT E x c σ) ⁻¹' Iio r =
      (⋃ q : ℚ, {c | ((q : ℝ) < r ∧ 0 ≤ (q : ℝ))} ∩ {c | σ ≤ sT E x c q}) ∪
        ({c : Curve | 0 < r} ∩ ⋂ q : ℚ, ({c | 0 ≤ (q : ℝ)} ∩ {c | σ ≤ sT E x c q})ᶜ) := by
    ext c
    simp only [mem_preimage, mem_Iio, key, mem_union, mem_iUnion, mem_inter_iff, mem_setOf_eq,
      mem_iInter, mem_compl_iff, and_assoc]
  rw [e]
  refine (MeasurableSet.iUnion fun q => (MeasurableSet.const _).inter
    (measurableSet_le measurable_const (measurable_sT_at hE hd x _))).union
    ((MeasurableSet.const _).inter (MeasurableSet.iInter fun q => ((MeasurableSet.const _).inter
    (measurableSet_le measurable_const (measurable_sT_at hE hd x _))).compl))

theorem measurable_logGap (σ : ℝ≥0∞) : Measurable fun c => logGap E x c σ := by
  unfold logGap
  exact Real.measurable_log.comp ((continuous_abs.measurable.comp
    ((measurable_gapR_pair hE hd x).comp (measurable_id.prodMk (measurable_sInvT hE hd x σ)))).div_const x)

end Meas

/-! ### The s-clock at the cut of the s-clock stop -/

/-- **At the cut of the s-clock stop the s-clock has the level.** -/
theorem sclk_cut_eq {E : Set Curve} {x : ℝ} {c : Curve} {ℓ : ℝ≥0∞} {τ : ℝ} (hτ0 : 0 < τ)
    (hτ1 : τ < 1) (hτ : τ = sInf (insert 1 {u | u ∈ I ∧ ℓ ≤ sclk E x c u}))
    (hcont : ContinuousOn (sclk E x c) (Ico 0 1)) : sclk E x c τ = ℓ := by
  set S := {u | u ∈ I ∧ ℓ ≤ sclk E x c u} with hSdef
  have hbdd : BddBelow (insert 1 S) := ⟨0, by
    rintro u (rfl | hu)
    · norm_num
    · exact hu.1.1⟩
  have hτm : τ ∈ Ico (0 : ℝ) 1 := ⟨hτ0.le, hτ1⟩
  have hc := hcont τ hτm
  refine le_antisymm ?_ ?_
  · by_contra h
    push Not at h
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 (hc.eventually (lt_mem_nhds h))
    set u := max (τ / 2) (τ - δ / 2) with hu
    have hu1 : u < τ := max_lt (by linarith) (by linarith)
    have hu0 : 0 ≤ u := le_trans (by linarith) (le_max_left _ _)
    have hud : dist u τ < δ := by
      rw [Real.dist_eq, abs_of_neg (by linarith)]
      have := le_max_right (τ / 2) (τ - δ / 2)
      linarith
    have h1 : ℓ < sclk E x c u := hball ⟨hud, ⟨hu0, hu1.trans hτ1⟩⟩
    have h2 : ¬ ℓ ≤ sclk E x c u := fun hle => by
      have : τ ≤ u := hτ ▸ csInf_le hbdd (mem_insert_of_mem _ ⟨⟨hu0, (hu1.trans hτ1).le⟩, hle⟩)
      linarith
    exact h2 h1.le
  · by_contra h
    push Not at h
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 (hc.eventually (gt_mem_nhds h))
    have hlt : sInf (insert 1 S) < min (τ + δ) 1 := by
      rw [← hτ]; exact lt_min (by linarith) hτ1
    obtain ⟨u, hu, hult⟩ := exists_lt_of_csInf_lt (insert_nonempty _ _) hlt
    have hu1 : u < 1 := lt_of_lt_of_le hult (min_le_right _ _)
    rcases hu with rfl | hu
    · exact lt_irrefl _ hu1
    have hτu : τ ≤ u := hτ ▸ csInf_le hbdd (mem_insert_of_mem _ hu)
    have hud : dist u τ < δ := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith)]
      have := lt_of_lt_of_le hult (min_le_left _ _)
      linarith
    have h3 : sclk E x c u < ℓ := hball ⟨hud, ⟨hu.1.1, hu1⟩⟩
    exact absurd hu.2 (not_le.2 h3)

/-! ### The key -/

/-- The s-clock of `c` is continuous in curve time, reaches every finite level before curve
time `1`, and the gap is positive at every finite passage. -/
def ClockOK (E : Set Curve) (x : ℝ) (c : Curve) : Prop :=
  ContinuousOn (sclk E x c) (Ico 0 1) ∧
    ∀ σ : ℝ≥0∞, σ ≠ ⊤ → (∃ u ∈ Ico (0 : ℝ) 1, σ ≤ sclk E x c u) ∧
      0 < gapR E x c (sInvT E x c σ)

/-- The restart predicate of the family (the hypothesis of `steps45`): the chart carries the mark
`x` to `v` and the restarted law is `G v`. -/
def MarkQ (G : ℝ → Measure Curve) (x : ℝ) (c : Curve) (f : SphereMap) (ν : Measure Curve) :
    Prop :=
  ∃ v, (0 ≤ v ∧ f (realPt v) = realPt (sSup (insert x (c.realTrace ∩ Ici 0))) ∧
    BijOn (f ∘ realPt) (Ioi v) (realPt '' Ioi (sSup (insert x (c.realTrace ∩ Ici 0))))) ∧
    ν = G v

section Key

variable {E E' : Set Curve} {x : ℝ} {Ψ : ℚ → Curve → ℝ≥0∞}

/-- **Along a good pair the log-gap of the restarted curve is the increment of the log-gap.** -/
theorem tail_logGap {E₂ : Set Curve} (hx : 0 < x) (hEg : ∀ c ∈ E, GoodD c)
    (hE₂g : ∀ c ∈ E₂, GoodD c)
    (hΨ : ∀ c ∈ E, ∀ ℓ, passT (envL Ψ) ℓ c = sInf (insert 1 {u | u ∈ I ∧ ℓ ≤ sclk E x c u}))
    (hE'E : E' ⊆ E) (hE'C : ∀ c ∈ E', ClockOK E x c) {s : ℝ≥0}
    (hcut : CutAt (passStop (envL Ψ) s) E') {a : Curve} {U : Region} {f : SphereMap}
    (hU : IsComp (half \ a.trace) U) (hf : ChordChart f U a.finish pole) {v : ℝ}
    (hfv : f (realPt v) = realPt (sSup (insert x (a.realTrace ∩ Ici 0))))
    (hmaps : MapsTo (f ∘ realPt) (Ioi v) (realPt '' Ioi (sSup (insert x (a.realTrace ∩ Ici 0)))))
    {d : Curve} (hd : d ∈ E₂) (hgp : (a, d.map f) ∈ goodPairs (passStop (envL Ψ) s) E')
    (σ : ℝ≥0) :
    0 < v ∧ logGap E₂ v d σ = logGap E x (N1_1J.joinC (a, d.map f)) ((s : ℝ≥0∞) + σ) -
      logGap E x (N1_1J.joinC (a, d.map f)) s := by
  set c := N1_1J.joinC (a, d.map f) with hcdef
  obtain ⟨hcE', hlive, hcut', htail⟩ := goodPairs_spec hcut hgp
  obtain ⟨τ, hτ, hcτ, hL, -⟩ := hcut c hcE' hlive
  have hτI : τ ∈ I := ⟨hτ.1.le, hτ.2.le⟩
  have hcE := hE'E hcE'
  have hgc := hEg c hcE
  have hgd := hE₂g d hd
  have ha : a = c.part 0 τ := hcut'.symm.trans hcτ
  have htail' : c.part τ 1 = d.map f := by
    rw [← after_part c hτI hL, ← hcτ]
    exact htail
  rw [ha] at hU hf hfv hmaps
  have hpre := pre_part hgc.1.1 hgc.1.2.2 hτ.1.le hτ.2
  obtain ⟨α, b, hα, hfab⟩ := hpre.chart hU hf
  have hc3 : c ∈ E ∪ E₂ := Or.inl hcE
  have hd3 : d ∈ E ∪ E₂ := Or.inr hd
  obtain ⟨hWd, hvT⟩ := tail_stage hc3 hd3 hgc hgd hτ.1 hτ.2 hα hfab hf.2.2 hf.1.2 htail' hx.le
    hfv hmaps
  set T := capClock (cf c) (τ / (1 - τ)) with hTdef
  have hT : 0 ≤ T := hgc.2.1.capClock_nonneg (div_nonneg hτ.1.le (by linarith [hτ.2]))
  have hpass : passT (envL Ψ) (s : ℝ≥0∞) c = τ := by
    have h1 : c.part 0 (passT (envL Ψ) (s : ℝ≥0∞) c) = c.part 0 τ := hcτ
    have := congrArg Lc h1
    rw [Lc_part c (passT_mem c), Lc_part c hτI] at this
    exact mul_right_cancel₀ hL.ne' this
  have hsT : sT E x c T = s := by
    rw [hTdef, ← sclk_eq_sT E x c hτ.2]
    exact sclk_cut_eq hτ.1 hτ.2 (hpass.symm.trans (hΨ c hcE _)) (hE'C c hcE').1
  obtain ⟨-, hok⟩ := hE'C c hcE'
  have hst : (s : ℝ≥0∞) + σ ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.coe_ne_top, ENNReal.coe_ne_top⟩
  have hfin : sT E x c T ≠ ⊤ := by rw [hsT]; exact ENNReal.coe_ne_top
  have hX : 0 < gapR E x c T := by
    have := (hok s ENNReal.coe_ne_top).2
    rwa [← hsT, sInvT_sT hT hfin] at this
  have hreach : ∃ T', 0 ≤ T' ∧ sT E x c T + σ ≤ sT E x c T' := by
    obtain ⟨u, hu, hle⟩ := (hok _ hst).1
    refine ⟨capClock (cf c) (u / (1 - u)),
      hgc.2.1.capClock_nonneg (div_nonneg hu.1 (by linarith [hu.2])), ?_⟩
    rw [hsT, ← sclk_eq_sT E x c hu.2]
    exact hle
  have hg : gapR E x c (sInvT E x c (sT E x c T + σ)) ≠ 0 := by
    rw [hsT]; exact (hok _ hst).2.ne'
  have e1 := sT_congr hcE hc3 x
  have e2 := gapR_congr hcE hc3 x
  have e3 := sInvT_congr hcE hc3 x
  rw [e1] at hfin hreach
  rw [e2] at hX
  rw [e2, e3, e1] at hg
  have hlog := logGap_tail hT hα hWd hx hfin hX hreach hg
  rw [← hvT, ← e1, hsT, ← logGap_congr hcE hc3 x, logGap_congr hd3 hd v] at hlog
  refine ⟨?_, hlog⟩
  have hv' : v = gapR (E ∪ E₂) x c T / α := hvT
  rw [hv']
  exact div_pos hX hα

/-- **The key of the restart identity**: every restarted law carried by good pairs gives the
increment event of the log-gap the mass of the log-gap event of the unrestarted family. -/
theorem key_restart {G : ℝ → Measure Curve} (hx : 0 < x)
    (hprob : ∀ y, 0 ≤ y → IsProbabilityMeasure (G y))
    (hdil : ∀ a : ℝ, 0 < a → inChart (dilation a) (G x) = G (a * x))
    (hgood : ∀ y, 0 ≤ y → ∀ᵐ c ∂G y, GoodD c)
    (hEm : MeasurableSet E) (hEg : ∀ c ∈ E, GoodD c) (hEx : ∀ᵐ c ∂G x, c ∈ E)
    (hΨ : ∀ c ∈ E, ∀ ℓ, passT (envL Ψ) ℓ c = sInf (insert 1 {u | u ∈ I ∧ ℓ ≤ sclk E x c u}))
    (hE'E : E' ⊆ E) (hE'C : ∀ c ∈ E', ClockOK E x c) {s t : ℝ≥0} (hst : s ≤ t)
    (hcut : CutAt (passStop (envL Ψ) s) E') {A : Set ℝ} (hA : MeasurableSet A) {a : Curve}
    {U : Region} {f : SphereMap} {ν' : Measure Curve} (hU : IsComp (half \ a.trace) U)
    (hf : ChordChart f U a.finish pole) (hq : MarkQ G x a f ν')
    (hgp : ∀ᵐ d ∂ν', (a, d.map f) ∈ goodPairs (passStop (envL Ψ) s) E') :
    ν' {d | logGap E x (N1_1J.joinC (a, d.map f)) t -
        logGap E x (N1_1J.joinC (a, d.map f)) s ∈ A} =
      G x ((fun c => logGap E x c ((t - s : ℝ≥0) : ℝ≥0∞)) ⁻¹' A) := by
  obtain ⟨v, ⟨hv0, hfv, hbij⟩, rfl⟩ := hq
  have := hprob v hv0
  obtain ⟨E₂, hE₂m, hE₂0, hE₂g⟩ := exists_measurable_ae (hgood v hv0)
  have hE₂ae : ∀ᵐ d ∂G v, d ∈ E₂ := mem_ae_iff.2 hE₂0
  have hall := hgp.and hE₂ae
  have hpath : ∀ d, ((a, d.map f) ∈ goodPairs (passStop (envL Ψ) s) E' ∧ d ∈ E₂) →
      0 < v ∧ logGap E₂ v d ((t - s : ℝ≥0) : ℝ≥0∞) = logGap E x (N1_1J.joinC (a, d.map f)) t -
        logGap E x (N1_1J.joinC (a, d.map f)) s := by
    intro d hd
    have h := tail_logGap hx hEg hE₂g hΨ hE'E hE'C hcut hU hf hfv hbij.mapsTo hd.2 hd.1 (t - s)
    have ht : (s : ℝ≥0∞) + ((t - s : ℝ≥0) : ℝ≥0∞) = t := by
      rw [← ENNReal.coe_add, add_tsub_cancel_of_le hst]
    rw [ht] at h
    exact h
  obtain ⟨d₀, hd₀⟩ := hall.exists
  have hv : 0 < v := (hpath d₀ hd₀).1
  set k : ℝ≥0 := (v / x).toNNReal with hkdef
  have hk : 0 < k := Real.toNNReal_pos.2 (div_pos hv hx)
  have hkx : (k : ℝ) * x = v := by
    rw [hkdef, Real.coe_toNNReal _ (div_pos hv hx).le]
    field_simp
  set E₃ := E ∪ E₂ with hE₃def
  have hE₃m : MeasurableSet E₃ := hEm.union hE₂m
  have hE₃d : ∀ c ∈ E₃, IsDrivenCurve (cf c) := fun c hc => by
    rcases hc with hc | hc
    exacts [(hEg c hc).2.1, (hE₂g c hc).2.1]
  have hmeas := measurable_logGap hE₃m hE₃d
  have hdk : inChart (dilation k) (G x) = G v := by
    rw [hdil k hk, hkx]
  have hmapm : AEMeasurable (fun c : Curve => c.map (dilation k)) (G x) :=
    N17_2Chart.aemeasurable_map isCompact_univ
      (continuous_dilation' (k := (k : ℝ)) (ne_of_gt hk)).continuousOn
      (Eventually.of_forall fun c => subset_univ _)
  have hgx : ∀ᵐ c ∂G x, c ∈ E₃ ∧ GoodD c ∧ c.map (dilation k) ∈ E₃ ∧
      GoodD (c.map (dilation k)) := by
    have h2 : ∀ᵐ c ∂G x, c.map (dilation k) ∈ E₂ := by
      have : ∀ᵐ d ∂(G x).map (fun c : Curve => c.map (dilation k)), d ∈ E₂ := by
        have e : inChart (dilation k) (G x) = (G x).map (fun c : Curve => c.map (dilation k)) := rfl
        rw [← e, hdk]
        exact hE₂ae
      exact (ae_map_iff hmapm hE₂m).1 this
    filter_upwards [hEx, h2] with c hc hc2
    exact ⟨Or.inl hc, hEg c hc, Or.inr hc2, hE₂g _ hc2⟩
  have hΦ : AEMeasurable (fun c => (fun Y : ℝ≥0∞ → ℝ => Y ((t - s : ℝ≥0) : ℝ≥0∞))
      (logGap E₃ (k * x) c)) (G v) := by
    rw [hkx]
    exact (hmeas v _).aemeasurable
  have hlaw := map_logGap_eq (x := x) (Φ := fun Y : ℝ≥0∞ → ℝ => Y ((t - s : ℝ≥0) : ℝ≥0∞))
    hk hdk hgx hΦ
  rw [hkx] at hlaw
  have hA1 : ((G v).map fun c => logGap E₃ v c ((t - s : ℝ≥0) : ℝ≥0∞)) A =
      ((G x).map fun c => logGap E₃ x c ((t - s : ℝ≥0) : ℝ≥0∞)) A := by
    rw [← hlaw]
  rw [Measure.map_apply (hmeas v _) hA, Measure.map_apply (hmeas x _) hA] at hA1
  calc G v {d | logGap E x (N1_1J.joinC (a, d.map f)) t -
          logGap E x (N1_1J.joinC (a, d.map f)) s ∈ A}
        = G v ((fun d => logGap E₃ v d ((t - s : ℝ≥0) : ℝ≥0∞)) ⁻¹' A) := by
          refine measure_congr (eventuallyEq_set.2 ?_)
          filter_upwards [hall] with d hd
          obtain ⟨-, h⟩ := hpath d hd
          simp only [mem_preimage]
          rw [← h, logGap_congr hd.2 (show d ∈ E₃ from Or.inr hd.2) v]
      _ = G x ((fun c => logGap E₃ x c ((t - s : ℝ≥0) : ℝ≥0∞)) ⁻¹' A) := hA1
      _ = G x ((fun c => logGap E x c ((t - s : ℝ≥0) : ℝ≥0∞)) ⁻¹' A) := by
          refine measure_congr (eventuallyEq_set.2 ?_)
          filter_upwards [hEx] with c hc
          simp only [mem_preimage]
          rw [logGap_congr (Or.inl hc : c ∈ E₃) hc x]

/-- **The product formula for the log-gap increments at the s-clock stops.** -/
theorem mul_logGap {G : ℝ → Measure Curve} (hx : 0 < x)
    (hprob : ∀ y, 0 ≤ y → IsProbabilityMeasure (G y))
    (hdil : ∀ a : ℝ, 0 < a → inChart (dilation a) (G x) = G (a * x))
    (hgood : ∀ y, 0 ≤ y → ∀ᵐ c ∂G y, GoodD c) (hR : RestartU (G x) (MarkQ G x))
    (hEm : MeasurableSet E) (hEg : ∀ c ∈ E, GoodD c) (hEx : ∀ᵐ c ∂G x, c ∈ E)
    (hΨv : ∀ ℓ, (passStop (envL Ψ) ℓ).Valid)
    (hΨ : ∀ c ∈ E, ∀ ℓ, passT (envL Ψ) ℓ c = sInf (insert 1 {u | u ∈ I ∧ ℓ ≤ sclk E x c u}))
    (hE'm : MeasurableSet E') (hE'x : ∀ᵐ c ∂G x, c ∈ E') (hE'E : E' ⊆ E)
    (hE'C : ∀ c ∈ E', ClockOK E x c) {s t : ℝ≥0} (hst : s ≤ t)
    (hcut : CutAt (passStop (envL Ψ) s) E') {A : Set ℝ} (hA : MeasurableSet A)
    {B : Set Curve} (hB : MeasurableSet B) :
    G x ((passStop (envL Ψ) s).live ∩ (passStop (envL Ψ) s).cut ⁻¹' B ∩
        (fun c => logGap E x c t - logGap E x c s) ⁻¹' A) =
      G x ((passStop (envL Ψ) s).live ∩ (passStop (envL Ψ) s).cut ⁻¹' B) *
        G x ((fun c => logGap E x c ((t - s : ℝ≥0) : ℝ≥0∞)) ⁻¹' A) := by
  have hEd : ∀ c ∈ E, IsDrivenCurve (cf c) := fun c hc => (hEg c hc).2.1
  have hΔ : Measurable fun c => logGap E x c t - logGap E x c s :=
    (measurable_logGap hEm hEd x _).sub (measurable_logGap hEm hEd x _)
  exact restart_mul hR (hΨv s) hE'm hE'x hcut hΔ hA
    (fun a U f ν' hU hf hq hgp => key_restart hx hprob hdil hgood hEm hEg hEx hΨ hE'E hE'C hst
      hcut hA hU hf hq hgp) hB

/-- **The passage of a positive level** is interior, and the s-clock has the level there. -/
theorem passT_spec
    (hΨ : ∀ c ∈ E, ∀ ℓ, passT (envL Ψ) ℓ c = sInf (insert 1 {u | u ∈ I ∧ ℓ ≤ sclk E x c u}))
    {c : Curve} (hcE : c ∈ E) (hcd : IsDrivenCurve (cf c)) (hC : ClockOK E x c) {s : ℝ≥0}
    (hs : 0 < s) :
    0 < passT (envL Ψ) s c ∧ passT (envL Ψ) s c < 1 ∧ sclk E x c (passT (envL Ψ) s c) = s := by
  set S := {u | u ∈ I ∧ (s : ℝ≥0∞) ≤ sclk E x c u} with hSdef
  have hτe : passT (envL Ψ) s c = sInf (insert 1 S) := hΨ c hcE _
  have hbdd : BddBelow (insert 1 S) := ⟨0, by
    rintro u (rfl | hu)
    · norm_num
    · exact hu.1.1⟩
  obtain ⟨u, hu, hle⟩ := (hC.2 s ENNReal.coe_ne_top).1
  have hτ1 : passT (envL Ψ) s c < 1 := by
    rw [hτe]
    exact lt_of_le_of_lt (csInf_le hbdd (mem_insert_of_mem _ ⟨⟨hu.1, hu.2.le⟩, hle⟩)) hu.2
  have hτ0 : 0 < passT (envL Ψ) s c := by
    rcases (passT_mem (Φ := envL Ψ) (ℓ := (s : ℝ≥0∞)) c).1.lt_or_eq with h | h
    · exact h
    exfalso
    have h0 : sclk E x c 0 = 0 := by
      rw [sclk_eq_sT E x c zero_lt_one, zero_div, hcd.capClock_zero]
      unfold sT
      rw [Ico_self, Measure.restrict_empty, lintegral_zero_measure]
    have hc0 := hC.1 0 ⟨le_rfl, zero_lt_one⟩
    have hs' : sclk E x c 0 < s := by rw [h0]; exact ENNReal.coe_pos.2 hs
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 (hc0.eventually (gt_mem_nhds hs'))
    have hlt : sInf (insert 1 S) < min δ 1 := by
      rw [← hτe, ← h]; exact lt_min hδ zero_lt_one
    obtain ⟨w, hw, hwlt⟩ := exists_lt_of_csInf_lt (insert_nonempty _ _) hlt
    have hw1 : w < 1 := lt_of_lt_of_le hwlt (min_le_right _ _)
    rcases hw with rfl | hw
    · exact lt_irrefl _ hw1
    have hwd : dist w 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hw.1.1]
      exact lt_of_lt_of_le hwlt (min_le_left _ _)
    have h3 : sclk E x c w < s := hball ⟨hwd, ⟨hw.1.1, hw1⟩⟩
    exact absurd hw.2 (not_le.2 h3)
  exact ⟨hτ0, hτ1, sclk_cut_eq hτ0 hτ1 hτe hC.1⟩

/-- **The s-clock stops at positive levels cut at interior times.** -/
theorem cutAt_sclk (hEg : ∀ c ∈ E, GoodD c)
    (hΨ : ∀ c ∈ E, ∀ ℓ, passT (envL Ψ) ℓ c = sInf (insert 1 {u | u ∈ I ∧ ℓ ≤ sclk E x c u}))
    (hE'E : E' ⊆ E) (hE'C : ∀ c ∈ E', ClockOK E x c) {s : ℝ≥0} (hs : 0 < s) :
    CutAt (passStop (envL Ψ) s) E' := by
  intro c hc _
  have hcE := hE'E hc
  obtain ⟨⟨hch, -, hfirst⟩, hcd, -⟩ := hEg c hcE
  obtain ⟨hτ0, hτ1, -⟩ := passT_spec hΨ hcE hcd (hE'C c hc) hs
  set τ := passT (envL Ψ) (s : ℝ≥0∞) c with hτdef
  have hτI : τ ∈ I := passT_mem c
  have hL : 0 < Lc c := Lc_pos_of_ne (by
    rw [show c.start = pt 0 from hch.1, show c.finish = pole from hch.2.1]
    exact OnePoint.coe_ne_infty 0)
  have hend : c.run τ ≠ c.run 1 := by
    rw [show c.run 1 = pole from hch.2.1]
    exact run_ne_pole_of hfirst ⟨hτI.1, hτ1⟩
  exact ⟨τ, ⟨hτ0, hτ1⟩, passStop_cut c, hL, hend⟩

/-- **A curve with a good s-clock is live at the stops of positive level.** -/
theorem mem_live_sclk (hEg : ∀ c ∈ E, GoodD c)
    (hΨ : ∀ c ∈ E, ∀ ℓ, passT (envL Ψ) ℓ c = sInf (insert 1 {u | u ∈ I ∧ ℓ ≤ sclk E x c u}))
    (henv : ∀ c ∈ E, ∀ v ∈ I, envL Ψ (c.part 0 v) = sclk E x c v) {c : Curve} (hcE : c ∈ E)
    (hC : ClockOK E x c) {s : ℝ≥0} (hs : 0 < s) : c ∈ (passStop (envL Ψ) s).live := by
  obtain ⟨⟨hch, -, -⟩, hcd, -⟩ := hEg c hcE
  obtain ⟨-, hτ1, hcl⟩ := passT_spec hΨ hcE hcd hC hs
  have hL : 0 < Lc c := Lc_pos_of_ne (by
    rw [show c.start = pt 0 from hch.1, show c.finish = pole from hch.2.1]
    exact OnePoint.coe_ne_infty 0)
  refine ⟨?_, fun h => ?_⟩
  · show (s : ℝ≥0∞) ≤ envL Ψ (c.part 0 (passT (envL Ψ) s c))
    rw [henv c hcE _ (passT_mem c), hcl]
  · have h' : c.part 0 (passT (envL Ψ) s c) = c := h
    have := congrArg Lc h'
    rw [Lc_part c (passT_mem c)] at this
    have h1 : passT (envL Ψ) s c = 1 := by
      have := mul_right_cancel₀ hL.ne' (this.trans (one_mul (Lc c)).symm)
      exact this
    exact absurd h1 hτ1.ne

/-- `exists_sclk_stop`, with the envelope read on the prefixes of the curves of `E`. -/
theorem exists_sclk_stop' {E : Set Curve} (hE : MeasurableSet E) (hg : ∀ c ∈ E, GoodD c)
    (x : ℝ) :
    ∃ Ψ : ℚ → Curve → ℝ≥0∞, (∀ ℓ, (passStop (envL Ψ) ℓ).Valid) ∧
      (∀ c ∈ E, ∀ ℓ, passT (envL Ψ) ℓ c = sInf (insert 1 {u | u ∈ I ∧ ℓ ≤ sclk E x c u})) ∧
      ∀ c ∈ E, ∀ v ∈ I, envL Ψ (c.part 0 v) = sclk E x c v := by
  obtain ⟨Ψ, hΨm, hΨ⟩ := exists_prefix_clock_on hE
    (measurable_sclk_cut hE (fun c hc => (hg c hc).2.1) x)
    (fun r hr c hc c' hc' hrc hrc' h => sclk_of_part hc hc' (hg c hc) (hg c' hc')
      ⟨div_nonneg hr (Lc_nonneg c), (div_le_one (hg c hc).1.Lc_pos).2 hrc⟩
      ⟨div_nonneg hr (Lc_nonneg c'), (div_le_one (hg c' hc').1.Lc_pos).2 hrc'⟩ h)
  refine ⟨Ψ, passStop_envL_valid hΨm, fun c hc ℓ => ?_, fun c hc v hv => ?_⟩
  · exact passT_envL_eq (hg c hc).1.Lc_pos (hΨ c hc) (sclk_mono (hg c hc).2.1)
      (fun u hu hu0 => sclk_leftCont (hg c hc) hu hu0) ℓ
  · exact envL_part_of (hg c hc).1.Lc_pos (hΨ c hc) (sclk_mono (hg c hc).2.1)
      (fun u hu hu0 => sclk_leftCont (hg c hc) hu hu0) hv

end Key

end IGBlueprint.Lib.N1_1
