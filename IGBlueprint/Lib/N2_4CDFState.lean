import InteractingSLE.Spec.Sec4.Aux25Ident

/-! A regularized pair of gaps for arbitrary separated weights. The passive drift
is integrated directly, so at weight −2 we still retain the force integral. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N2_4
open InteractingSLE InteractingSLE.Aux25

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {𝓖 : Filtration ℝ≥0 mΩ}
  {B : ℝ≥0 → Ω → ℝ} {ω : Ω} {sk ρ c x y : ℝ}

theorem signed_lipschitz (r : ℝ) (hc : 0 < c) :
    LipschitzWith (Real.toNNReal (|r| / c ^ 2)) (Bessel.regDrift r c) := by
  rcases le_total 0 r with hr|hr
  · rw [abs_of_nonneg hr]
    exact Bessel.lipschitzWith_regDrift hr hc
  · rw [abs_of_nonpos hr]
    intro a b
    have h := Bessel.lipschitzWith_regDrift (neg_nonneg.2 hr) hc a b
    simpa only [Bessel.regDrift,neg_div,edist_neg_neg] using h

theorem signed_bound (r : ℝ) (hc : 0 < c) (u : ℝ) :
    |Bessel.regDrift r c u| ≤ |r| / c := by
  unfold Bessel.regDrift
  rw [abs_div, abs_of_pos (hc.trans_le (le_max_right u c))]
  exact div_le_div_of_nonneg_left (abs_nonneg _) hc (le_max_right _ _)

def shiftRate (sk ρ c x : ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :=
  Bessel.regDrift ρ c (tU1 sk ρ c (fun _ => x) B t ω - (sk * B t ω - x))

def gapShift (sk ρ c x : ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :=
  ∫ s in (0 : ℝ)..t, shiftRate sk ρ c x B s.toNNReal ω

def passiveIncrement (sk ρ c x y : ℝ) (B : ℝ≥0 → Ω → ℝ) :=
  Sec2.markFlow (Bessel.regDrift 2 c) 0 (fun _ => ⊤)
    (fun t ω => sk * B t ω - y - gapShift sk ρ c x B t ω)

def pairState (sk ρ c y x : ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : StateE 0 1 :=
  (0, fun _ => x + tU1 sk ρ c (fun _ => x) B t ω, fun _ => 0,
    y + passiveIncrement sk ρ c x y B t ω + gapShift sk ρ c x B t ω)

def pairDrift (sk ρ c : ℝ) (p : StateE 0 1 × ℝ) : StateE 0 1 :=
  (0, fun _ => Bessel.regDrift (2 + ρ) c (gapU sk 0 p), fun _ => 0,
    Bessel.regDrift 2 c (gapX sk p) + Bessel.regDrift ρ c (gapU sk 0 p))

theorem continuous_pairDrift (hc : 0 < c) : Continuous (pairDrift sk ρ c) := by
  have hU := continuous_gapU (nL := 0) sk (0 : Fin 1)
  have hX := continuous_gapX (nL := 0) (nR := 1) sk
  refine continuous_const.prodMk (Continuous.prodMk ?_ (continuous_const.prodMk ?_))
  · exact continuous_pi fun _ => (signed_lipschitz _ hc).continuous.comp hU
  · exact ((signed_lipschitz _ hc).continuous.comp hX).add
      ((signed_lipschitz _ hc).continuous.comp hU)

theorem signed_flow {r : ℝ} {W : ℝ≥0 → Ω → ℝ}
    (hc : 0 < c) (hW : Continuous (W · ω)) :
    let f := Sec2.markFlow (Bessel.regDrift r c) 0 (fun _ => ⊤) W
    Continuous (f · ω) ∧ ∀ t : ℝ≥0, f t ω =
      ∫ s in (0 : ℝ)..t, Bessel.regDrift r c (f s.toNNReal ω - W s.toNNReal ω) := by
  obtain ⟨h₁,h₂⟩ := Sec2.markFlow_eq_of_continuousOn (y := 0) (ζ := fun _ : Ω => (⊤ : ℝ≥0∞))
    (W := W) (signed_lipschitz r hc) (signed_bound r hc) hW.continuousOn
  exact ⟨continuousOn_univ.1 (h₁.mono fun _ _ => ENNReal.coe_lt_top),
    fun t => by simpa only [zero_add] using h₂ t ENNReal.coe_lt_top⟩

theorem continuous_forceInc (hc : 0 < c) (hBc : Continuous (B · ω)) :
    Continuous (fun t => tU1 sk ρ c (fun _ => x) B t ω) :=
  (signed_flow (r := 2+ρ) (W := fun t z => sk * B t z - x) hc
    ((continuous_const.mul hBc).sub continuous_const)).1

theorem continuous_shiftRate (hc : 0 < c) (hBc : Continuous (B · ω)) :
    Continuous (fun t => shiftRate sk ρ c x B t ω) :=
  (signed_lipschitz _ hc).continuous.comp ((continuous_forceInc hc hBc).sub
    ((continuous_const.mul hBc).sub continuous_const))

theorem continuous_gapShift (hc : 0 < c) (hBc : Continuous (B · ω)) :
    Continuous (fun t => gapShift sk ρ c x B t ω) := by
  have h := (continuous_shiftRate (sk := sk) (ρ := ρ) (x := x) hc hBc).comp continuous_real_toNNReal
  exact (intervalIntegral.continuous_primitive (μ := volume) (fun a b => h.intervalIntegrable a b) 0).comp NNReal.continuous_coe

theorem continuous_pairState (hc : 0 < c) (hBc : Continuous (B · ω)) :
    Continuous (fun t => pairState sk ρ c y x B t ω) := by
  have h := continuous_gapShift (sk := sk) (ρ := ρ) (x := x) hc hBc
  have hf := (signed_flow (r := 2)
    (W := fun t z => sk * B t z - y - gapShift sk ρ c x B t z) hc
    (((continuous_const.mul hBc).sub continuous_const).sub h)).1
  refine continuous_const.prodMk (Continuous.prodMk ?_ (continuous_const.prodMk ?_))
  · exact continuous_pi fun _ => continuous_const.add (continuous_forceInc hc hBc)
  · exact (continuous_const.add hf).add h

theorem measurable_forceInc (hc : 0 < c) (hB : ∀ t, Measurable[𝓖 t] (B t)) (t : ℝ≥0) :
    Measurable[𝓖 t] (tU1 sk ρ c (fun _ => x) B t) :=
  Sec2.measurable_markFlow (signed_lipschitz _ hc).continuous.measurable
    (adaptedBefore_top fun s => ((hB s).const_mul sk).sub measurable_const) t

theorem measurable_gapShift (hc : 0 < c) (hB : ∀ t, Measurable[𝓖 t] (B t))
    (hBc : ∀ ω, Continuous (B · ω)) (t : ℝ≥0) :
    Measurable[𝓖 t] (gapShift sk ρ c x B t) := by
  let f (s : ℝ) := shiftRate sk ρ c x B (min s.toNNReal t)
  have hc' (ω : Ω) : Continuous (fun s => f s ω) :=
    (continuous_shiftRate hc (hBc ω)).comp (continuous_real_toNNReal.min continuous_const)
  have hm (s : ℝ) : Measurable[𝓖 t] (f s) := by
    refine Measurable.mono ?_ (𝓖.mono (min_le_right s.toNNReal t)) le_rfl
    exact (signed_lipschitz ρ hc).continuous.measurable.comp
      ((measurable_forceInc hc hB _).sub (((hB _).const_mul sk).sub measurable_const))
  have he : gapShift sk ρ c x B t = fun ω => ∫ s in Ioc (0 : ℝ) t, f s ω := by
    funext ω
    rw [gapShift, intervalIntegral.integral_of_le t.coe_nonneg]
    exact setIntegral_congr_fun measurableSet_Ioc fun s hs => by
      unfold f
      rw [min_eq_left ((Real.toNNReal_le_iff_le_coe).2 hs.2)]
  rw [he]
  letI : MeasurableSpace Ω := 𝓖 t
  have hj : Measurable (Function.uncurry f) :=
    measurable_uncurry_of_continuous_of_measurable hc' hm
  exact ((hj.comp measurable_swap).stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ioc (0 : ℝ) t))).measurable

theorem measurable_pairState (hc : 0 < c) (hB : ∀ t, Measurable[𝓖 t] (B t))
    (hBc : ∀ ω, Continuous (B · ω)) (t : ℝ≥0) :
    Measurable[𝓖 t] (pairState sk ρ c y x B t) := by
  have hm := measurable_gapShift (x := x) (sk := sk) (ρ := ρ) hc hB hBc
  have hp : Measurable[𝓖 t] (passiveIncrement sk ρ c x y B t) :=
    Sec2.measurable_markFlow (signed_lipschitz _ hc).continuous.measurable
      (adaptedBefore_top fun s => (((hB s).const_mul sk).sub measurable_const).sub (hm s)) t
  unfold pairState
  refine measurable_const.prodMk (Measurable.prodMk ?_ (measurable_const.prodMk ?_))
  · exact @Measurable.of_eval Ω (Fin 1) (fun _ => ℝ) (𝓖 t) _ _ fun _ =>
      measurable_const.add (measurable_forceInc hc hB t)
  · exact (measurable_const.add hp).add (hm t)

theorem pairState_eq (hc : 0 < c) (hBc : Continuous (B · ω)) (t : ℝ≥0) :
    pairState sk ρ c y x B t ω = pairState sk ρ c y x B 0 ω +
      ∫ s in (0 : ℝ)..t, pairDrift sk ρ c (statePath (pairState sk ρ c y x B) B s.toNNReal ω) := by
  let Λ := pairState sk ρ c y x B
  let z (s : ℝ) := statePath Λ B s.toNNReal ω
  have hpc : Continuous z :=
    ((continuous_pairState hc hBc).prodMk hBc).comp continuous_real_toNNReal
  have h₁ := (signed_flow (r := 2+ρ) (W := fun t v => sk * B t v - x) hc
    ((continuous_const.mul hBc).sub continuous_const)).2 t
  have h₂ := (signed_flow (r := 2)
    (W := fun t v => sk * B t v - y - gapShift sk ρ c x B t v) hc
    (((continuous_const.mul hBc).sub continuous_const).sub (continuous_gapShift hc hBc))).2 t
  have hu (s : ℝ) : gapU sk 0 (z s) =
      tU1 sk ρ c (fun _ => x) B s.toNNReal ω - (sk * B s.toNNReal ω - x) := by
    simp only [gapU, stW, z, statePath, Λ, pairState]
    ring
  have hv (s : ℝ) : gapX sk (z s) = passiveIncrement sk ρ c x y B s.toNNReal ω -
      (sk * B s.toNNReal ω - y - gapShift sk ρ c x B s.toNNReal ω) := by
    simp only [gapX, stW, z, statePath, Λ, pairState]
    ring
  have hint : IntervalIntegrable (fun s : ℝ => pairDrift sk ρ c (z s)) volume 0 t :=
    ((continuous_pairDrift hc).comp hpc).intervalIntegrable _ _
  obtain ⟨e₁,e₂,e₃⟩ := integral_stateE01 hint
  have hf : tU1 sk ρ c (fun _ => x) B 0 ω = 0 := Sec2.markFlow_zero _ _ _ _ ω
  have hp : passiveIncrement sk ρ c x y B 0 ω = 0 := Sec2.markFlow_zero _ _ _ _ ω
  have hs : gapShift sk ρ c x B 0 ω = 0 := by simp [gapShift]
  change Λ t ω = Λ 0 ω + ∫ s in (0 : ℝ)..t, pairDrift sk ρ c (z s)
  refine stateE01_ext ?_ ?_ ?_
  · rw [Prod.fst_add, e₁]
    simp [Λ,pairState,pairDrift]
  · rw [Prod.snd_add, Prod.fst_add, Pi.add_apply, e₂]
    change x + tU1 sk ρ c (fun _ => x) B t ω =
      x + tU1 sk ρ c (fun _ => x) B 0 ω +
        ∫ s in (0 : ℝ)..t, Bessel.regDrift (2+ρ) c (gapU sk 0 (z s))
    simp only [hu, hf, add_zero]
    exact congrArg (x + ·) h₁
  · rw [Prod.snd_add, Prod.snd_add, Prod.snd_add, e₃]
    have hi₁ : IntervalIntegrable (fun s => Bessel.regDrift 2 c (gapX sk (z s))) volume 0 t :=
      ((signed_lipschitz _ hc).continuous.comp ((continuous_gapX sk).comp hpc)).intervalIntegrable _ _
    have hi₂ : IntervalIntegrable (fun s => Bessel.regDrift ρ c (gapU sk 0 (z s))) volume 0 t :=
      ((signed_lipschitz _ hc).continuous.comp ((continuous_gapU sk 0).comp hpc)).intervalIntegrable _ _
    simp only [Λ, pairState, hp, hs, add_zero, pairDrift]
    rw [intervalIntegral.integral_add hi₁ hi₂, ← add_assoc]
    simp only [hu, hv]
    exact congrArg (fun r => y + r + gapShift sk ρ c x B t ω) h₂

end IGBlueprint.Lib.N2_4
