import IGBlueprint.Lib.N25_2Bump

/-!
# Node 25.2, (R5): one side of the comparison

`side_bound`: let `Z` be Dirichlet noise on `W ⊇ B̄(z, 3r + 1 + δ)` and `K` an independent field,
harmonic on `W`. If the increments `K(ψ_y) − K(ψ_z)` of the radial bumps of radius `δ` have
second moments at most `V` for `y ∈ B̄(z, 3r)`, then the phased law of `Z + K` on `B(z, r)` is
within `c₁ √V / ∫ψ` of the phased law of `Z` alone, with `c₁` depending only on `r`.

The route: the oscillation of the harmonic function on `B(z, 2r)` is at most a multiple of its
mean oscillation over `B̄(z, 3r)` (`abs_sub_le_integral_of_harmonic`), which is read off the bumps
(`famT_eval`); the cut-off (`exists_cut`) and one shift (`tv_osc_step`) bound the variation at a
fixed harmonic part, and the mixture over the harmonic part (`tv_mix`) is controlled through
Tonelli and Cauchy–Schwarz (`tonelli_bound`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Metric TopologicalSpace
open scoped ENNReal

namespace IGBlueprint.Lib.N25_2

open IGBlueprint LQGMetric LQGMetric.GM InteractingSLE.GFF

/-- **Tonelli and Cauchy–Schwarz.** -/
theorem tonelli_bound {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {S : Set ℂ} (hS : volume S < ∞) {D : Ω → ℂ → ℝ} (hD : Measurable (Function.uncurry D))
    (hint : ∀ ω, IntegrableOn (D ω) S) {V : ℝ}
    (hV : ∀ y ∈ S, MemLp (fun ω => D ω y) 2 P ∧ ∫ ω, D ω y ^ 2 ∂P ≤ V) :
    Integrable (fun ω => ∫ y in S, |D ω y|) P ∧
      ∫ ω, (∫ y in S, |D ω y|) ∂P ≤ (volume S).toReal * Real.sqrt V := by
  set F : Ω × ℂ → ℝ≥0∞ := fun p => ENNReal.ofReal |D p.1 p.2| with hFdef
  have hF : Measurable F := ENNReal.measurable_ofReal.comp hD.abs
  have e : ∀ ω, ∫ y in S, |D ω y| = (∫⁻ y in S, F (ω, y)).toReal := fun ω =>
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun y => abs_nonneg _)
      (hint ω).abs.aestronglyMeasurable
  have hm : Measurable fun ω => ∫⁻ y in S, F (ω, y) := hF.lintegral_prod_right'
  have hy : ∀ y ∈ S, ∫⁻ ω, F (ω, y) ∂P ≤ ENNReal.ofReal (Real.sqrt V) := by
    intro y hyS
    obtain ⟨hL, hb⟩ := hV y hyS
    rw [← ofReal_integral_eq_lintegral_ofReal (hL.integrable one_le_two).abs
      (Eventually.of_forall fun ω => abs_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ((integral_abs_le_sqrt hL).trans ?_)
    exact Real.sqrt_le_sqrt hb
  have htot : ∫⁻ ω, (∫⁻ y in S, F (ω, y)) ∂P ≤ ENNReal.ofReal (Real.sqrt V) * volume S := by
    rw [lintegral_lintegral_swap (f := fun ω y => F (ω, y)) hF.aemeasurable]
    calc ∫⁻ y in S, (∫⁻ ω, F (ω, y) ∂P) ≤ ∫⁻ _y in S, ENNReal.ofReal (Real.sqrt V) :=
          setLIntegral_mono measurable_const hy
      _ = _ := by rw [setLIntegral_const]
  have hfin : ∫⁻ ω, (∫⁻ y in S, F (ω, y)) ∂P ≠ ∞ :=
    (htot.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hS)).ne
  simp_rw [e]
  refine ⟨integrable_toReal_of_lintegral_ne_top hm.aemeasurable hfin, ?_⟩
  have hae : ∀ᵐ ω ∂P, ∫⁻ y in S, F (ω, y) < ∞ := ae_lt_top hm hfin
  rw [integral_toReal hm.aemeasurable hae]
  calc (∫⁻ ω, (∫⁻ y in S, F (ω, y)) ∂P).toReal
      ≤ (ENNReal.ofReal (Real.sqrt V) * volume S).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hS).ne htot
    _ = (volume S).toReal * Real.sqrt V := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _), mul_comm]

/-- the constant of the mean value bound at radius `r` -/
def oscC (r : ℝ) : ℝ := expNegInvGlue (r ^ 2) / ∫ y, radProf r y

theorem oscC_nonneg {r : ℝ} (hr : 0 < r) : 0 ≤ oscC r :=
  div_nonneg (expNegInvGlue.nonneg _) (integral_radProf_pos hr).le

/-- **Oscillation by mean oscillation.** -/
theorem osc_le {W : Window} {gh : ℂ → ℝ} (hgh : Harmonic (points W) gh) {z : ℂ} {r : ℝ}
    (hr : 0 < r) (hW : closedBall z (3 * r) ⊆ points W) {w : ℂ} (hw : w ∈ ball z (2 * r)) :
    |gh w - gh z| ≤ oscC r * ∫ y in closedBall z (3 * r), |gh y - gh z| := by
  have hB : closedBall w r ⊆ closedBall z (3 * r) := by
    intro x hx
    rw [mem_closedBall] at hx ⊢
    rw [mem_ball] at hw
    linarith [dist_triangle x w z]
  have h1 := abs_sub_le_integral_of_harmonic W.isOpen hgh hr (hB.trans hW) (gh z)
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (oscC_nonneg hr))
  have hint : IntegrableOn (fun y => |gh y - gh z|) (closedBall z (3 * r)) :=
    ((hgh.continuousOn.mono hW).sub continuousOn_const).abs.integrableOn_compact
      (isCompact_closedBall _ _)
  exact setIntegral_mono_set hint (Eventually.of_forall fun y => abs_nonneg _)
    (Eventually.of_forall hB)

theorem integral_prof_pos {δ : ℝ} (hδ : 0 < δ) : 0 < ∫ x, prof δ x := by
  rw [integral_prof hδ.le]
  exact mul_pos (by positivity) integral_prof_one_pos

/-- **One side.** -/
theorem side_bound {r : ℝ} (hr : 0 < r) (z : ℂ) : ∃ c₁ : ℝ, 0 ≤ c₁ ∧
    ∀ (W : Window) (δ : ℝ) (hδ : 0 < δ)
      (hK : ((famK z (3 * r) δ : Compacts ℂ) : Set ℂ) ⊆ (W : Set ℂ)),
      ball z (4 * r) ⊆ points W → ZBAdmissible W →
      ∀ {g : Gauge}, g.plane →
      ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {Z K : Ω → Fld W}, Measurable Z → Measurable K → IsZeroBoundaryGFF W Z P →
        IndepFun Z K P → (∀ᵐ ω ∂P, HarmonicDist (K ω) (points W)) →
      ∀ V : ℝ, (∀ y ∈ closedBall z (3 * r),
        MemLp (fun ω => K ω (famT z (3 * r) hδ hK y) - K ω (famT z (3 * r) hδ hK z)) 2 P ∧
        ∫ ω, (K ω (famT z (3 * r) hδ hK y) - K ω (famT z (3 * r) hδ hK z)) ^ 2 ∂P ≤ V) →
      tv ((P.prod unif).map fun q =>
          phased g (restrictDist (win (ball z r)) (Z q.1 + K q.1)) q.2)
        (((gffLaw W fun _ => 0).prod unif).map fun p =>
          phased g (restrictDist (win (ball z r)) p.1) p.2) ≤
        c₁ * Real.sqrt V / ∫ x, prof δ x := by
  obtain ⟨K₀, hK₀0, hcut⟩ := exists_cut hr
  set cB := closedBall z (3 * r)
  refine ⟨Real.sqrt (2 * K₀) * oscC r * (volume cB).toReal,
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (oscC_nonneg hr)) ENNReal.toReal_nonneg, ?_⟩
  intro W δ hδ hK hball hadm g hg Ω _ P _ Z K hZm hKm hZ hind hharm V hV
  haveI := isProb_unif
  haveI := measurableAdd₂_fld (U := W)
  haveI : IsProbabilityMeasure (gffLaw W fun _ => 0) :=
    isProbabilityMeasure_gffLaw hadm (m := fun _ => 0) locallyIntegrableOn_zero
  set B := win (ball z r)
  set I := ∫ x, prof δ x
  have hI : 0 < I := integral_prof_pos hδ
  set T := famT z (3 * r) hδ hK
  have hBne : (points B).Nonempty := ⟨z, by rw [points_ballWin]; exact mem_ball_self hr⟩
  have hWne : (points W).Nonempty := ⟨z, hball (mem_ball_self (by positivity))⟩
  have hcBW : cB ⊆ points W := fun x hx => hK (by
    show x ∈ closedBall z (3 * r + 1 + δ)
    exact closedBall_subset_closedBall (by linarith) hx)
  set D : Ω → ℂ → ℝ := fun ω y => K ω (T y) - K ω (T z)
  have hD : Measurable (Function.uncurry D) :=
    (measurable_pair_famT hδ hK hKm).sub
      (((measurable_distOn_apply _).comp hKm).comp measurable_fst)
  have hint : ∀ ω, IntegrableOn (D ω) cB := fun ω =>
    (((map_continuous (K ω)).comp (continuous_famT hδ hK)).sub
      continuous_const).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  obtain ⟨hSint, hSle⟩ := tonelli_bound measure_closedBall_lt_top hD hint hV
  set S : Ω → ℝ := fun ω => ∫ y in cB, |D ω y|
  have hS0 : ∀ ω, 0 ≤ S ω := fun ω => integral_nonneg fun y => abs_nonneg _
  have hR : Measurable (restrictDist (D := W) B) := measurable_restrictDist B
  have hΦ : Measurable fun p : Fld W × (Fld W × ℝ) => phased g (restrictDist B (p.2.1 + p.1)) p.2.2 :=
    (measurable_phased hBne hg).comp
      ((hR.comp ((measurable_fst.comp measurable_snd).add measurable_fst)).prodMk
        (measurable_snd.comp measurable_snd))
  have hΦ' : Measurable fun p : Fld W × (Fld W × ℝ) => phased g (restrictDist B p.2.1) p.2.2 :=
    (measurable_phased hBne hg).comp
      ((hR.comp (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd))
  have hPZ : P.map Z = gffLaw W fun _ => 0 := map_eq_gffLaw_zero hadm hZ
  have hH : Measurable fun p : Fld W × ℝ => phased g (restrictDist B p.1) p.2 :=
    (measurable_phased hBne hg).comp ((hR.comp measurable_fst).prodMk measurable_snd)
  have hright : ((gffLaw W fun _ => 0).prod unif).map
      (fun p => phased g (restrictDist B p.1) p.2) =
      (P.prod unif).map fun q => phased g (restrictDist B (Z q.1)) q.2 := by
    rw [← hPZ]
    have := Measure.map_prod_map P unif hZm measurable_id
    rw [Measure.map_id] at this
    rw [this, Measure.map_map hH (hZm.prodMap measurable_id)]
    simp only [Function.comp_def, Prod.map, id]
  rw [hright]
  -- the bound for each `ε`
  have key : ∀ ε : ℝ, 0 < ε →
      tv ((P.prod unif).map fun q => phased g (restrictDist B (Z q.1 + K q.1)) q.2)
        ((P.prod unif).map fun q => phased g (restrictDist B (Z q.1)) q.2) ≤
      ∫ ω, Real.sqrt (2 * K₀) * (oscC r / I * S ω + ε) ∂P := by
    intro ε hε
    refine tv_mix (Φ := fun x k t => phased g (restrictDist B (x + k)) t)
      (Φ' := fun x _ t => phased g (restrictDist B x) t) hZm hKm hind hΦ hΦ'
      (((hSint.const_mul (oscC r / I)).add (integrable_const ε)).const_mul _) ?_
    filter_upwards [hharm] with ω hω
    obtain ⟨gh, hgh, hrep⟩ := hω
    rw [hPZ]
    set s := oscC r / I * S ω + ε
    have hs : 0 < s := add_pos_of_nonneg_of_pos
      (mul_nonneg (div_nonneg (oscC_nonneg hr) hI.le) (hS0 ω)) hε
    have hDy : ∀ y ∈ cB, D ω y = I * (gh y - gh z) := by
      intro y hy
      simp only [D, T]
      rw [famT_eval hδ hK hgh hrep, famT_eval hδ hK hgh hrep, cutw_eq_one hy,
        cutw_eq_one (mem_closedBall_self (by positivity))]
      ring
    have hmean : ∫ y in cB, |gh y - gh z| = S ω / I := by
      rw [eq_div_iff hI.ne']
      simp only [S]
      rw [← integral_mul_const]
      refine setIntegral_congr_fun measurableSet_closedBall fun y hy => ?_
      rw [hDy y hy, abs_mul, abs_of_pos hI]
      ring
    have hosc : ∀ w ∈ ball z (2 * r), |gh w - gh z| ≤ s := by
      intro w hw
      refine (osc_le hgh hr hcBW hw).trans ?_
      rw [hmean]
      have : oscC r * (S ω / I) = oscC r / I * S ω := by ring
      rw [this]
      linarith
    obtain ⟨f, hf1, hf2⟩ := hcut W z hball (K ω) gh hgh hrep s hs hosc
    have h1 := tv_osc_step hBne hadm hWne hg (K ω) f (gh z) hf1
    have h2 : Real.sqrt (Real.exp (QuantumZipper.dirichletEnergyOn (W : Set ℂ) f.1) - 1) ≤
        Real.sqrt (Real.exp (K₀ * s ^ 2) - 1) :=
      Real.sqrt_le_sqrt (by linarith [Real.exp_le_exp.2 hf2])
    calc _ ≤ min 1 (Real.sqrt (Real.exp (K₀ * s ^ 2) - 1)) := le_min tv_le_one (h1.trans h2)
      _ ≤ Real.sqrt (2 * K₀) * s := min_sqrt_exp_le hK₀0 hs.le
  -- letting `ε → 0`
  have hES : ∫ ω, S ω ∂P ≤ (volume cB).toReal * Real.sqrt V := hSle
  have hfinal : ∀ ε : ℝ, 0 < ε →
      tv ((P.prod unif).map fun q => phased g (restrictDist B (Z q.1 + K q.1)) q.2)
        ((P.prod unif).map fun q => phased g (restrictDist B (Z q.1)) q.2) ≤
      Real.sqrt (2 * K₀) * oscC r * (volume cB).toReal * Real.sqrt V / I +
        Real.sqrt (2 * K₀) * ε := by
    intro ε hε
    refine (key ε hε).trans ?_
    rw [integral_const_mul, integral_add (hSint.const_mul _) (integrable_const ε),
      integral_const_mul, integral_const, smul_eq_mul, probReal_univ, one_mul]
    have hc : 0 ≤ oscC r / I := div_nonneg (oscC_nonneg hr) hI.le
    have := mul_le_mul_of_nonneg_left hES hc
    have h2 : 0 ≤ Real.sqrt (2 * K₀) := Real.sqrt_nonneg _
    calc Real.sqrt (2 * K₀) * (oscC r / I * ∫ ω, S ω ∂P + ε)
        ≤ Real.sqrt (2 * K₀) * (oscC r / I * ((volume cB).toReal * Real.sqrt V) + ε) := by
          gcongr
      _ = _ := by field_simp
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hε' : 0 < ε / (Real.sqrt (2 * K₀) + 1) := div_pos hε (by positivity)
  refine (hfinal _ hε').trans ?_
  have : Real.sqrt (2 * K₀) * (ε / (Real.sqrt (2 * K₀) + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [Real.sqrt_nonneg (2 * K₀)]
  linarith

end IGBlueprint.Lib.N25_2
