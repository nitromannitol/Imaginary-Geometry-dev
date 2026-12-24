import IGBlueprint.Lib.N46_3FinRdXOne
import IGBlueprint.Lib.N46_3FinPak
import IGBlueprint.Lib.N53_3FinKnE
import IGBlueprint.Lib.N30_2FinFine

/-!
# Node 46.3, `ReadStep`: the noise at a visit, and the change of the section

**`noise_at`**: the field minus its mean has no boundary values in the chart of the domain; this is `noise` of node 53.3 for the visits of 46.3.
**`reads_of`**: the reading of the mean in one section of the field gives `Reads` in the pinned section.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N46_3Fin.RdX

open scoped IGBlueprint.Lib.N46_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N46_3Fin
open IGBlueprint.Lib.N46_2Fin (Sight Mean Grows)
open IGBlueprint.Lib.N34_5Fin (rec_ac rec_map rec_congr)
open IGBlueprint.Lib.N30_4Fin (Recovers.trans)
open IGBlueprint.Lib.N53_3Fin (noi toH_read word_zero hvalue_zero harmonicDist_zero harm_eq)
open SupercriticalConformalCovariance (IsConformalBijection)

variable {K : ℝ} {p : Seed} {z : ℕ → ℂ} {i : ℕ} {M : WPField p.r → PlaneField}

/-- The view with the chart of the chain. -/
def vc (K : ℝ) (p : Seed) (z : ℕ → ℂ) (i : ℕ) (g : WPField p.r) : OuterView := ⟨tm K p z i g, (chn K p g).f (tm K p z i g), 0, 0⟩

/-- The view at the visit. -/
def vz (K : ℝ) (p : Seed) (z : ℕ → ℂ) (i : ℕ) (g : WPField p.r) : OuterView :=
  vw (strp K p g) (drv (strp K p g)) (sep (strp K p g)) (tm K p z i g)

theorem disk_vz {g : WPField p.r} (h : Geo K p z g) : normalizedDisk (dom K p z i g) (vz K p z i g).time (vz K p z i g).f := (h.clk.2.2.2 _).1

theorem noi_same {g : WPField p.r} (h : Geo K p z g) (T : PlaneField) : noi (vc K p z i g) T = noi (vz K p z i g) T := by
  have hm : ∀ w ∈ points hWin, cy w ∈ D := fun w hw => (cb_cy hw).1
  exact N21_2Fin.pullAdd_congr_window T (fun w hw => (N53_3Fin.chart_eq (o := vc K p z i g) (o' := vz K p z i g) h.disk (disk_vz h) (p := p) (hm w hw)).1)
    fun _ _ => rfl

/-- **The noise has no boundary values.** -/
theorem noise_at (E : Env K p z) (hM : Mean (sight K p z) i M) :
    ∀ᵐ g ∂(sight K p z).law i, N62_1Fin.Good (noi (vz K p z i g) ((sight K p z).f i g - M g)) := by
  have := E.prob
  set Q := (sight K p z).law i with hQ
  have hfQ : IsFiniteMeasure Q := by rw [hQ]; unfold N46_2Fin.Sight.law; infer_instance
  by_cases h0 : Q univ = 0
  · rw [Measure.measure_univ_eq_zero.1 h0]; exact ae_zero.symm ▸ Filter.eventually_bot
  have hZ : AEMeasurable (fun g => (rcd K p z i g, M g)) Q := (E.rcd_aem i).prodMk hM.1.1
  have hf1 : Recovers Q (fun g => (rcd K p z i g, M g)) (rcd K p z i) := rec_map hZ measurable_fst
  have hc : (Q univ)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (measure_ne_top _ _)
  have hc' : (Q univ)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 h0
  have hP : IsProbabilityMeasure ((Q univ)⁻¹ • Q) := ⟨by rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel h0 (measure_ne_top _ _)]⟩
  have hac : (Q univ)⁻¹ • Q ≪ Q := Measure.smul_absolutelyContinuous
  have hrc {ζ : ℂ} (hζ : ζ ∈ D) := rec_ac (Recovers.trans hf1 (E.read_chart i hζ)) hac
  obtain ⟨g1, g2⟩ := N62_2Fin.green_residual (N21_3.readSigma_le _ _) ((E.f_aem i).mono_ac hac) (green_smul hc hc' (E.f_aem i) hM.1)
  have key := given_disk (P := (Q univ)⁻¹ • Q) (M := fun _ => 0) g1 (hZ.mono_ac hac)
    (A := dom K p z i) (F := Fj K p z i) (β := fun _ _ => 0)
    (s := fun _ => (0 : ℝ)) (a := fun _ => CircleWord.reciprocal 0 0 (-2)) (q := 1) (C := 0) (ρ := -2)
    ((ae_smul hc _).2 ((E.at_ae i).mono fun g h => chart_adm h.geo.disk)) g2
    (ae_of_all _ fun h => harmonicDist_zero _)
    ((ae_smul hc _).2 ((E.at_ae i).mono fun g h => ⟨chart_conf h.geo.disk, continuousOn_const⟩))
    (fun ζ hζ => Recovers.trans (hrc hζ) (rec_map (N34_5Fin.Recovers.meas (hrc hζ)) measurable_fst))
    (fun ζ hζ => rec_map (hZ.mono_ac hac) measurable_const) (rec_map (hZ.mono_ac hac) measurable_const) measurable_const one_pos
    (ae_of_all _ fun _ => N34_5Fin.mem_rcp (by constructor <;> simp [Real.pi_pos.le]))
    ((ae_smul hc _).2 ((E.at_ae i).mono fun g h ζ hζ => by
      have h7 : hvalue (0 : PlaneField) (Fj K p z i g ζ) = 0 := hvalue_zero ((chart_conf (h.geo.disk (j := i))).2.mapsTo hζ)
      rw [h7, word_zero]; simp))
  have e0 : (fun ζ => (CircleWord.reciprocal 0 0 (-2)).harmonic 1 0 ζ) = fun _ => 0 := funext fun _ => word_zero
  have h1 : ((Q univ)⁻¹ • Q).map (fun x => pullAdd dWin (Fj K p z i x) (fun _ => 0) (-((sight K p z).f i x - M x))) = gffLaw dWin fun _ => 0 := by
    refine Measure.ext fun B hB => ?_
    rw [Measure.map_apply_of_aemeasurable key.2.1 hB]
    have h2 := key.2.2.2.2 univ B MeasurableSet.univ hB
    simp only [mem_univ, true_and, preimage_univ, Measure.restrict_univ] at h2
    refine h2.trans ?_
    rw [lintegral_const, measure_univ, mul_one]
    exact congrArg (fun m => gffLaw dWin m B) e0
  obtain ⟨S, hS, hS1, hS2⟩ := N28_3.exists_boundary_good_set
  have h3 : ∀ᵐ k ∂gffLaw hWin fun _ => 0, k ∈ S := by
    have g3 := ((N25_2.gff_iff ((locallyIntegrable_const 0).locallyIntegrableOn _)).1 (IGBlueprint.Lib.N27_1Q8.gff_const 0))
    have := g3.1
    have g4 := hS1 g3.2.2
    refine g4.mono fun k hk => ?_
    have h6 : regular hWin (fun _ => 0) = 0 := N25_2.fld_ext fun φ => by
      rw [N25_2.regular_apply ((locallyIntegrable_const 0).locallyIntegrableOn _)]; simp
    rw [h6, sub_zero] at hk
    exact hk
  have h4 : (gffLaw dWin fun _ => 0).map toH = gffLaw hWin fun _ => 0 := by
    rw [law_toH continuousOn_const]; simp
  rw [← h4, ← h1] at h3
  have h5 := (ae_smul hc _).1 (ae_of_ae_map key.2.1 (ae_of_ae_map meas_toH.aemeasurable h3))
  filter_upwards [h5, E.at_ae i] with g a b
  have e := toH_read (o := vc K p z i g) (U := dom K p z i g) b.geo.disk ((sight K p z).f i g - M g)
  have a' : toH (pullAdd dWin (localCoord (vc K p z i g).f) (fun _ => 0) (-((sight K p z).f i g - M g))) ∈ S := a
  rw [e, noi_same b.geo] at a'
  exact hS2 _ a'

/-- The growth in another section. -/
theorem grow_shift {U : Window} {s : ℝ} {F : SphereMap} (h : normalizedDisk U s F) {N : PlaneField} (hN : Grows U N) (c : ℝ) : fieldGrowth U (shift N c) := by
  refine ⟨N30_2Ker.harmonicDist_shift hN.1 c, ⟨_, _, h⟩, fun t f hf => ?_⟩
  obtain ⟨C, hC, h1⟩ := hN.2 t f hf
  refine ⟨C + |c|, by positivity, fun z hz => ?_⟩
  rw [N30_2Fin.HD.value_shift U.isOpen (subset_univ _) hN.1 c ((chart_conf hf).2.mapsTo hz)]
  have hl : Real.log (1 - ‖z‖) ≤ 0 := Real.log_nonpos (by linarith [mem_ball_zero_iff.1 hz]) (by linarith [norm_nonneg z])
  have h2 := h1 z hz
  have h3 := abs_add_le (hvalue N (localCoord f z)) c
  nlinarith [abs_nonneg c]

/-- The section of the field minus the section of the mean. -/
theorem sec_sub {r : ℝ} (g : WPField r) (N : PlaneField) (c : ℝ) : g.rep - shift N (-c) = shift g.rep c - N := by
  refine N25_2.fld_ext fun φ => ?_
  show g.rep φ - shift N (-c) φ = shift g.rep c φ - N φ
  rw [N30_2Ker.shift_apply, N30_2Ker.shift_apply]
  ring

/-- **The harmonic function in the pinned section.** -/
theorem reads_of (hK : 8 ≤ K) (hp : p.sector K) {g : WPField p.r} (h : Geo K p z g) {N : PlaneField} (hN : HarmonicDist N (points (dom K p z i g)))
    (hr : ∀ ζ ∈ D, -hvalue (shift N (-(pin K p z i g * p.r))) (localCoord (vz K p z i g).f ζ) + N53_3Fin.tw (vz K p z i g) p ζ =
      (vz K p z i g).mean (p.exteriorSeed K) ζ) : Reads K p z i N g := by
  intro ζ hζ
  set q := p.exteriorSeed K with hq
  set s := tm K p z i g with hs0
  set F := localCoord ((chn K p g).f s) with hF
  obtain ⟨hs, e1, e2, -, -, -, -, -⟩ := ext_num hK hp
  have h1 := hr ζ hζ
  obtain ⟨c1, c2⟩ := N53_3Fin.chart_eq (o := vc K p z i g) (o' := vz K p z i g) h.disk (disk_vz h) (p := p) hζ
  rw [N30_2Fin.HD.value_shift (dom K p z i g).isOpen (subset_univ _) hN _ ((chart_conf (disk_vz h)).2.mapsTo hζ), ← c1, ← c2] at h1
  have hc : q.σ = -p.σ := by
    show chi K = -chi p.q
    rw [hp.2.1, N41_1Fin.chi_dual (by linarith), neg_neg]
  have ha : q.a = p.A := by
    show 2 * q.σ + ((p.exteriorSeed K).r / fullTurn - q.σ) = p.r / fullTurn - p.σ
    rw [ext_r hp, hc]; ring
  have e3 : q.a * (logRatio D F (-s) ζ).im + q.b * (logRatio D F (-s) ζ).re - q.σ * (logDeriv D F (-s) ζ).im = N53_3Fin.tw (vc K p z i g) p ζ := by
    rw [ha, hc]
    have e : N53_3Fin.tw (vc K p z i g) p ζ = p.A * (logRatio D F (-s) ζ).im + p.b * (logRatio D F (-s) ζ).re + p.σ * (logDeriv D F (-s) ζ).im := rfl
    have e' : q.b = p.b := rfl
    rw [e, e']; ring
  rw [e3]
  have hcis : ∀ t : ℝ, cis (-(t + (pin K p z i g : ℤ) * fullTurn)) = cis (-t) := fun t => by
    unfold cis
    refine Complex.exp_eq_exp_iff_exists_int.2 ⟨-(pin K p z i g), ?_⟩
    unfold fullTurn; push_cast; ring
  have e4 : ((chn K p g).word q s (pin K p z i g)).harmonic q.q (q.C + q.P) ζ = (vz K p z i g).mean q ζ - pin K p z i g * p.r := by
    unfold Inward.word OuterView.mean
    have w1 : (chn K p g).w s = (vz K p z i g).w := rfl
    have w2 : (chn K p g).v s = (vz K p z i g).v := rfl
    rw [harm_eq, harm_eq, w1, w2, hcis, hcis]
    have e5 : (pin K p z i g * fullTurn + q.ρ * (pin K p z i g * fullTurn) / 2) / Real.sqrt q.q = pin K p z i g * p.r := by
      show (_ + (p.exteriorSeed K).ρ * _ / 2) / Real.sqrt (p.exteriorSeed K).q = _
      rw [e1, e2]
      unfold fullTurn
      have := Real.pi_pos
      field_simp
      ring
    rw [← e5]; ring
  rw [e4]
  have : (localCoord (vc K p z i g).f ζ) = F ζ := rfl
  rw [this] at h1
  linarith

end IGBlueprint.Lib.N46_3Fin.RdX
