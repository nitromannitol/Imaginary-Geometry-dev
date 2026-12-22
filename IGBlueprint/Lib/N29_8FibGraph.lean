import IGBlueprint.Lib.N29_8FibMean
import IGBlueprint.Lib.N29_8FibKnown
import IGBlueprint.Lib.N29_8FinGraph
import IGBlueprint.Lib.N29_2AngleNormalize

/-!
# Node 29.8, one fibre: the graph statement

`fib_all`: the clauses of `Fib`, when every sample is good. `fibre_graph`: the frozen interface `FibreGraph`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N29_8Fib
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N29_8Fin IGBlueprint.Lib.N29_8Geo
  IGBlueprint.Lib.N21_2Fin IGBlueprint.Lib.N29_4Fin
open IGBlueprint.Lib.N22_1Fin (rayCode RayPath)

variable {p : Seed} {θ φ d : ℝ} {l : Lens} {a : PlaneRay}
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {κ : Measure Ω} {b : Ω → PlaneRay} {g : Ω → PlaneField}
  {D : ℚ → Ω → PlaneField}

/-- **The clauses of `Fib`** when every sample is good. -/
theorem fib_all [IsProbabilityMeasure κ] (hp' : p.good) (hd : d ∈ Ioo 0 p.r)
    (hb : Measurable b) (hg : Measurable g)
    (hR : ∀ x, N29_8Geo.Runs p φ (b x) l (timesIn l (b x)) (posIn l (b x)))
    (S : ∀ t : ℚ, Slice κ p θ φ d l a b g (D t) (cod b t) t)
    (hB : ∀ t : ℚ, ∀ᵐ x ∂κ, BankLim p φ a (b x) t (hvalue (g x - D t x)))
    {W : Ω → ℝ≥0 → ℝ} (hW : ∀ x, (pth (fun x => timesIn l (b x)) (fun x => posIn l (b x)) x).driven (W x)) :
    Fib κ (fun t : ℚ => readSigma κ (cod b t)) (fun x => timesIn l (b x)) (fun x => posIn l (b x))
      (fun x => l.field p φ (g x)) p.q (coneWord p d) (bR p.q (coneWord p d)) W
      (fun t x => l.field p φ (g x - D t x)) := by
  have hne : Nonempty Ω := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h1 := measure_univ (μ := κ)
    rw [univ_eq_empty_iff.2 h, measure_empty] at h1
    exact zero_ne_one h1
  have hO := fib_obs (κ := κ) hb hR
  refine ⟨hO, (measurable_field (p := p) (S 0).clean (S 0).inc φ).comp hg, hW, fun t => ?_, fun t => ?_, fun t => ?_,
    fun t ψ => ?_⟩
  · refine ⟨readSigma κ fun x => (cod b t x, g x - D t x),
      N42_1Fin.readSigma_mono_of measurable_fst (ae_of_all _ fun x => rfl), N42_1Fin.readSigma_le _, fun ψ => ?_⟩
    filter_upwards [fib_law (t := (t : ℝ)) (N42_1Fin.readSigma_le _) (S t).clean (S t).inc hR (S t).mD
      (mean_known (S t).mc (S t).mg (S t).mD) (S t).green ψ] with x hx ht _
    exact hx ht
  · filter_upwards [(S t).harm] with x hx ht _
    exact ⟨_, mean_rep (S t).clean (S t).inc (hR x) ht hx⟩
  · have hE : ∀ x, IsOpen (H \ Kf (hp l (b x)) (cks l (b x) t)) ∧ H \ Kf (hp l (b x)) (cks l (b x) t) ⊆ H := fun x =>
      ext_open _ (run_valid (hR x).run) _
    filter_upwards [(S t).rep, (S t).free, (S t).growth hE, hB t] with x h1 h2 h3 h4 ht hz ψ hψ
    have hsub := ext_reg (hR x) ht
    have h5 := mean_id (d := d) (S t).clean (S t).inc hp' (hR x) ht hz (hW x) h1.1 h4 h2 (h3 hsub)
    have hψ' : tsupport (ψ : ℂ → ℝ) ⊆ H \ Kf (hp l (b x)) (cks l (b x) t) := fun z hz' =>
      (ext_eq (run_valid (hR x).run) (cks l (b x) t)).subset (hψ hz')
    rw [h1.2 ψ (hψ'.trans hsub)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    by_cases h0 : ψ z = 0
    · simp only [h0, mul_zero]
    · beta_reduce
      rw [h5 z (hψ' (subset_closure h0)), cone_b hp']
      rfl
  · obtain ⟨v, h1, h2⟩ := chr_known (q := p.q) (b := bR p.q (coneWord p d)) hO hW (cone_legal hp' hd) t ψ
    exact ⟨v, h1, ae_of_all _ fun x ht _ hs => h2 x ht hs⟩

/-- **The graph statement** when every sample is good. -/
theorem graph_all (hp' : p.good) (hd : (φ - θ) * p.σ ∈ Ioo 0 p.r) (hl : l.based p θ a.sequence)
    (hF : FibreData κ p θ φ a b g D) (hb : Measurable b) (hg : Measurable g) (hP : ∀ x, Pair p θ φ a (b x)) :
    ∀ᵐ x ∂κ, l.transit p φ (b x).sequence = graphPath p.q (coneWord p ((φ - θ) * p.σ)) (l.field p φ (g x)) := by
  have := hF.prob
  have hR : ∀ x, N29_8Geo.Runs p φ (b x) l (timesIn l (b x)) (posIn l (b x)) := fun x => run_cross p θ φ a (b x) (hP x) l hl
  have hgff := cone_gff ((measurable_field (p := p) hF.clean hl.1 φ).comp hg) (hF.law l hl)
  obtain ⟨W, hW⟩ := fib_driver hR
  have hS : ∀ t : ℚ, Slice κ p θ φ ((φ - θ) * p.σ) l a b g (D t) (cod b t) t := fun t =>
    ⟨hF.clean, hl.1, fun x => (hR x).cross.fine, hF.meas_g, hF.meas_D t, cod_meas hb (fun x => (hR x).cross.fine) t,
      hgff, hF.green t, hF.harm t⟩
  have h1 := (fib_all hp' hd hb hg hR hS hF.bank hW).graph (cone_legal hp' hd) hp'.1 (cone_gff_word hp' hgff)
  filter_upwards [h1] with x hx
  rw [← (hR x).curve]; exact hx

/-- **The graph statement for one fibre and one lens.** -/
theorem fibre_graph : FibreGraph := by
  classical
  intro Ω _ κ p θ φ a b g D hp' hq hφ hF l hl _
  have := hF.prob
  have hσ : 0 < p.σ := N29_2.seed_sigma_pos hp' hq
  have hd : (φ - θ) * p.σ ∈ Ioo 0 p.r := ⟨mul_pos hφ.1 hσ, (lt_div_iff₀ hσ).1 hφ.2⟩
  -- good samples
  have hgood : ∀ᵐ x ∂κ, b x = hF.meas_b.mk b x ∧ Pair p θ φ a (b x) := hF.meas_b.ae_eq_mk.and hF.pair
  set N : Set Ω := toMeasurable κ {x | ¬ (b x = hF.meas_b.mk b x ∧ Pair p θ φ a (b x))} with hN
  have hN0 : κ N = 0 := by rw [hN, measure_toMeasurable]; exact hgood
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hNg : ∀ x ∉ N, b x = hF.meas_b.mk b x ∧ Pair p θ φ a (b x) := fun x hx => by
    by_contra h; exact hx (subset_toMeasurable _ _ h)
  have hae : ∀ᵐ x ∂κ, x ∉ N := measure_eq_zero_iff_ae_notMem.1 hN0
  obtain ⟨x₀, hx₀⟩ := hae.exists
  set b' : Ω → PlaneRay := N.piecewise (fun _ => b x₀) (hF.meas_b.mk b) with hb'
  have hbm : Measurable b' := measurable_const.piecewise hNm hF.meas_b.measurable_mk
  have hbe : ∀ᵐ x ∂κ, b x = b' x := by
    filter_upwards [hae] with x hx
    rw [hb', piecewise_eq_of_notMem _ _ _ hx]; exact (hNg x hx).1
  have hbP : ∀ x, Pair p θ φ a (b' x) := fun x => by
    by_cases hx : x ∈ N
    · rw [hb', piecewise_eq_of_mem _ _ _ hx]; exact (hNg x₀ hx₀).2
    · rw [hb', piecewise_eq_of_notMem _ _ _ hx, ← (hNg x hx).1]; exact (hNg x hx).2
  set g' := hF.meas_g.mk g with hg'
  have hge : ∀ᵐ x ∂κ, g x = g' x := hF.meas_g.ae_eq_mk
  have hF' : FibreData κ p θ φ a b' g' D := by
    refine ⟨hF.prob, hF.std, hF.clean, hbm.aemeasurable, hF.meas_g.measurable_mk.aemeasurable, hF.meas_D, ae_of_all _ hbP,
      fun l hl => ?_, fun t => ?_, fun t => ?_, fun t => ?_⟩
    · have h1 := hF.law l hl
      have h2 : (fun x => l.field p φ (g x)) =ᵐ[κ] fun x => l.field p φ (g' x) := by
        filter_upwards [hge] with x hx
        rw [hx]
      exact ⟨h1.1.congr h2, by rw [← Measure.map_congr h2]; exact h1.2⟩
    · have h1 : readSigma κ (fun x => (rayCode ((b' x).absolute t), g' x - D t x)) =
          readSigma κ fun x => (rayCode ((b x).absolute t), g x - D t x) := N42_1Fin.readSigma_congr (by
        filter_upwards [hbe, hge] with x h2 h3
        rw [h2, h3])
      rw [h1]
      refine ⟨(hF.green t).1, (hF.green t).2.1, fun ψ => ((hF.green t).2.2 ψ).trans ?_⟩
      filter_upwards [hbe] with x hx
      rw [hx]
    · filter_upwards [hF.harm t, hbe, hge] with x h1 h2 h3
      rw [← h2, ← h3]; exact h1
    · filter_upwards [hF.bank t, hbe, hge] with x h1 h2 h3
      rw [← h2, ← h3]; exact h1
  filter_upwards [graph_all hp' hd hl hF' hbm hF.meas_g.measurable_mk hbP, hbe, hge] with x h1 h2 h3
  rw [h2, h3]; exact h1

end IGBlueprint.Lib.N29_8Fib
