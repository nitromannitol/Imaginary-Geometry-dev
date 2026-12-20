import IGBlueprint.Lib.N29_4MeanRead
import InteractingSLE.GFF.LocalSets.PointVariance

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex MeasureTheory Metric
open scoped NNReal
open InnerProductSpace

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE

private theorem harmonic_const_mul {f : ℂ → ℝ} {z : ℂ} (h : HarmonicAt f z) (c : ℝ) :
    HarmonicAt (fun w => c*f w) z := by
  exact h.const_smul (c := c)

private theorem harmonic_sum {ι : Type} (S : Finset ι) {f : ι → ℂ → ℝ} {z : ℂ}
    (h : ∀ i ∈ S, HarmonicAt (f i) z) : HarmonicAt (fun w => ∑ i ∈ S, f i w) z := by
  have he : (fun w => ∑ i ∈ S, f i w) = ∑ i ∈ S, f i := by funext w; rw [Finset.sum_apply]
  rw [he]
  exact Finset.sum_induction _ (fun g => HarmonicAt g z) (fun _ _ => HarmonicAt.add)
    (harmonicAt_const 0) h

/-- The entire actual force mean, with its derivative argument normalized at
infinity, is harmonic in the surviving domain. -/
theorem actual_force_harmonic {a : HalfPath} (ha : a.valid) (q : ℝ) (w : Word) (b : ℝ)
    (t : ℝ≥0) (W e : ℝ) : HarmonicOnNhd (a.forceMean q w b t W e) (a.exterior t) := by
  intro z hz
  have hg : DifferentiableOn ℂ (a.g t) (a.exterior t) := by
    rw [exterior_eq_fill ha]; exact (actual_mapOut ha t).1.1
  have hgH := (actual_mapOut ha t).1.2.mapsTo (by rwa [←exterior_eq_fill ha] : z ∈ H \ fillH (a.track t))
  have harg (v : ℝ) : HarmonicAt (fun u => (a.g t u-v).arg) z := by
    have hd : AnalyticAt ℂ (fun u => a.g t u-(v : ℂ)) z :=
      (hg.analyticAt ((exterior_open ha t).mem_nhds hz)).sub analyticAt_const
    have hn : a.g t z-(v : ℂ) ∈ slitPlane := Or.inr (by simpa using (ne_of_gt (show 0 < (a.g t z).im from hgH)))
    have hh := (AnalyticAt.comp (g := log) (f := fun u => a.g t u-(v : ℂ)) (analyticAt_clog hn) hd).harmonicAt_im
    simpa [Function.comp_def,log_im] using hh
  have hsum (s : Side) : HarmonicAt (fun u => a.weightedArgs w s t (a.g t u)) z := by
    unfold HalfPath.weightedArgs
    exact harmonic_sum _ fun i _ => harmonic_const_mul (harg _) _
  have h1 := harmonic_const_mul (harg W) 2
  have h2 := harmonic_const_mul ((harg (a.edge .right t)).sub (harg (a.edge .left t))) e
  have h3 := harmonic_const_mul ((h1.add ((hsum .left).add (hsum .right))).add h2) (Real.sqrt q)⁻¹
  have h4 := harmonic_const_mul (actual_arg_harmonic ha t z hz) (chi q)
  exact ((harmonicAt_const b).sub h3).sub h4

/-- The conditional tested formula on a surviving radial bump is exactly
its center value times the mass. -/
theorem formula_bump_read {a : HalfPath} (ha : a.valid) {q : ℝ} {w : Word} {b : ℝ}
    {t : ℝ≥0} {W e : ℝ} {m : HTest → ℝ} (hf : a.formula q w b t W e m)
    {x : ℂ} {δ : ℝ} (hδ : 0 < δ) (hB : closedBall x δ ⊆ a.exterior t) :
    m (GFF.bumpTest x hδ (hB.trans diff_subset)) = a.forceMean q w b t W e x*(δ^2*GFF.bumpMass) := by
  let φ : HTest := GFF.bumpTest x hδ (hB.trans diff_subset)
  have hs : a.survives φ t := (GFF.tsupport_bumpFun_subset hδ).trans hB
  change m φ = _
  rw [hf.2 φ hs]
  exact GFF.integral_mul_bumpFun_of_harmonic (exterior_open ha t) (actual_force_harmonic ha q w b t W e) hδ hB

end IGBlueprint.Lib.N29_4
