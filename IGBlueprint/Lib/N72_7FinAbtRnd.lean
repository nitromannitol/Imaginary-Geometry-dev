import IGBlueprint.Lib.N72_7FinAbf
import IGBlueprint.Lib.N72_4FinHgt
import IGBlueprint.Lib.N40_2RepNull
import IGBlueprint.Lib.N23_1HarmonicRestart

/-!
# Node 72.7, `AbtField`: the field in the domain at a rational time

`zero_all`: for almost every pair and all rational times `v` the field in the domain at the time `v` is a zero boundary part plus the harmonic function of the marks at
the time `v`, and the zero boundary part has the boundary value zero in both charts of the disk.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_7Fin.Abt

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit T hK0 marked_ordered ae_all used72 marginal)
open IGBlueprint.Lib.N46_1Noise (inAtlas)

/-- The zero boundary part at the time `v`. -/
def zb (p : ConeProfile) (x : DiskPair) (v : ℝ≥0) : DiskField :=
  x.1.rechart (p.circular.strength p.K) (chi p.K) (-p.b) v x.2 - regular dWin ((x.1.atCut (markedWord p) v).harmonic p.K p.C)

theorem zero_all {p : ConeProfile} (hp : Fit p) : ∀ᵐ x ∂markedLaw p, ∀ (v : ℚ≥0) (i : Fin 2), boundaryValue (inAtlas i (zb p x v)) univ 0 := by
  rw [ae_all_iff]
  intro v
  obtain ⟨E, hEm, hEa, hE⟩ := N28_3.exists_boundary_good_set
  have hK := hK0 hp
  have hspec := N35_2Fin.diskK_spec p.K (-p.b) p.C hK
  have hw := ae_of_ae_map measurable_fst.aemeasurable (by rw [marginal hp]; exact ae_all used72 hp : ∀ᵐ r ∂(markedLaw p).map Prod.fst, N72_3Fin.Sol p r ∧ N72_3Fin.Sound p r)
  have hk : ¬ (markedWord p).killed := fun hk => by
    have := N72_3Fin.prob_rad hp
    obtain ⟨r, h2, h3⟩ := ((ae_all used72 hp).and (N21_1Pair.ae_radial_valid_all (μ := -p.b / Real.sqrt p.K) hK (marked_ordered hp.1))).exists
    have := h3.2.2 hk
    rw [h2.1.life] at this
    exact ENNReal.top_ne_zero this
  have ho := ae_of_ae_map measurable_fst.aemeasurable (by rw [marginal hp]; exact N21_1Parts.ae_live_cut hK (marked_ordered hp.1) hk :
    ∀ᵐ r ∂(markedLaw p).map Prod.fst, ∀ t : ℝ≥0, (t : ℝ≥0∞) < r.life → (r.atCut (markedWord p) t).ordered ∧ ¬(r.atCut (markedWord p) t).killed)
  obtain ⟨M, h⟩ := N35_2Fin.exists_data hspec (marked_ordered hp.1) ((ae_all used72 hp).mono fun r h => h.1.life)
  have hg := h.given _ (N21_2Fin.recordStop_const v)
  rw [Abf.marked_strength] at hg
  have hsub : Measurable fun z : CircleWord × DiskPair => z.2.2 - regular dWin (z.1.harmonic p.K p.C) := by
    refine N25_2.measurable_fld_iff.2 fun φ => ?_
    have h1 : Measurable fun z : CircleWord × DiskPair => z.2.2 φ := (N25_2.measurable_eval φ).comp measurable_snd.snd
    have h0 : Measurable fun a : CircleWord => regular dWin (a.harmonic p.K p.C) := by
      refine N25_2.measurable_fld_iff.2 fun φ => ?_
      have he : (fun a : CircleWord => regular dWin (a.harmonic p.K p.C) φ) = fun a => against (a.harmonic p.K p.C) φ :=
        funext fun a => N25_2.regular_apply ((N40_2Rep.contOn_harmonic a p.K p.C).locallyIntegrableOn dWin.isOpen.measurableSet) φ
      rw [he]
      exact (RepDisk.measurable_againstPar φ).comp (measurable_id.prodMk (measurable_const (a := ((p.K, 0, p.C) : ℝ × ℝ × ℝ))))
    exact h1.sub ((N25_2.measurable_eval φ).comp (h0.comp measurable_fst))
  set S : Set (CircleWord × DiskPair) := {z : CircleWord × DiskPair | ∀ i : Fin 2,
      SupercriticalConformalCovariance.ZBConformal.distPullback (N28_3.boundaryAtlas_conformal i) (z.2.2 - regular dWin (z.1.harmonic p.K p.C)) ∈ E} with hSd
  have hS : MeasurableSet S :=
    measurableSet_setOfPred.2 (Measurable.forall fun i => measurableSet_setOfPred.1 (((SupercriticalConformalCovariance.ZBConformal.measurable_distPullback (N28_3.boundaryAtlas_conformal i)).comp hsub) hEm))
  have : IsProbabilityMeasure (diskK p.K (-p.b) p.C (markedWord p)) := hspec.1.2 _ (marked_ordered hp.1)
  have key := N23_1.ae_of_given_on_samples hg (E := {z | (z.1.2.2, z.2) ∈ S}) ((measurable_fst.snd.snd.prodMk measurable_snd) hS) (by
    filter_upwards [hw, ho] with x hs hox
    have hc := (hox v (by rw [hs.1.life]; exact ENNReal.coe_lt_top)).1
    have hJ := (hspec.2 _ hc).1.2
    have hm := N24_1Fin.harm_locInt (x.1.atCut (markedWord p) v) p.K p.C
    have := N25_2.isProbabilityMeasure_gffLaw N21_1Pair.diskWin_admissible hm
    have h1 := N25_2.isZeroBoundaryGFF_gffLaw N21_1Pair.diskWin_admissible hm
    have h2 := ae_all_iff.2 fun i : Fin 2 => hEa (SupercriticalConformalCovariance.ZBConformal.isZeroBoundaryGFF_distPullback (N28_3.boundaryAtlas_conformal i) h1)
    rw [← hJ] at h2
    have h3 := ae_of_ae_map measurable_snd.aemeasurable h2
    exact h3)
  filter_upwards [key] with x hx i
  rw [N46_1Noise.inAtlas_eq]
  exact N46_1Noise.bv_good (hE _ (hx i))

end IGBlueprint.Lib.N72_7Fin.Abt
