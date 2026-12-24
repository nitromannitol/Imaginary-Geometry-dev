import IGBlueprint.Lib.N78_MocGeo
import IGBlueprint.Lib.N78_MocWrd
import IGBlueprint.Lib.N62_5FinLaw
import IGBlueprint.Lib.N62_6FinQKLaw
import IGBlueprint.Lib.N43_5FinArM

/-!
# Node 78.1, the continuation: the fibres of the seed line

`d` is the ray of the seed line in a standard space. `fibres`: under almost every conditional law given `d` the seed line, its landing index, the corner
and the word at the corner are fixed; the field is free off the seed line, and at the corner it is the field of the word.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Moc

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin (fib GaussOn integrable_cis condExp_readSigma readSigma_mono_of)
open IGBlueprint.Lib.N28_2Fin (RayStd encR decR measurable_encR measurable_decR decR_encR)
open IGBlueprint.Lib.N62_5Fin
open IGBlueprint.Lib.N62_7Fin (Slit)
open IGBlueprint.Lib.N62_2Fin (pas indexStep)
open IGBlueprint.Lib.N59_2Fin (hf ext)

variable {q : ℝ} {w : Word} {z : ℂ}

instance prob_word (q : ℝ) (w : Word) : IsProbabilityMeasure (w.field q) := (N78_Mco.gff_word q w).1

/-- The seed line, coded. -/
def cod (q : ℝ) (w : Word) (z : ℂ) (h : HField) : RayStd := encR (halfRay q 0 (N7_1H.stepsOf q w) z h)

/-- The corner of the continuation. -/
def cor (q : ℝ) (w : Word) (z : ℂ) (h : HField) : ℝ := (arr q w z h).port (arr q w z h).chosen

/-- The additive term of the chart from the corner. -/
def my (q : ℝ) (L : Curve) (y : ℝ) (v : ℂ) : ℝ := (0 * chi q - chi q * L.hydroArg (v + (y : ℂ))) + 0 * chi q

/-- What almost every field knows about its fibre. -/
structure Fibre (q : ℝ) (w : Word) (z : ℂ) (h₀ : HField) : Prop where
  free : GaussOn (fib (w.field q) (cod q w z) h₀) (H \ (arr q w z h₀).stem.finiteTrace) id
  same : ∀ᵐ h ∂fib (w.field q) (cod q w z) h₀, cod q w z h = cod q w z h₀ ∧ (arr q w z h).stem = (arr q w z h₀).stem ∧
    (Goes (arr q w z h) ↔ Goes (arr q w z h₀))
  goes : Goes (arr q w z h₀) → Slit (arr q w z h₀).stem z (arr q w z h₀).x (arr q w z h₀).port (arr q w z h₀).seam ∧
    ContinuousOn (my q (arr q w z h₀).stem (cor q w z h₀)) H ∧
    (fib (w.field q) (cod q w z) h₀).map (fun h => pullAdd hWin (Uy (arr q w z h₀).stem (cor q w z h₀)) (my q (arr q w z h₀).stem (cor q w z h₀)) h) =
      (contWord q w z h₀).field q ∧
    ∀ᵐ h ∂fib (w.field q) (cod q w z) h₀, cor q w z h = cor q w z h₀ ∧ contWord q w z h = contWord q w z h₀ ∧
      contField q w z h = pullAdd hWin (Uy (arr q w z h₀).stem (cor q w z h₀)) (my q (arr q w z h₀).stem (cor q w z h₀)) h

theorem meas_cod (hq : flowing q) (hz : z ∈ H) : Measurable (cod q w z) :=
  measurable_encR.comp (N43_2Fin.version (θ := 0) hq (N7_1H.stepsOf_valid q w) hz).1

/-- **The fibres of the seed line.** -/
theorem fibres (hq : flowing q) (hz : z ∈ H) : ∀ᵐ h₀ ∂w.field q, Fibre q w z h₀ := by
  have hsb : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hP := prob_word q w
  have hb := N7_1H.stepsOf_valid q w
  have hlaw : (N7_1H.stepsOf q w).law = w.field q := N43_2Fin.law_stepsOf w
  set b := N7_1H.stepsOf q w with hbd
  let A : HField → Arrival := arr q w z
  obtain ⟨M, hG, hH, hC⟩ := ae_core (θ := 0) hq hb hz
  have hj := N62_1Fin.jumps (θ := 0) hq hb hz
  have ht := ae_term (θ := 0) hq hb hz
  have hi := indexStep q 0 b z hq hb hz
  have hgood : ∀ᵐ h ∂b.law, ∀ n, halfRay q 0 b z h n ∈ N22_1Fin.Good :=
    (N43_2Fin.ae_rg_half (θ := 0) hq hb hz).mono fun h hh n => (hh.adm n).good
  rw [hlaw] at hG hH hC hj ht hi hgood
  have hd := meas_cod (w := w) hq hz
  have hdR : ∀ᵐ h ∂w.field q, halfRay q 0 b z h = decR (cod q w z h) := hgood.mono fun h hh => (decR_encR hh).symm
  have hsig : readSigma (w.field q) (halfRay q 0 b z) = readSigma (w.field q) (cod q w z) :=
    le_antisymm (readSigma_mono_of measurable_decR hdR) (readSigma_mono_of measurable_encR (ae_of_all _ fun _ => rfl))
  have hchar : ∀ φ : HTest, (w.field q)[fun h : HField => cis (h φ) | observed (cod q w z)] =ᵐ[w.field q]
      fun h => charGaussian (M h φ) (greenCov (H \ (halfPath q 0 b z h).finiteTrace) φ φ) := fun φ => by
    have h1 := hG.2.2 φ
    rw [hsig] at h1
    exact (condExp_readSigma hd (integrable_cis (P := w.field q)
      (LQGMetric.measurable_distOn_apply φ).aestronglyMeasurable)).symm.trans h1
  have hAo : ∀ᵐ h ∂w.field q, IsOpen (H \ (halfPath q 0 b z h).finiteTrace) ∧ H \ (halfPath q 0 b z h).finiteTrace ⊆ H :=
    ae_of_all _ fun h => ⟨N43_3Fin.Rst.isOpen_off _, sdiff_subset⟩
  have hidx : ∀ᵐ h ∂w.field q, (A h).regularHit → (pas (A h)).terminalIndex (A h).x (A h).index ∧
      ∀ j, (pas (A h)).terminalIndex (A h).x j → (A h).index = j := by
    filter_upwards [ht, hj, hi] with h h1 h2 h3 hh
    exact ⟨h1 hh, fun j hj => h3 _ j (h2 hh).1 hj⟩
  have hconst : ∀ᵐ h₀ ∂w.field q, ∀ᵐ h ∂fib (w.field q) (cod q w z) h₀, cod q w z h = cod q w z h₀ ∧ halfRay q 0 b z h = halfRay q 0 b z h₀ := by
    filter_upwards [InteractingSLE.Exist.Staged.ae_ae_eq_of_comap (P := w.field q) hd,
      CondKernelAe.ae_ae_condExpKernel (m := observed (cod q w z)) hdR, hdR] with h₀ a1 a2 a3
    filter_upwards [a1, a2] with h e1 e2
    exact ⟨e1, by rw [e2, e1, ← a3]⟩
  filter_upwards [N43_3Fin.Rst.all_tests hd hAo hchar, N43_5Fin.all_means hd hAo hchar, hconst, hC, hH, hidx,
    CondKernelAe.ae_ae_condExpKernel (m := observed (cod q w z)) hC, CondKernelAe.ae_ae_condExpKernel (m := observed (cod q w z)) hidx]
    with h₀ a1 a2 a3 a4 a5 a6 a7 a8
  have hκ : IsProbabilityMeasure (fib (w.field q) (cod q w z) h₀) := inferInstance
  -- the fixed data
  have hst : ∀ h, halfRay q 0 b z h = halfRay q 0 b z h₀ → (A h).stem = (A h₀).stem ∧ ((A h).regularHit ↔ (A h₀).regularHit) := fun h e => by
    constructor
    · show Ray.limitPath hWin z (halfRay q 0 b z h) = Ray.limitPath hWin z (halfRay q 0 b z h₀)
      rw [e]
    · show Hit b z (halfRay q 0 b z h) ↔ Hit b z (halfRay q 0 b z h₀)
      rw [e]
  have hall : ∀ᵐ h ∂fib (w.field q) (cod q w z) h₀, (A h₀).regularHit → (A h).index = (A h₀).index := by
    filter_upwards [a3, a8] with h ⟨_, e⟩ c1 hh
    obtain ⟨e1, e2⟩ := hst h e
    refine (c1 (e2.2 hh)).2 _ ?_
    have e3 : pas (A h) = pas (A h₀) := by
      show Passage.ray hWin z (halfRay q 0 b z h) q 0 = Passage.ray hWin z (halfRay q 0 b z h₀) q 0
      rw [e]
    have e4 : (A h).x = (A h₀).x := by
      show (value (A h).stem.finish).re = (value (A h₀).stem.finish).re
      rw [e1]
    rw [e3, e4]; exact (a6 hh).1
  have hrec : ∀ᵐ h ∂fib (w.field q) (cod q w z) h₀, (A h₀).regularHit → (A h).record = (A h₀).record := by
    filter_upwards [a3, hall] with h ⟨_, e⟩ c1 hh
    show ((A h).stem, (A h).index, (A h).seam) = ((A h₀).stem, (A h₀).index, (A h₀).seam)
    rw [seam_eq, seam_eq, (hst h e).1, c1 hh]
  refine ⟨fun φ => ?_, ?_, fun hGo => ?_⟩
  · refine (a1 φ).trans ?_
    rw [← a2 φ]; rfl
  · filter_upwards [a3, hall] with h ⟨e0, e⟩ c1
    obtain ⟨e1, e2⟩ := hst h e
    refine ⟨e0, e1, ?_⟩
    have e4 : (A h).x = (A h₀).x := by
      show (value (A h).stem.finish).re = (value (A h₀).stem.finish).re
      rw [e1]
    have key : (A h₀).regularHit → ((A h).turns = (A h₀).turns ∧ (A h).chosen = (A h₀).chosen) := fun hh => by
      unfold Arrival.turns Arrival.chosen
      rw [c1 hh]; exact ⟨rfl, rfl⟩
    constructor
    · rintro ⟨g1, g2, g3⟩
      obtain ⟨k1, k2⟩ := key (e2.1 g1)
      exact ⟨e2.1 g1, k1 ▸ g2, by rw [← k2, ← e4]; exact g3⟩
    · rintro ⟨g1, g2, g3⟩
      obtain ⟨k1, k2⟩ := key g1
      exact ⟨e2.2 g1, k1.trans g2, by rw [k2, e4]; exact g3⟩
  · have hE := hGo.1
    have hc := a4 hE
    have S : Slit (A h₀).stem z (A h₀).x (A h₀).port (A h₀).seam := hc.slit
    have hcf : N42_1Fin.Conf (hf (A h₀).stem) := ⟨hc.hyd.near.diff, hc.hyd.bij.injOn, fun v hv => (hc.hyd.bij.mapsTo hv).1⟩
    have hac : ContinuousOn (fun v => 0 * chi q - chi q * (A h₀).stem.hydroArg v) H :=
      continuousOn_const.sub (continuousOn_const.mul hc.hyd.lift.1.1)
    have hsh := N42_1Fin.conf_shift (cor q w z h₀)
    have hcomp : ∀ h : HField, N62_6Fin.mvf q (cor q w z h₀) 0 (pullAdd hWin (hf (A h₀).stem) (fun v => 0 * chi q - chi q * (A h₀).stem.hydroArg v) h) =
        pullAdd hWin (Uy (A h₀).stem (cor q w z h₀)) (my q (A h₀).stem (cor q w z h₀)) h := fun h =>
      hcf.pullAdd_comp hsh hac continuousOn_const h
    refine ⟨S, (hac.comp hsh.hol.continuousOn hsh.maps).add continuousOn_const, ?_, ?_⟩
    · have h1 := fiber_law (κ := fib (w.field q) (cod q w z) h₀) (a := A h₀) hq hb hc a1 a5
      have hv := N62_7Fin.slit_valid S hb
      obtain ⟨l1, l2⟩ := N62_6Fin.Qk.law_mvf (d := (A h₀).slitData) hq hv (cor q w z h₀) 0
      rw [← h1] at l1 l2
      have h2 := AEMeasurable.map_map_of_aemeasurable l1 (hcf.meas_pull hac).aemeasurable
      rw [l2] at h2
      refine Eq.trans ?_ h2.symm
      exact congrArg (fun f => Measure.map f (fib (w.field q) (cod q w z) h₀)) (funext fun h => (hcomp h).symm)
    · filter_upwards [a3, hrec, a7] with h ⟨_, e⟩ c1 c2
      obtain ⟨e1, e2⟩ := hst h e
      have hr := c1 hE
      have e3 : (A h).index = (A h₀).index := congrArg (fun r : Curve × ℤ × ℝ => r.2.1) hr
      have e5 : cor q w z h = cor q w z h₀ := by
        have k1 : (A h).chosen = (A h₀).chosen := by unfold Arrival.chosen; rw [e3]
        have k2 : (A h).corners = (A h₀).corners := by
          show cornersC (A h).stem = cornersC (A h₀).stem
          rw [e1]
        show (A h).port (A h).chosen = (A h₀).port (A h₀).chosen
        unfold Arrival.port
        rw [k1, k2]
      have e6 : (A h).slitData = (A h₀).slitData := by
        rw [slitData_eq, slitData_eq, hr]; rfl
      refine ⟨e5, ?_, ?_⟩
      · show (A h).slitData.word q (cor q w z h) 0 = (A h₀).slitData.word q (cor q w z h₀) 0
        rw [e5, e6]
      · rw [← hcomp h]
        show N62_6Fin.mvf q (cor q w z h) 0 (A h).unzipped = _
        have e7 : (A h).unzipped = pullAdd hWin (hf (A h).stem) (fun v => 0 * chi q - chi q * (A h).stem.hydroArg v) h :=
          unz_eq (a := A h) (c2 (e2.2 hE)).hyd
        rw [e5, e7, e1]

end IGBlueprint.Lib.N78_Moc
