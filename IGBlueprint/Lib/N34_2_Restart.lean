import IGBlueprint.Lib.N34_2_Noise
import IGBlueprint.Lib.N34_2_Occupation
import IGBlueprint.Lib.N34_2_NoEndpointDrift
import IGBlueprint.Lib.N34_2_DiskKernel
import IGBlueprint.Lib.N34_2_KernelPaths
import IGBlueprint.Lib.N34_2_Reciprocal
import IGBlueprint.Lib.N21_2Inward
import IGBlueprint.Lib.N21_1DiskHarmonicAE
import IGBlueprint.Lib.N25_2FieldBasics
import IGBlueprint.S24Window
import IGBlueprint.S21Radial

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N34_2
open IGBlueprint IGBlueprint.Lib
variable {p : Seed} {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]

theorem reciprocal_ordered_of {w v ρ : ℝ} (h : w - v ∈ Icc 0 fullTurn) :
    (CircleWord.reciprocal w v ρ).ordered :=
  N21_2.reciprocal_ordered h

/-- Card 26: the path marginal. -/
theorem Marginal (hp : p.good) (w : CircleWord) (M : Measure DiskPair) [IsProbabilityMeasure M]
    (hc : w.legal ∧
      (M).map Prod.snd = gffLaw dWin (w.harmonic p.q (p.C+p.P)) ∧
      ∀ᵐ x ∂(M), let r := x.1
        w = CircleWord.reciprocal (r.W 0) (r.V 0 0) p.ρ ∧
        r.frozen w ∧ r.life = ⊤ ∧
        separatorODE (Ici 0) (fun t : ℝ => r.W t.toNNReal) (fun t : ℝ => r.V 0 t.toNNReal) ∧
        LocallyBoundedVariationOn (fun t : ℝ => r.V 0 t.toNNReal) (Ici 0))
    (ht : ∀ m n : ℕ, let t := (m:ℝ≥0)/(n+1)
      ProjectionTest (M) (readSigma (M) (fun x : DiskPair => x.1.record w (t))) (fun x : DiskPair => x.2) 0 (fun x : DiskPair => x.1.dom (t)) ∧
       ∀ φ : DiskTest, ∀ᵐ x ∂(M), tsupport φ ⊆ (fun x : DiskPair => x.1.dom (t)) x →
         condExp (readSigma (M) (fun x : DiskPair => x.1.record w (t))) (M) (fun y => cis ((fun x : DiskPair => x.2) y φ)) x =
           charGaussian (against ((fun x : DiskPair => x.1.survivorMean w p.q p.b (p.C+p.P) (t)) x) φ) (greenCov ((fun x : DiskPair => x.1.dom (t)) x) φ φ)) :
    M.map Prod.fst = radial p.q (p.b/Real.sqrt p.q) w := by

  obtain ⟨F, hF, hB⟩ := Noise hp w M hc ht
  have hocc := Occupation hp w M hc ⟨F, hF, hB⟩
  have hdr := NoEndpointDrift hp w M hc ⟨F, hF, hB⟩
  have hq : Real.sqrt p.q ≠ 0 := (Real.sqrt_pos.2 hp.1).ne'
  let B : ℝ≥0 → DiskPair → ℝ := fun t x =>
    (x.1.W t - x.1.W 0 + p.ρ/2*(x.1.V 0 t - x.1.V 0 0))/Real.sqrt p.q - p.b*t
  have hsol : ∀ᵐ x ∂M, x.1.solves p.q (p.b/Real.sqrt p.q) w (fun t => B t x) := by
    filter_upwards [hc.2.2, hocc, hdr] with x hx ho hn
    obtain ⟨hw, hfr, hlife, hsep, -⟩ := hx
    refine ⟨hfr, fun t _ => ?_⟩
    have hgap : ∀ u : ℝ≥0, x.1.W u - x.1.V 0 u ∈ Icc 0 fullTurn := by
      intro u
      have h := (hsep.2.2 (u:ℝ) u.2).1
      simpa only [Real.toNNReal_coe] using h
    have hcut : x.1.atCut (CircleWord.reciprocal (x.1.W 0) (x.1.V 0 0) p.ρ) t =
        CircleWord.reciprocal (x.1.W t) (x.1.V 0 t) p.ρ := rfl
    have hg : ∀ i : (CircleWord.reciprocal (x.1.W 0) (x.1.V 0 0) p.ρ).Idx,
        x.1.gap (CircleWord.reciprocal (x.1.W 0) (x.1.V 0 0) p.ρ) i =
          fun u => fullTurn - (x.1.W u - x.1.V 0 u) := by
      intro i
      have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.1 i.2)
      subst hi
      funext u
      change x.1.V 0 u + 2*π*((1:ℤ):ℝ) - x.1.W u = 2*π - (x.1.W u - x.1.V 0 u)
      push_cast; ring
    rw [hw, hcut]
    refine ⟨reciprocal_ordered_of (hgap t), ?_, ?_, ?_⟩
    · rw [hlife]
      refine iff_of_false ?_ ENNReal.coe_ne_top
      exact not_killed_reciprocal hp.2 _ _
    · intro i
      rw [hg i]
      have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.1 i.2)
      subst hi
      exact ⟨ho t, hn t⟩
    · have hsum : (∑ i : (CircleWord.reciprocal (x.1.W 0) (x.1.V 0 0) p.ρ).Idx,
          (CircleWord.reciprocal (x.1.W 0) (x.1.V 0 0) p.ρ).ρ i *
            cotInt (x.1.gap (CircleWord.reciprocal (x.1.W 0) (x.1.V 0 0) p.ρ) i) t) =
          p.ρ * cotInt (fun u => fullTurn - (x.1.W u - x.1.V 0 u)) t := by
        simp only [hg]
        change (∑ i : Fin 1, _) = _
        rw [Fin.sum_univ_one]
        rfl
      rw [hsum]
      have h2 : p.q*(p.b/Real.sqrt p.q)*(t:ℝ) = Real.sqrt p.q*(p.b*t) := by
        have h3 : p.q/Real.sqrt p.q = Real.sqrt p.q := Real.div_sqrt
        calc p.q*(p.b/Real.sqrt p.q)*(t:ℝ) = (p.q/Real.sqrt p.q)*(p.b*t) := by ring
          _ = _ := by rw [h3]
      have h4 : Real.sqrt p.q * B t x =
          x.1.W t - x.1.W 0 + p.ρ/2*(x.1.V 0 t - x.1.V 0 0) - Real.sqrt p.q*(p.b*t) := by
        simp only [B]; field_simp
      change x.1.W t = x.1.W 0 + Real.sqrt p.q * B t x + p.q*(p.b/Real.sqrt p.q)*(t:ℝ) - _
      rw [h2, h4, hn t]; ring
  have hlaw : RadialLaw p.q (p.b/Real.sqrt p.q) w (M.map Prod.fst) :=
    ⟨⟨DiskPair, inferInstance, M⟩, F, Prod.fst, B,
      ⟨inferInstanceAs (IsProbabilityMeasure M), measurable_fst, hB, hF, hsol⟩,
      measurable_fst.aemeasurable, rfl⟩
  have huniq := ((n21_1 p.q p.b 0 hp.1).1 w hc.1.1).2.1
  have hrad : RadialLaw p.q (p.b/Real.sqrt p.q) w (radial p.q (p.b/Real.sqrt p.q) w) :=
    Classical.epsilon_spec huniq.exists
  exact huniq.unique hlaw hrad

/-- Card 27: the pair law is the disk kernel. -/
theorem Disk (hp : p.good) (w : CircleWord) (M : Measure DiskPair) [IsProbabilityMeasure M]
    (hc : w.legal ∧
      (M).map Prod.snd = gffLaw dWin (w.harmonic p.q (p.C+p.P)) ∧
      ∀ᵐ x ∂(M), let r := x.1
        w = CircleWord.reciprocal (r.W 0) (r.V 0 0) p.ρ ∧
        r.frozen w ∧ r.life = ⊤ ∧
        separatorODE (Ici 0) (fun t : ℝ => r.W t.toNNReal) (fun t : ℝ => r.V 0 t.toNNReal) ∧
        LocallyBoundedVariationOn (fun t : ℝ => r.V 0 t.toNNReal) (Ici 0))
    (ht : ∀ m n : ℕ, let t := (m:ℝ≥0)/(n+1)
      ProjectionTest (M) (readSigma (M) (fun x : DiskPair => x.1.record w (t))) (fun x : DiskPair => x.2) 0 (fun x : DiskPair => x.1.dom (t)) ∧
       ∀ φ : DiskTest, ∀ᵐ x ∂(M), tsupport φ ⊆ (fun x : DiskPair => x.1.dom (t)) x →
         condExp (readSigma (M) (fun x : DiskPair => x.1.record w (t))) (M) (fun y => cis ((fun x : DiskPair => x.2) y φ)) x =
           charGaussian (against ((fun x : DiskPair => x.1.survivorMean w p.q p.b (p.C+p.P) (t)) x) φ) (greenCov ((fun x : DiskPair => x.1.dom (t)) x) φ φ)) :
    M = diskK p.q p.b (p.C+p.P) w := by
  have hm := Marginal hp w M hc ht
  refine (n24_2 p.q p.b (p.C+p.P) w hp.1 hc.1 M ⟨inferInstance, ⟨hm, hc.2.1⟩,
    hc.2.2.mono fun x hx => hx.2.2.1, fun τ hτ => ?_⟩).2
  have h := Stopping w M (hc.2.2.mono fun x hx => ⟨hx.2.1.1, hx.2.1.2.1⟩) ht τ hτ
  refine ⟨?_, h.2⟩
  have hz : LocallyIntegrableOn (0 : ℂ → ℝ) (points dWin) := locallyIntegrableOn_zero
  have e1 : ∀ {k : ℕ} (v : Fin k → DiskTest),
      coefficients (U := dWin) v (w.harmonic p.q (p.C+p.P)) = coefficients (U := dWin) v 0 := by
    intro k v
    funext g i
    have h0 : regular dWin (0 : ℂ → ℝ) (dirTest (v i)) = 0 := by
      rw [IGBlueprint.Lib.N25_2.regular_apply hz]
      simp
    unfold coefficients
    simp only [ContinuousLinearMap.sub_apply, N21_1Pair.disk_regular_dirTest_zero, h0]
  have e2 : ∀ {k : ℕ} (v : Fin k → DiskTest),
      remainder (U := dWin) v (w.harmonic p.q (p.C+p.P)) = remainder (U := dWin) v 0 := by
    intro k v
    funext g
    unfold remainder
    rw [e1]
  intro k v hv u
  rw [e1, e2]
  exact h.1 k v hv u

/-- Card 28, given the conclusion of card 18 (`Fibers`) as a hypothesis. -/
theorem restart_of_fibers (hp : p.good) (hK : 4 < p.q) (hr : p.P/2 ≤ p.r) (P : Measure Ω) (d : InwardSurvey p Ω Y) (hd : d.valid P) (ht : d.tests P)
    (h18 : ∀ (j : ℕ) (L : Kernel (ℝ × Y × CircleWord) DiskPair) [IsMarkovKernel L],
      Given (d.law P j) (d.Z j) (fun x => (d.tail j x,d.chart j x)) L →
      ∀ᵐ z ∂(d.law P j).map (d.Z j), ∀ m n : ℕ, let t := (m:ℝ≥0)/(n+1)
      ProjectionTest (L z) (readSigma (L z) (fun x : DiskPair => x.1.record z.2.2 (t))) (fun x : DiskPair => x.2) 0 (fun x : DiskPair => x.1.dom (t)) ∧
       ∀ φ : DiskTest, ∀ᵐ x ∂(L z), tsupport φ ⊆ (fun x : DiskPair => x.1.dom (t)) x →
         condExp (readSigma (L z) (fun x : DiskPair => x.1.record z.2.2 (t))) (L z) (fun y => cis ((fun x : DiskPair => x.2) y φ)) x =
           charGaussian (against ((fun x : DiskPair => x.1.survivorMean z.2.2 p.q p.b (p.C+p.P) (t)) x) φ) (greenCov ((fun x : DiskPair => x.1.dom (t)) x) φ φ)) :
    d.restarts P := by
  intro j
  obtain ⟨L, hLm, hL⟩ := DiskKernel hp P d hd ht j
  have h10 := KernelPaths hp P d hd ht j L hL
  have h18j := h18 j L hL
  have heq : ∀ᵐ z ∂(d.law P j).map (d.Z j), L z = diskK p.q p.b (p.C+p.P) z.2.2 := by
    filter_upwards [h10, h18j] with z h1 h2
    exact Disk hp z.2.2 (L z) h1 h2
  obtain ⟨hZ, hG, hLa, hLp, hrect⟩ := hL
  have heqQ := ae_of_ae_map hZ heq
  refine ⟨hZ, hG, hLa.congr heq, ?_, fun A B hA hB => ?_⟩
  · filter_upwards [heq, hLp] with z h1 h2
    rwa [h1] at h2
  · rw [hrect A B hA hB]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [heqQ] with x hx
    rw [hx]

end IGBlueprint.Lib.N34_2
