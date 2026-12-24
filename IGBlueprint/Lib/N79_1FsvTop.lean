import IGBlueprint.Lib.N79_1FsvSht
import IGBlueprint.Lib.N79_1FsvIni
import IGBlueprint.Lib.N79_1FsvMid
import IGBlueprint.Lib.N79_1FobTop

/-!
# Node 79.1, second line: `SurveyStep` from its parts

`surveyStep_of`. At a positive time the mean of the survey of the two plane lines, read in the disc, has the value of the word on the free arc (`stub_sheet`) and the value `lineMean` on
the banks (`line_sheet`). So it is the survivor mean (`mean_wide`), a function of the gap and of the path; so it is also the mean given `Gt` (`tower_mid`), although `Gt` does not see the
second line inside the stub. At the time 0 it is `cut_zero`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Fsv

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Fog IGBlueprint.Lib.N79_1Fob IGBlueprint.Lib.N79_1F IGBlueprint.Lib.N24_2Fin
open IGBlueprint.Lib.N21_1Pair (RadialCode)

variable {p : PairParameters} {v : ℝ}

/-- Points of the disc near a prime end come from points of the domain other than the centre. -/
theorem ev_dom {r : Radial} (hc : Continuous r.W) {t : ℝ≥0} (hg : diskGenerated r.W t) (θ : ℝ) :
    ∀ᶠ w in 𝓝[D] cis θ, r.inv t w ∈ r.dom t ∧ r.inv t w ≠ 0 := by
  have hW : ContinuousOn (fun s : ℝ => r.W s.toNNReal) (Icc 0 (t : ℝ)) := (hc.comp continuous_real_toNNReal).continuousOn
  have hb : BijOn (r.inv t) D (r.dom t) := hg.2.2.1
  have h0 : r.inv t 0 = 0 := IGBlueprint.Lib.radialInv_zero hW
  have hne : ∀ᶠ w in 𝓝[D] cis θ, w ≠ 0 := mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds (Complex.exp_ne_zero _))
  filter_upwards [self_mem_nhdsWithin, hne] with w hw hw0
  exact ⟨hb.mapsTo hw, fun h => hw0 (hb.injOn hw (Metric.mem_ball_self one_pos) (h.trans h0.symm))⟩

/-- The stub has its chart at the time 1. -/
theorem ae_chart (hp : p.good) : ∀ᵐ k ∂wpField (ps p).r, reciprocalDisk ((one p k).trace 1) 1 ((one p k).inv 1) :=
  (N40_2Rep.ae_version_aligned (ps_good hp) (show (ps p).q < 4 from hp.1.2)).mono fun _ h => (N24_5Ray.atTip_of_generated h.1 1).1

/-- Nothing lies between two times when one of them is 0. -/
theorem not_born_zero {r : Radial} {θ : ℝ} {u : ℝ≥0} : ¬Born r 0 θ u := fun h => absurd h.2.1 (not_lt.2 (zero_le (a := u)))

theorem gt_le_gw (Y : Smp p → Radial) (t : ℝ≥0) : Gt p Y t ≤ Gw p v Y t := fun A hA => by
  obtain ⟨h, B, hB, he⟩ := N22_1Fin.mem_readSigma.1 hA
  exact N22_1Fin.mem_readSigma.2 ⟨h, (fun z => (z.1, z.2.2)) ⁻¹' B, (measurable_fst.prodMk measurable_snd.snd) hB, he⟩

/-- **From the survey to the past of the path.** -/
theorem cut_of_wide (hp : p.good) {Y : Smp p → Radial} (hYm : Measurable Y) (hY : ∀ᵐ k ∂wpField (ps p).r, Carries p v k (Y k)) {φ : Smp p → DiskField} {t : ℝ≥0}
    {M : Smp p → ℂ → ℝ} (hM : Wide (Gw p v Y t) (wpField (ps p).r) φ (fun k => (Y k).dom t) M)
    (hme : ∀ᵐ k ∂wpField (ps p).r, ∀ z ∈ (Y k).dom t, M k z = (Y k).survivorMean (fore p v (gap p k)) p.q 0 (cst p) t z) : Cut p Y φ t M := by
  have i0 : IsProbabilityMeasure (wpField (ps p).r) := (Classical.epsilon_spec
    (N21_2.existsUnique_isWPField_seed (ps_good hp)).exists : IsWPField (wpField (ps p).r)).1
  refine ⟨hM.harm, fun ψ => ?_, fun ψ χ E hE hEA => hM.shift ψ χ E (gt_le_gw Y t E hE) hEA, hM.rep⟩
  let S : Smp p → ℝ × RadialCode := fun k => (gap p k, cod t (Y k))
  have hS : Measurable S := (measurable_gap hp).prodMk ((measurable_cod t).comp hYm)
  obtain ⟨g, hg, hgs⟩ := seen_read (p := p)
  have hSG : MeasurableSpace.comap S inferInstance ≤ Gt p Y t := by
    rintro _ ⟨A, hA, rfl⟩
    refine N22_1Fin.mem_readSigma.2 ⟨hS hA, g ⁻¹' A, hg hA, ae_of_all _ fun k => ?_⟩
    show S k ∈ A ↔ g (obs p Y t k) ∈ A
    rw [← hgs Y (fun _ => 0) t k]; rfl
  have hE : MeasurableSet {c : ℝ × RadialCode | tsupport ψ ⊆ dm t c.2} := (measurableSet_dm t ψ.hasCompactSupport).preimage measurable_snd
  let R : Smp p → ℂ := fun k => charGaussian (against ((Y k).survivorMean (fore p v (gap p k)) p.q 0 (cst p) t) ψ) (greenCov ((Y k).dom t) ψ ψ)
  have hO : ∀ᵐ k ∂wpField (ps p).r, k ∈ {k | Y k ∈ N21_3.Cset ∧ (Y k).life = ⊤} := hY.mono fun k hk => ⟨⟨hk.marked.1.1, hk.marked.1.2.1⟩, hk.marked.2.1⟩
  have e1 : ∀ k, (∀ z ∈ (Y k).dom t, M k z = (Y k).survivorMean (fore p v (gap p k)) p.q 0 (cst p) t z) → tsupport ψ ⊆ (Y k).dom t →
      charGaussian (against (M k) ψ) (greenCov ((Y k).dom t) ψ ψ) = R k := fun k h1 h2 => by
    have h3 : against (M k) ψ = against ((Y k).survivorMean (fore p v (gap p k)) p.q 0 (cst p) t) ψ := by
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      by_cases hz : z ∈ tsupport ψ
      · simp only [h1 z (h2 hz)]
      · simp only [image_eq_zero_of_notMem_tsupport hz, mul_zero]
    show _ = charGaussian _ _
    rw [h3]
  have key := tower_mid (std_wp hp) hS hSG (gt_le_gw (v := v) Y t) (N21_3.readSigma_le _ _) (f := fun x => cis (φ x ψ)) hE (R := R) hO
    (fun x hx y hy hxy => by
      have h1 : gap p x = gap p y := congrArg Prod.fst hxy
      obtain ⟨h2, h3⟩ := surv_code hx.1 hx.2 hy.1 hy.2 (congrArg Prod.snd hxy) (fore p v (gap p y)) p.q (cst p)
      show charGaussian _ _ = charGaussian _ _
      rw [h1, h2, h3])
    (by
      filter_upwards [hM.char ψ, hme, hO] with k h1 h2 h3 h4
      have h5 : tsupport ψ ⊆ (Y k).dom t := by rw [← dm_cod h3.1 h3.2 t]; exact h4
      exact (h1 h5).trans (e1 k h2 h5))
  filter_upwards [key, hme, hO] with k h1 h2 h3 h4
  exact (h1 (by show tsupport ψ ⊆ dm t (cod t (Y k)); rw [dm_cod h3.1 h3.2 t]; exact h4)).trans (e1 k h2 h4).symm

/-- **`SurveyStep` from its parts.** -/
theorem surveyStep_of (h1 : BaseStep) (h2 : HullStep) (h3 : PlaneStep) (h4 : DiskStep) (h5 : StubStep) (h6 : LineStep) (h7 : ClockStep)
    (g1 : HeightStep) (g2 : ArcStep) (g3 : GrowStep) (g4 : BirthStep) : SurveyStep := by
  intro p hp v Y φ hYm hY hφ t
  rcases eq_or_ne t 0 with rfl | ht0
  · refine ⟨_, cut_zero hp hY hφ, ae_of_all _ fun k => ⟨fun θ _ _ => ?_, fun _ _ _ _ _ _ _ hu => absurd hu not_born_zero⟩⟩
    unfold Same
    simp only [sub_self]
    exact tendsto_const_nhds
  have ht : 0 < t := pos_iff_ne_zero.2 ht0
  have hu := h2 p hp v Y hYm hY
  obtain ⟨N, hN, hV⟩ := h3 p hp v Y hYm hY hu t ht
  obtain ⟨M, hM, hMN⟩ := h4 p hp v Y φ hYm hY hφ (h1 p hp v φ hφ) hu t ht N hN
  have hB : ∀ᵐ k ∂wpField (ps p).r,
      (∀ θ ∈ Ioo ((Y k).V 0 t) ((Y k).V 2 t + 2 * π), θ ≠ (Y k).V 1 t → Same (Y k) t θ (M k) ((fore p v (gap p k)).harmonic p.q (cst p))) ∧
      ∀ i j : ℤ, Lifts p k i j → ∀ T : ℝ≥0 → ℝ, Clock p v k (Y k) T → ∀ θ : ℝ, ∀ u : ℝ≥0, Born (Y k) t θ u → ∀ a : ℚ, T u < a → (a : ℝ) < T t →
        Same (Y k) t θ (M k) (lineMean p v k i j a) := by
    filter_upwards [hY, hV, hMN, h5 p hp v Y hYm hY hu, h6 p hp v Y hYm hY hu, h7 p hp v Y hYm hY, ae_chart hp, ae_lifts hp, hN.harm] with k hk a1 a2 a3 a4 a5 hf hl hh
    have hsub : ∀ z ∈ (Y k).dom t, z ≠ 0 → z ∈ D \ {0} := fun z hz h => ⟨RadSew.radialDomain_subset_D hz, h⟩
    refine ⟨fun θ hθ hne => ?_, fun i j hij T hT θ u hu a ha1 ha2 => ?_⟩
    · obtain ⟨i, j, hij⟩ := hl
      refine (a3 t ht (N k) i _ hh (a1 i j hij).1 θ hθ hne).congr' ?_
      filter_upwards [ev_dom hk.marked.1.1 (hk.gen t) θ] with w ⟨hw, hw0⟩
      rw [a2 _ hw hw0, ← stub_sheet hp hf i (hsub _ hw hw0), whole_eq i]
      unfold pulled; ring
    · have hc : Clock p v k (Y k) (clk p v Y k) := Classical.epsilon_spec (p := Clock p v k (Y k)) ⟨T, hT⟩
      rw [a5 _ _ hT hc u hu.1] at ha1
      rw [a5 _ _ hT hc t ht] at ha2
      refine (a4 t ht (N k) j _ hh (a1 i j hij).2 θ u hu a ha1 ha2).congr' ?_
      filter_upwards [ev_dom hk.marked.1.1 (hk.gen t) θ] with w ⟨hw, hw0⟩
      rw [a2 _ hw hw0, ← line_sheet i j a]
      unfold pulled; ring
  obtain ⟨B, hBd⟩ := fore_bdd p v
  have hdom : ∀ᵐ k ∂wpField (ps p).r, IsOpen ((Y k).dom t) ∧ (Y k).dom t ⊆ D := hY.mono fun k hk =>
    ⟨RadGen.isOpen_radialDomain (hk.marked.1.1.comp continuous_real_toNNReal).continuousOn, fun _ h => RadSew.radialDomain_subset_D h⟩
  have hgr := g3 (Gw p v Y t) (wpField (ps p).r) φ (fun k => (fore p v (gap p k)).harmonic p.q (cst p)) M (fun k => (Y k).dom t) B
    (N21_3.readSigma_le _ _) (noise hp hφ) (hY.mono fun k hk => ⟨fore_cont v _, fun z _ => hBd _ hk.mem z⟩)
    (by filter_upwards [hdom, hM.harm] with k a b using ⟨a.1, a.2, b⟩) hM.char
  exact ⟨M, cut_of_wide hp hYm hY hM (mean_wide hp g1 g2 g4 hYm hY hM.harm hgr hB), hB⟩

end IGBlueprint.Lib.N79_1Fsv
