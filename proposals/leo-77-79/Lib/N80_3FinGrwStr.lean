import IGBlueprint.Lib.N80_3FinColPts
import IGBlueprint.Lib.N79_GrownArms
import IGBlueprint.Lib.N80_3FinClkCmp
import IGBlueprint.Lib.N79_2CutMaps

/-!
# Node 80.3, `GrowStep`: the strip of a cut in the upper half-plane

`strip_chart`: the disk coordinate of the ray, read along the strip, has a logarithm `Θ` which is continuous and injective up to
the inner edge. On the inner edge it is the decreasing real function `θ`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N80_3Fin.Grw

open IGBlueprint IGBlueprint.Lib
open Clk Edg
open IGBlueprint.Lib.N30_1FinKoebe (Ann)

/-- The logarithm of the disk coordinate along the strip, with its values on the inner edge. -/
structure StripC (I : AnnularCut) (e : PlaneRay) (Θ : ℂ → ℂ) (θ : ℝ → ℝ) : Prop where
  cont : ContinuousOn Θ {w | w.re ∈ Ico 0 I.modulus}
  inj : InjOn Θ {w | w.re ∈ Ico 0 I.modulus}
  im : ∀ w : ℂ, w.re ∈ Ico 0 I.modulus → 0 ≤ (Θ w).im
  im0 : ∀ w : ℂ, w.re ∈ Ico 0 I.modulus → (Θ w).im = 0 → w.re = 0
  edge : ∀ y : ℝ, Θ (y * Complex.I) = θ y
  per : ∀ w : ℂ, w.re ∈ Ico 0 I.modulus → Θ (w + 2 * π * Complex.I) = Θ w - 2 * π
  contθ : Continuous θ
  anti : StrictAnti θ
  perθ : ∀ y, θ (y + 2 * π) = θ y - 2 * π
  exp : ∀ w ∈ I.openStrip, Complex.exp (Complex.I * Θ w) = value (e.j I.time (I.logPoint w))
  read : ∀ w : ℂ, w.re ∈ Ico 0 I.modulus → e.inv I.time (pt (Complex.exp (Complex.I * Θ w))) = I.logPoint w
  lim : ∀ y : ℝ, Tendsto (fun w => value (e.j I.time (I.logPoint w))) (𝓝[I.openStrip] (y * Complex.I)) (𝓝 (cis (θ y)))

/-- A turn of the logarithm. -/
theorem StripC.turn {I : AnnularCut} {e : PlaneRay} {Θ : ℂ → ℂ} {θ : ℝ → ℝ} (h : StripC I e Θ θ) (n : ℤ) :
    StripC I e (fun w => Θ w + n * (2 * π)) fun y => θ y + n * (2 * π) := by
  have hexp : ∀ z : ℂ, Complex.exp (Complex.I * (z + n * (2 * π))) = Complex.exp (Complex.I * z) := fun z => by
    rw [show Complex.I * (z + n * (2 * π)) = Complex.I * z + n * (2 * π * Complex.I) by ring, Complex.exp_add,
      Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have him : ∀ w, (Θ w + n * (2 * π)).im = (Θ w).im := fun w => by
    have : ((n : ℂ) * (2 * π)) = ((n * (2 * π) : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.add_im, Complex.ofReal_im, add_zero]
  refine ⟨h.cont.add continuousOn_const, fun a ha b hb hab => h.inj ha hb (add_right_cancel hab), fun w hw => ?_, fun w hw h0 => ?_,
    fun y => ?_, fun w hw => ?_, h.contθ.add continuous_const, fun a b hab => ?_, fun y => ?_, fun w hw => ?_, fun w hw => ?_, fun y => ?_⟩
  · rw [him]; exact h.im w hw
  · rw [him] at h0; exact h.im0 w hw h0
  · simp only [h.edge]; push_cast; ring
  · simp only [h.per w hw]; ring
  · have := h.anti hab
    show _ + _ < _ + _
    linarith
  · simp only [h.perθ]; ring
  · rw [hexp]; exact h.exp w hw
  · rw [hexp]; exact h.read w hw
  · simp only [N79_Arms.cis_turns]; exact h.lim y

/-- **The chart of the strip.** -/
theorem strip_chart {I : AnnularCut} (hI : I.marked) {e : PlaneRay} (he : e.generated) (hst : I.stub = e.prefixTo I.time) :
    ∃ Θ θ, StripC I e Θ θ := by
  set m := I.modulus with hm
  have hm0 : 0 < m := hI.2.2.2.1
  have hb := (ext_map hI).1.2.2.1
  have hreg : ∀ z ∈ Ann (Real.exp (-m)) 1, I.map (pt z) ∈ I.region := fun z hz => hb.mapsTo ⟨z, hz, rfl⟩
  have hfin : ∀ z ∈ Ann (Real.exp (-m)) 1, I.map (pt z) ≠ pole := fun z hz => region_ne_pole hI.1 (hreg z hz).1
  have hfill := fill_eq he hst
  have hcl : ∀ z : ℂ, Real.exp (-m) ≤ ‖z‖ ∧ ‖z‖ ≤ 1 → pt z ∈ closure (pt '' AnnularCut.ring m) := fun z hz => by
    rw [show AnnularCut.ring m = N79_2.ringSet m from rfl, N79_2.closure_pt_ringSet]
    exact ⟨_, N79_2.mem_closure_ringSet hm0 hz, rfl⟩
  have hin : ∀ z : ℂ, ‖z‖ = Real.exp (-m) → I.map (pt z) ∉ unboundedComp (e.trace I.time) := fun z hz => by
    have hE : z = Complex.exp ((Complex.arg z : ℂ) * Complex.I - (I.modulus : ℂ)) := by
      have h1 := Complex.norm_mul_exp_arg_mul_I z
      rw [hz, Real.exp_neg] at h1
      push_cast at h1
      rw [Complex.exp_sub, div_eq_inv_mul]; exact h1.symm
    have h1 := edge_fill hI (Complex.arg z)
    rw [hfill] at h1
    rw [hE]; exact h1
  obtain ⟨G, θ, hG, hθc, hθa, hθp, hGc, hGb, hGi, hGt⟩ := N79_Arms.chart e he I.time (Real.exp (-m)) (Real.exp_pos _)
    (Real.exp_lt_one_iff.2 (by linarith)) (fun z => I.map (pt z))
    ((ext_map hI).2.comp OnePoint.continuous_coe.continuousOn hcl)
    (fun z hz w hw h => OnePoint.coe_injective (hb.injOn ⟨z, hz, rfl⟩ ⟨w, hw, rfl⟩ h))
    (fun z hz => by
      by_contra h
      exact (hreg z hz).2 (hfill ▸ h)) hfin
    (fun z hz => ((ext_map hI).1.2.2.2.2 z ⟨z, hz, rfl⟩ (hfin z hz)).differentiableWithinAt) hin
  have hG0 : ∀ z ∈ Ann (Real.exp (-m)) 1, G z ≠ 0 := fun z hz h0 => by
    have h1 := (hGb z hz).2
    rw [h0, (rec_disk he I.time).2.1] at h1
    exact hfin z hz h1.symm
  obtain ⟨Θ, k, c1, c2, c3, c4, c5, c6, c7⟩ := N79_Arms.strip_log hm0 hθc hθp hθa hGc (fun z hz => (hGb z hz).1) hG0 hGi hGt
  have hexp : ∀ w ∈ I.openStrip, Complex.exp (w - (m : ℂ)) ∈ Ann (Real.exp (-m)) 1 := fun w hw => ring_mem (I := I) hw
  have hlim : ∀ y : ℝ, Tendsto (fun w => value (e.j I.time (I.logPoint w))) (𝓝[I.openStrip] (y * Complex.I)) (𝓝 (cis (θ y))) := fun y => by
    have h1 : Tendsto (fun w : ℂ => Complex.exp (w - (m : ℂ))) (𝓝[I.openStrip] (y * Complex.I))
        (𝓝[Ann (Real.exp (-m)) 1] N79_Boundary.ringPt (Real.exp (-m)) y) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall hexp⟩
      have h2 : N79_Boundary.ringPt (Real.exp (-m)) y = Complex.exp ((y : ℂ) * Complex.I - m) := by
        unfold N79_Boundary.ringPt
        rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
      rw [h2]
      exact ((by fun_prop : Continuous fun w : ℂ => Complex.exp (w - (m : ℂ))).tendsto _).mono_left nhdsWithin_le_nhds
    refine ((hGt y).comp h1).congr fun w => ?_
    show G _ = _
    rw [hG]; rfl
  have hθk : ∀ y, θ y + k * (2 * π) = θ y + k * (2 * π) := fun y => rfl
  have hrd := rec_disk he I.time
  have hread : ∀ w : ℂ, w.re ∈ Ico 0 m → e.inv I.time (pt (Complex.exp (Complex.I * Θ w))) = I.logPoint w := by
    intro w hw
    have hop : ∀ v : ℂ, v.re ∈ Ioo 0 m → e.inv I.time (pt (Complex.exp (Complex.I * Θ v))) = I.logPoint v := fun v hv => by
      rw [c3 v hv]; exact (hGb _ (hexp v hv)).2
    rcases hw.1.eq_or_lt with h0 | h0
    · have hw0 : w = (w.im : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [← h0]
      haveI hne : (𝓝[I.openStrip] w).NeBot := by rw [hw0]; exact near_edge' hm0 _
      have hsub : I.openStrip ⊆ {w | w.re ∈ Ico 0 m} := fun v hv => Ioo_subset_Ico_self hv
      have t1 : Tendsto (fun v => e.inv I.time (pt (Complex.exp (Complex.I * Θ v)))) (𝓝[I.openStrip] w)
          (𝓝 (e.inv I.time (pt (Complex.exp (Complex.I * Θ w))))) := by
        have d1 : ∀ v : ℂ, v.re ∈ Ico 0 m → pt (Complex.exp (Complex.I * Θ v)) ∈ closure disc := fun v hv => by
          refine image_closure_subset_closure_image OnePoint.continuous_coe ⟨_, ?_, rfl⟩
          rw [show D = Metric.ball (0 : ℂ) 1 from rfl, closure_ball _ one_ne_zero, mem_closedBall_zero_iff, Complex.norm_exp]
          simpa using c4 v hv
        have t2 : ContinuousWithinAt (fun v => pt (Complex.exp (Complex.I * Θ v))) {w | w.re ∈ Ico 0 m} w :=
          (OnePoint.continuous_coe.comp (by fun_prop : Continuous fun z : ℂ => Complex.exp (Complex.I * z))).continuousAt.comp_continuousWithinAt (c1 w hw)
        exact (ContinuousWithinAt.comp (g := e.inv I.time) (f := fun v => pt (Complex.exp (Complex.I * Θ v))) (t := closure disc)
          (hrd.1.2 _ (d1 w hw)) t2 d1).mono_left (nhdsWithin_mono _ hsub)
      have t3 : Tendsto I.logPoint (𝓝[I.openStrip] w) (𝓝 (I.logPoint w)) := by
        have := tendsto_edge hI w.im
        rwa [← hw0] at this
      exact @tendsto_nhds_unique _ _ _ _ _ _ _ _ hne (t1.congr' (eventually_nhdsWithin_of_forall hop)) t3
    · exact hop w ⟨h0, hw.2⟩
  refine ⟨Θ, fun y => θ y + k * (2 * π), ⟨c1, c2, c4, c5, c6, c7, hθc.add continuous_const, fun a b hab => ?_, fun y => ?_, fun w hw => ?_, hread, fun y => ?_⟩⟩
  · have := hθa hab
    show _ + _ < _ + _
    linarith
  · simp only [hθp]; ring
  · rw [c3 w hw, hG]; rfl
  · simp only [N79_Arms.cis_turns]; exact hlim y

/-- The chart with the driver at a given height. -/
theorem strip_chart_at {I : AnnularCut} (hI : I.marked) {e : PlaneRay} (he : e.generated) (hst : I.stub = e.prefixTo I.time)
    (ht : I.readsTip e) {c : ℝ} (hc : cis c = cis (e.w I.time)) : ∃ Θ θ, StripC I e Θ θ ∧ θ I.driver = c := by
  obtain ⟨Θ, θ, h⟩ := strip_chart hI he hst
  have hne : (𝓝[I.openStrip] ((I.driver : ℂ) * Complex.I)).NeBot := near_edge' hI.2.2.2.1 _
  have h1 : cis (θ I.driver) = cis (e.w I.time) := tendsto_nhds_unique (h.lim I.driver) ht
  obtain ⟨n, hn⟩ := N79_Arms.cis_eq_turns (hc.trans h1.symm)
  exact ⟨_, _, h.turn n, by show _ + _ = _; linarith⟩

end IGBlueprint.Lib.N80_3Fin.Grw
