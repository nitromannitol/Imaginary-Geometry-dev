import IGBlueprint.Lib.N52_1FinNull
import IGBlueprint.Lib.N52_1FinDefs
import IGBlueprint.Lib.N29_12FinSep
import IGBlueprint.Lib.N9_4FinMob
import InteractingSLE.Foundations.Topology.SimplyConnected

/-!
# Node 52.1, step 5: a side of a line near one of its points, and single points

`half_near`: a side of a proper line has small connected neighbourhoods at each point of the line. `point_null`: a uniformization
of a set which does not contain `z` takes the boundary value `z` on a null set only.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N52_1Fin

open IGBlueprint
open QuantumZipper (H)
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet SidePair)
open IGBlueprint.Lib.N29_11Fin (prj locArc_line)
open IGBlueprint.Lib.N29_12Fin (ex prj_zero signed_sides)

/-- **A side of a line is locally connected at the line.** -/
theorem half_near {f : ℝ → ℂ} (hf : ProperLine f) {S S' : Set ℂ} (hS : SidePair f S S') (s : ℝ) {O : Set ℂ} (hO : O ∈ 𝓝 (f s)) :
    ∃ W ⊆ O ∩ S, IsPreconnected W ∧ ∃ O' ∈ 𝓝 (f s), S ∩ O' ⊆ W := by
  obtain ⟨G, hG⟩ := N28_4Fin.exists_flat (x := ex f) (s := s) (by rw [← prj_zero]; exact locArc_line hf 0 s)
  obtain ⟨σ, hσ, N, hN, hside⟩ := signed_sides hf hG hS
  have hG0 : G.F (Complex.exp (f s)) = 0 := hG.2.1
  have hd : DifferentiableOn ℂ Complex.exp (ball (f s) 1) := Complex.differentiable_exp.differentiableOn
  set e := QuantumZipper.CA.univalentOPH isOpen_ball hd (N29_1.exp_injOn_ball (f s)) with he
  have es : ∀ w ∈ ball (f s) 1, e.symm (Complex.exp w) = w := fun w hw =>
    QuantumZipper.CA.univalentOPH_symm_apply_apply isOpen_ball hd (N29_1.exp_injOn_ball (f s)) hw
  let g : ℂ → ℂ := fun ζ => e.symm (G.F.symm ζ)
  have hg : ∀ w ∈ ball (f s) 1, g (G.F (Complex.exp w)) = w := fun w hw => by
    show e.symm (G.F.symm (G.F (Complex.exp w))) = w
    rw [Homeomorph.symm_apply_apply, es w hw]
  obtain ⟨Q, hQs, hQo, hQm⟩ := _root_.mem_nhds_iff.1 (inter_mem (inter_mem hO hN) (ball_mem_nhds (f s) one_pos))
  have hop : IsOpen ((fun w => G.F (Complex.exp w)) '' Q) :=
    (G.F.isOpenMap.comp Complex.isOpenMap_exp) Q hQo
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hop 0 ⟨f s, hQm, hG0⟩
  set B : Set ℂ := ball 0 ρ ∩ {ζ | 0 < σ * ζ.im} with hB
  have hBc : IsPreconnected B := by
    refine ((convex_ball (0 : ℂ) ρ).inter ?_).isPreconnected
    exact convex_halfSpace_gt (𝕜 := ℝ) (f := fun ζ : ℂ => σ * ζ.im)
      ⟨fun x y => by simp [mul_add], fun c x => by simp; ring⟩ 0
  have key : ∀ ζ ∈ B, ∃ w ∈ Q, G.F (Complex.exp w) = ζ ∧ g ζ = w := fun ζ hζ => by
    obtain ⟨w, hw, h⟩ := hball hζ.1
    have h' : G.F (Complex.exp w) = ζ := h
    exact ⟨w, hw, h', by rw [← h', hg w (hQs hw).2]⟩
  have hgc : ContinuousOn g B := by
    refine e.continuousOn_symm.comp G.F.symm.continuous.continuousOn fun ζ hζ => ?_
    obtain ⟨w, hw, h, -⟩ := key ζ hζ
    show G.F.symm ζ ∈ Complex.exp '' ball (f s) 1
    rw [← h, Homeomorph.symm_apply_apply]
    exact ⟨w, (hQs hw).2, rfl⟩
  refine ⟨g '' B, ?_, hBc.image g hgc, Q ∩ (fun w => G.F (Complex.exp w)) ⁻¹' ball 0 ρ, inter_mem (hQo.mem_nhds hQm) ?_, ?_⟩
  · rintro _ ⟨ζ, hζ, rfl⟩
    obtain ⟨w, hw, h, h'⟩ := key ζ hζ
    rw [h']
    exact ⟨(hQs hw).1.1, (hside w (hQs hw).1.2).1.1 (by rw [h]; exact hζ.2)⟩
  · exact (G.F.continuous.comp Complex.continuous_exp).continuousAt.preimage_mem_nhds (by
      show ball 0 ρ ∈ 𝓝 (G.F (Complex.exp (f s)))
      rw [hG0]; exact ball_mem_nhds _ hρ)
  · rintro w ⟨hwS, hwQ, hwρ⟩
    exact ⟨G.F (Complex.exp w), ⟨hwρ, (hside w (hQs hwQ).1.2).1.2 hwS⟩, hg w (hQs hwQ).2⟩

/-- A chart near a real point: finite values close to the boundary value. -/
theorem ext_near {f : SphereMap} {U : Region} (hf : Extended f half U) {x₀ : ℝ} {z : ℂ} (h : f (realPt x₀) = pt z) {O : Set ℂ}
    (hO : O ∈ 𝓝 z) : ∃ r > 0, ∀ w ∈ Hc ∩ ball (x₀ : ℂ) r, f (pt w) = pt (localCoord f w) ∧ localCoord f w ∈ O := by
  have h1 : ContinuousWithinAt f (closure half) (pt (x₀ : ℂ)) := hf.2 _ (N9_4Fin.mem_shut.2 (by simp))
  have h2 : pt '' O ∈ 𝓝 (f (pt (x₀ : ℂ))) := by
    rw [show f (pt (x₀ : ℂ)) = pt z from h]
    exact OnePoint.isOpenEmbedding_coe.isOpenMap.image_mem_nhds hO
  have h3 : Tendsto pt (𝓝[Hc] (x₀ : ℂ)) (𝓝[closure half] (pt (x₀ : ℂ))) :=
    tendsto_nhdsWithin_iff.2 ⟨(OnePoint.continuous_coe.tendsto _).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun w hw => N9_4Fin.mem_shut.2 hw⟩
  obtain ⟨r, hr, h4⟩ := Metric.mem_nhdsWithin_iff.1 (h3 (h1 h2))
  refine ⟨r, hr, fun w hw => ?_⟩
  obtain ⟨v, hv, he⟩ := h4 ⟨hw.2, hw.1⟩
  have he' : pt v = f (pt w) := he
  have h5 : localCoord f w = v := by show value (f (pt w)) = v; rw [← he']; rfl
  exact ⟨by rw [h5, he'], h5 ▸ hv⟩

theorem ext_cont {f : SphereMap} {U : Region} (hf : Extended f half U) {A : Set ℂ} (hA : A ⊆ Hc)
    (h : ∀ w ∈ A, f (pt w) = pt (localCoord f w)) : ContinuousOn (localCoord f) A := fun w hw => by
  have h1 : ContinuousWithinAt f (closure half) (pt w) := hf.2 _ (N9_4Fin.mem_shut.2 (hA hw))
  have h2 : ContinuousWithinAt (f ∘ pt) A w :=
    h1.comp (OnePoint.continuous_coe.continuousAt.continuousWithinAt) fun v hv => N9_4Fin.mem_shut.2 (hA hv)
  exact ContinuousAt.comp_continuousWithinAt (g := value) (by
    show ContinuousAt value (f (pt w)); rw [h w hw]; exact N1_1.continuousAt_value _) h2

theorem ext_diff {f : SphereMap} {U : Region} (hf : Extended f half U) {A : Set ℂ} (hA : A ⊆ H)
    (h : ∀ w ∈ A, f (pt w) = pt (localCoord f w)) : DifferentiableOn ℂ (localCoord f) A := fun w hw =>
  (hf.1.2.2.2.2 w ⟨w, hA hw, rfl⟩ (by rw [h w hw]; exact OnePoint.coe_ne_infty _)).differentiableWithinAt

/-- **A single point is a boundary value on a null set only.** -/
theorem point_null {f : SphereMap} {U : Region} (hf : Extended f half U) {S : Set ℂ} (hU : U ⊆ pt '' S) {z : ℂ} (hz : z ∉ S) :
    volume {x : ℝ | f (realPt x) = pt z} = 0 := by
  refine measure_null_of_locally_null _ fun x₀ hx₀ => ?_
  obtain ⟨r, hr, h1⟩ := ext_near hf hx₀ (ball_mem_nhds z one_pos)
  set A : Set ℂ := H ∩ ball (x₀ : ℂ) r with hA
  have hHc : ∀ w ∈ H, w ∈ Hc := fun w (hw : 0 < w.im) => hw.le
  have h2 : ∀ w ∈ A, f (pt w) = pt (localCoord f w) ∧ localCoord f w ∈ ball z 1 := fun w hw => h1 w ⟨hHc w hw.1, hw.2⟩
  have hoA : IsOpen A := QuantumZipper.isOpen_H.inter isOpen_ball
  have hcA : Convex ℝ A := (convex_halfSpace_im_gt 0).inter (convex_ball _ _)
  have hne : ∀ w ∈ A, localCoord f w - z ≠ 0 := fun w hw h => by
    obtain ⟨v, hv, he⟩ := hU (hf.1.2.2.1.mapsTo ⟨w, hw.1, rfl⟩)
    rw [(h2 w hw).1] at he
    exact hz (by rw [← sub_eq_zero.1 h, ← OnePoint.coe_injective he]; exact hv)
  have hAne : A.Nonempty := ⟨(x₀ : ℂ) + (r / 2 : ℝ) * Complex.I, by
    show 0 < ((x₀ : ℂ) + (r / 2 : ℝ) * Complex.I).im; simp; positivity, by
    rw [mem_ball, dist_eq_norm]; simp [abs_of_pos hr]; linarith⟩
  have hsc : IsSimplyConnected A := by
    have : ContractibleSpace A := hcA.contractibleSpace hAne
    exact (inferInstance : SimplyConnectedSpace A)
  obtain ⟨L, hL, hLe⟩ := InteractingSLE.exists_differentiableOn_exp_eq_of_isSimplyConnected hoA hsc
    ((ext_diff hf inter_subset_left fun w hw => (h2 w hw).1).sub_const z) hne
  have hre : ∀ w ∈ A, (L w).re < 0 := fun w hw => by
    have h3 : ‖Complex.exp (L w)‖ < 1 := by rw [hLe w hw, ← dist_eq_norm]; exact (h2 w hw).2
    rw [Complex.norm_exp] at h3
    exact Real.exp_lt_one_iff.1 h3
  have hL0 : ∀ w ∈ A, L w ≠ 0 := fun w hw h => by have := hre w hw; rw [h] at this; exact lt_irrefl _ this
  let q : ℂ → ℂ := fun w => -Complex.I * (L w)⁻¹
  have hq : DifferentiableOn ℂ q A := (hL.inv hL0).const_mul _
  have hqm : MapsTo q A H := fun w hw => by
    show 0 < (-Complex.I * (L w)⁻¹).im
    have h3 : (-Complex.I * (L w)⁻¹).im = -(L w).re / Complex.normSq (L w) := by simp [Complex.inv_re]; ring
    rw [h3]
    exact div_pos (by linarith [hre w hw]) (Complex.normSq_pos.2 (hL0 w hw))
  set K : Set ℝ := {x | f (realPt x) = pt z} ∩ closedBall x₀ (r / 2) with hK
  have hreal : ∀ x : ℝ, |x - x₀| < r → (x : ℂ) ∈ Hc ∩ ball (x₀ : ℂ) r := fun x hx =>
    ⟨by show 0 ≤ (x : ℂ).im; simp, by
      rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real]; exact hx⟩
  have hKr : ∀ t ∈ K, |t - x₀| < r := fun t ht => by
    have := ht.2; rw [mem_closedBall, Real.dist_eq] at this; linarith
  have hcl : ∀ y : ℝ, realPt y ∈ closure half := fun y => N9_4Fin.mem_shut.2 (Complex.ofReal_im y).ge
  have hcr : Continuous realPt := OnePoint.continuous_coe.comp Complex.continuous_ofReal
  have hKc : IsCompact K := by
    have hc : ContinuousOn (fun x : ℝ => f (realPt x)) (closedBall x₀ (r / 2)) := fun x _ =>
      ContinuousWithinAt.comp (g := f) (f := realPt) (t := closure half) (hf.2 _ (hcl x)) hcr.continuousAt.continuousWithinAt
        fun y _ => hcl y
    have h4 := hc.preimage_isClosed_of_isClosed isClosed_closedBall (isClosed_singleton (x := pt z))
    rw [hK, inter_comm]
    exact (isCompact_closedBall x₀ (r / 2)).of_isClosed_subset h4 inter_subset_left
  refine ⟨K, mem_nhdsWithin.2 ⟨ball x₀ (r / 2), isOpen_ball, mem_ball_self (by positivity), fun x hx =>
    ⟨hx.2, ball_subset_closedBall hx.1⟩⟩, null_half (N := {0}) hr hq hqm (by simp) hKc hKr fun t ht => ⟨0, rfl, ?_⟩⟩
  have hft : f (pt (t : ℂ)) = pt z := ht.1
  have e1 : localCoord f t = z := by show value (f (pt (t : ℂ))) = z; rw [hft]; rfl
  have h5 : Tendsto (localCoord f) (𝓝[A] (t : ℂ)) (𝓝 z) := by
    have h6 := ext_cont hf (A := Hc ∩ ball (x₀ : ℂ) r) inter_subset_left (fun w hw => (h1 w hw).1) t (hreal t (hKr t ht))
    have h7 : Tendsto (localCoord f) (𝓝[Hc ∩ ball (x₀ : ℂ) r] (t : ℂ)) (𝓝 z) := by
      have := h6.tendsto; rwa [e1] at this
    exact h7.mono_left (nhdsWithin_mono _ fun w hw => ⟨hHc w hw.1, hw.2⟩)
  rw [Complex.ofReal_zero, tendsto_zero_iff_norm_tendsto_zero]
  have h8 : Tendsto (fun w => ‖localCoord f w - z‖) (𝓝[A] (t : ℂ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun w hw => norm_pos_iff.2 (hne w hw)⟩
    simpa using (h5.sub_const z).norm
  have h9 : Tendsto (fun w => -(L w).re) (𝓝[A] (t : ℂ)) atTop := by
    refine (tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp h8)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    show -Real.log ‖localCoord f w - z‖ = _
    rw [← hLe w hw, Complex.norm_exp, Real.log_exp]
  have h10 : Tendsto (fun w => ‖L w‖) (𝓝[A] (t : ℂ)) atTop :=
    tendsto_atTop_mono (fun w => (neg_le_abs _).trans (Complex.abs_re_le_norm _)) h9
  refine (tendsto_inv_atTop_zero.comp h10).congr fun w => ?_
  show ‖L w‖⁻¹ = ‖-Complex.I * (L w)⁻¹‖
  rw [norm_mul, norm_inv]; simp

end IGBlueprint.Lib.N52_1Fin
