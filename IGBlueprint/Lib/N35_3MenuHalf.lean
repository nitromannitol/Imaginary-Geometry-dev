import IGBlueprint.Lib.N35_3MenuAssembly
import IGBlueprint.Lib.N35_3ChartFree

/-!
# Node 35.3: the list of tests from two comparisons in the half-plane

* `edge_of_chord`: the comparison of the branch to a real point with the branch to an interior
  point follows from the comparison of the branch to the pole with the branch to an interior point,
  for the word with the exchanged target.
* `menu35_of_half`: the list of tests of `menu35` follows from the advance property in the
  half-plane for two interior targets, for the pole and an interior target, and for a real target
  and an interior target.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N35_3

theorem targetMap_injective {e : ℝ} (he : e ≠ 0) : Function.Injective (targetMap e) := by
  intro x y h
  have h1 := congrArg (targetMap (-e)) h
  have h2 := fun z => congrFun (targetMap_neg_comp he) z
  simp only [Function.comp_apply, id] at h2
  rwa [h2, h2] at h1

theorem half_subset_targetMap {e : ℝ} (he : e ≠ 0) : half ⊆ targetMap e '' half := by
  rintro _ ⟨z, hz, rfl⟩
  have hz' : 0 < z.im := hz
  have h0 : (e : ℂ) - z ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp only [Complex.sub_im, Complex.ofReal_im, Complex.zero_im] at this
    linarith
  have he' : (e : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 he
  have h2 : targetMap (-e) (pt z) = pt ((e : ℂ) * z / (e - z)) := by
    rw [targetMap_pt, if_neg]
    · congr 1
      rw [div_eq_div_iff _ h0]
      · push_cast; ring
      · push_cast
        intro h
        exact h0 (by linear_combination -h)
    · push_cast
      intro h
      exact h0 (by linear_combination -h)
  refine ⟨targetMap (-e) (pt z), ?_, ?_⟩
  · rw [h2]
    refine ⟨_, ?_, rfl⟩
    show 0 < ((e : ℂ) * z / (e - z)).im
    have h3 : ((e : ℂ) * z / (e - z)).im = e ^ 2 * z.im / Complex.normSq (e - z) := by
      rw [Complex.div_im]
      simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.sub_re, Complex.sub_im]
      ring
    rw [h3]
    exact div_pos (mul_pos (by positivity) hz') (Complex.normSq_pos.2 h0)
  · have h4 := congrFun (targetMap_neg_comp (neg_ne_zero.2 he)) (pt z)
    rw [neg_neg] at h4
    exact h4

/-- The advance property passes through the exchange of the target. -/
theorem advance_targetMap {e : ℝ} (he : e ≠ 0) {v u : Sph} (hv : v ∈ closure half)
    (hu : u ∈ closure half) (hv0 : v ≠ pt 0) (hu0 : u ≠ pt 0) {a b : Curve} (ha : Ends a v)
    (hb : Ends b u) (h : Advance35 half v u a b) :
    Advance35 half (targetMap e v) (targetMap e u) (a.map (targetMap e)) (b.map (targetMap e)) :=
  advance_map isClosed_closure.isCompact subset_closure (continuous_targetMap he).continuousOn
    (targetMap_injective he).injOn (half_subset_targetMap he) hv hu ha.2.2 hb.2.2
    (ends_not_subsingleton ha hv0) (ends_not_subsingleton hb hu0) h

theorem pole_ne_zero : pole ≠ pt 0 := OnePoint.infty_ne_coe 0

theorem interior_ne_zero {u : ℂ} (hu : u ∈ H) : pt u ≠ pt 0 := by
  intro h
  have h1 : u = 0 := OnePoint.coe_injective h
  have h2 : 0 < u.im := hu
  rw [h1, Complex.zero_im] at h2
  exact lt_irrefl _ h2

theorem edge_of_chord (K : ℝ) (hK : 0 < K) (w : Word) (e : ℝ) (he : e ≠ 0)
    (hb : boundaryGraph K w e) (u u' : ℂ) (hu' : u' ∈ H)
    (hm : targetMap e (pt u') = pt u) (hi : interiorGraph K (w.retarget K e) u')
    (ht : ∀ᵐ h ∂w.field K, interiorTarget K w u h =
      (interiorTarget K (w.retarget K e) u' (targetField K e h)).map (targetMap e))
    (hc : ∀ᵐ h ∂(w.retarget K e).field K, Advance35 half pole (pt u')
      (graphPath K (w.retarget K e) h) (interiorTarget K (w.retarget K e) u' h)) :
    ∀ᵐ h ∂w.field K, Advance35 half (realPt e) (pt u) (boundaryTarget K w e h)
      (interiorTarget K w u h) := by
  obtain ⟨ha, hG, hlaw⟩ := hb
  have h1 := (graph_ends K hK _ ha hG).and ((interior_ends K hK _ u' hu' hi).and hc)
  rw [← N4_1.paired_snd' hK ha.1, ← hlaw.2] at h1
  have h2 := ae_of_ae_map hlaw.1 (ae_of_ae_map measurable_snd.aemeasurable h1)
  filter_upwards [h2, ht] with h hh h3
  obtain ⟨h4, h5, h6⟩ := hh
  have h7 := advance_targetMap he N1_1.pole_mem_closure_half
    (subset_closure ⟨u', hu', rfl⟩) pole_ne_zero (interior_ne_zero hu') h4 h5 h6
  rw [hm] at h7
  rw [h3]
  exact h7

theorem menu35_of_half (K : ℝ) (w : Word) (hK : 4 < K) (hw : w.branching K)
    (U : Region) (x y : Sph) (f : SphereMap) (hf : StripChart f U x y)
    (hg : FieldGraph K w (graphPath K w))
    (hi : ∀ u ∈ H, Inside35 K w f u)
    (hb : ∀ e, e ≠ 0 → boundaryGraph K w e)
    (hd : ∀ v ∈ H, ∀ u ∈ H, u ≠ v → ∀ᵐ h ∂w.field K, Advance35 half (pt v) (pt u)
      (interiorTarget K w v h) (interiorTarget K w u h))
    (hc : ∀ u ∈ H, ∀ᵐ h ∂w.field K, Advance35 half pole (pt u)
      (graphPath K w h) (interiorTarget K w u h))
    (hr : ∀ e : ℝ, e ≠ 0 → ∀ u ∈ H, ∀ᵐ h ∂w.field K, Advance35 half (realPt e) (pt u)
      (boundaryTarget K w e h) (interiorTarget K w u h))
    (v u : Sph) (hv : v ∈ closure half) (hu : u ∈ closure half) :
    ∃ M : Menu35, ∀ᵐ h ∂w.field K,
      let a := (targetBranch K w v h).map f
      let b := (targetBranch K w u h).map f
      a.start = b.start ∧ Predict35 M h a ∧ Predict35 M h b ∧
        Covers35 M U (f v) (f u) a b := by
  have hK0 : 0 < K := by linarith
  have hE : ∀ y ∈ closure half, ∀ᵐ h ∂w.field K, Ends (targetBranch K w y h) y :=
    fun y hy => branch_ends K hK0 w hw.1 hg (fun u hu => (hi u hu).1) hb y hy
  have eI : ∀ u ∈ H, targetBranch K w (pt u) = interiorTarget K w u := by
    intro u hu
    funext h
    exact (if_neg (interior_ne_zero hu)).trans
      ((if_neg (OnePoint.coe_ne_infty u)).trans (if_pos ⟨u, hu, rfl⟩))
  refine menu35_of K w hK hw U x y f hf hg hi hb ?_ v u hv hu
  rintro v hv hv0 _ ⟨u, hu, rfl⟩ huv
  have hu1 : pt u ∈ closure half := subset_closure ⟨u, hu, rfl⟩
  have key : ∀ᵐ h ∂w.field K, Advance35 half v (pt u) (targetBranch K w v h)
      (targetBranch K w (pt u) h) := by
    rw [eI u hu]
    by_cases h1 : v = pole
    · have e : targetBranch K w v = graphPath K w := by
        funext h
        exact (if_neg hv0).trans (if_pos h1)
      rw [e, h1]
      exact hc u hu
    by_cases h2 : v ∈ half
    · obtain ⟨z, hz, rfl⟩ := h2
      rw [eI z hz]
      exact hd z hz u hu fun h => huv (congrArg pt h)
    · obtain ⟨e, rfl⟩ := N34_3.real_of_mem_closure_half hv h1 h2
      have e1 : targetBranch K w (realPt e) = boundaryTarget K w e := by
        funext h
        exact (if_neg hv0).trans ((if_neg h1).trans (if_neg h2))
      rw [e1]
      exact hr e (fun h => hv0 (by rw [h]; exact congrArg pt Complex.ofReal_zero)) u hu
  filter_upwards [key, hE v hv, hE (pt u) hu1] with h h3 h4 h5
  exact advance_map isClosed_closure.isCompact subset_closure hf.1.1.2 hf.2
    hf.1.1.1.2.2.1.surjOn hv hu1 h4.2.2 h5.2.2 (ends_not_subsingleton h4 hv0)
    (ends_not_subsingleton h5 (interior_ne_zero hu)) h3

end IGBlueprint.Lib.N35_3
