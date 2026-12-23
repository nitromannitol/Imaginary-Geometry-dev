import IGBlueprint.Lib.N35_3Ends
import IGBlueprint.Lib.N35_3MenuOf
import IGBlueprint.Lib.N35_3Hub

/-!
# Node 35.3: the list of tests from pairs with an interior target

* `advance_self`: a curve has the advance property with itself.
* `advance_all`: if the advance property holds almost surely for every pair with one interior
  target, then it holds almost surely for every pair of targets different from the start.
* `menu35_of`: the list of tests of `menu35` under the same hypothesis.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N35_3

/-- The advance property for the branches to `v` and to `u` in the chart. -/
def Pair35 (K : ℝ) (w : Word) (U : Region) (f : SphereMap) (v u : Sph) :=
  ∀ᵐ h ∂w.field K, Advance35 U (f v) (f u)
    ((targetBranch K w v h).map f) ((targetBranch K w u h).map f)

theorem mem_trace_part (a : Curve) {t s : ℝ} (hs : s ∈ Icc 0 t) (ht : t ≤ 1) :
    a.run s ∈ (a.part 0 t).trace := by
  rw [N15_1.trace_part a le_rfl (hs.1.trans hs.2) ht]
  exact ⟨s, hs, rfl⟩

theorem not_available_start {U : Region} {v u : Sph} {a : Curve} {t : ℝ} (ht : t ∈ unitInterval)
    (h : a.start = v ∨ a.start = u) : ¬ availableTogether U v u a t := by
  rintro ⟨hv, hu, -⟩
  have h1 : a.start ∈ (a.part 0 t).trace := mem_trace_part a ⟨le_rfl, ht.1⟩ ht.2
  rcases h with h | h
  · exact hv (h ▸ h1)
  · exact hu (h ▸ h1)

theorem not_available_finish {U : Region} {v u : Sph} {a : Curve}
    (h : a.finish = v ∨ a.finish = u) : ¬ availableTogether U v u a 1 := by
  rintro ⟨hv, hu, -⟩
  have h1 : a.finish ∈ (a.part 0 1).trace := mem_trace_part a ⟨zero_le_one, le_rfl⟩ le_rfl
  rcases h with h | h
  · exact hv (h ▸ h1)
  · exact hu (h ▸ h1)

theorem advance_self (U : Region) (v : Sph) (a : Curve) (h : a.finish = v) :
    Advance35 U v v a a := by
  refine ⟨rfl, fun t ht s hs he hav => ⟨1, ⟨lt_of_le_of_ne ht.2 ?_, le_rfl⟩, 1,
    ⟨lt_of_le_of_ne hs.2 ?_, le_rfl⟩, rfl⟩⟩
  · rintro rfl
    exact not_available_finish (Or.inl h) hav
  · rintro rfl
    exact not_available_finish (Or.inl h) ((available_congr U v v a a he).1 hav)

theorem image_ends {U : Region} {x y : Sph} {f : SphereMap} (hf : StripChart f U x y) {c : Curve}
    {v : Sph} (hc : Ends c v) :
    (c.map f).start = f (pt 0) ∧ (c.map f).finish = f v := by
  obtain ⟨h1, h2, h3⟩ := hc
  obtain ⟨e1, e2, -⟩ := ends_map isClosed_closure.isCompact hf.1.1.2 h3
  exact ⟨by rw [e1, h1], by rw [e2, h2]⟩

theorem exists_dense_targets {U : Region} {x y : Sph} {f : SphereMap} (hf : StripChart f U x y) :
    ∃ S : Set Sph, S ⊆ half ∧ S.Countable ∧
      ∀ O : Set Sph, IsOpen O → O ⊆ U → O.Nonempty → (O ∩ f '' S).Nonempty := by
  obtain ⟨D, hc, hd⟩ := TopologicalSpace.exists_countable_dense ℂ
  have hHo : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  refine ⟨pt '' (H ∩ D), image_mono inter_subset_left, (hc.mono inter_subset_right).image _,
    fun O hO hOU hne => ?_⟩
  obtain ⟨p, hp⟩ := hne
  obtain ⟨hhalf, -, hbij, hcf, -⟩ := hf.1.1.1
  obtain ⟨x, ⟨z, hz, rfl⟩, rfl⟩ := hbij.surjOn (hOU hp)
  have h2 : ContinuousAt (fun z : ℂ => f (pt z)) z :=
    (hcf.continuousAt (hhalf.1.mem_nhds ⟨z, hz, rfl⟩)).comp OnePoint.continuous_coe.continuousAt
  have h1 : (fun z : ℂ => f (pt z)) ⁻¹' O ∩ H ∈ 𝓝 z :=
    inter_mem (h2.preimage_mem_nhds (hO.mem_nhds hp)) (hHo.mem_nhds hz)
  obtain ⟨s, hs, hsD⟩ := hd.inter_nhds_nonempty h1
  exact ⟨f (pt s), hsD.1, pt s, ⟨s, ⟨hsD.2, hs⟩, rfl⟩, rfl⟩

theorem advance_all (K : ℝ) (w : Word) (U : Region) (x y : Sph) (f : SphereMap)
    (hf : StripChart f U x y)
    (hE : ∀ y ∈ closure half, ∀ᵐ h ∂w.field K, Ends (targetBranch K w y h) y)
    (hin : ∀ v ∈ closure half, v ≠ pt 0 → ∀ u ∈ half, u ≠ v → Pair35 K w U f v u)
    (v u : Sph) (hv : v ∈ closure half) (hu : u ∈ closure half) (hv0 : v ≠ pt 0)
    (hu0 : u ≠ pt 0) : Pair35 K w U f v u := by
  obtain ⟨S, hS, hc, hd⟩ := exists_dense_targets hf
  have key : ∀ v ∈ closure half, v ≠ pt 0 → ∀ᵐ h ∂w.field K, ∀ z ∈ S,
      Advance35 U (f v) (f z) ((targetBranch K w v h).map f) ((targetBranch K w z h).map f) := by
    intro v hv hv0
    refine (ae_ball_iff hc).2 fun z hz => ?_
    by_cases hzv : z = v
    · subst hzv
      filter_upwards [hE z hv] with h hh
      exact advance_self _ _ _ (image_ends hf hh).2
    · exact hin v hv hv0 z (hS hz) hzv
  filter_upwards [key v hv hv0, key u hu hu0, hE v hv, hE u hu] with h h1 h2 h3 h4
  let c : Sph → Curve := fun p => (targetBranch K w (Function.invFunOn f S p) h).map f
  refine advance_of_hub hf.1.1.1.2.1.1 ((image_ends hf h3).1.trans (image_ends hf h4).1.symm)
    (W := f '' S) hd (c := c) ?_ ?_
  · intro p hp
    have h5 := h1 _ (Function.invFunOn_mem hp)
    rwa [Function.invFunOn_eq hp] at h5
  · intro p hp
    have h5 := h2 _ (Function.invFunOn_mem hp)
    rwa [Function.invFunOn_eq hp] at h5

theorem menu35_of (K : ℝ) (w : Word) (hK : 4 < K) (hw : w.branching K)
    (U : Region) (x y : Sph) (f : SphereMap) (hf : StripChart f U x y)
    (hg : FieldGraph K w (graphPath K w))
    (hi : ∀ u ∈ H, Inside35 K w f u)
    (hb : ∀ e, e ≠ 0 → boundaryGraph K w e)
    (hin : ∀ v ∈ closure half, v ≠ pt 0 → ∀ u ∈ half, u ≠ v → Pair35 K w U f v u)
    (v u : Sph) (hv : v ∈ closure half) (hu : u ∈ closure half) :
    ∃ M : Menu35, ∀ᵐ h ∂w.field K,
      let a := (targetBranch K w v h).map f
      let b := (targetBranch K w u h).map f
      a.start = b.start ∧ Predict35 M h a ∧ Predict35 M h b ∧
        Covers35 M U (f v) (f u) a b := by
  have hE : ∀ y ∈ closure half, ∀ᵐ h ∂w.field K, Ends (targetBranch K w y h) y :=
    fun y hy => branch_ends K (by linarith) w hw.1 hg (fun u hu => (hi u hu).1) hb y hy
  refine menu_of_advance (w.field K) U (f v) (f u) (fun h => (targetBranch K w v h).map f)
    (fun h => (targetBranch K w u h).map f) ?_
  have hadv : Pair35 K w U f v u := by
    by_cases h0 : v = pt 0 ∨ u = pt 0
    · filter_upwards [hE v hv, hE u hu] with h h3 h4
      refine ⟨(image_ends hf h3).1.trans (image_ends hf h4).1.symm, fun t ht s _ _ hav => ?_⟩
      refine absurd hav (not_available_start ht ?_)
      rw [(image_ends hf h3).1]
      exact h0.imp (fun e => by rw [e]) (fun e => by rw [e])
    · rw [not_or] at h0
      exact advance_all K w U x y f hf hE hin v u hv hu h0.1 h0.2
  filter_upwards [hadv, hE v hv, hE u hu] with h h1 h3 h4
  exact ⟨h1, not_available_finish (Or.inl (image_ends hf h3).2),
    not_available_finish (Or.inr (image_ends hf h4).2)⟩

end IGBlueprint.Lib.N35_3
