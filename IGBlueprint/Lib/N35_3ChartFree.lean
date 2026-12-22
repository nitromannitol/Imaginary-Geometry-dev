import IGBlueprint.Lib.N35_3MenuDefs
import IGBlueprint.Lib.N35_3SplitAt
import IGBlueprint.Lib.N35_3Ends
import IGBlueprint.Lib.N6_4Sup
import IGBlueprint.Lib.N7_4CurveTools

/-!
# Node 35.3: the advance property passes through a chart

* `inverseOn_left`: the chosen inverse of an injective map is a left inverse.
* `available_pull`: if two targets are available together in the image, they are available together
  before the map.
* `advance_map`: the advance property passes from the half-plane to its image under a map that is
  continuous and injective on a compact set containing the curves and the targets.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N35_3

theorem inverseOn_left {f : SphereMap} {K : Set Sph} (hi : InjOn f K) {x : Sph} (hx : x ∈ K) :
    InverseOn f K (f x) = x := by
  have h := Classical.epsilon_spec (p := fun z : Sph => z ∈ K ∧ f z = f x) ⟨x, hx, rfl⟩
  exact hi h.1 hx h.2

theorem prefix_trace_subset (a : Curve) {t : ℝ} (ht : t ∈ unitInterval) :
    (a.part 0 t).trace ⊆ a.trace := by
  have h := prefix_trace_mono a ht.1 ht.2 le_rfl
  rwa [N1_1.part_zero_one] at h

theorem available_pull {U V : Region} {f : SphereMap} {K : Set Sph} (hK : IsCompact K)
    (hVK : V ⊆ K) (hf : ContinuousOn f K) (hi : InjOn f K) (hUV : U ⊆ f '' V) {v u : Sph}
    (hv : v ∈ K) (hu : u ∈ K) {a c : Curve} {t s : ℝ} (hc : (a.part 0 t).trace ⊆ K)
    (he : c.part 0 s = (a.part 0 t).map f) (h : availableTogether U (f v) (f u) c s) :
    availableTogether V v u a t := by
  obtain ⟨h1, h2, A, ⟨z, hz, rfl⟩, h3, h4⟩ := h
  have hB : (c.part 0 s).trace = f '' (a.part 0 t).trace := by
    rw [he]; exact N7_3Base.curve_trace_map hK hf hc
  rw [hB] at h1 h2 h3 h4 hz
  set A := connectedComponentIn (U \ f '' (a.part 0 t).trace) z with hA
  have hAs : A ⊆ U \ f '' (a.part 0 t).trace := connectedComponentIn_subset _ _
  have hAK : A ⊆ f '' K := fun x hx => image_mono hVK (hUV (hAs hx).1)
  have hg : ContinuousOn (InverseOn f K) (f '' K) := N14_1.continuousOn_inverseOn hK hf hi
  have hpre : IsPreconnected (InverseOn f K '' A) :=
    isPreconnected_connectedComponentIn.image _ (hg.mono hAK)
  have hsub : InverseOn f K '' A ⊆ V \ (a.part 0 t).trace := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, rfl⟩ := hUV (hAs hx).1
    rw [inverseOn_left hi (hVK hy)]
    exact ⟨hy, fun h => (hAs hx).2 ⟨y, h, rfl⟩⟩
  have hzA : InverseOn f K z ∈ InverseOn f K '' A := ⟨z, mem_connectedComponentIn hz, rfl⟩
  have hcc := hpre.subset_connectedComponentIn hzA hsub
  have key : ∀ x ∈ K, f x ∈ closure A →
      x ∈ closure (connectedComponentIn (V \ (a.part 0 t).trace) (InverseOn f K z)) := by
    intro x hx hxA
    have h5 := ((hg (f x) ⟨x, hx, rfl⟩).mono hAK).mem_closure_image hxA
    rw [inverseOn_left hi hx] at h5
    exact closure_mono hcc h5
  exact ⟨fun h => h1 ⟨v, h, rfl⟩, fun h => h2 ⟨u, h, rfl⟩, _,
    ⟨InverseOn f K z, hsub hzA, rfl⟩, key v hv h3, key u hu h4⟩

theorem advance_map {U V : Region} {f : SphereMap} {K : Set Sph} (hK : IsCompact K)
    (hVK : V ⊆ K) (hf : ContinuousOn f K) (hi : InjOn f K) (hUV : U ⊆ f '' V) {v u : Sph}
    (hv : v ∈ K) (hu : u ∈ K) {a b : Curve} (ha : a.trace ⊆ K) (hb : b.trace ⊆ K)
    (hna : ¬ a.trace.Subsingleton) (hnb : ¬ b.trace.Subsingleton) (h : Advance35 V v u a b) :
    Advance35 U (f v) (f u) (a.map f) (b.map f) := by
  obtain ⟨φ, hφ, -, hφs, -, -, -, hφp⟩ := N6_4.exists_map_clock hK ha hf hi hna
  obtain ⟨ψ, hψ, -, hψs, -, -, -, hψp⟩ := N6_4.exists_map_clock hK hb hf hi hnb
  refine ⟨?_, fun t ht s hs he hav => ?_⟩
  · rw [(ends_map hK hf ha).1, (ends_map hK hf hb).1, h.1]
  obtain ⟨t₀, ht₀⟩ := hφs ⟨t, ht⟩
  obtain ⟨s₀, hs₀⟩ := hψs ⟨s, hs⟩
  have et : t = φ t₀ := (congrArg Subtype.val ht₀).symm
  have es : s = ψ s₀ := (congrArg Subtype.val hs₀).symm
  rw [et] at he hav
  rw [es] at he
  have hta := (prefix_trace_subset a t₀.2).trans ha
  have h1 : a.part 0 t₀ = b.part 0 s₀ := by
    refine N7_4.map_injective_on hK hta ((prefix_trace_subset b s₀.2).trans hb) hf hi ?_
    rw [hφp, hψp, he]
  obtain ⟨t', ht', s', hs', h2⟩ := h.2 t₀ t₀.2 s₀ s₀.2 h1
    (available_pull hK hVK hf hi hUV hv hu hta (hφp t₀).symm hav)
  have ht1 : t' ∈ unitInterval := ⟨t₀.2.1.trans ht'.1.le, ht'.2⟩
  have hs1 : s' ∈ unitInterval := ⟨s₀.2.1.trans hs'.1.le, hs'.2⟩
  have h3 := hφp ⟨t', ht1⟩
  have h4 := hψp ⟨s', hs1⟩
  refine ⟨φ ⟨t', ht1⟩, ⟨?_, (φ ⟨t', ht1⟩).2.2⟩, ψ ⟨s', hs1⟩, ⟨?_, (ψ ⟨s', hs1⟩).2.2⟩, ?_⟩
  · rw [et]
    exact hφ (show t₀ < ⟨t', ht1⟩ from ht'.1)
  · rw [es]
    exact hψ (show s₀ < ⟨s', hs1⟩ from hs'.1)
  · rw [← h3, ← h4]
    exact congrArg (fun c : Curve => c.map f) h2

theorem ends_not_subsingleton {c : Curve} {y : Sph} (hc : Ends c y) (hy : y ≠ pt 0) :
    ¬ c.trace.Subsingleton := by
  intro h
  refine hy ?_
  rw [← hc.1, ← hc.2.1]
  exact h ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩ ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩

end IGBlueprint.Lib.N35_3
