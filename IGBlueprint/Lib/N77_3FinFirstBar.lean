import IGBlueprint.Lib.N77_3FinFirstRay

/-!
# Node 77.3, first clause: words with total weights zero and no weight at the origin

`supp_tot`: a chord of such a word is close to each path in the open half-plane with positive probability.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical Real

namespace IGBlueprint.Lib.N77_3Fin.Sup

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N7_2Fin IGBlueprint.Lib.N13_1Fin IGBlueprint.Lib.N13_2Fin
open IGBlueprint.Lib.N7_3Fin (map_facts)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

/-- The image of a near path is near. -/
theorem map_near {f : SphereMap} (hf : ContinuousOn f (closure half)) {a : Curve} (ha : a.trace ⊆ closure half) {ε : ℝ}
    (hε : 0 < ε) : ∃ δ > 0, ∀ C : Curve, C.trace ⊆ closure half → a.fd C < δ → (a.map f).fd (C.map f) < ε := by
  have h1 := N17_2Chart.continuousOn_map isClosed_closure.isCompact hf a ha
  obtain ⟨δ, hδ, h2⟩ := Metric.continuousWithinAt_iff.1 h1 ε hε
  refine ⟨δ, hδ, fun C hC h3 => ?_⟩
  have h4 := h2 (x := C) hC (by rw [dist_comm]; exact h3)
  rw [dist_comm] at h4
  exact h4

theorem supp_congr {k : ℝ} (hk : 0 < k) {w v : Word} (hw : w.ordered) (hv : v.ordered)
    (hc : ∀ s r, 0 ≤ r → w.cum s r = v.cum s r) (h : Supp k v) : Supp k w := by
  unfold Supp
  rw [N14_1.chordal_eq_of_cum hk hw hv hc]
  exact h

/-- No marks. -/
def noS : Shp := ⟨fun _ => 0, fun _ i => i.elim0, fun _ i => i.elim0, fun _ i => i.elim0⟩

theorem supp_null {k : ℝ} (hk : ordinary k) (hk4 : k ≤ 4) {w : Word} (hw : w.ordered)
    (h : ∀ s, ∀ m ∈ w.atSide s, m.2 = 0) : Supp k w := by
  have hc : ∀ (u : Word), (∀ s, ∀ m ∈ u.atSide s, m.2 = 0) → ∀ s r, u.cum s r = 0 := fun u hu s r => by
    rw [N14_1.cum_list']
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hx
    split_ifs
    · exact hu s m hm
    · rfl
  refine supp_congr hk.1 hw (noS.ordered fun _ _ => 0) (fun s r _ => ?_) (sup_zero hk hk4 fun _ _ => rfl)
  rw [hc w h, hc _ fun s m hm => ?_]
  rw [Shp.atSide] at hm
  rcases List.mem_cons.1 hm with rfl | hm
  · rfl
  · obtain ⟨i, -⟩ := List.mem_ofFn.1 hm
    exact i.elim0

/-- **The support for total weights zero.** -/
theorem supp_tot {k : ℝ} (hk : ordinary k) (hk4 : k ≤ 4) {v : Word} (hv : v.legal) (h0 : ∀ s, v.cum s 0 = 0)
    (ht : ∀ s, v.total s = 0) : Supp k v := by
  intro a ha ε hε
  obtain ⟨h, w, h1, h2, -, h4, h5, h6, h7⟩ := live_embed hk hv ht ha isOpen_univ (subset_univ _)
  have hf := Fine.of_emb h1 h2
  obtain ⟨m1, m2⟩ := hf.lift_mid ha.2.1 (by rw [h2]; exact ha.1.1) (by rw [h1.inf]; exact ha.1.2.1) h4
  obtain ⟨δ, hδ, h8⟩ := map_near hf.cont m1.1.2.2 hε
  rw [m2] at h8
  intro hnull
  have n1 : ∀ᵐ C ∂chordal k v, ¬ a.fd C < ε := by rw [ae_iff]; simpa using hnull
  have n2 := ae_of_ae_map (N14_1.aemeasurable_map_chordal hk.1 h5.1 h1.cont) (h6.ae_le n1)
  refine supp_null hk hk4 h5.1 (h7 h0) _ m1 δ hδ ?_
  have n3 : ∀ᵐ C ∂chordal k w, ¬ (a.map (InverseOn h (closure half))).fd C < δ := by
    filter_upwards [n2, N3_2.ae_trace hk.1 h5.1] with C c1 c2 c3
    exact c1 (h8 C c2 c3)
  rw [ae_iff] at n3
  simpa using n3

end IGBlueprint.Lib.N77_3Fin.Sup
