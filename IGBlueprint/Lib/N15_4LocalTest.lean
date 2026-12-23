import IGBlueprint.Lib.N15_4CapTransfer
import IGBlueprint.Lib.N15_4LocalWord
import IGBlueprint.Lib.N15_4MapEvent
import IGBlueprint.Lib.N5_2FiniteSimple
import IGBlueprint.Lib.N5_2FullBoundary
import IGBlueprint.Lib.N37_3Opening
import IGBlueprint.Lib.N3_2Read

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N15_4

open IGBlueprint N5_2

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

/-- Centering a compact hit test at its new opening uses the same physical
points, not a conditioning of the old chord at the new seed. -/
theorem translated_test_measure {k x b r : ℝ} (hk : flowing k) (hb : b∈Ioo 0 (2*lam k))
    {E : Set ℝ} (he : IsCompact E) :
    let K := realPt '' E
    let T := pt '' Metric.closedBall (x : ℂ) r
    let S := {c : Curve | ∃ t∈unitInterval,c.run t∈K ∧ c.run '' Icc 0 t⊆T}
    let S' := {c : Curve | ∃ t∈unitInterval,c.run t∈(translate x) ⁻¹' K ∧ c.run '' Icc 0 t⊆(translate x) ⁻¹' T}
    inChart (translate x) (adjLaw k (-b / lam k) (b / lam k - 2)) S =
      adjLaw k (-b / lam k) (b / lam k - 2) S' := by
  intro K T S S'
  have hLam : 0<lam k := InteractingSLE.Sec4.sleLambda_pos hk.1
  have hw : (Word.adjacent (-b / lam k) (b / lam k - 2)).ready :=
    N37_3.adjacent_ready (by rw [lt_div_iff₀ hLam]; linarith [hb.2]) (by linarith [div_pos hb.1 hLam])
  have hK : IsClosed K := (he.image (OnePoint.continuous_coe.comp Complex.continuous_ofReal)).isClosed
  have hT : IsClosed T := (isCompact_closedBall _ _ |>.image OnePoint.continuous_coe).isClosed
  have hm : Measurable (fun c : Curve => c.map (translate x)) :=
    (N17_2Chart.continuous_mapCurve (continuous_translate _)).measurable
  rw [inChart,Measure.map_apply hm (measurable_hit_prefix hK hT)]
  apply measure_congr
  filter_upwards [ae_chordal_simple_ready hk hw] with c hc
  have hne : ¬ c.trace.Subsingleton := fun h => zero_ne_one (hc unitInterval.zero_mem unitInterval.one_mem
    (h (N9_8.run_mem_trace c 0) (N9_8.run_mem_trace c 1)))
  exact propext (hit_map_iff (continuous_translate _) (N5_2L.translate_injective _) hne)

/-- A valid concentric nest with any three strictly increasing radii. -/
theorem cap_nest_valid {r R S : ℝ} (hr : 0<r) (hR : r<R) (hS : R<S) :
    (⟨N6_3Nest.semiCap r,N6_3Nest.semiCap R,N6_3Nest.semiCap S⟩ : Nest).valid :=
  ⟨N6_3Nest.semiCap_valid hr,N6_3Nest.semiCap_valid (hr.trans hR),
    N6_3Nest.semiCap_valid (hr.trans (hR.trans hS)),N6_3Nest.semiCap_within hr hR,
    N6_3Nest.semiCap_within (hr.trans hR) hS⟩

/-- Transfer a prescribed compact target from the adjacent test law to the
actual recentered word by the actual local launch comparison. -/
theorem positive_centered_test {k x b r S : ℝ} (hk : flowing k) (h41 : N4_6.Launch41 k)
    {D : Steps} (hD : D.valid) (hb : b∈Ioo 0 (2*lam k)) (hr : 0<r) (hS : r<S)
    (hh : ∀ y ∈ Ioo (x-S) (x+S),D.value y=b-lam k) {E : Set ℝ} (he : IsCompact E)
    (hit : 0 < inChart (translate x) (adjLaw k (-b / lam k) (b / lam k - 2))
      {c | ∃ t∈unitInterval,c.run t∈realPt '' E ∧ c.run '' Icc 0 t⊆pt '' Metric.closedBall (x : ℂ) r}) :
    0 < chordal k (D.word k x 0) {c | ∃ t∈unitInterval,c.run t∈(translate x) ⁻¹' (realPt '' E) ∧
      c.run '' Icc 0 t⊆(translate x) ⁻¹' (pt '' Metric.closedBall (x : ℂ) r)} := by
  let ρ := r+(S-r)/3
  let R := r+2*(S-r)/3
  have hρ : r<ρ := by dsimp [ρ]; linarith
  have hR : ρ<R := by dsimp [ρ,R]; linarith
  have hRS : R<S := by dsimp [R]; linarith
  let N : Nest := ⟨N6_3Nest.semiCap ρ,N6_3Nest.semiCap R,N6_3Nest.semiCap S⟩
  have hN : N.valid := cap_nest_valid (hr.trans hρ) hR hRS
  have hLam : 0<lam k := InteractingSLE.Sec4.sleLambda_pos hk.1
  have hv : (Word.adjacent (-b / lam k) (b / lam k - 2)).ready :=
    N37_3.adjacent_ready (by rw [lt_div_iff₀ hLam]; linarith [hb.2]) (by linarith [div_pos hb.1 hLam])
  have hw : (D.word k x 0).ready := local_seed_ready hk.1 hD hb ⟨by linarith,by linarith⟩ hh
  have hm := local_matches (x := x) (b := b) (a := x-S) (d := x+S) hk.1 hD hh (N := N) (fun t ht => by
    change t∈Ioo (-S) S at ht
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩)
  have hE := (h41 N _ _ hN (N4_6.idLaunch_valid hN hw) (N4_6.idLaunch_valid hN hv) hm).1
  have hK : IsClosed ((translate (x:ℂ)) ⁻¹' (realPt '' E)) :=
    (he.image (OnePoint.continuous_coe.comp Complex.continuous_ofReal)).isClosed.preimage (continuous_translate _)
  have hT : IsClosed ((translate (x:ℂ)) ⁻¹' (pt '' Metric.closedBall (x:ℂ) r)) :=
    (isCompact_closedBall _ _ |>.image OnePoint.continuous_coe).isClosed.preimage (continuous_translate _)
  have hdis : Disjoint ((translate (x:ℂ)) ⁻¹' (pt '' Metric.closedBall (x:ℂ) r)) N.inner.edge.trace := by
    apply disjoint_left.2
    intro z hz hez
    obtain ⟨t,ht,rfl⟩ := N6_3Nest.mem_arc_trace hez
    obtain ⟨v,hv,hve⟩ := hz
    change pt v = pt (N6_3Nest.arcF ρ t + (x:ℂ)) at hve
    have he := OnePoint.coe_injective hve
    rw [Metric.mem_closedBall,dist_eq_norm,he,add_sub_cancel_right,N6_3Nest.norm_arcF (hr.trans hρ).le] at hv
    exact not_le_of_gt hρ hv
  apply local_hit_transfer hk.1 hN hw hv hE hK hT hdis
  rw [translated_test_measure hk hb he] at hit
  exact hit

end IGBlueprint.Lib.N15_4
