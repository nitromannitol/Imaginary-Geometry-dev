import IGBlueprint.Lib.N30_1PrefixParts
import IGBlueprint.S30AccessData

/-! Identify the actual stopped ray prefix with the raw representative
used in compact logarithmic subdivision. Translations are applied
to the full original record, so each simple part retains its original
survey label and canonical time. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N30_1RayPrefix

open N30_1PrefixParts

/-- Translating the actual PlaneRay prefix gives the raw stopped
prefix at the physical seed. Only geometry up to the cut is needed. -/
theorem prefixTo_map_eq_raw {e : PlaneRay} {T : ℝ} (hgeo : e.geometricTo T) (z : ℂ) :
    let hη : ContinuousOn (fun t => e.η t+z) (Iic T) := hgeo.2.2.1.add continuousOn_const
    let hlim : Tendsto (fun t => e.η t+z) atBot (𝓝 z) := by simpa using hgeo.1.add_const z
    (e.prefixTo T).map (translate z) = Curve.ofRaw (prefixRaw (fun t => e.η t+z) z T hη hlim) := by
  let p₀ := prefixRaw e.η 0 T hgeo.2.2.1 hgeo.1
  let p := prefixRaw (fun t => e.η t+z) z T (hgeo.2.2.1.add continuousOn_const)
    (by simpa using hgeo.1.add_const z)
  have he : e.prefixTo T = Curve.ofRaw p₀ := by
    apply N17_2Chart.ofFun_eq
    intro u
    change pt (prefixParam e.η 0 T u) = _
    unfold prefixParam
    by_cases h : (u : ℝ) ≤ 0
    · simp [h]
    · simp [h]
  have htr : Continuous (translate z) := (Homeomorph.addRight z).onePointCongr.continuous
  change (e.prefixTo T).map (translate z) = Curve.ofRaw p
  rw [he,N17_2Chart.map_ofRaw isCompact_univ (fun _ => mem_univ _) htr.continuousOn]
  congr 1
  ext u
  change translate z (pt (prefixParam e.η 0 T u)) = pt (prefixParam (fun t => e.η t+z) z T u)
  by_cases h : (u : ℝ) ≤ 0
  · simp [prefixParam,h,translate,atInfinity,pt]
  · simp [prefixParam,h,translate,atInfinity,pt]

/-- Every actual stopped prefix has the translated seed and past
trace, without an injectivity assumption. -/
theorem finiteTrace_prefixTo_map {e : PlaneRay} {T : ℝ} (hgeo : e.geometricTo T) (z : ℂ) :
    ((e.prefixTo T).map (translate z)).finiteTrace =
      insert z ((fun t => e.η t+z) '' Iic T) := by
  have he := prefixTo_map_eq_raw hgeo z
  dsimp at he
  unfold Curve.finiteTrace
  rw [he,N15_3G1Cut.trace_ofRaw,range_prefixRaw]
  exact OnePoint.coe_injective.preimage_image _

/-- A compact simple logarithmic lift of the physical traversal
produces a finite collection of actual simple parts of the entire
translated stopped prefix, covering exactly that compact subtraversal. -/
theorem exists_parts_prefixTo_map {e : PlaneRay} {s T : ℝ} (hgeo : e.geometricTo T)
    (hst : s < T) (z : ℂ) {w : ℝ → ℂ}
    (hwc : ContinuousOn w (Icc s T)) (hwi : InjOn w (Icc s T))
    (hlog : ∀ t ∈ Icc s T, e.η t = Complex.exp (w t)) :
    let c := (e.prefixTo T).map (translate z)
    ∃ S : Set (ℝ × ℝ), S.Finite ∧
      (∀ i ∈ S, 0 ≤ i.1 ∧ i.1 < i.2 ∧ i.2 ≤ 1 ∧ (c.part i.1 i.2).Simple) ∧
      ((fun t => e.η t+z) '' Icc s T) = ⋃ i ∈ S, (c.part i.1 i.2).finiteTrace := by
  have hη : ContinuousOn (fun t => e.η t+z) (Iic T) := hgeo.2.2.1.add continuousOn_const
  have hlim : Tendsto (fun t => e.η t+z) atBot (𝓝 z) := by simpa using hgeo.1.add_const z
  obtain ⟨S,hS,hvalid,hcover⟩ := exists_recorded_parts_of_prefix hη hlim hst hwc hwi
    (fun t ht => congrArg (·+z) (hlog t ht))
  have he := prefixTo_map_eq_raw hgeo z
  dsimp at he
  rw [← he] at hvalid hcover
  refine ⟨S,hS,hvalid,?_⟩
  have h := congrArg (fun K : Set Sph => pt ⁻¹' K) hcover
  have hpre : pt ⁻¹' pt '' ((fun t => e.η t+z) '' Icc s T) = (fun t => e.η t+z) '' Icc s T :=
    OnePoint.coe_injective.preimage_image _
  simpa only [hpre,preimage_iUnion,Curve.finiteTrace] using h

/-- The actual Survey.arc for a finite cut has the raw prefix trace
of its chosen stopped representative. -/
theorem survey_arc_trace_eq {n : ℕ} (d : Survey n) (γ : Fin n → Ray) (r : Request n) {T : ℝ}
    (hr : r.atCut = .cut T)
    (hgeo : (Ray.atClock (around d.b.U (d.z r.label)) (γ r.label) T).geometricTo T) :
    (d.arc γ r).finiteTrace = insert (d.z r.label)
      ((fun t => (Ray.atClock (around d.b.U (d.z r.label)) (γ r.label) T).η t+d.z r.label) '' Iic T) := by
  unfold Survey.arc
  rw [hr]
  exact finiteTrace_prefixTo_map hgeo _

end IGBlueprint.Lib.N30_1RayPrefix
