import IGBlueprint.Lib.N4_6TailPrefix

/-! First receiving-edge cuts travel through the zipping map as ordered
prefixes of the original physical future. A whole compact initial trace
strictly inside the inner cap precedes that cut. -/

set_option autoImplicit false
noncomputable section

open Set Topology
open scoped Classical

namespace IGBlueprint.Lib.N4_6FirstEdgePrefix

open IGBlueprint IGBlueprint.Lib.N4_6TailPrefix IGBlueprint.Lib.N4_3Rep
open IGBlueprint.Lib.N17_2Chart IGBlueprint.Lib.N4_5B

/-- Every raw curve has a first time at a closed target, taking the terminal
parameter if the target is never visited. -/
theorem exists_raw_first {p : RawCurve} {E : Set Sph} (hE : IsClosed E) :
    ∃ α : unitInterval, (∀ u : unitInterval, u < α → p u ∉ E) ∧ (p α ∈ E ∨ α = 1) := by
  let T := p ⁻¹' E
  have hT : IsCompact T := (hE.preimage p.continuous).isCompact
  by_cases hn : T.Nonempty
  · obtain ⟨α,hα,hmin⟩ := hT.exists_isMinOn hn continuous_subtype_val.continuousOn
    refine ⟨α,?_,Or.inl hα⟩
    intro u hu hmem
    exact not_lt_of_ge (isMinOn_iff.1 hmin u hmem) hu
  · refine ⟨1,fun u hu hmem => hn ⟨u,hmem⟩,Or.inr rfl⟩

/-- A raw prefix contains every visited point no later than its cut. -/
theorem mem_raw_cut {p : RawCurve} {α v : unitInterval} (hv : v ≤ α) :
    p v ∈ (Curve.ofRaw (N6_1C.cut.curry (p,α))).trace := by
  rw [IGBlueprint.Lib.N4_1.trace_ofRaw]
  rcases α.2.1.eq_or_lt with hα | hα
  · have hα0 : α = 0 := Subtype.ext hα.symm
    have hv0 : v = 0 := le_antisymm (hα0 ▸ hv) (show 0 ≤ v from v.2.1)
    refine ⟨0,?_⟩
    rw [hα0,hv0]
    change p (N6_1C.tmul 0 0) = p 0
    rw [show N6_1C.tmul 0 0 = 0 from Subtype.ext (by simp [N6_1C.tmul])]
  · let β : unitInterval := ⟨(v : ℝ)/(α : ℝ),div_nonneg v.2.1 hα.le,(div_le_one hα).2 hv⟩
    refine ⟨β,?_⟩
    change p (N6_1C.tmul α β) = p v
    congr 1
    apply Subtype.ext
    change (α : ℝ)*((v : ℝ)/(α : ℝ)) = (v : ℝ)
    rw [mul_div_cancel₀ _ hα.ne']

/-- The first-edge initial curve in a compact chart maps exactly to an
original canonical part. Moreover all the raw values preceding its cut lie
on that part. -/
theorem first_edge_maps_to_part {K E : Set Sph} (hK : IsCompact K) (hE : IsClosed E)
    {f : SphereMap} (hf : ContinuousOn f K) {p : RawCurve} (hp : ∀ u, p u ∈ K)
    {c : Curve} {u : ℝ} (hu : u ∈ unitInterval)
    (he : (Curve.ofRaw p).map f = c.part u 1)
    (hL : 0 < Curve.clock (comp f p hf hp) 1) (hL' : 0 < Curve.clock (partP c u 1) 1) :
    ∃ α : unitInterval, (∀ v : unitInterval, v < α → p v ∉ E) ∧ (p α ∈ E ∨ α = 1) ∧
      ∃ b ∈ Icc u 1, ((Curve.ofRaw p).through E).map f = c.part u b ∧
        (∀ v : unitInterval, v ≤ α → f (p v) ∈ (c.part u b).trace) := by
  obtain ⟨α,hα,hαend⟩ := exists_raw_first (p := p) hE
  let q := comp f p hf hp
  have hq : Curve.ofRaw q = c.part u 1 := by
    rw [← map_ofRaw hK hp hf]
    exact he
  obtain ⟨b,hb,hbe,-⟩ := raw_cut_of_tail hu hq hL hL' α
  have hcut : ∀ v : unitInterval, N6_1C.cut.curry (p,α) v ∈ K := fun v => hp (N6_1C.tmul α v)
  have hmap : ((Curve.ofRaw p).through E).map f = Curve.ofRaw (N6_1C.cut.curry (q,α)) := by
    rw [N6_1.through_ofRaw p hα hαend,map_ofRaw hK hcut hf]
    congr 1
  refine ⟨α,hα,hαend,b,hb,hmap.trans hbe,?_⟩
  intro v hv
  rw [← hbe]
  exact mem_raw_cut (p := q) hv

end IGBlueprint.Lib.N4_6FirstEdgePrefix
