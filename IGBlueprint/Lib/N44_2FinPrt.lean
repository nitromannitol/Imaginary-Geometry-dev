import IGBlueprint.Lib.N44_2FinCmp
import IGBlueprint.Lib.N44_2FinCut

/-!
# Node 44.2, step `EdgeStep`: what is read from a pair of arms

Open sets of pairs of curves: `Oo v` (the point `v` is in the side of the opening) and `Uc e C` (the compact set `C` is in the component of the target
`e`). `past_iff`: the target is in the past of the seed `i` if and only if seeds before `i` converge to it.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N44_2Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N44_1Fin IGBlueprint.Lib.N44_1Fin.OrdAux IGBlueprint.Lib.N43_5Fin
open IGBlueprint.Lib.N36_2Fin (Cell exists_cell)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

/-- The pairs of curves with `v` in the side of the opening. -/
def Oo (v : ℂ) : Set (Curve × Curve) := ⋃ (L : Set ℂ) (_ : Joiner (cayley (pt v)) L), missing L ×ˢ missing L

theorem isOpen_oo (v : ℂ) : IsOpen (Oo v) := isOpen_iUnion fun _ => isOpen_iUnion fun hL =>
  (isOpen_missing hL.comp.isClosed).prod (isOpen_missing hL.comp.isClosed)

theorem meas_oo (v : ℂ) : MeasurableSet (Oo v) := (isOpen_oo v).measurableSet

variable {l r : Curve} {v : ℂ} {e : ℝ}

theorem oo_iff (h1 : l.trace ⊆ closure half) (h2 : r.trace ⊆ closure half) (hv : v ∈ QuantumZipper.H) : (l, r) ∈ Oo v ↔ pt v ∈ opening l r := by
  have e : pt v ∈ opening l r ↔ cayley (pt v) ∈ early l r := ⟨fun h => h.2, fun h => ⟨⟨v, hv, rfl⟩, h⟩⟩
  rw [e, mem_early_iff h1 h2]
  simp only [Oo, mem_iUnion, mem_prod, exists_prop]
  refine exists_congr fun L => and_congr_right fun _ => ?_
  rw [ext_disjoint_iff h1, ext_disjoint_iff h2]
  rfl

/-- A set which joins `C` to the target. -/
structure Hld (e : ℝ) (C : Set ℂ) (L : Set Sph) : Prop where
  closed : IsClosed L
  conn : IsPreconnected L
  sub : L ⊆ half ∪ {realPt e}
  mem : realPt e ∈ L
  all : pt '' C ⊆ L

/-- The pairs of curves which leave `C` joined to the target. -/
def Uc (e : ℝ) (C : Set ℂ) : Set (Curve × Curve) := ⋃ (L : Set Sph) (_ : Hld e C L), {c | Disjoint c.trace L} ×ˢ {c | Disjoint c.trace L}

theorem meas_uc (e : ℝ) (C : Set ℂ) : MeasurableSet (Uc e C) := (isOpen_iUnion fun _ => isOpen_iUnion fun hL =>
  (N10_3Fin.isOpen_miss hL.closed).prod (N10_3Fin.isOpen_miss hL.closed)).measurableSet

theorem uc_iff (he : realPt e ∉ closure (opening l r)) (hl : realPt e ∉ l.trace) (hr : realPt e ∉ r.trace) (hV : IsComp (off2 l r) (Vr l r e)) {C : Set ℂ}
    (hC : IsCompact C) (hCH : C ⊆ QuantumZipper.H) : C ⊆ Vr l r e ↔ (l, r) ∈ Uc e C := by
  have hc := exists_cell (isClosed_closure (s := opening l r)) (real_cl e) he
  obtain ⟨N, hNo, heN, hN⟩ := hc.near
  set V := Vr l r e with hVd
  have hVo : IsOpen V := by obtain ⟨x, -, h⟩ := hV; rw [h]; exact (isOpen_off2 l r).connectedComponentIn
  have hVc : IsPreconnected V := by obtain ⟨x, -, h⟩ := hV; rw [h]; exact isPreconnected_connectedComponentIn
  have hVs : V ⊆ off2 l r := SphereTopology.isComp_subset hV
  constructor
  · intro h
    have hN' : ∀ y : ℂ, pt y ∈ N → y ∈ QuantumZipper.H → y ∈ V := fun y h1 h2 => hN ⟨h1, y, h2, rfl⟩
    obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 (hNo.preimage OnePoint.continuous_coe) (e : ℂ) heN
    set q : ℝ → ℂ := fun s => (e : ℂ) + (s : ℂ) * Complex.I with hq
    have hq1 : ∀ s, 0 < s → s < δ → q s ∈ V := fun s h0 h1 => hN' _ (hb (by
      rw [mem_ball, dist_eq_norm, hq]; simp only [add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      rwa [abs_of_pos h0])) (by show 0 < (q s).im; simp [hq, h0])
    obtain ⟨D, hD, hDc, hDp, hCD, hqD⟩ := exists_hold hVo hVc hC h (hq1 (δ / 2) (by linarith) (by linarith))
    have hqc : Continuous q := by fun_prop
    set S := q '' Icc 0 (δ / 2) with hS
    have hSc : IsCompact S := isCompact_Icc.image hqc
    have hq0 : q 0 = (e : ℂ) := by simp [hq]
    have heS : (e : ℂ) ∈ S := ⟨0, ⟨le_rfl, by linarith⟩, hq0⟩
    have hSV : ∀ x ∈ S, x = (e : ℂ) ∨ x ∈ V := by
      rintro _ ⟨s, hs, rfl⟩
      rcases hs.1.eq_or_lt with h1 | h1
      · left; rw [← h1]; exact hq0
      · exact .inr (hq1 s h1 (by linarith [hs.2]))
    have hU : ∀ x ∈ D ∪ S, x = (e : ℂ) ∨ x ∈ V := fun x hx => hx.elim (fun h => .inr (hD h)) (hSV x)
    have hmiss : ∀ c : Curve, realPt e ∉ c.trace → (∀ x ∈ V, x ∉ c.finiteTrace) → Disjoint c.trace (pt '' (D ∪ S)) := fun c h1 h2 =>
      disjoint_right.2 fun x ⟨y, hy, hx⟩ h3 => by
        rcases hU y hy with h4 | h4
        · rw [← hx, h4] at h3; exact h1 h3
        · rw [← hx] at h3; exact h2 y h4 h3
    have hH : Hld e C (pt '' (D ∪ S)) := ?_
    · exact mem_iUnion₂.2 ⟨pt '' (D ∪ S), hH, hmiss l hl fun x hx h => (hVs hx).2 (.inl h), hmiss r hr fun x hx h => (hVs hx).2 (.inr h)⟩
    refine ⟨((hDc.union hSc).image OnePoint.continuous_coe).isClosed, ?_, ?_, ?_, ?_⟩
    · exact (IsPreconnected.union (q (δ / 2)) hqD (show q (δ / 2) ∈ S from ⟨δ / 2, ⟨by linarith, le_rfl⟩, rfl⟩) hDp (isPreconnected_Icc.image _ hqc.continuousOn)).image _
        OnePoint.continuous_coe.continuousOn
    · rintro _ ⟨x, hx, rfl⟩
      rcases hU x hx with h1 | h1
      · right; rw [h1]; rfl
      · exact .inl ⟨x, (hVs h1).1, rfl⟩
    · exact ⟨e, .inr heS, rfl⟩
    · exact image_mono (hCD.trans subset_union_left)
  · intro h
    obtain ⟨L, hL, h1, h2⟩ := mem_iUnion₂.1 h
    intro v hv
    by_contra hn
    have hvL := hL.all ⟨v, hv, rfl⟩
    set W : Set Sph := pt '' (off2 l r \ V) with hW
    have hWo : IsOpen W := by
      refine OnePoint.isOpenEmbedding_coe.isOpenMap _ ?_
      refine isOpen_iff_mem_nhds.2 fun x hx => ?_
      have h4 : connectedComponentIn (off2 l r) x ∈ 𝓝 x := (isOpen_off2 l r).connectedComponentIn.mem_nhds (mem_connectedComponentIn hx.1)
      filter_upwards [h4] with y hy
      refine ⟨connectedComponentIn_subset _ _ hy, fun hy' => hx.2 ?_⟩
      obtain ⟨u, hu, h5⟩ := hV
      rw [h5] at hy' ⊢
      rw [connectedComponentIn_eq hy', ← connectedComponentIn_eq hy]
      exact mem_connectedComponentIn hx.1
    have hoff : ∀ x : ℂ, pt x ∈ L → x ∈ QuantumZipper.H → x ∈ off2 l r := fun x hx hxH => ⟨hxH, fun h3 =>
      h3.elim (fun h3 => disjoint_left.1 h1 h3 hx) fun h3 => disjoint_left.1 h2 h3 hx⟩
    have hcov : L ⊆ (pt '' V ∪ N) ∪ W := fun x hx => by
      rcases hL.sub hx with ⟨y, hy, rfl⟩ | h3
      · by_cases h4 : y ∈ V
        · exact .inl (.inl ⟨y, h4, rfl⟩)
        · exact .inr ⟨y, ⟨hoff y hx hy, h4⟩, rfl⟩
      · rw [mem_singleton_iff] at h3; exact .inl (.inr (h3 ▸ heN))
    have hvH : v ∈ QuantumZipper.H := hCH hv
    obtain ⟨x, hx, h3, h4⟩ := hL.conn _ _ ((OnePoint.isOpenEmbedding_coe.isOpenMap _ hVo).union hNo) hWo hcov ⟨_, hL.mem, .inr heN⟩
      ⟨_, hvL, ⟨v, ⟨hoff v hvL hvH, hn⟩, rfl⟩⟩
    obtain ⟨y, ⟨hy, hy'⟩, rfl⟩ := h4
    refine hy' ?_
    rcases h3 with ⟨u, hu, h5⟩ | h3
    · exact OnePoint.coe_injective h5 ▸ hu
    · exact hN ⟨h3, ⟨y, hy.1, rfl⟩⟩

/-- **The target is in the past** if and only if points of the opening from a dense list converge to it. -/
theorem past_iff {z : SeedList} (hz : inHalf z) (h1 : l.trace ⊆ closure half) (h2 : r.trace ⊆ closure half) :
    realPt e ∈ closure (opening l r) ↔ ∀ n : ℕ, ∃ k, pt (z k) ∈ opening l r ∧ ‖z k - e‖ < 1 / ((n : ℝ) + 1) := by
  have ho := isOpen_opening h1 h2
  constructor
  · intro h n
    have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have h3 : IsOpen (pt '' ball (e : ℂ) (1 / ((n : ℝ) + 1))) := OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball
    obtain ⟨x, hx, hx'⟩ := mem_closure_iff.1 h _ h3 ⟨e, mem_ball_self hn, rfl⟩
    obtain ⟨y, hy, rfl⟩ := hx
    have hyH : y ∈ QuantumZipper.H := N6_6.mem_of_pt_mem_half hx'.1
    obtain ⟨w, ⟨hw, hw'⟩, k, rfl⟩ := mem_closure_iff.1 (hz.1.2 hyH) _ (isOpen_ball.inter (ho.preimage OnePoint.continuous_coe)) ⟨hy, hx'⟩
    exact ⟨k, hw', by rwa [mem_ball, dist_eq_norm] at hw⟩
  · intro h
    choose k hk hk' using h
    have h3 : Tendsto (fun n => z (k n)) atTop (𝓝 (e : ℂ)) := by
      refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun n => (hk' n).le) ?_)
      exact tendsto_one_div_add_atTop_nhds_zero_nat
    exact mem_closure_of_tendsto ((OnePoint.continuous_coe.tendsto (e : ℂ)).comp h3) (Eventually.of_forall hk)

end IGBlueprint.Lib.N44_2Fin
