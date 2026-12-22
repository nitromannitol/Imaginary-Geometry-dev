import IGBlueprint.Lib.N37_1FinDefs

/-!
# Node 37.1: the source before a live time

* `near_iso'`: up to a live time the source is a plane conic ray of a good plane field, which agrees with the given field on a given
  compact set. This is `near_iso` of node 29.12 for any property `Q` of the plane field.
* `cont_live`, `exits_leave`: the source is continuous, and its exits from the levels leave every compact set.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N37_1Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N29_12Fin
open IGBlueprint.Lib.N25_1Fin (Rg mem_around)
open IGBlueprint.Lib.N25_6Fin (posAt Alive around_zero)

variable {p : Seed} {Φ : WPField p.r → PlaneRay} {Q : PlaneField → Prop} {U : Window} {h : Fld U} {γ : Ray}

/-- **The source is a plane conic ray up to a live time.** -/
theorem near_iso' (hQ : ∀ H, Q H → Nice (con Φ 0 H)) (hN : Near p Φ 0 Q h γ) (hrg : Rg p (around U 0) γ)
    (hfi : Fine (around U 0) γ) {K : Set ℂ} (hK : IsCompact K) (hKc : IsConnected K) (hKU : K ⊆ points U)
    (h0 : (0 : ℂ) ∈ K) {t : ℝ} (ht : t ∈ Alive (around U 0) γ) :
    ∃ c H, K ⊆ points (cw c) ∧ insideCompactly (cw c) U ∧ Q H ∧
      fieldCongr p.r (restrictField (cw c) h) (restrictField (cw c) H) ∧
      ∃ T T' : ℝ, t < T ∧ ∃ e : Iic T ≃o Iic T', ∀ r : Iic T, pos (con Φ 0 H) 0 (e r) = posAt (around U 0) γ r := by
  have hU0 : ∀ v ∈ points (around U 0), v ∈ points U := fun v hv => by rwa [around_zero] at hv
  have h0U : ∀ v ∈ points U, v ∈ points (around U 0) := fun v hv => by rwa [around_zero]
  obtain ⟨n, htn, -, hpos⟩ := hfi.at_live ht
  set K' : Set ℂ := (γ n).trace t with hK'
  have hK'U : K' ⊆ points U := by
    rintro _ (rfl | ⟨q, hq, rfl⟩)
    · exact hKU h0
    · have hqA : q ∈ Alive (around U 0) γ := low_alive ht hq
      rw [← hpos q hq]
      exact hU0 _ (hfi.walks.pos_mem hqA)
  have hK'0 : (0 : ℂ) ∈ K' := mem_insert _ _
  have hK'c : IsConnected K' := connected_trace (hrg.adm n).tendsto (hrg.adm n).continuous_η t
  obtain ⟨c, hc1, hc2, hc3⟩ := window_of U.isOpen (hK.union ((hrg.adm n).compact_trace t))
    ⟨⟨0, Or.inl h0⟩, hKc.isPreconnected.union 0 h0 hK'0 hK'c.isPreconnected⟩ (union_subset hKU hK'U)
  have hloc : ∀ s ∈ Alive (around U 0) γ, LocArc (posAt (around U 0) γ) s := fun s hs => by
    have h1 := locArc_of ((hfi.isPath (p := p) (θ := 0) (j := 0)).arc s hs)
    refine LocArc.shiftBy h1 0 ?_
    filter_upwards [(isOpen_alive hfi.walks).mem_nhds hs] with r hr
    rw [hfi.pos_eq hr, add_zero, add_zero]
  obtain ⟨a, b, hP, hb, T, htT, hTA, hst, hη⟩ := stop_in hrg hfi ht hloc (cw c).isOpen
    (fun v hv => h0U v (hc3.2 (subset_closure hv))) (hc1 (Or.inl h0))
    fun q hq => hc1 (Or.inr (by rw [hpos q hq]; exact mem_insert_of_mem _ ⟨q, hq, rfl⟩))
  have hP' : Pr (cw a) (cw c) := ⟨hP.1, hP.2.1, hc2,
    ⟨compact_cw a, hP.2.2.2.1.2.trans (subset_closure.trans hb)⟩, compact_cw c⟩
  obtain ⟨H, hH, hf, hpath⟩ := hN a c hP' hc3
  have hs' := stp_of_nice (hQ H hH) (cw a)
  obtain ⟨e, he⟩ := iso_of_prefix hst.geo hs'.geo hst.arc hs'.arc (hst.pre.trans (hpath.trans hs'.pre.symm))
  refine ⟨c, H, fun v hv => hc1 (Or.inl hv), hc3, hH, hf, T, _, htT, e, fun r => ?_⟩
  rw [← hη r r.2]
  show (con Φ 0 H).η (e r) + 0 = _
  rw [he r, add_zero]

variable {V : Window}

/-- The source is continuous. -/
theorem cont_live (hrg : Rg p V γ) (hfi : Fine V γ) : ContinuousOn (posAt V γ) (Alive V γ) := by
  intro t ht
  obtain ⟨ε, hε, hεA⟩ := Metric.isOpen_iff.1 (isOpen_alive hfi.walks) t ht
  have h1 : t + ε / 2 ∈ Alive V γ := hεA (by rw [mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos] <;> linarith)
  obtain ⟨n, -, -, h2⟩ := hfi.at_live h1
  refine ContinuousAt.continuousWithinAt ?_
  refine ((hrg.adm n).continuous_η.continuousAt).congr ?_
  filter_upwards [Iio_mem_nhds (show t < t + ε / 2 by linarith)] with s hs using (h2 s (le_of_lt hs)).symm

theorem mono_end (hfi : Fine V γ) : Monotone (Ray.endTime V γ) := fun _ _ hij => (hfi.walks.past hij).1

/-- The exits from the levels leave every compact set. -/
theorem exits_leave (hrg : Rg p V γ) (hfi : Fine V γ) {K : Set ℂ} (hK : IsCompact K) (hKV : K ⊆ points V) :
    ∀ᶠ n in atTop, posAt V γ (Ray.endTime V γ n) ∉ K := by
  have hmono := N22_1Fin.exhausts_mono hrg.ex
  obtain ⟨n₀, hn₀⟩ := hK.elim_directed_cover (fun n => points (exhauster V n)) (fun n => (exhauster V n).isOpen)
    (by rw [hrg.ex.2]; exact hKV) hmono.directed_le
  filter_upwards [eventually_ge_atTop n₀] with n hn hmem
  rw [(hfi.walks.read le_rfl).2] at hmem
  exact (hfi.walks.cons n).1.1 (hmono hn (hn₀ hmem))

end IGBlueprint.Lib.N37_1Fin
