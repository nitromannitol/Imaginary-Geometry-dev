import IGBlueprint.Lib.N9_3FinPiece
import IGBlueprint.Lib.N4_1BVCluster
import IGBlueprint.Lib.N4_6PostPhys
import IGBlueprint.Lib.N8_3FinReal
import IGBlueprint.Lib.N10_6FinSeg
import IGBlueprint.Lib.N8_2FinRst

/-!
# Node 10.7: charts after a part of a curve

`Zp Φ`: a chart of the closed half-plane that is injective on the open half-plane and has totally
disconnected fibres. `Zp.lift`: a path in the range is lifted, also at its two ends. `zp_zip`: the chart
of a stage before its lifetime is of this kind; `tip_unique`: only the origin is sent to the tip.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_7Fin

open IGBlueprint
open IGBlueprint.Lib.N7_3Fin
open IGBlueprint.Lib.N9_3Fin

/-- A chart of the closed half-plane that may glue points of the real line. -/
structure Zp (Φ : SphereMap) : Prop where
  cont : ContinuousOn Φ (closure half)
  injh : InjOn Φ half
  up : MapsTo Φ half half
  diff : DifferentiableOn ℂ (localCoord Φ) H
  uni : ∀ p ∈ closure half, ∀ q ∈ half, Φ p = Φ q → p = q
  fib : ∀ y : Sph, IsTotallyDisconnected (closure half ∩ Φ ⁻¹' {y})

theorem _root_.IGBlueprint.Lib.N9_3Fin.Cht.zp {Φ : SphereMap} (h : Cht Φ) : Zp Φ where
  cont := h.cont
  injh := h.inj.mono subset_closure
  up := h.up
  diff := h.diff
  uni := fun p hp q hq e => h.inj hp (subset_closure hq) e
  fib := fun y => by
    intro t ht _ p hp0 q hq0
    obtain ⟨hp, hp'⟩ := ht hp0
    obtain ⟨hq, hq'⟩ := ht hq0
    exact h.inj hp hq (Eq.trans hp' (Eq.symm hq'))

/-- A path whose limit points at the end lie in a totally disconnected set has a limit. -/
theorem exists_limit {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] {g : ℝ → X}
    {a b : ℝ} (hab : a < b) (hg : ContinuousOn g (Ioo a b)) {F : Set X}
    (hF : IsTotallyDisconnected F) (hcl : ∀ x, ClusterPt x (map g (𝓝[<] b)) → x ∈ F) :
    ∃ x ∈ F, Tendsto g (𝓝[<] b) (𝓝 x) := by
  set c : ℕ → ℝ := fun n => b - (b - a) / (n + 1) with hc
  have hba : 0 < b - a := sub_pos.2 hab
  have hcb : ∀ n, c n < b := fun n => by simp only [hc]; linarith [div_pos hba (by positivity : (0:ℝ) < n + 1)]
  have hca : ∀ n, a ≤ c n := fun n => by
    have : (b - a) / (n + 1) ≤ b - a := div_le_self hba.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
    simp only [hc]; linarith
  have hcm : Monotone c := fun m n hmn => by
    simp only [hc]
    have : (m : ℝ) ≤ n := by exact_mod_cast hmn
    gcongr
  set K : ℕ → Set X := fun n => closure (g '' Ioo (c n) b) with hK
  have hmem : ∀ n, Ioo (c n) b ∈ 𝓝[<] b := fun n => Ioo_mem_nhdsLT (hcb n)
  have h1 : IsConnected (⋂ n, K n) := N4_1BVCluster.connected_nested_inter (fun n => isClosed_closure)
    (fun m n hmn => closure_mono (image_mono (Ioo_subset_Ioo_left (hcm hmn))))
    (fun n => ((isConnected_Ioo (hcb n)).image g (hg.mono (Ioo_subset_Ioo_left (hca n)))).closure)
  have h2 : (⋂ n, K n) ⊆ F := by
    intro x hx
    refine hcl x (clusterPt_iff_nonempty.2 fun U hU V hV => ?_)
    obtain ⟨ε, hε, hεV⟩ : ∃ l < b, Ioo l b ⊆ g ⁻¹' V := by
      obtain ⟨l, hl, h⟩ := (mem_nhdsLT_iff_exists_Ioo_subset).1 (mem_map.1 hV)
      exact ⟨l, hl, h⟩
    obtain ⟨n, hn⟩ : ∃ n, ε ≤ c n := by
      obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / (b - ε))
      refine ⟨n, ?_⟩
      have h3 : 0 < b - ε := sub_pos.2 hε
      have h4 : (b - a) / (n + 1) ≤ b - ε := by
        rw [div_le_iff₀ (by positivity)]
        rw [div_lt_iff₀ h3] at hn
        nlinarith
      simp only [hc]; linarith
    obtain ⟨_, h5, t, ht, rfl⟩ := mem_closure_iff_nhds.1 (mem_iInter.1 hx n) U hU
    exact ⟨g t, h5, hεV ⟨hn.trans_lt ht.1, ht.2⟩⟩
  have h3 := hF _ h2 h1.isPreconnected
  obtain ⟨x, hx⟩ := h1.nonempty
  refine ⟨x, h2 hx, le_nhds_of_unique_clusterPt fun y hy => h3 (mem_iInter.2 fun n => ?_) hx⟩
  rw [hK, mem_closure_iff_clusterPt]
  exact hy.mono (le_principal_iff.2 (image_mem_map (hmem n)))

namespace Zp

variable {Φ : SphereMap}

theorem maps (h : Zp Φ) : MapsTo Φ (closure half) (closure half) := fun p hp =>
  closure_mono h.up.image_subset (h.cont.image_closure ⟨p, hp, rfl⟩)

theorem pt_eq (h : Zp Φ) {z : ℂ} (hz : z ∈ H) : Φ (pt z) = pt (localCoord Φ z) := by
  refine (N17_2Chart.pt_value fun e => ?_).symm
  have h1 := h.up (show pt z ∈ half from ⟨z, hz, rfl⟩)
  rw [e] at h1
  obtain ⟨w, -, hw⟩ := h1
  exact OnePoint.coe_ne_infty w hw

theorem injH (h : Zp Φ) : InjOn (localCoord Φ) H := by
  intro z hz w hw e
  have h1 : Φ (pt z) = Φ (pt w) := by rw [h.pt_eq hz, h.pt_eq hw, e]
  exact OnePoint.coe_injective (h.injh ⟨z, hz, rfl⟩ ⟨w, hw, rfl⟩ h1)

theorem isOpen_sub (h : Zp Φ) {U : Set ℂ} (hU : IsOpen U) (hUH : U ⊆ H) :
    IsOpen (Φ '' (pt '' U)) := by
  have e : Φ '' (pt '' U) = pt '' (localCoord Φ '' U) := by
    ext p
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨_, ⟨z, hz, rfl⟩, (h.pt_eq (hUH hz)).symm⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨pt z, ⟨z, hz, rfl⟩, h.pt_eq (hUH hz)⟩
  rw [e]
  refine OnePoint.isOpenMap_coe _ (isOpen_iff_mem_nhds.2 ?_)
  rintro _ ⟨z, hz, rfl⟩
  have h1 := N3_2.open_upper_image h.diff h.injH
  have hd := QuantumZipper.CA.deriv_ne_zero_of_injOn N1_1.isOpen_H h.diff h.injH (hUH hz)
  have h2 : AnalyticAt ℂ (localCoord Φ) z :=
    h.diff.analyticAt (N1_1.isOpen_H.mem_nhds (hUH hz))
  have h3 := h2.hasStrictDerivAt.map_nhds_eq hd
  rw [← h3]
  exact image_mem_map (hU.mem_nhds hz)

theorem isOpen_image (h : Zp Φ) : IsOpen (Φ '' half) := h.isOpen_sub N1_1.isOpen_H subset_rfl

/-- The inverse on the open range is continuous. -/
theorem continuousOn_inv (h : Zp Φ) : ContinuousOn (InverseOn Φ half) (Φ '' half) := by
  rw [_root_.continuousOn_iff']
  intro O hO
  refine ⟨Φ '' (pt '' (pt ⁻¹' O ∩ H)),
    h.isOpen_sub ((hO.preimage OnePoint.continuous_coe).inter N1_1.isOpen_H) inter_subset_right, ?_⟩
  ext p
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨h3, h4⟩ := N14_1.inverseOn_spec h2
    refine ⟨?_, h2⟩
    obtain ⟨z, hz, e⟩ := h3
    exact ⟨pt z, ⟨z, ⟨by show pt z ∈ O; rw [e]; exact h1, hz⟩, rfl⟩, by rw [e]; exact h4⟩
  · rintro ⟨⟨_, ⟨z, ⟨hz, hzH⟩, rfl⟩, rfl⟩, h2⟩
    refine ⟨?_, h2⟩
    obtain ⟨h3, h4⟩ := N14_1.inverseOn_spec h2
    show InverseOn Φ half _ ∈ O
    rw [h.injh h3 ⟨z, hzH, rfl⟩ h4]
    exact hz

/-- A limit of a lifted path at the right end. -/
theorem lift_end (h : Zp Φ) {γ : ℝ → Sph} {a b : ℝ} (hab : a < b) (hγ : ContinuousOn γ (Icc a b))
    (hin : ∀ t ∈ Ioo a b, γ t ∈ Φ '' half) :
    ∃ p ∈ closure half, Φ p = γ b ∧ Tendsto (fun t => InverseOn Φ half (γ t)) (𝓝[<] b) (𝓝 p) := by
  have hc : ContinuousOn (fun t => InverseOn Φ half (γ t)) (Ioo a b) :=
    h.continuousOn_inv.comp (hγ.mono Ioo_subset_Icc_self) hin
  have hmem : Ioo a b ∈ 𝓝[<] b := Ioo_mem_nhdsLT hab
  have hle : 𝓝[<] b ≤ 𝓝[Icc a b] b := by
    refine le_inf (nhdsWithin_le_nhds) (le_principal_iff.2 ?_)
    exact mem_of_superset hmem Ioo_subset_Icc_self
  have hlim : Tendsto γ (𝓝[<] b) (𝓝 (γ b)) := ((hγ b ⟨hab.le, le_rfl⟩).tendsto).mono_left hle
  obtain ⟨p, ⟨hp, hpe⟩, ht⟩ := exists_limit hab hc (h.fib (γ b)) (by
    intro x hx
    have h1 : x ∈ closure half := mem_closure_iff_clusterPt.2 (hx.mono (le_principal_iff.2
      (mem_map.2 (mem_of_superset hmem fun t ht => (N14_1.inverseOn_spec (hin t ht)).1))))
    refine ⟨h1, ?_⟩
    set l := map (fun t => InverseOn Φ half (γ t)) (𝓝[<] b) with hl
    have hlh : half ∈ l :=
      mem_map.2 (mem_of_superset hmem fun t ht => (N14_1.inverseOn_spec (hin t ht)).1)
    have h2 : Tendsto Φ (𝓝 x ⊓ l) (𝓝 (Φ x)) := (h.cont x h1).tendsto.mono_left
      (le_inf inf_le_left (inf_le_right.trans (le_principal_iff.2 (mem_of_superset hlh subset_closure))))
    have h3 : Tendsto Φ l (𝓝 (γ b)) := by
      rw [hl, tendsto_map'_iff]
      refine hlim.congr' ?_
      filter_upwards [hmem] with t ht using (N14_1.inverseOn_spec (hin t ht)).2.symm
    have : (𝓝 x ⊓ l).NeBot := hx
    exact tendsto_nhds_unique h2 (h3.mono_left inf_le_right))
  exact ⟨p, hp, hpe, ht⟩

/-- **Paths in the range are lifted**, also at their ends. -/
theorem lift (h : Zp Φ) {γ : ℝ → Sph} {a b : ℝ} (hab : a < b) (hγ : ContinuousOn γ (Icc a b))
    (hin : ∀ t ∈ Ioo a b, γ t ∈ Φ '' half) :
    ∃ β : ℝ → Sph, ContinuousOn β (Icc a b) ∧ (∀ t ∈ Icc a b, β t ∈ closure half ∧ Φ (β t) = γ t) ∧
      ∀ t ∈ Ioo a b, β t ∈ half := by
  obtain ⟨p, hp, hpe, hpt⟩ := h.lift_end hab hγ hin
  obtain ⟨q, hq, hqe, hqt⟩ := h.lift_end (γ := fun t => γ (a + b - t)) hab
    (hγ.comp (by fun_prop) fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    (fun t ht => hin _ ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  have hqt' : Tendsto (fun t => InverseOn Φ half (γ t)) (𝓝[>] a) (𝓝 q) := by
    have h1 : Tendsto (fun t : ℝ => a + b - t) (𝓝[>] a) (𝓝[<] b) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun t : ℝ => a + b - t) (𝓝 a) (𝓝 (a + b - a)) :=
          (by fun_prop : Continuous fun t : ℝ => a + b - t).tendsto a
        rw [show a + b - a = b by ring] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        have : a < t := ht
        show a + b - t < b
        linarith
    refine (hqt.comp h1).congr fun t => ?_
    show InverseOn Φ half (γ (a + b - (a + b - t))) = _
    rw [show a + b - (a + b - t) = t by ring]
  have hc : ContinuousOn (fun t => InverseOn Φ half (γ t)) (Ioo a b) :=
    h.continuousOn_inv.comp (hγ.mono Ioo_subset_Icc_self) hin
  have hs : ∀ t ∈ Ioo a b, InverseOn Φ half (γ t) ∈ half ∧ Φ (InverseOn Φ half (γ t)) = γ t :=
    fun t ht => N14_1.inverseOn_spec (hin t ht)
  have hE := continuousOn_Icc_extendFrom_Ioo hc hqt' hpt
  have e1 : ∀ t ∈ Ioo a b, extendFrom (Ioo a b) (fun t => InverseOn Φ half (γ t)) t =
      InverseOn Φ half (γ t) := fun t ht => by
    refine extendFrom_eq (subset_closure ht) ?_
    exact (hc t ht).tendsto
  have ea : extendFrom (Ioo a b) (fun t => InverseOn Φ half (γ t)) a = q :=
    eq_lim_at_left_extendFrom_Ioo hab hqt'
  have eb : extendFrom (Ioo a b) (fun t => InverseOn Φ half (γ t)) b = p :=
    eq_lim_at_right_extendFrom_Ioo hab hpt
  refine ⟨_, hE, fun t ht => ?_, fun t ht => by rw [e1 t ht]; exact (hs t ht).1⟩
  rcases ht.1.eq_or_lt with rfl | h1
  · rw [ea]
    refine ⟨hq, ?_⟩
    rw [hqe]
    show γ (a + b - b) = γ a
    rw [show a + b - b = a by ring]
  rcases ht.2.eq_or_lt with rfl | h2
  · rw [eb]; exact ⟨hp, hpe⟩
  · rw [e1 t ⟨h1, h2⟩]
    exact ⟨subset_closure (hs t ⟨h1, h2⟩).1, (hs t ⟨h1, h2⟩).2⟩

end Zp

end IGBlueprint.Lib.N10_7Fin
