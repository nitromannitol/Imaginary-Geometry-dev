import IGBlueprint.Lib.StrongMarkovRestart
import IGBlueprint.Lib.StrongMarkovGood
import IGBlueprint.Lib.N6_3Ext
import IGBlueprint.Lib.N19_2
import IGBlueprint.Lib.N19_2Geo
import IGBlueprint.Lib.N1_1Mirror
import QuantumZipper.Proofs.Zipper.AreaCoordBasic
import QuantumZipper.Proofs.RS.GenerationBasic

/-!
# The lifted future is the restarted path (M2), off two-sided touches

`Stage.liftedFuture a t` is an epsilon choice among curves `c` from `pt 0` in the closed upper half
with `c.map (zipChart t) = future t`. The restarted path `rpathAt w (fun _ => t) a` is one of them
(`StrongMarkov.future_eq_map`). The zipping chart is not injective on the real line (the two sides
of the past trace have the same image), so the choice is unique exactly when no point of the
restarted path has a second preimage (`UniqueLift`).

* `continuousOn_invFunOn`: a continuous injection on a compact set has a continuous inverse on
  the image.
* **`eq_of_map_eq`**: two curves in a compact set `K` with the same image under a map that is
  continuous and injective on `K` are equal.
* `rpath_start`: the restarted path of a good stage starts at `pt 0`.
* **`liftedFuture_eq`**: on a good stage, under `UniqueLift w a t`, the lifted future at `t > 0`
  is the restarted path.
* **`ae_liftedFuture_eq`**: (M2) at a stopping time `T`, almost surely on `B`, given `UniqueLift`
  at `T` almost surely on `B` (for the word conditions of `ae_goodSt`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.LiftedFuture

open IGBlueprint IGBlueprint.Lib.StrongMarkov

/-- A continuous injection on a compact set has a continuous inverse on the image. -/
theorem continuousOn_invFunOn {Z : SphereMap} {K : Set Sph} (hK : IsCompact K)
    (hZ : ContinuousOn Z K) (hinj : InjOn Z K) :
    ContinuousOn (Function.invFunOn Z K) (Z '' K) := by
  refine continuousOn_iff_isClosed.2 fun s hs => ⟨Z '' (K ∩ s),
    ((hK.inter_right hs).image_of_continuousOn (hZ.mono inter_subset_left)).isClosed, ?_⟩
  ext y
  simp only [mem_inter_iff, mem_preimage]
  constructor
  · rintro ⟨hys, x, hx, rfl⟩
    have e : Function.invFunOn Z K (Z x) = x := hinj.leftInvOn_invFunOn hx
    rw [e] at hys
    exact ⟨⟨x, ⟨hx, hys⟩, rfl⟩, x, hx, rfl⟩
  · rintro ⟨⟨x, ⟨hx, hxs⟩, rfl⟩, -⟩
    have e : Function.invFunOn Z K (Z x) = x := hinj.leftInvOn_invFunOn hx
    exact ⟨by rw [e]; exact hxs, x, hx, rfl⟩

/-- **Curves with the same image under an injective chart are equal.** -/
theorem eq_of_map_eq {c d : Curve} {Z : SphereMap} {K : Set Sph} (hK : IsCompact K)
    (hZ : ContinuousOn Z K) (hinj : InjOn Z K) (hc : c.trace ⊆ K) (hd : d.trace ⊆ K)
    (h : c.map Z = d.map Z) : c = d := by
  have hL : IsCompact (Z '' K) := hK.image_of_continuousOn hZ
  have hG := continuousOn_invFunOn hK hZ hinj
  have hGZ : EqOn (Function.invFunOn Z K ∘ Z) id K := fun x hx => hinj.leftInvOn_invFunOn hx
  have key : ∀ e : Curve, e.trace ⊆ K → (e.map Z).map (Function.invFunOn Z K) = e := by
    intro e he
    rw [N17_2Chart.map_map hK hL he hZ (mapsTo_image Z K) hG, N17_2Chart.map_congr he hGZ,
      N1_1.map_id]
  rw [← key c hc, ← key d hd, h]

/-- The restarted path of a good stage starts at `pt 0`. -/
theorem rpath_start (w : Word) {a : Stage} (ha : a ∈ GoodSt) (t : ℝ≥0) :
    (rpathAt w (fun _ => t) a).start = pt 0 := by
  have hW : Continuous a.W := ha.2.2.1.1
  have hγ : InteractingSLE.IsGeneratingTrace a.W ⊤ a.η := by
    have h := ha.1.1
    rwa [ha.2.1] at h
  have hend : Tendsto (fun s => pt (a.η s)) atTop (𝓝 pole) := by
    have h := PathMeasurable.tendsto_end ha.1
    simpa [Stage.endPoint, ha.2.1] using h
  obtain ⟨η₂, hη₂, htr₂, -, -⟩ :=
    InteractingSLE.Supp8.GB8.exists_restart_trace hW ha.2.2.2 hγ (norm_tendsto_of_pole hend) t
  obtain ⟨hbW, hbl⟩ := Ψ_cSh w t ha.2.2.1 ha.2.1
  have hv : Continuous (InteractingSLE.Sec7.shiftNN a.W t) :=
    (hW.comp (continuous_const.add continuous_id)).sub continuous_const
  have hv0 := InteractingSLE.Sec7.shiftNN_zero a.W t
  have hSg := generated_mkStage hv hv0 hη₂ htr₂ hbW hbl
  have e1 : rpathAt w (fun _ => t) a =
      Curve.ofRaw (PathMeasurable.raw (N61_1.mkStage (N2_1.Ψ w (cSh w (fun _ => t) a)))) := rfl
  rw [e1, ← PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hSg),
    N4_3Start.path_start hSg]
  show pt ((0 : ℝ) : ℂ) = pt 0
  rw [Complex.ofReal_zero]

/-- No point of the restarted path at `t` has a second preimage under the zipping chart. -/
def UniqueLift (w : Word) (a : Stage) (t : ℝ≥0) : Prop :=
  InjOn (a.zipChart t)
    (closure half ∩ a.zipChart t ⁻¹' (a.zipChart t '' (rpathAt w (fun _ => t) a).trace))

/-- **(M2) at a fixed time, off two-sided touches.** -/
theorem liftedFuture_eq (w : Word) {a : Stage} (ha : a ∈ GoodSt) {t : ℝ≥0} (ht : 0 < t)
    (hu : UniqueLift w a t) : a.liftedFuture t = rpathAt w (fun _ => t) a := by
  set Z := a.zipChart t
  set d := rpathAt w (fun _ => t) a
  have hZ : ContinuousOn Z (closure half) :=
    (Classical.epsilon_spec (N6_3.ext_unzip ha.2.2.1.1 ha.2.2.2 ha.1 ha.2.1 ht)).1
  have hd : d.trace ⊆ closure half := rpath_trace w ha.2.2.1 ha.2.2.2 ha.1 ha.2.1 ht
  have hfut : a.future t = d.map Z := future_eq_map w ha.2.2.1 ha.2.2.2 ha.1 ha.2.1 ht
  have hP : ∃ c : Curve, c.start = pt 0 ∧ c.trace ⊆ closure half ∧ c.map Z = a.future t :=
    ⟨d, rpath_start w ha t, hd, hfut.symm⟩
  obtain ⟨-, h2, h3⟩ := Classical.epsilon_spec hP
  set K := closure half ∩ Z ⁻¹' (Z '' d.trace)
  have hK : IsCompact K :=
    (hZ.preimage_isClosed_of_isClosed isClosed_closure
      ((N19_2.isCompact_trace d).image_of_continuousOn (hZ.mono hd)).isClosed).isCompact
  have hdK : d.trace ⊆ K := fun x hx => ⟨hd hx, x, hx, rfl⟩
  set c := Classical.epsilon fun c : Curve =>
    c.start = pt 0 ∧ c.trace ⊆ closure half ∧ c.map Z = a.future t
  have hcK : c.trace ⊆ K := by
    intro x hx
    refine ⟨h2 hx, ?_⟩
    have e : Z '' c.trace = Z '' d.trace := by
      rw [← N19_2.trace_map_eq h2 hZ, ← N19_2.trace_map_eq hd hZ, h3, hfut]
    show Z x ∈ Z '' d.trace
    rw [← e]
    exact ⟨x, hx, rfl⟩
  exact eq_of_map_eq hK (hZ.mono inter_subset_left) hu hcK hdK (h3.trans hfut)

/-! ### The zipping chart off the boundary -/

section Chart

variable {a : Stage} {t : ℝ≥0}

theorem pt_injective : Function.Injective pt := fun _ _ h => OnePoint.coe_injective h

theorem mem_half_pt {z : ℂ} : pt z ∈ half ↔ z ∈ H := by
  constructor
  · rintro ⟨z', hz', e⟩
    rwa [← pt_injective e]
  · exact fun hz => ⟨z, hz, rfl⟩

theorem realDriver_cont (hW : Continuous a.W) : Continuous a.toDrive.realDriver :=
  hW.comp continuous_real_toNNReal

theorem realDriver_zero' (hw0 : a.W 0 = 0) : a.toDrive.realDriver 0 = 0 := by
  show a.W (0 : ℝ).toNNReal = 0
  rw [Real.toNNReal_zero, hw0]

theorem zipChart_spec (ha : a ∈ GoodSt) (ht : 0 < t) :
    ContinuousOn (a.zipChart t) (closure half) ∧
      ∀ z ∈ H, a.zipChart t (pt z) = pt (a.unzip t z) :=
  Classical.epsilon_spec (N6_3.ext_unzip ha.2.2.1.1 ha.2.2.2 ha.1 ha.2.1 ht)

/-- The zipping chart is injective on the open half. -/
theorem zipChart_injOn (ha : a ∈ GoodSt) (ht : 0 < t) : InjOn (a.zipChart t) half := by
  rintro _ ⟨z, hz, rfl⟩ _ ⟨z', hz', rfl⟩ h
  rw [(zipChart_spec ha ht).2 z hz, (zipChart_spec ha ht).2 z' hz'] at h
  exact congrArg pt (QuantumZipper.RS.injOn_fwdMapInv_H (realDriver_cont ha.2.2.1.1)
    (realDriver_zero' ha.2.2.2) (NNReal.coe_nonneg t) hz hz' (pt_injective h))

/-- **A boundary point and an interior point have different images under the zipping chart.** -/
theorem zipChart_ne (ha : a ∈ GoodSt) (ht : 0 < t) {x : Sph} (hx : x ∈ closure half)
    (hxh : x ∉ half) {z₀ : ℂ} (hz₀ : z₀ ∈ H) : a.zipChart t x ≠ a.zipChart t (pt z₀) := by
  intro hxz
  set Z := a.zipChart t
  set W := a.toDrive.realDriver
  have hW := realDriver_cont ha.2.2.1.1
  have hW0 := realDriver_zero' ha.2.2.2
  have ht0 : (0 : ℝ) ≤ t := NNReal.coe_nonneg t
  set F := QuantumZipper.fwdMapInv W t
  have hZF : ∀ z ∈ H, Z (pt z) = pt (F z) := (zipChart_spec ha ht).2
  set y := F z₀
  have hy : y ∈ QuantumZipper.H \ QuantumZipper.fwdHull W t :=
    QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull hW hW0 ht0 hz₀
  have hfy : QuantumZipper.fwdMap W t y = z₀ := QuantumZipper.RS.fwdMap_fwdMapInv hW hW0 ht0 hz₀
  have hNe : (𝓝[half] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hx
  set L := Filter.comap pt (𝓝[half] x)
  have hL : L.NeBot := hNe.comap_of_range_mem
    (mem_of_superset self_mem_nhdsWithin fun p ⟨z, _, e⟩ => ⟨z, e⟩)
  have hLH : ∀ᶠ z in L, z ∈ H := by
    filter_upwards [Filter.preimage_mem_comap (self_mem_nhdsWithin (s := half) (a := x))]
      with z hz
    exact mem_half_pt.1 hz
  have hpt : Tendsto pt L (𝓝[half] x) := tendsto_comap
  have h1 : Tendsto (fun z => Z (pt z)) L (𝓝 (pt y)) := by
    have hc := (zipChart_spec ha ht).1 x hx
    have := (hc.mono subset_closure).tendsto.comp hpt
    rw [show a.zipChart t x = pt y from hxz.trans (hZF z₀ hz₀)] at this
    exact this
  have h2 : Tendsto F L (𝓝 y) := by
    have h3 : Tendsto (fun z => pt (F z)) L (𝓝 (pt y)) :=
      h1.congr' (by filter_upwards [hLH] with z hz using hZF z hz)
    exact OnePoint.isOpenEmbedding_coe.isEmbedding.tendsto_nhds_iff.2 h3
  have hcy : ContinuousAt (QuantumZipper.fwdMap W t) y :=
    (QuantumZipper.E6.continuousOn_fwdMap_compl hW ht0).continuousAt
      ((QuantumZipper.FwdHolo.isOpen_compl_fwdHull hW ht0).mem_nhds hy)
  have h4 : Tendsto (fun z : ℂ => z) L (𝓝 z₀) := by
    have := hcy.tendsto.comp h2
    rw [hfy] at this
    refine this.congr' ?_
    filter_upwards [hLH] with z hz
    exact QuantumZipper.RS.fwdMap_fwdMapInv hW hW0 ht0 hz
  have h5 : Tendsto pt L (𝓝 (pt z₀)) :=
    (OnePoint.continuous_coe.tendsto z₀).comp h4
  have h6 : Tendsto pt L (𝓝 x) := hpt.mono_right nhdsWithin_le_nhds
  exact hxh (tendsto_nhds_unique h6 h5 ▸ ⟨z₀, hz₀, rfl⟩)

/-- **`UniqueLift` from the boundary points of the restarted path alone.** -/
theorem uniqueLift_of (w : Word) (ha : a ∈ GoodSt) (ht : 0 < t)
    (hb : ∀ p ∈ (rpathAt w (fun _ => t) a).trace, p ∉ half →
      ∀ x ∈ closure half, a.zipChart t x = a.zipChart t p → x = p) :
    UniqueLift w a t := by
  set Z := a.zipChart t
  have hd : (rpathAt w (fun _ => t) a).trace ⊆ closure half :=
    rpath_trace w ha.2.2.1 ha.2.2.2 ha.1 ha.2.1 ht
  have key : ∀ x ∈ closure half, x ∉ half → ∀ q ∈ half, Z x ≠ Z q := by
    rintro x hx hxh _ ⟨z, hz, rfl⟩
    exact zipChart_ne ha ht hx hxh hz
  rintro x ⟨hx, p, hp, hpx⟩ y ⟨hy, -⟩ hxy
  by_cases hxh : x ∈ half
  · by_cases hyh : y ∈ half
    · exact zipChart_injOn ha ht hxh hyh hxy
    · exact absurd hxy.symm (key y hy hyh x hxh)
  · by_cases hyh : y ∈ half
    · exact absurd hxy (key x hx hxh y hyh)
    · have hph : p ∉ half := fun hph => key x hx hxh p hph hpx.symm
      rw [hb p hp hph x hx hpx.symm, hb p hp hph y hy (hxy.symm.trans hpx.symm)]

/-- **(M2) at a fixed time from the boundary points of the restarted path.** -/
theorem liftedFuture_eq_of (w : Word) (ha : a ∈ GoodSt) (ht : 0 < t)
    (hb : ∀ p ∈ (rpathAt w (fun _ => t) a).trace, p ∉ half →
      ∀ x ∈ closure half, a.zipChart t x = a.zipChart t p → x = p) :
    a.liftedFuture t = rpathAt w (fun _ => t) a :=
  liftedFuture_eq w ha ht (uniqueLift_of w ha ht hb)

/-- On the closed half the zipping chart is the explicit unzipping chart. -/
theorem zipChart_eq_uz (ha : a ∈ GoodSt) (ht : 0 < t) {p : Sph} (hp : p ∈ closure half) :
    a.zipChart t p = N6_3Inv.uzChart a.toDrive.realDriver t p := by
  rw [← N6_3.foldChart_of_mem (a.zipChart t) hp,
    N6_3.foldChart_zipChart ha.2.2.1.1 ha.2.2.2 ha.1 ha.2.1 ht]

/-- The pole is the only point of the closed half sent to the image of the pole. -/
theorem eq_pole (ha : a ∈ GoodSt) (ht : 0 < t) {x : Sph} (hx : x ∈ closure half)
    (h : a.zipChart t x = a.zipChart t pole) : x = pole := by
  rw [zipChart_eq_uz ha ht hx, zipChart_eq_uz ha ht N1_1.pole_mem_closure_half] at h
  induction x using OnePoint.rec with
  | infty => rfl
  | coe z => exact absurd h (OnePoint.coe_ne_infty _)

/-- The real points of the restarted path have no second preimage under the zipping chart. -/
def RealUnique (w : Word) (a : Stage) (t : ℝ≥0) : Prop :=
  ∀ r : ℝ, pt r ∈ (rpathAt w (fun _ => t) a).trace →
    ∀ x ∈ closure half, a.zipChart t x = a.zipChart t (pt r) → x = pt r

/-- **(M2) at a fixed time from the real points of the restarted path.** -/
theorem liftedFuture_eq_of_real (w : Word) (ha : a ∈ GoodSt) (ht : 0 < t)
    (hr : RealUnique w a t) : a.liftedFuture t = rpathAt w (fun _ => t) a := by
  refine liftedFuture_eq_of w ha ht fun p hp hph x hx hxp => ?_
  induction p using OnePoint.rec with
  | infty => exact eq_pole ha ht hx hxp
  | coe z =>
    have hz : z.im = 0 := by
      have hpc := rpath_trace w ha.2.2.1 ha.2.2.2 ha.1 ha.2.1 ht hp
      have h0 : 0 ≤ z.im := by
        have h1 : z ∈ closure (pt ⁻¹' half) :=
          OnePoint.isOpenEmbedding_coe.isOpenMap.preimage_closure_subset_closure_preimage hpc
        have h2 : pt ⁻¹' half ⊆ {u : ℂ | 0 ≤ u.im} := fun u hu => le_of_lt (show 0 < u.im from mem_half_pt.1 hu)
        exact (closure_minimal h2 (isClosed_le continuous_const Complex.continuous_im)) h1
      refine le_antisymm (not_lt.1 fun hlt => hph ⟨z, hlt, rfl⟩) h0
    have e : (z : Sph) = pt (z.re : ℂ) := by
      show pt z = pt (z.re : ℂ)
      congr 1
      exact Complex.ext (by simp) (by simp [hz])
    rw [e] at hp hxp ⊢
    exact hr z.re hp x hx hxp

end Chart

/-- **(M2) at a stopping time**, given `RealUnique` there almost surely on `B`. -/
theorem ae_liftedFuture_eq_of_real {K : ℝ} (hK : 0 < K) {w : Word} (hw : w.ordered)
    (hL : -2 < ∑ i, min (w.ρL i) 0) (hR : -2 < ∑ i, min (w.ρR i) 0)
    {T : Stage → ℝ≥0} {B : Set Stage} (hBT : ∀ a ∈ B, 0 < T a)
    (hu : ∀ᵐ a ∂stageLaw K w, a ∈ B → RealUnique w a (T a)) :
    ∀ᵐ a ∂stageLaw K w, a ∈ B → a.liftedFuture (T a) = rpathAt w T a := by
  filter_upwards [ae_goodSt hK hw hL hR, hu] with a hg h hB
  exact liftedFuture_eq_of_real w hg (hBT a hB) (h hB)

/-- **(M2) at a stopping time**, given `UniqueLift` there almost surely on `B`. -/
theorem ae_liftedFuture_eq {K : ℝ} (hK : 0 < K) {w : Word} (hw : w.ordered)
    (hL : -2 < ∑ i, min (w.ρL i) 0) (hR : -2 < ∑ i, min (w.ρR i) 0)
    {T : Stage → ℝ≥0} {B : Set Stage} (hBT : ∀ a ∈ B, 0 < T a)
    (hu : ∀ᵐ a ∂stageLaw K w, a ∈ B → UniqueLift w a (T a)) :
    ∀ᵐ a ∂stageLaw K w, a ∈ B → a.liftedFuture (T a) = rpathAt w T a := by
  filter_upwards [ae_goodSt hK hw hL hR, hu] with a hg h hB
  exact liftedFuture_eq w hg (hBT a hB) (h hB)

end IGBlueprint.Lib.LiftedFuture
