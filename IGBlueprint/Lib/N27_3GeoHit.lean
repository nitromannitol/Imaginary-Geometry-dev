import IGBlueprint.Lib.N27_3GeoLand
import IGBlueprint.Lib.N27_3GeoDefs
import InteractingSLE.Spec.Supplement.SBS3GeoSecond
import InteractingSLE.Spec.Supplement.SB2FinHull

/-! The second line, up to the meeting, seen in the forward chart of the first line
(node 27.3). -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex Bornology
open scoped NNReal ENNReal
open QuantumZipper (H Hbar fwdMap fwdMapInv fwdHull)
open InteractingSLE (fillH IsGeneratingTrace)

namespace IGBlueprint.Lib.N27_3

/-- If one point of a connected set off the closure of `A` is outside the filling, all are. -/
theorem notMem_fillH_of_preconnected {A S : Set ℂ} (hS : IsPreconnected S)
    (hSA : S ⊆ H \ closure A) {z₀ : ℂ} (hz₀ : z₀ ∈ S) (hz : z₀ ∉ fillH A) :
    ∀ z ∈ S, z ∉ fillH A := by
  intro z hzS hzf
  have hb : ¬ IsBounded (connectedComponentIn (H \ closure A) z₀) := fun h =>
    hz ⟨(hSA hz₀).1, Or.inr h⟩
  rcases hzf.2 with h | h
  · exact (hSA hzS).2 h
  refine hb (h.subset ?_)
  have h1 : z₀ ∈ connectedComponentIn (QuantumZipper.H \ closure A) z :=
    hS.subset_connectedComponentIn hzS hSA hz₀
  exact (connectedComponentIn_eq h1).symm.subset

theorem hit_data {w : ℝ≥0 → ℝ} {ζ : ℝ≥0∞} {η : ℝ≥0 → ℂ} (hη : IsGeneratingTrace w ζ η)
    (hw : ContinuousOn w {s : ℝ≥0 | (s : ℝ≥0∞) < ζ}) (hw0 : w 0 = 0)
    (hinj : InjOn η {t : ℝ≥0 | (t : ℝ≥0∞) ≤ ζ}) {q : ℝ≥0} (hq : (q : ℝ≥0∞) < ζ) (hq0 : 0 < q)
    {X σ r : ℝ} {φ : ℂ → ℂ} (hX : X ≠ 0) (hXη : (X : ℂ) ∉ η '' Icc 0 q) (hr : 0 < r)
    (hφ : CollarMap φ r)
    (hinv : ∀ z ∈ H, φ z + (X : ℂ) = fwdMapInv (fun s => w s.toNNReal) q (z + (σ : ℂ)))
    (hlim : Tendsto (fun z => fwdMap (fun s => w s.toNNReal) q (z + (X : ℂ)) - (σ : ℂ))
      (𝓝[H] 0) (𝓝 0))
    (hσ : fwdMap (fun s => w s.toNNReal) q (X : ℂ) = (σ : ℂ))
    (hW : Continuous fun s : ℝ => w s.toNNReal)
    {x y t : ℝ} (hXy : y - x = X) {B : ℝ → ℂ} (ht : 0 < t) (hBc : ContinuousOn B (Icc 0 t))
    (hBinj : InjOn B (Icc 0 t)) (hB0 : B 0 = y) (hBH : ∀ u ∈ Ioc 0 t, 0 < (B u).im)
    {p : ℝ≥0} (hpq : p ≤ q) (hmeet : B t - x = η p)
    (hoff : ∀ u ∈ Ioo 0 t, ∀ τ ≤ q, B u - x ≠ η τ) :
    ∃ y' : ℝ,
      InteractingSLE.Sec7.ReverseArc.IsChart η q (fwdMap (fun s => w s.toNNReal) q)
        (extendFrom H (fwdMapInv (fun s => w s.toNNReal) q)) ∧
      (∀ u ∈ Ioo 0 t, B u - x ∈ H \ fillH (η '' Icc 0 q)) ∧
      Tendsto (fun u => fwdMap (fun s => w s.toNNReal) q (B u - x)) (𝓝[>] 0) (𝓝 (σ : ℂ)) ∧
      Tendsto (fun u => fwdMap (fun s => w s.toNNReal) q (B u - x)) (𝓝[<] t) (𝓝 (y' : ℂ)) ∧
      extendFrom H (fwdMapInv (fun s => w s.toNNReal) q) (y' : ℂ) = η p ∧
      HitArc (fun u => fwdMap (fun s => w s.toNNReal) q (B u - x) - (σ : ℂ)) t (y' - σ) ∧
      ∀ u ∈ Ioo 0 t, φ (fwdMap (fun s => w s.toNNReal) q (B u - x) - (σ : ℂ)) = B u - y := by
  obtain ⟨hc, hhull, -, -, -, hfib⟩ :=
    InteractingSLE.Theorem14.SB.S3.Geo.secondChart_facts hη hw hw0 hinj hq hq0
  set V : ℝ → ℝ := fun s => w s.toNNReal with hVdef
  set f := fwdMap V q with hf
  set Φ := extendFrom H (fwdMapInv V q) with hΦ
  set A := η '' Icc 0 q with hA
  set P : ℝ → ℂ := fun u => B u - x with hP
  have hV0 : V 0 = 0 := by
    change w (0 : ℝ).toNNReal = 0
    rw [Real.toNNReal_zero, hw0]
  have hAc : IsCompact A := by
    refine isCompact_Icc.image_of_continuousOn (hη.2.1.mono fun s hs => ?_)
    exact (ENNReal.coe_le_coe.2 hs.2).trans hq.le
  have hPc : ContinuousOn P (Icc 0 t) := hBc.sub continuousOn_const
  have hPH : ∀ u ∈ Ioc 0 t, P u ∈ H := fun u hu => by
    change 0 < (B u - (x : ℂ)).im
    simpa using hBH u hu
  have hP0 : P 0 = (X : ℂ) := by
    rw [hP, ← hXy]
    push_cast
    rw [hB0]
  have hPA : ∀ u ∈ Ioo 0 t, P u ∉ A := by
    rintro u hu ⟨τ, hτ, he⟩
    exact hoff u hu τ hτ.2 he.symm
  -- a half disc at the second starting point is outside the filling
  obtain ⟨δ, hδ, hδA⟩ : ∃ δ > 0, ball (X : ℂ) δ ⊆ Aᶜ :=
    Metric.isOpen_iff.1 hAc.isClosed.isOpen_compl _ hXη
  have hPat : Tendsto P (𝓝[Ioo 0 t] 0) (𝓝 (X : ℂ)) := by
    rw [← hP0]
    exact ((hPc 0 ⟨le_rfl, ht.le⟩).mono Ioo_subset_Icc_self).tendsto
  have h0ne : (𝓝[Ioo 0 t] (0 : ℝ)).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 ?_
    rw [closure_Ioo ht.ne]
    exact ⟨le_rfl, ht.le⟩
  have hφc : ContinuousAt φ 0 :=
    (hφ.diff.continuousOn.mono subset_union_right).continuousAt (ball_mem_nhds _ hr)
  have h0H : (𝓝[H] (0 : ℂ)).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 ?_
    change (0 : ℂ) ∈ closure {z : ℂ | 0 < z.im}
    rw [Complex.closure_setOf_lt_im]
    exact le_refl (0 : ℝ)
  have hhalf : ∀ z ∈ H ∩ ball (X : ℂ) δ, z ∉ fillH A := by
    have hlimφ : Tendsto (fun z => φ z + (X : ℂ)) (𝓝[H] 0) (𝓝 (X : ℂ)) := by
      have h := (hφc.tendsto.mono_left (nhdsWithin_le_nhds (s := H))).add_const (X : ℂ)
      rwa [hφ.zero, zero_add] at h
    obtain ⟨z, hzH, hzb⟩ := (eventually_mem_nhdsWithin.and
      (hlimφ.eventually (ball_mem_nhds (X : ℂ) hδ))).exists
    have hzσ : z + (σ : ℂ) ∈ H := by
      change 0 < (z + (σ : ℂ)).im
      simpa using (show 0 < z.im from hzH)
    have hmem := QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull hW hV0 q.coe_nonneg hzσ
    rw [← hinv z hzH, hhull] at hmem
    have hS : H ∩ ball (X : ℂ) δ ⊆ H \ closure A := fun v hv =>
      ⟨hv.1, fun h => hδA hv.2 (hAc.isClosed.closure_eq ▸ h)⟩
    have hconv : Convex ℝ (H ∩ ball (X : ℂ) δ) :=
      (convex_halfSpace_im_gt 0).inter (convex_ball _ _)
    exact notMem_fillH_of_preconnected hconv.isPreconnected hS ⟨hmem.1, hzb⟩ hmem.2
  have hPD : ∀ u ∈ Ioo 0 t, P u ∈ H \ fillH A := by
    have hS : P '' Ioo 0 t ⊆ H \ closure A := by
      rintro z ⟨u, hu, rfl⟩
      refine ⟨hPH u ⟨hu.1, hu.2.le⟩, fun h => hPA u hu ?_⟩
      rwa [hAc.isClosed.closure_eq] at h
    obtain ⟨u₀, hu₀, hu₀b⟩ := (eventually_mem_nhdsWithin.and
      (hPat.eventually (ball_mem_nhds (X : ℂ) hδ))).exists
    have h0 := hhalf (P u₀) ⟨hPH u₀ ⟨hu₀.1, hu₀.2.le⟩, hu₀b⟩
    intro u hu
    refine ⟨hPH u ⟨hu.1, hu.2.le⟩, ?_⟩
    exact notMem_fillH_of_preconnected
      (isPreconnected_Ioo.image _ (hPc.mono Ioo_subset_Icc_self)) hS
      (mem_image_of_mem P hu₀) h0 _ (mem_image_of_mem P hu)
  have hPt : P t = η p := hmeet
  have hPtH : P t ∈ H := hPH t ⟨ht, le_rfl⟩
  obtain ⟨y', hy', hΦy'⟩ := land_tendsto hc hfib ht hPc hPD hPtH
    (hPt ▸ mem_image_of_mem η ⟨zero_le, hpq⟩)
  -- the starting limit
  have hstart : Tendsto (fun u => f (P u)) (𝓝[>] 0) (𝓝 (σ : ℂ)) := by
    have h1 : Tendsto (fun u => P u - (X : ℂ)) (𝓝[>] 0) (𝓝[H] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · rw [← nhdsWithin_Ioo_eq_nhdsGT ht]
        simpa using hPat.sub_const (X : ℂ)
      · filter_upwards [Ioo_mem_nhdsGT ht] with u hu
        change 0 < (P u - (X : ℂ)).im
        simpa using (show 0 < (P u).im from hPH u ⟨hu.1, hu.2.le⟩)
    have h2 := (hlim.comp h1).add_const (σ : ℂ)
    rw [zero_add] at h2
    refine h2.congr fun u => ?_
    simp only [Function.comp_apply, sub_add_cancel]
  have hfim : ∀ u ∈ Ioo 0 t, f (P u) - (σ : ℂ) ∈ H := fun u hu => by
    change 0 < (f (P u) - (σ : ℂ)).im
    have h : 0 < (f (P u)).im := hc.maps (hPD u hu)
    simpa using h
  have harc : HitArc (fun u => f (P u) - (σ : ℂ)) t (y' - σ) := by
    refine ⟨ht, ?_, ?_, hfim, ?_, ?_⟩
    · exact (hc.cont.comp (hPc.mono Ioo_subset_Icc_self) hPD).sub continuousOn_const
    · intro u hu v hv he
      have h1 : f (P u) = f (P v) := sub_left_injective he
      have h2 : P u = P v := hc.injOn (hPD u hu) (hPD v hv) h1
      exact hBinj (Ioo_subset_Icc_self hu) (Ioo_subset_Icc_self hv) (sub_left_injective h2)
    · simpa using hstart.sub_const (σ : ℂ)
    · rw [Complex.ofReal_sub]
      exact hy'.sub_const _
  have hback : ∀ u ∈ Ioo 0 t, φ (f (P u) - (σ : ℂ)) = B u - y := by
    intro u hu
    have h1 := hinv _ (hfim u hu)
    rw [sub_add_cancel, hf,
      QuantumZipper.RS.fwdMapInv_fwdMap hW hV0 q.coe_nonneg (hhull ▸ hPD u hu)] at h1
    rw [eq_sub_of_add_eq h1, hP, ← hXy]
    push_cast
    ring
  exact ⟨y', hc, hPD, hstart, hy', hΦy'.trans hPt, harc, hback⟩

end IGBlueprint.Lib.N27_3
