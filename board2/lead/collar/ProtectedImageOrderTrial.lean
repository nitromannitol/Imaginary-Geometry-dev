import IGBlueprint.Lib.N4_1ProtectedImageEquation
import IGBlueprint.Lib.N4_1RetainedThreshold

/-! The image force banks preserve the order of their retained original
marks and the continuation threshold exactly. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open scoped NNReal ENNReal
open InteractingSLE QuantumZipper ConformalImage Zhan.Retarget
namespace IGBlueprint.Lib.N4_1
variable {W : ℝ → ℝ} {T : ℝ≥0} {a l r : ℝ} {K : Set ℂ} {φ : ℂ → ℂ}

set_option maxHeartbeats 500000 in
theorem ProtectedChartGeometry.image_order {nL nR : ℕ}
    (hW : Continuous W) (hW0 : W 0=0)
    (p : ProtectedChartGeometry W T a l r K φ) (hl : l<0) (hr : 0<r) (hra : r<a)
    (hK : IsHPHull K) (hφ : IsMapOut K φ) {X : ℝ → Fin nL ⊕ Fin nR → ℝ}
    (hX : ∀ i t, t∈Icc 0 (T:ℝ) → X t i∈Icc (gmap W t l).re (gmap W t r).re)
    (hleft : ∀ t∈Icc 0 (T:ℝ), Antitone fun i : Fin nL => X t (.inl i))
    (hleftW : ∀ t∈Icc 0 (T:ℝ), ∀ i : Fin nL, X t (.inl i)≤W t)
    (hWright : ∀ t∈Icc 0 (T:ℝ), ∀ i : Fin nR, W t≤X t (.inr i))
    (hright : ∀ t∈Icc 0 (T:ℝ), Monotone fun i : Fin nR => X t (.inr i)) :
    let F := fun t : ℝ => canonicalChart a K (fun u => W u) t.toNNReal
    let s := p.s ∘ p.C
    let V := chartImageForces T s F X
    (∀ u∈Icc 0 (s T), Antitone fun i : Fin nL => V u (.inl i)) ∧
    (∀ u∈Icc 0 (s T), ∀ i : Fin nL, V u (.inl i)≤p.U u) ∧
    (∀ u∈Icc 0 (s T), ∀ i : Fin nR, p.U u≤V u (.inr i)) ∧
    (∀ u∈Icc 0 (s T), Monotone fun i : Fin nR => V u (.inr i)) := by
  intro F s V
  have hRate := (p.pull.sep.isSep_of_lt (ENNReal.coe_lt_coe.2 p.hTS)).isRate p.pull.pos
  have hs : ContinuousOn s (Icc 0 (T:ℝ)) := p.scont.comp hRate.continuousOn_clk (fun _ ht => p.clock_mem ht)
  have hs0 : s 0=0 := by change p.s (p.C 0)=0; rw [show p.C 0=0 from clk_zero _,p.szero]
  have hsm : StrictMonoOn s (Icc 0 (T:ℝ)) :=
    fun t ht u hu htu => p.smono (p.clock_mem ht) (p.clock_mem hu) (hRate.strictMonoOn_clk ht hu htu)
  have hd := (p.clock_read hW hW0 hl hr hra hK hφ).2.2.2.1
  have hWmem := (canonical_force_bounds hW hW0 T.coe_nonneg hl hr p.leftFlow p.rightFlow).1
  have horder (t : ℝ) (ht : t∈Icc 0 (T:ℝ)) :
      MonotoneOn (fun x : ℝ => (F t (x:ℂ)).re) (Icc (gmap W t l).re (gmap W t r).re) := by
    have h := p.real_order hW (hl.trans hr) hra hK hφ (Real.toNNReal_le_iff_le_coe.2 ht.2)
    simpa only [F,Real.coe_toNNReal _ ht.1] using h.monotoneOn
  have hread (t : ℝ) (ht : t∈Icc 0 (T:ℝ)) (i : Fin nL ⊕ Fin nR) :
      V (s t) i=(F t (X t i)).re := chartImageForces_read hsm F X ht i
  have hdr (t : ℝ) (ht : t∈Icc 0 (T:ℝ)) : p.U (s t)=(F t (W t)).re :=
    (congrArg Complex.re (hd t ht).1).symm
  have hsurj (u : ℝ) (hu : u∈Icc 0 (s T)) : ∃ t∈Icc 0 (T:ℝ), s t=u :=
    intermediate_value_Icc T.coe_nonneg hs (by rwa [hs0])
  refine ⟨?_,?_,?_,?_⟩
  · intro u hu i j hij
    obtain ⟨t,ht,rfl⟩ := hsurj u hu
    change V (s t) (.inl j)≤V (s t) (.inl i)
    rw [hread t ht (.inl i),hread t ht (.inl j)]
    exact horder t ht (hX (.inl j) t ht) (hX (.inl i) t ht) (hleft t ht hij)
  · intro u hu i
    obtain ⟨t,ht,rfl⟩ := hsurj u hu
    rw [hread t ht (.inl i),hdr t ht]
    exact horder t ht (hX (.inl i) t ht) (Ioo_subset_Icc_self (hWmem t ht)) (hleftW t ht i)
  · intro u hu i
    obtain ⟨t,ht,rfl⟩ := hsurj u hu
    rw [hread t ht (.inr i),hdr t ht]
    exact horder t ht (Ioo_subset_Icc_self (hWmem t ht)) (hX (.inr i) t ht) (hWright t ht i)
  · intro u hu i j hij
    obtain ⟨t,ht,rfl⟩ := hsurj u hu
    change V (s t) (.inr i)≤V (s t) (.inr j)
    rw [hread t ht (.inr i),hread t ht (.inr j)]
    exact horder t ht (hX (.inr i) t ht) (hX (.inr j) t ht) (hright t ht hij)

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.ProtectedChartGeometry.image_order
