import IGBlueprint.Lib.N4_1ProtectedImageEquation
import IGBlueprint.Lib.N4_1RetainedThreshold
import IGBlueprint.Lib.N4_1ClosedImagePath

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

/-! On the finite positive image horizon the actual centered image
driver and retained force paths satisfy the frozen local SLE system.
The original and image continuation conditions agree before the stop. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric MeasureTheory
open scoped NNReal ENNReal
open InteractingSLE QuantumZipper ConformalImage Zhan.Retarget
namespace IGBlueprint.Lib.N4_1
variable {W : ℝ → ℝ} {T : ℝ≥0} {a l r : ℝ} {K : Set ℂ} {φ : ℂ → ℂ}

set_option maxHeartbeats 700000 in
theorem ProtectedChartGeometry.image_sle {nL nR mL mR : ℕ}
    (hW : Continuous W) (hW0 : W 0=0)
    (p : ProtectedChartGeometry W T a l r K φ) (hl : l<0) (hr : 0<r) (hra : r<a)
    (hK : IsHPHull K) (hφ : IsMapOut K φ)
    (eL : Fin mL ↪ Fin nL) (eR : Fin mR ↪ Fin nR)
    (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ)
    (vL : ℝ → Fin nL → ℝ) (vR : ℝ → Fin nR → ℝ)
    {X : ℝ → Fin mL ⊕ Fin mR → ℝ}
    (hXL : ∀ t i, X t (.inl i)=vL t (eL i))
    (hXR : ∀ t i, X t (.inr i)=vR t (eR i))
    (hXc : ∀ i, Continuous (X · i))
    (hX : ∀ i t, t∈Icc 0 (T:ℝ) → X t i∈Icc (gmap W t l).re (gmap W t r).re)
    (hforce : ∀ i, ClosedForce W (X · i) T)
    (hleft : ∀ t∈Icc 0 (T:ℝ), Antitone fun i : Fin mL => X t (.inl i))
    (hleftW : ∀ t∈Icc 0 (T:ℝ), ∀ i : Fin mL, X t (.inl i)≤W t)
    (hWright : ∀ t∈Icc 0 (T:ℝ), ∀ i : Fin mR, W t≤X t (.inr i))
    (hright : ∀ t∈Icc 0 (T:ℝ), Monotone fun i : Fin mR => X t (.inr i))
    (hremoteL : ∀ t∈Icc 0 (T:ℝ), ∀ i, i∉range eL → vL t i≠W t)
    (hremoteR : ∀ t∈Icc 0 (T:ℝ), ∀ i, i∉range eR → vR t i≠W t)
    (hthr : ∀ t∈Ico 0 (T:ℝ), ¬ ForceWord.ThresholdCondition ρL ρR (W t) (vL t) (vR t))
    {q : ℝ} (hq : 0<q) {B : ℝ≥0 → ℝ}
    (hB : ∀ t : ℝ≥0, t≤T → B (p.s (p.C t)).toNNReal =
      ((canonicalChart a K (fun u => W u) t (W t)).re-(canonicalChart a K (fun u => W u) 0 (W 0)).re)/Real.sqrt q -
        chartCompensator q (Sum.elim (ρL ∘ eL) (ρR ∘ eR))
          (fun u => canonicalChart a K (fun v => W v) u.toNNReal) X t) :
    let F := fun t : ℝ => canonicalChart a K (fun u => W u) t.toNNReal
    let s := p.s ∘ p.C
    let V := chartImageForces T s F X
    let S := (s T).toNNReal
    Sec2.IsSLEPathUpTo q (fun i => V 0 (.inl i)-p.U 0) (fun i => V 0 (.inr i)-p.U 0)
      (ρL ∘ eL) (ρR ∘ eR) (fun t : ℝ≥0 => p.U t-p.U 0)
      (fun i t => V t (.inl i)-p.U 0) (fun i t => V t (.inr i)-p.U 0) B (S:ℝ≥0∞) := by
  intro F s V S
  let b := Sum.elim (ρL ∘ eL) (ρR ∘ eR)
  obtain ⟨hd,hf⟩ := p.image_equation hW hW0 hl hr hra hK hφ hXc hX hforce hq b hB
  obtain ⟨hLo,hLW,hWR,hRo⟩ := p.image_order hW hW0 hl hr hra hK hφ hX hleft hleftW hWright hright
  have hRate := (p.pull.sep.isSep_of_lt (ENNReal.coe_lt_coe.2 p.hTS)).isRate p.pull.pos
  have hs : ContinuousOn s (Icc 0 (T:ℝ)) := p.scont.comp hRate.continuousOn_clk (fun _ ht => p.clock_mem ht)
  have hs0 : s 0=0 := by change p.s (p.C 0)=0; rw [show p.C 0=0 from clk_zero _,p.szero]
  have hsm : StrictMonoOn s (Icc 0 (T:ℝ)) :=
    fun t ht u hu htu => p.smono (p.clock_mem ht) (p.clock_mem hu) (hRate.strictMonoOn_clk ht hu htu)
  have hsT : 0 ≤ s T := by rw [←hs0];exact hsm.monotoneOn ⟨le_rfl,T.coe_nonneg⟩ ⟨T.coe_nonneg,le_rfl⟩ T.coe_nonneg
  have hS : (S:ℝ)=s T := Real.coe_toNNReal _ hsT
  have hc (i : Fin mL ⊕ Fin mR) :
      IntervalIntegrable (fun u => 2/((V u i-p.U 0)-(p.U u-p.U 0))) volume 0 S ∧
      (∀ u∈Icc 0 (S:ℝ), V u i-p.U 0=V 0 i-p.U 0+
        ∫ y in (0:ℝ)..u,2/((V y i-p.U 0)-(p.U y-p.U 0))) ∧
      ∀ᵐ u : ℝ, u∈Icc 0 (S:ℝ) → p.U u-p.U 0≠V u i-p.U 0 := by
    have h := hf i
    simp only [hS,sub_sub_sub_cancel_right]
    refine ⟨h.1,fun u hu => ?_,?_⟩
    · have he := h.2.1 u hu
      linarith
    · filter_upwards [h.2.2] with u hu hmem hn
      exact hu hmem (by linarith)
  have hdriver (u : ℝ) (hu : u∈Icc 0 (S:ℝ)) :
      p.U u-p.U 0=p.U 0-p.U 0+Real.sqrt q*B u.toNNReal+
        ∫ v in (0:ℝ)..u, ∑ i,b i/((p.U v-p.U 0)-(V v i-p.U 0)) := by
    have hu' : u∈Icc 0 (s T) := by rwa [hS] at hu
    simp only [sub_sub_sub_cancel_right]
    linarith [hd u hu']
  refine closed_image_isSLEPathUpTo (W:=fun u => p.U u-p.U 0) (V:=fun u i => V u i-p.U 0)
    (by simp) (p.Ucont.continuousOn.sub continuousOn_const) hc (fun _ => rfl) (fun _ => rfl) hdriver ?_ ?_ ?_ ?_ ?_
  · intro u hu i j hij
    rw [hS] at hu
    exact sub_le_sub_right (hLo u hu hij) _
  · intro u hu i
    rw [hS] at hu
    exact sub_le_sub_right (hLW u hu i) _
  · intro u hu i
    rw [hS] at hu
    exact sub_le_sub_right (hWR u hu i) _
  · intro u hu i j hij
    rw [hS] at hu
    exact sub_le_sub_right (hRo u hu hij) _
  · intro u hu hbad
    rw [hS] at hu
    have hu' : u∈Icc (s 0) (s T) := by rw [hs0]; exact Ico_subset_Icc_self hu
    obtain ⟨t,ht,rfl⟩ := intermediate_value_Icc T.coe_nonneg hs hu'
    have ht' : t<T := (hsm.lt_iff_lt ht ⟨T.coe_nonneg,le_rfl⟩).1 hu.2
    have hord := p.real_order hW (hl.trans hr) hra hK hφ (Real.toNNReal_le_iff_le_coe.2 ht.2)
    have hord' : StrictMonoOn (fun x : ℝ => (F t (x:ℂ)).re) (Icc (gmap W t l).re (gmap W t r).re) := by
      simpa only [F,Real.coe_toNNReal _ ht.1] using hord
    have hWmem := Ioo_subset_Icc_self ((canonical_force_bounds hW hW0 T.coe_nonneg hl hr p.leftFlow p.rightFlow).1 t ht)
    have hW' : p.U (s t)=(F t (W t)).re := (congrArg Complex.re ((p.clock_read hW hW0 hl hr hra hK hφ).2.2.2.1 t ht).1).symm
    have hve (i : Fin mL ⊕ Fin mR) : V (s t) i=(F t (X t i)).re := chartImageForces_read hsm F X ht i
    have he (i : Fin mL ⊕ Fin mR) : X t i=W t ↔ V (s t) i-p.U 0=p.U (s t)-p.U 0 := by
      rw [hve i,hW']
      constructor
      · intro h
        rw [h]
      · intro h
        exact hord'.injOn (hX i t ht) hWmem (by linarith)
    apply hthr t ⟨ht.1,ht'⟩
    apply (retained_threshold_iff eL eR ρL (vL t) ρR (vR t)
      (fun i => V (s t) (.inl i)-p.U 0) (fun i => V (s t) (.inr i)-p.U 0) (W t) (p.U (s t)-p.U 0)
      (hremoteL t ht) (hremoteR t ht) (fun i => hXL t i ▸ he (.inl i)) (fun i => hXR t i ▸ he (.inr i))).2
    exact hbad

end IGBlueprint.Lib.N4_1
#print axioms IGBlueprint.Lib.N4_1.ProtectedChartGeometry.image_sle
