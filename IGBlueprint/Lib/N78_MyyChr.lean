import IGBlueprint.Lib.N78_MyyEnd
import IGBlueprint.Lib.N78_MyyBrk
import IGBlueprint.Lib.N78_MyrJoi
import IGBlueprint.Lib.N78_MypTop
import IGBlueprint.Lib.N43_5FinWnd

/-!
# Node 78.1, `TieStep`: the values of the record at the tip

`bank_lim`: the density of the record minus the density of the head tends to zero at the banks of the head. `tip_tie`: `TipTie` of the record from the
values at the tip of the head (`tip_near`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function
open scoped Real

namespace IGBlueprint.Lib.N78_Myy

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N78_Mva IGBlueprint.Lib.N78_Mvm IGBlueprint.Lib.N78_Mvq

/-- **The two densities agree at a bank.** -/
theorem bank_lim {φ : ℂ → ℂ} {s t : ℝ} (h : Mp φ s t) {A D : Set ℂ} (hD : IsOpen D) (hDA : D ⊆ A) (hAH : A ⊆ H) (hm : MapsTo φ H A)
    (hb : ∀ x ∈ Ioo s t, φ (x : ℂ) ∉ A) {x : ℝ} (hx : x ∈ Ioo s t) (hev : ∀ᶠ u in 𝓝[H] (x : ℂ), φ u ∈ D) {old M : HField} {g₀ g₁ : ℂ → ℝ}
    (h0 : Harmonic A g₀) (h1 : Harmonic D g₁) (r0 : Represents old A g₀) (r1 : Represents M D g₁) (hin : inheritsOn A D old M) :
    Tendsto (fun u => g₁ (φ u) - g₀ (φ u)) (𝓝[H] (x : ℂ)) (𝓝 0) := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev
  have hr0 : 0 < min (x - s) (t - x) := lt_min (sub_pos.2 hx.1) (sub_pos.2 hx.2)
  set r := min δ (min (x - s) (t - x)) with hrd
  have hr : 0 < r := lt_min hδ hr0
  let f : ℂ → ℂ := fun w => φ (x + w)
  have hsh : ∀ w ∈ halfDisk r, (x : ℂ) + w ∈ H := fun w hw => by
    show 0 < ((x : ℂ) + w).im
    rw [Complex.add_im, Complex.ofReal_im, zero_add]; exact hw.1
  have hfD : MapsTo f (halfDisk r) D := fun w hw => hball ⟨by
    have h2 : ‖w‖ < r := mem_ball_zero_iff.1 hw.2
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact h2.trans_le (min_le_left _ _), hsh w hw⟩
  have hchart : bankChart A r f := by
    refine ⟨hr, h.diff.comp ((differentiable_const _).add differentiable_id).differentiableOn hsh,
      fun a ha b hb hab => add_left_cancel (h.inj (hsh a ha) (hsh b hb) hab), fun w hw => hm (hsh w hw), fun y hy L hL hLc => ?_⟩
    have hy' : x + y ∈ Ioo s t := by
      have h1 := (lt_min_iff.1 (lt_min_iff.1 hy.2).2).2
      have h3 := (lt_min_iff.1 (lt_min_iff.1 (neg_lt.1 hy.1)).2).1
      exact ⟨by linarith, by linarith⟩
    have hout : φ ((x + y : ℝ) : ℂ) ∉ L := fun h1 => hb _ hy' (hL h1)
    have h1 : Tendsto (fun w : ℂ => (x : ℂ) + w) (𝓝[halfDisk r] (y : ℂ)) (𝓝[H] ((x + y : ℝ) : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono hsh⟩
      have : ContinuousAt (fun w : ℂ => (x : ℂ) + w) y := by fun_prop
      have h4 := this.tendsto
      rw [← Complex.ofReal_add] at h4
      exact h4.mono_left nhdsWithin_le_nhds
    exact ((h.lim hy').comp h1).eventually (hLc.isClosed.isOpen_compl.mem_nhds hout)
  have key := N78_Myr.inherit_chart hD hDA hAH h0 h1 r0 r1 hin hchart hfD
  have hinv : Tendsto (fun y : ℂ => y - x) (𝓝[H] (x : ℂ)) (𝓝[H] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun y hy => ?_⟩
    · have : ContinuousAt (fun y : ℂ => y - x) x := by fun_prop
      have h2 := this.tendsto
      rw [sub_self] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    · show 0 < (y - x).im
      rw [Complex.sub_im, Complex.ofReal_im, sub_zero]; exact hy
  refine (key.comp hinv).congr fun u => ?_
  show g₁ (φ (x + (u - x))) - g₀ (φ (x + (u - x))) = _
  rw [add_sub_cancel]

variable {q : ℝ} {gY g : ℂ → ℝ} {Y : Curve} {K : Set ℂ} {M : HField}

/-- **The tie at the tip**, from the values at the tip of the head. -/
theorem tip_tie (hs : Y.Simple) (hstart : Y.run 0 ∉ half) (ho : IsOpen (H \ K)) (hend : ∃ z ∈ H \ K, pt z = Y.run 1)
    (htip : ∃ σ, 0 ≤ σ ∧ σ < 1 ∧ (∀ v ∈ Icc σ 1, Y.run v ∈ half) ∧ ∃ ψ b yl yr, Tip q gY Y σ ψ b yl yr)
    (h0 : Harmonic (H \ Y.finiteTrace) gY) (h1 : Harmonic (H \ (K ∪ Y.finiteTrace)) g)
    (r0 : Represents (regular hWin gY) (H \ Y.finiteTrace) gY) (r1 : Represents M (H \ (K ∪ Y.finiteTrace)) g)
    (hin : inheritsOn (H \ Y.finiteTrace) (H \ (K ∪ Y.finiteTrace)) (regular hWin gY) M)
    {F : SphereMap} (hF0 : F (pt 0) = Y.run 1) {z₀ : ℂ} (hz₀ : z₀ ∈ H \ (K ∪ Y.finiteTrace))
    (hF : Extended F half (pt '' connectedComponentIn (H \ (K ∪ Y.finiteTrace)) z₀)) :
    ∃ a : ℂ → ℝ, Lift H (localCoord F) a ∧ ∃ ε > (0 : ℝ), ∀ t ∈ Ioo 0 ε,
      Tendsto (fun u => g (localCoord F u) - chi q * a u) (𝓝[H] ((-t : ℝ) : ℂ)) (𝓝 (-lam q)) ∧
      Tendsto (fun u => g (localCoord F u) - chi q * a u) (𝓝[H] (t : ℂ)) (𝓝 (lam q)) := by
  have hYc : IsClosed Y.finiteTrace := ChartChoice.isClosed_finiteTrace _
  have hD : IsOpen (H \ (K ∪ Y.finiteTrace)) := by rw [← sdiff_sdiff]; exact ho.sdiff hYc
  have hDA : H \ (K ∪ Y.finiteTrace) ⊆ H \ Y.finiteTrace := sdiff_subset_sdiff_right subset_union_right
  have hcf := N43_5Fin.conf_of_ext hF
  set φ := localCoord F with hφ
  have hφD : MapsTo φ H (H \ (K ∪ Y.finiteTrace)) := fun u hu => connectedComponentIn_subset _ _ (hcf.2.mapsTo hu)
  have hV : IsComp (pt '' (H \ (K ∪ Y.finiteTrace))) (pt '' connectedComponentIn (H \ (K ∪ Y.finiteTrace)) z₀) := N43_5Fin.isComp_pt ⟨z₀, hz₀, rfl⟩
  have hpt : ∀ {u : ℂ} {w : ℂ}, F (pt u) = pt w → φ u = w := fun {u w} e => by show value (F (pt u)) = w; rw [e]; rfl
  have hFH : ∀ u ∈ H, F (pt u) = pt (φ u) := fun u hu => by
    obtain ⟨w, -, e⟩ := hF.1.2.2.1.mapsTo (⟨u, hu, rfl⟩ : pt u ∈ half)
    rw [hpt e.symm]; exact e.symm
  -- the boundary near zero lies in the head
  have hcr : Continuous fun x : ℝ => F (pt (x : ℂ)) :=
    hF.2.comp_continuous (OnePoint.continuous_coe.comp Complex.continuous_ofReal) fun x => N78_Myp.real_cl x
  obtain ⟨z₁, hz₁, ez₁⟩ := hend
  have hop : IsOpen (pt '' (H \ K)) := OnePoint.isOpenEmbedding_coe.isOpenMap _ ho
  have hev : ∀ᶠ x : ℝ in 𝓝 0, F (pt (x : ℂ)) ∈ pt '' (H \ K) :=
    hcr.continuousAt.eventually (hop.mem_nhds (by show F (pt ((0 : ℝ) : ℂ)) ∈ _; rw [Complex.ofReal_zero, hF0]; exact ⟨z₁, hz₁, ez₁⟩))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hbar : ∀ x ∈ Ioo (-ε) ε, F (pt (x : ℂ)) = pt (φ x) ∧ φ (x : ℂ) ∈ H \ K := fun x hx => by
    obtain ⟨w, hw, e⟩ := hball (y := x) (by rw [Real.dist_eq, sub_zero]; exact abs_lt.2 hx)
    rw [hpt e.symm]; exact ⟨e.symm, hw⟩
  have hbY : ∀ x ∈ Ioo (-ε) ε, φ (x : ℂ) ∈ Y.finiteTrace := fun x hx => by
    obtain ⟨e, hw⟩ := hbar x hx
    have h2 := N78_Myp.bdry (image_mono sdiff_subset) hV hF (N78_Myp.real_cl x) (N78_Myp.real_off x)
    by_contra h3
    refine h2 ?_
    show F (pt (x : ℂ)) ∈ _
    rw [e]
    exact ⟨_, ⟨hw.1, fun h4 => h4.elim hw.2 h3⟩, rfl⟩
  have hMp : Mp φ (-ε) ε := by
    refine ⟨hcf.1, hcf.2.injOn, OnePoint.isOpenEmbedding_coe.isEmbedding.continuousOn_iff.2 ?_⟩
    have hsub : ∀ u ∈ H ∪ (fun x : ℝ => (x : ℂ)) '' Ioo (-ε) ε, pt u ∈ closure half ∧ F (pt u) = pt (φ u) := by
      rintro u (hu | ⟨x, hx, rfl⟩)
      · exact ⟨subset_closure ⟨u, hu, rfl⟩, hFH u hu⟩
      · exact ⟨N78_Myp.real_cl x, (hbar x hx).1⟩
    exact (hF.2.comp OnePoint.continuous_coe.continuousOn fun u hu => (hsub u hu).1).congr fun u hu => (hsub u hu).2.symm
  obtain ⟨a, la⟩ := lift_H hMp.diff hMp.inj
  obtain ⟨σ, s0, s1, hup, ψ, b, yl, yr, hT⟩ := htip
  have m0 : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
  have hp : pt (φ (0 : ℝ)) = Y.run 1 := by rw [← (hbar 0 m0).1, Complex.ofReal_zero, hF0]
  obtain ⟨n, δ, hδ, v1, v2⟩ := tip_near hs hstart s0 s1 hup hT la m0 hMp (fun u hu => hDA (hφD hu)) hp fun x hx => .inl (hbY x hx)
  have hl : ∀ x ∈ Ioo (-ε) ε, Tendsto (fun u => g (φ u) - gY (φ u)) (𝓝[H] (x : ℂ)) (𝓝 0) := fun x hx =>
    bank_lim hMp hD hDA sdiff_subset (fun u hu => hDA (hφD hu)) (fun x hx h3 => h3.2 (hbY x hx)) hx (eventually_mem_nhdsWithin.mono hφD) h0 h1 r0 r1 hin
  have hval : ∀ x ∈ Ioo (-ε) ε, ∀ v, Tendsto (fun u => gY (φ u) - chi q * a u) (𝓝[H] (x : ℂ)) (𝓝 (v - chi q * (2 * π * n))) →
      Tendsto (fun u => g (φ u) - chi q * (a u + 2 * π * ((-n : ℤ) : ℝ))) (𝓝[H] (x : ℂ)) (𝓝 v) := fun x hx v hv => by
    have h2 := ((hl x hx).add hv).add_const (chi q * (2 * π * n))
    rw [zero_add, sub_add_cancel] at h2
    refine h2.congr fun u => ?_
    push_cast; ring
  refine ⟨_, lift_add_int la (-n), min ε δ, lt_min hε hδ, fun t ht => ?_⟩
  have t1 := ht.2.trans_le (min_le_left _ _)
  have t2 := ht.2.trans_le (min_le_right _ _)
  exact ⟨hval (-t) ⟨by linarith, by linarith [ht.1]⟩ _ (v1 (-t) ⟨by linarith, by linarith [ht.1]⟩),
    hval t ⟨by linarith [ht.1], t1⟩ _ (v2 t ⟨ht.1, by linarith⟩)⟩

end IGBlueprint.Lib.N78_Myy
