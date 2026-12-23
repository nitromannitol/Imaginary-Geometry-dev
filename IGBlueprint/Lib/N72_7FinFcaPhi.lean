import IGBlueprint.Lib.N14_1FinTrcPokMon
import IGBlueprint.Lib.N72_6FinWlkJnt
import IGBlueprint.Lib.N72_7FinFotDefs

/-!
# Node 72.7, `CarryStepH`: the chart at the foot

`cht_ivl`: a chart of the half-plane which takes an interval of the line to the line is increasing there. `cht_near`: it covers the half-plane near an inner point of the interval.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N72_7Fin.Fca

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N14_1FinTrc IGBlueprint.Lib.N14_1FinTrcFwd
open IGBlueprint.Lib.N9_3Fin (Cht)
open QuantumZipper (H)

variable {φ : SphereMap}

/-- **On an interval which goes to the line the chart is increasing.** -/
theorem cht_ivl (h : Cht φ) {L R : ℝ} (h1 : ∀ x ∈ Ioo L R, ∃ r, φ (realPt x) = realPt r) :
    ∃ p : ℝ → ℝ, ContinuousOn p (Ioo L R) ∧ StrictMonoOn p (Ioo L R) ∧ ∀ x ∈ Ioo L R, φ (realPt x) = realPt (p x) := by
  have hlim : ∀ x : ℝ, ∀ r : ℝ, φ (realPt x) = realPt r → Tendsto (localCoord φ) (𝓝[H] (x : ℂ)) (𝓝 (r : ℂ)) := fun x r e => by
    have h2 : Tendsto (fun z : ℂ => φ (pt z)) (𝓝[H] (x : ℂ)) (𝓝 (φ (realPt x))) :=
      (h.cont _ (real_closed x)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨(OnePoint.continuous_coe.tendsto _).mono_left nhdsWithin_le_nhds,
        by filter_upwards [self_mem_nhdsWithin] with z hz using subset_closure ⟨z, hz, rfl⟩⟩)
    rw [e] at h2
    exact (N4_5.continuousAt_value (OnePoint.coe_ne_infty _)).tendsto.comp h2
  have hal : N48_2Fin.Along (localCoord φ) (Ioo L R) := by
    refine ⟨h.diff, h.injH, h.mapsH, fun x hx => ?_, fun x hx h2 => ?_⟩
    · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_Ioo x hx
      have hsh : ∀ {w : ℂ}, w ∈ halfDisk r → w + (x : ℂ) ∈ H := fun hw => N43_5Fin.shift_mem hw.1 x
      refine ⟨r, hr, hr, h.diff.comp (differentiableOn_id.add_const _) fun w hw => hsh hw,
        fun w hw v hv e => add_right_cancel (h.injH (hsh hw) (hsh hv) e), fun w hw => h.mapsH (hsh hw), fun y hy K hC hCc => ?_⟩
      have hy' : y + x ∈ Ioo L R := hball (by rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_right, abs_lt]; exact hy)
      obtain ⟨r', hr'⟩ := h1 _ hy'
      have h3 : Tendsto (fun w : ℂ => w + (x : ℂ)) (𝓝[halfDisk r] (y : ℂ)) (𝓝[H] ((y + x : ℝ) : ℂ)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, by filter_upwards [self_mem_nhdsWithin] with w hw using hsh hw⟩
        have h2 : Continuous fun w : ℂ => w + (x : ℂ) := by fun_prop
        rw [Complex.ofReal_add]
        exact (h2.tendsto _).mono_left nhdsWithin_le_nhds
      refine ((hlim _ r' hr').comp h3).eventually (hCc.isClosed.isOpen_compl.mem_nhds fun h4 => ?_)
      have h5 : (0 : ℝ) < (r' : ℂ).im := hC h4
      rw [Complex.ofReal_im] at h5; exact lt_irrefl _ h5
    · have := N43_5Fin.Two.neBot x
      obtain ⟨r, hr⟩ := h1 x hx
      exact not_tendsto_nhds_of_tendsto_atTop h2 _ (hlim x r hr).norm
  obtain ⟨p, α, -, hpc, hpm, hp⟩ := N48_2Fin.exists_ivl hal
  refine ⟨p, hpc, hpm, fun x hx => ?_⟩
  have := N43_5Fin.Two.neBot x
  obtain ⟨r, hr⟩ := h1 x hx
  have h2 := tendsto_nhds_unique (hlim x r hr) ((hp x hx).1.mono_right nhdsWithin_le_nhds)
  rw [hr]; exact congrArg pt h2

theorem closed_half : IsCompact (closure half : Set Sph) := isClosed_closure.isCompact

/-- **Near an inner point of the interval the image is all of the half-plane.** -/
theorem cht_near (h : Cht φ) {L R x r : ℝ} (h1 : ∀ x ∈ Ioo L R, ∃ r, φ (realPt x) = realPt r) (hx : x ∈ Ioo L R) (hr : φ (realPt x) = realPt r) :
    ∃ δ > 0, ∀ z ∈ ball (r : ℂ) δ, z ∈ H → pt z ∈ φ '' half := by
  obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.1 isOpen_Ioo x hx
  set K : Set Sph := closure half ∩ (pt '' ball (x : ℂ) η)ᶜ with hK
  have hKc : IsCompact K := closed_half.inter_right (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball).isClosed_compl
  have hφK : IsClosed (φ '' K) := (hKc.image_of_continuousOn (h.cont.mono inter_subset_left)).isClosed
  have hn : realPt r ∉ φ '' K := by
    rintro ⟨y, hy, e⟩
    rw [← hr] at e
    exact hy.2 (h.inj hy.1 (real_closed x) e ▸ ⟨(x : ℂ), mem_ball_self hη, rfl⟩)
  obtain ⟨δ, hδ, h2⟩ := Metric.isOpen_iff.1 (hφK.isOpen_compl.preimage OnePoint.continuous_coe) (r : ℂ) hn
  refine ⟨δ, hδ, ?_⟩
  set M : Set ℂ := ball (r : ℂ) δ ∩ H with hM
  have hMc : IsPreconnected M := ((convex_ball _ _).inter N72_6Fin.conv_H).isPreconnected
  have hA : IsOpen (pt ⁻¹' (φ '' half)) := h.isOpen_image.preimage OnePoint.continuous_coe
  have hB : IsOpen (pt ⁻¹' (φ '' closure half)ᶜ) := (closed_half.image_of_continuousOn h.cont).isClosed.isOpen_compl.preimage OnePoint.continuous_coe
  have hcov : M ⊆ pt ⁻¹' (φ '' half) ∪ pt ⁻¹' (φ '' closure half)ᶜ := fun z hz => by
    by_cases hc : pt z ∈ φ '' closure half
    · left
      obtain ⟨y, hy, e⟩ := hc
      by_cases hyK : y ∈ K
      · exact absurd ⟨y, hyK, e⟩ (h2 hz.1)
      · obtain ⟨w, hw, rfl⟩ : y ∈ pt '' ball (x : ℂ) η := by by_contra hh; exact hyK ⟨hy, hh⟩
        by_cases hwH : w ∈ H
        · exact ⟨pt w, ⟨w, hwH, rfl⟩, e⟩
        · exfalso
          have hwi : w.im = 0 := le_antisymm (not_lt.1 hwH) (N27_4Fin.closure_half_im' hy)
          have ew : w = ((w.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [hwi])
          rw [ew] at hw e
          have hwb : w.re ∈ Ioo L R := hball (by rwa [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, ← dist_eq_norm] at hw)
          obtain ⟨r', hr'⟩ := h1 _ hwb
          have e2 : pt (r' : ℂ) = pt z := hr'.symm.trans e
          have h3 : (0 : ℝ) < z.im := hz.2
          rw [← OnePoint.coe_injective e2, Complex.ofReal_im] at h3
          exact lt_irrefl _ h3
    · exact Or.inr hc
  have hmeet : (M ∩ pt ⁻¹' (φ '' half)).Nonempty := by
    have c1 : realPt r ∈ closure (φ '' half) := hr ▸ h.cont.image_closure ⟨_, real_closed x, rfl⟩
    obtain ⟨y, ⟨w, hw, rfl⟩, hy⟩ := _root_.mem_closure_iff.1 c1 (pt '' ball (r : ℂ) δ) (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball) ⟨(r : ℂ), mem_ball_self hδ, rfl⟩
    obtain ⟨w', hw', e⟩ := h.up.image_subset hy
    rw [← OnePoint.coe_injective (e : pt w' = pt w)] at hw hy
    exact ⟨w', ⟨hw, hw'⟩, hy⟩
  intro z hz hzH
  exact hMc.subset_left_of_subset_union hA hB (disjoint_left.2 fun y h3 h4 => h4 (image_mono subset_closure h3)) hcov hmeet ⟨hz, hzH⟩

variable {p : ConeProfile} {x : DiskPair} {d : ConeCollision} {g : HField} {a : ℂ → ℝ} {V : Window} {O : Region} {q v₀ v₁ σ₀ σ₁ : ℝ}

theorem near_cht (h : Fot.Near p x d g φ a V O q v₀ v₁ σ₀ σ₁) : Cht φ := by
  have hu : MapsTo φ half half := fun y hy => h.sub ⟨y, hy, rfl⟩
  refine ⟨h.ext.2, h.inj, hu, fun z hz => ?_⟩
  refine (h.ext.1.2.2.2.2 z ⟨z, hz, rfl⟩ fun e => ?_).differentiableWithinAt
  obtain ⟨w, -, hw⟩ := hu (show pt z ∈ half from ⟨z, hz, rfl⟩)
  rw [e] at hw
  exact OnePoint.coe_ne_infty w hw

/-- **The line at the foot.** -/
theorem near_line (h : Fot.Near p x d g φ a V O q v₀ v₁ σ₀ σ₁) : ∃ ε > 0, ∃ P : ℝ → ℝ, ContinuousOn P (Ioo (q - ε) (q + ε)) ∧ StrictMonoOn P (Ioo (q - ε) (q + ε)) ∧ P q = d.foot ∧
    ∀ y ∈ Ioo (q - ε) (q + ε), φ (realPt y) = realPt (P y) ∧ P y ∈ Ioo (-1 : ℝ) 0 := by
  obtain ⟨ε, hε, h1⟩ := h.line
  obtain ⟨P, h2, h3, h4⟩ := cht_ivl (near_cht h) (L := q - ε) (R := q + ε) fun y hy => by
    obtain ⟨r, -, e⟩ := h1 y (Ioo_subset_Icc_self hy); exact ⟨r, e.symm⟩
  refine ⟨ε, hε, P, h2, h3, (realPt_inj ((h4 q ⟨by linarith, by linarith⟩).symm.trans h.foot)), fun y hy => ⟨h4 y hy, ?_⟩⟩
  obtain ⟨r, hr, e⟩ := h1 y (Ioo_subset_Icc_self hy)
  rwa [← realPt_inj (e.trans (h4 y hy))]

end IGBlueprint.Lib.N72_7Fin.Fca
