import IGBlueprint.Lib.PrintedRayNamedAux
/-!
# IG IV: one integer for the line and for the ray of its arc

The logarithms of `(w - b) / w` of the line and of the ray of an arc of it differ by the logarithm from the
start of the arc; and a continuous real function which is a multiple of `2π` on a dense set is one multiple
of `2π` there.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped Real NNReal

namespace IGBlueprint.PrintedP5
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N24_3Fin
open IGBlueprint.Lib.N21_3 (puncDisc)

theorem isPreconnected_ext {K : Set ℂ} (hK : Hull K) : IsPreconnected (ext K) := by
  rw [← hK.F_image]
  refine isPreconnected_punc.image _ (hK.F_cont.mono fun z hz => ?_)
  exact ⟨mem_closedBall_zero_iff.2 (mem_punc.1 hz).1.le, (mem_punc.1 hz).2⟩

theorem ext_mem_cocompact {K : Set ℂ} (hK : Hull K) : ext K ∈ cocompact ℂ := by
  have ho : IsOpen (unboundedComp K) := hK.spec.1.1.2.1.1
  have hp : (OnePoint.infty : Sph) ∈ unboundedComp K := by
    refine mem_connectedComponentIn ?_
    rintro ⟨z, -, hz⟩
    exact OnePoint.coe_ne_infty z hz
  have h := ((OnePoint.isOpen_iff_of_mem hp).1 ho).2
  have h2 := h.compl_mem_cocompact
  rwa [compl_compl] at h2

/-- A translate of the exterior of a larger set lies in the exterior of the smaller one. -/
theorem sub_mem_ext {K L : Set ℂ} {c : ℂ} (hsub : ∀ k ∈ L, k + c ∈ K) {w : ℂ} (hw : w ∈ ext K) :
    w - c ∈ ext L := by
  set h : Sph ≃ₜ Sph := (Homeomorph.addRight (-c)).onePointCongr with hh
  have hpt : ∀ z : ℂ, h (pt z) = pt (z - c) := by
    intro z
    show pt (z + -c) = pt (z - c)
    rw [← sub_eq_add_neg]
  have hpole : h pole = pole := rfl
  have h1 : h '' unboundedComp K ⊆ unboundedComp L := by
    refine IsPreconnected.subset_connectedComponentIn ?_ ?_ ?_
    · exact isPreconnected_connectedComponentIn.image _ h.continuous.continuousOn
    · refine ⟨pole, mem_connectedComponentIn ?_, hpole⟩
      rintro ⟨z, -, hz⟩
      exact OnePoint.coe_ne_infty z hz
    · rintro p ⟨y, hy, rfl⟩ ⟨k, hk, hky⟩
      have hyc : y ∈ (pt '' K)ᶜ := connectedComponentIn_subset _ _ hy
      refine hyc ⟨k + c, hsub k hk, ?_⟩
      refine h.injective ?_
      rw [hpt, add_sub_cancel_right]
      exact hky
  have h2 := h1 (mem_image_of_mem h hw)
  rwa [hpt] at h2

/-- **The logarithm from a later point of the arc is the logarithm from its start, followed by the logarithm
of the ray of the arc.** Here `c` is the starting point of the ray of the arc in the coordinates of the line. -/
theorem line_log_add {e E : PlaneRay} {T T' u u' : ℝ} (hg : e.geometricTo T) (hu : u ≤ T)
    (hE : E.geometricTo T') (hu' : u' ≤ T') {b c : ℂ} (hb : b ∈ e.trace u) (hc : c ∈ e.trace u)
    (hsub : ∀ k ∈ E.trace u', k + c ∈ e.trace u) (hbE : b - c ∈ E.trace u') :
    ∀ w ∈ e.exterior u, w - c ∈ E.exterior u' ∧
      lineLog (e.trace u) b w = lineLog (e.trace u) c w + lineLog (E.trace u') (b - c) (w - c) := by
  have hK : Hull (e.trace u) := hull_trace hg hu
  obtain ⟨d1, l1, x1⟩ := lineLog_spec hg hu (b := b) hb
  obtain ⟨d2, l2, x2⟩ := lineLog_spec hg hu (b := c) hc
  obtain ⟨d3, l3, x3⟩ := lineLog_spec hE hu' (b := b - c) hbE
  set L1 := lineLog (e.trace u) b
  set L2 := lineLog (e.trace u) c
  set L3 := lineLog (E.trace u') (b - c)
  have hm : ∀ w ∈ e.exterior u, w - c ∈ E.exterior u' := fun w hw =>
    sub_mem_ext (K := e.trace u) (L := E.trace u') hsub hw
  set M : ℂ → ℂ := fun w => L1 w - L2 w - L3 (w - c) with hM
  have hMc : ContinuousOn M (e.exterior u) :=
    (d1.continuousOn.sub d2.continuousOn).sub
      (d3.continuousOn.comp (continuousOn_id.sub continuousOn_const) hm)
  have hM1 : ∀ w ∈ e.exterior u, Complex.exp (M w) = 1 := by
    intro w hw
    have hout : w ∉ e.trace u := Hull.ext_disjoint hw
    have hw0 : w ≠ 0 := fun h => hout (h ▸ hK.zero)
    have hwb : w - b ≠ 0 := sub_ne_zero.2 fun h => hout (h ▸ hb)
    have hwc : w - c ≠ 0 := sub_ne_zero.2 fun h => hout (h ▸ hc)
    simp only [hM]
    rw [Complex.exp_sub, Complex.exp_sub, x1 w hw, x2 w hw, x3 _ (hm w hw),
      sub_sub_sub_cancel_right]
    field_simp
  intro w hw
  refine ⟨hm w hw, ?_⟩
  have hMl : Tendsto M (cocompact ℂ) (𝓝 0) := by
    have hsh : Tendsto (fun w : ℂ => w - c) (cocompact ℂ) (cocompact ℂ) := by
      have := (Homeomorph.addRight (-c)).isClosedEmbedding.tendsto_cocompact
      simpa [sub_eq_add_neg] using this
    have h := (l1.sub l2).sub (l3.comp hsh)
    rw [sub_zero, sub_zero] at h
    exact h
  have h1 : M =ᶠ[cocompact ℂ] fun _ => M w := by
    filter_upwards [ext_mem_cocompact hK] with x hx
    exact const_of_exp_eq_one (isPreconnected_ext hK) hMc hM1 hx hw
  have h0 : M w = 0 := tendsto_nhds_unique (tendsto_const_nhds.congr' h1.symm) hMl
  simp only [hM] at h0
  linear_combination h0

/-- A continuous function which is an integer multiple of `2π` on a dense set of an open interval is one
such multiple on that set. -/
theorem one_integer {s r : ℝ} {Φ : ℝ → ℝ} (hΦ : ContinuousOn Φ (Ioo s r)) {S : Set ℝ} (hS : S ⊆ Ioo s r)
    (hd : Ioo s r ⊆ closure S) (hv : ∀ x ∈ S, ∃ m : ℤ, Φ x = 2 * π * m) :
    ∃ n : ℤ, ∀ x ∈ S, Φ x = 2 * π * n := by
  rcases S.eq_empty_or_nonempty with h | ⟨x0, hx0⟩
  · exact ⟨0, fun x hx => absurd hx (by simp [h])⟩
  set ψ : ℝ → ℝ := fun x => Φ x / (2 * π) with hψ
  have h2 : (2 : ℝ) * π ≠ 0 := by positivity
  have hψc : ContinuousOn ψ (Ioo s r) := hΦ.div_const _
  have hint : ∀ x ∈ Ioo s r, ψ x ∈ range (Int.cast : ℤ → ℝ) := by
    intro x hx
    have h1 : ContinuousWithinAt ψ S x := (hψc x hx).mono hS
    have h3 := h1.mem_closure_image (hd hx)
    refine Int.isClosedEmbedding_coe_real.isClosed_range.closure_subset_iff.2 ?_ h3
    rintro y ⟨z, hz, rfl⟩
    obtain ⟨m, hm⟩ := hv z hz
    refine ⟨m, ?_⟩
    simp only [hψ, hm]
    field_simp
  have hpre : IsPreconnected (ψ '' Ioo s r) := isPreconnected_Ioo.image _ hψc
  obtain ⟨n, hn⟩ := hint x0 (hS hx0)
  refine ⟨n, fun x hx => ?_⟩
  obtain ⟨m, hm⟩ := hint x (hS hx)
  have hmn : m = n := by
    by_contra hne
    have key : ∀ i j : ℤ, i < j → (i : ℝ) ∈ ψ '' Ioo s r → (j : ℝ) ∈ ψ '' Ioo s r → False := by
      intro i j hij hi hj
      have hij' : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
      have hmem : (i : ℝ) + 1 / 2 ∈ ψ '' Ioo s r :=
        hpre.ordConnected.out hi hj ⟨by linarith, by linarith⟩
      obtain ⟨y, hy, hyv⟩ := hmem
      obtain ⟨k, hk⟩ := hint y hy
      rw [hyv] at hk
      have h4 : (2 * k : ℤ) = 2 * i + 1 := by
        have : (2 : ℝ) * k = 2 * i + 1 := by linarith
        exact_mod_cast this
      omega
    have hm' : (m : ℝ) ∈ ψ '' Ioo s r := ⟨x, hS hx, hm.symm⟩
    have hn' : (n : ℝ) ∈ ψ '' Ioo s r := ⟨x0, hS hx0, hn.symm⟩
    rcases lt_or_gt_of_ne hne with h | h
    · exact key m n h hm' hn'
    · exact key n m h hn' hm'
  have h5 : ψ x = n := by rw [← hm, hmn]
  simp only [hψ] at h5
  rw [div_eq_iff h2] at h5
  linear_combination h5

end IGBlueprint.PrintedP5
