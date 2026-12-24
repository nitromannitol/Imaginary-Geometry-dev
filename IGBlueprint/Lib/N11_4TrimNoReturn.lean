import IGBlueprint.Lib.N11_4Modulus
import IGBlueprint.Lib.N14_1FinTrcInnDom

/-!
# Node 11.4: a side of the line of a chart does not come back across an outside continuum

The half circle from `u` to `v` is mapped by the chart to a loop through `a (realPt u)`. The loop and
the complement of the image region meet in that point only, so Janiszewski's theorem on the sphere
shows that the loop alone separates the two sides of the half circle. A continuum outside the image
region which joins `a (realPt w)` to `a pole` and misses `a (realPt u)` would connect them.
-/

set_option autoImplicit false

noncomputable section

namespace IGBlueprint.Lib.N11_4

open Set Filter Topology Metric IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N11_4F.Room

/-- A continuous injective map of the half plane into the sphere sends open sets to open sets. -/
theorem chart_isOpen_image {a : SphereMap} (hc : ContinuousOn a half) (hi : InjOn a half)
    {S : Set Sph} (hS : IsOpen S) (hSh : S ⊆ half) : IsOpen (a '' S) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨s, hs, rfl⟩
  obtain ⟨z, hz, rfl⟩ := hSh hs
  have hz0 : 0 < z.im := hz
  have hU : IsOpen (H ∩ pt ⁻¹' S) :=
    QuantumZipper.isOpen_H.inter (hS.preimage OnePoint.continuous_coe)
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 hU z ⟨hz, hs⟩
  have hin : ∀ w ∈ ball z r, pt w ∈ half := fun w hw => ⟨w, (hb hw).1, rfl⟩
  let z' : ℂ := z + (2 * r : ℝ) * Complex.I
  have hz' : z' ∈ H := by
    show 0 < z'.im
    simp [z']
    linarith
  have hfar : z' ∉ ball z r := by
    intro h
    rw [mem_ball_iff_norm, show z' - z = (2 * r : ℝ) * Complex.I by simp [z'], norm_mul,
      Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)] at h
    linarith
  obtain ⟨M, hM⟩ : ∃ M : Sph ≃ₜ Sph, M (a (pt z')) = pole := by
    rcases eq_or_ne (a (pt z')) pole with h | h
    · exact ⟨Homeomorph.refl _, h⟩
    · obtain ⟨q, hq⟩ := OnePoint.ne_infty_iff_exists.1 h
      exact ⟨sendHomeo q, hq ▸ sendHomeo_pt q⟩
  have hfin : ∀ w ∈ ball z r, M (a (pt w)) ≠ pole := by
    intro w hw h
    have e : a (pt w) = a (pt z') := M.injective (h.trans hM.symm)
    exact hfar (OnePoint.coe_injective (hi (hin w hw) ⟨z', hz', rfl⟩ e) ▸ hw)
  have hex : ∀ w ∈ ball z r, ∃ t : ℂ, pt t = M (a (pt w)) := fun w hw =>
    OnePoint.ne_infty_iff_exists.1 (hfin w hw)
  choose! f hf using hex
  have hfc : ContinuousOn f (ball z r) := by
    refine (OnePoint.isOpenEmbedding_coe (X := ℂ)).isInducing.continuousOn_iff.2 ?_
    refine ContinuousOn.congr ?_ (fun w hw => hf w hw)
    exact M.continuous.comp_continuousOn
      (hc.comp OnePoint.continuous_coe.continuousOn fun w hw => hin w hw)
  have hfi : InjOn f (ball z r) := by
    intro v hv w hw e
    have h1 : M (a (pt v)) = M (a (pt w)) := by rw [← hf v hv, ← hf w hw, e]
    exact OnePoint.coe_injective (hi (hin v hv) (hin w hw) (M.injective h1))
  have hO : IsOpen (M ⁻¹' (pt '' (f '' ball z r))) :=
    (OnePoint.isOpenMap_coe _
      (N14_1FinTrcInn.open_image isOpen_ball hfc hfi)).preimage M.continuous
  refine mem_of_superset (hO.mem_nhds ?_) ?_
  · exact ⟨f z, ⟨z, mem_ball_self hr, rfl⟩, hf z (mem_ball_self hr)⟩
  · rintro y ⟨_, ⟨w, hw, rfl⟩, e⟩
    exact ⟨pt w, (hb hw).2, M.injective ((hf w hw).symm.trans e)⟩

/-- A side of the line of a chart does not come back to a point across a point of an outside continuum which reaches the far end.
(The half circle from `u` to `v` closes up to a Jordan curve through `a (realPt u)`; it separates `a (realPt w)` from `a pole`.) -/
theorem chart_no_return {a : SphereMap} {V : Region} (ha : Extended a half V) {u w v : ℝ} (huw : u < w) (hwv : w < v)
    (huv : a (realPt u) = a (realPt v)) {A : Set Sph} (hA : IsPreconnected A) (hAV : Disjoint A V)
    (hwA : a (realPt w) ∈ A) (hpA : a pole ∈ A) (h0 : a (realPt u) ∉ A) : False := by
  have hbij : BijOn a half V := ha.1.2.2.1
  have hac : ContinuousOn a half := ha.1.2.2.2.1
  have hopen : ∀ S : Set Sph, IsOpen S → S ⊆ half → IsOpen (a '' S) := fun S hS hSh =>
    chart_isOpen_image hac hbij.injOn hS hSh
  let c : ℝ := (u + v) / 2
  let r : ℝ := (v - u) / 2
  have hr : 0 < r := by simp only [r]; linarith
  have hcl : ∀ z : ℂ, 0 ≤ z.im → pt z ∈ closure half := by
    intro z hz
    refine image_closure_subset_closure_image OnePoint.continuous_coe ⟨z, ?_, rfl⟩
    rw [show H = {z : ℂ | 0 < z.im} from rfl, Complex.closure_setOfPred_lt_im]
    exact hz
  let G : Set ℂ := sphere (c : ℂ) r ∩ {z | 0 ≤ z.im}
  have hGc : IsCompact G :=
    (isCompact_sphere _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)
  let L : Set Sph := a '' (pt '' G)
  have hGcl : pt '' G ⊆ closure half := by
    rintro _ ⟨z, hz, rfl⟩
    exact hcl z hz.2
  have hLc : IsClosed L :=
    ((hGc.image OnePoint.continuous_coe).image_of_continuousOn (ha.2.mono hGcl)).isClosed
  -- a boundary value of the chart is not a value
  have hbd : ∀ x ∈ closure half, x ∉ half → a x ∉ (V : Set Sph) := by
    intro x hx hxh hV
    obtain ⟨y, hy, hyx⟩ := hbij.surjOn hV
    have hne : x ≠ y := fun e => hxh (e ▸ hy)
    obtain ⟨N, M, oN, oM, mN, mM, hd⟩ := t2_separation hne
    have h1 := (hopen (half ∩ M) (half_open.inter oM) inter_subset_left).mem_nhds
      ⟨y, ⟨hy, mM⟩, hyx⟩
    have h2 : ∀ᶠ p in 𝓝[closure half] x, a p ∈ a '' (half ∩ M) := ha.2 x hx h1
    have h3 : ∃ᶠ p in 𝓝 x, p ∈ half := mem_closure_iff_frequently.1 hx
    obtain ⟨p, hp, hp1, hp2⟩ :=
      (h3.and_eventually ((eventually_nhdsWithin_iff.1 h2).and (oN.mem_nhds mN))).exists
    obtain ⟨p', hp', e⟩ := hp1 (subset_closure hp)
    have e2 : p' = p := hbij.injOn hp'.1 hp e
    exact hd.le_bot ⟨hp2, e2 ▸ hp'.2⟩
  have hGcase : ∀ z ∈ G, (pt z ∈ half ∧ a (pt z) ∈ (V : Set Sph)) ∨
      (a (pt z) = a (realPt u) ∧ a (pt z) ∉ (V : Set Sph)) := by
    intro z hz
    have hzn : ‖z - (c : ℂ)‖ = r := by
      have := hz.1
      rwa [mem_sphere_iff_norm] at this
    rcases lt_or_eq_of_le (show 0 ≤ z.im from hz.2) with h | h
    · have hh : pt z ∈ half := ⟨z, h, rfl⟩
      exact Or.inl ⟨hh, hbij.mapsTo hh⟩
    · right
      have hzre : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [← h])
      have habs : |z.re - c| = r := by
        rw [hzre, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hzn
        exact hzn
      have he : z.re = u ∨ z.re = v := by
        rcases (abs_eq hr.le).1 habs with h' | h'
        · right; simp only [c, r] at h'; linarith
        · left; simp only [c, r] at h'; linarith
      have hau : a (pt z) = a (realPt u) := by
        rcases he with h' | h'
        · rw [hzre, h']; rfl
        · rw [hzre, h', huv]; rfl
      refine ⟨hau, hbd (pt z) (hcl z hz.2) ?_⟩
      rintro ⟨t, ht, e⟩
      have : 0 < z.im := OnePoint.coe_injective e ▸ ht
      linarith
  have hAL : A ⊆ Lᶜ := by
    rintro p hp ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    rcases hGcase z hz with ⟨-, h⟩ | ⟨h, -⟩
    · exact Set.disjoint_left.1 hAV hp h
    · exact h0 (h ▸ hp)
  have hLV : IsPreconnected (L ∩ (V : Set Sph)ᶜ) := by
    refine Set.Subsingleton.isPreconnected (subsingleton_of_subset_singleton (a := a (realPt u)) ?_)
    rintro p ⟨⟨_, ⟨z, hz, rfl⟩, rfl⟩, hV⟩
    rcases hGcase z hz with ⟨-, h⟩ | ⟨h, -⟩
    · exact (hV h).elim
    · exact h
  -- the base point
  let z₀ : ℂ := c + (2 * r : ℝ) * Complex.I
  have hz₀ : pt z₀ ∈ half := ⟨z₀, show 0 < z₀.im by simp [z₀]; linarith, rfl⟩
  have hz₀n : ‖z₀ - (c : ℂ)‖ = 2 * r := by
    rw [show z₀ - (c : ℂ) = (2 * r : ℝ) * Complex.I by simp [z₀], norm_mul, Complex.norm_I,
      mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  let q : Sph := a (pt z₀)
  have hqV : q ∈ (V : Set Sph) := hbij.mapsTo hz₀
  have hqL : q ∉ L := by
    rintro ⟨_, ⟨z, hz, rfl⟩, e⟩
    rcases hGcase z hz with ⟨h, -⟩ | ⟨-, h⟩
    · have := OnePoint.coe_injective (hbij.injOn h hz₀ e)
      have h1 := hz.1
      rw [this, mem_sphere_iff_norm, hz₀n] at h1
      linarith
    · exact h (e ▸ hqV)
  obtain ⟨M, hM⟩ : ∃ M : Sph ≃ₜ Sph, M q = pole := by
    rcases eq_or_ne q pole with h | h
    · exact ⟨Homeomorph.refl _, h⟩
    · obtain ⟨t, ht⟩ := OnePoint.ne_infty_iff_exists.1 h
      exact ⟨sendHomeo t, ht ▸ sendHomeo_pt t⟩
  -- the component of the outside of the loop which holds `A`
  let C : Set Sph := connectedComponentIn Lᶜ (a (realPt w))
  have hCo : IsOpen C := hLc.isOpen_compl.connectedComponentIn
  have hwC : a (realPt w) ∈ C := mem_connectedComponentIn (hAL hwA)
  have hAC : A ⊆ C := hA.subset_connectedComponentIn hwA hAL
  -- a point inside the half circle
  obtain ⟨n, hnH, hnr, hnC⟩ : ∃ n : ℂ, n ∈ H ∧ ‖n - (c : ℂ)‖ < r ∧ a (pt n) ∈ C := by
    let γ : ℝ → ℂ := fun t => w + t * Complex.I
    have hγ : Tendsto γ (𝓝[>] 0) (𝓝 (w : ℂ)) := by
      have : Continuous γ := by fun_prop
      have h := this.tendsto 0
      simp only [γ, Complex.ofReal_zero, zero_mul, add_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, γ t ∈ H := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      show 0 < (γ t).im
      simpa [γ] using ht
    have hwb : pt (w : ℂ) ∈ closure half := hcl _ (by simp)
    have ht : Tendsto (fun t => pt (γ t)) (𝓝[>] 0) (𝓝[closure half] (pt (w : ℂ))) :=
      tendsto_nhdsWithin_iff.2 ⟨(OnePoint.continuous_coe.tendsto _).comp hγ,
        hpos.mono fun t h => subset_closure ⟨_, h, rfl⟩⟩
    have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), a (pt (γ t)) ∈ C :=
      (Tendsto.comp (ha.2 _ hwb) ht).eventually (hCo.mem_nhds hwC)
    have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), γ t ∈ ball (c : ℂ) r := by
      refine hγ.eventually (isOpen_ball.mem_nhds ?_)
      rw [mem_ball_iff_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      constructor <;> simp only [c, r] <;> linarith
    obtain ⟨t, ⟨h3, h4⟩, h5⟩ := ((hpos.and h1).and h2).exists
    exact ⟨γ t, h3, mem_ball_iff_norm.1 h5, h4⟩
  -- a point outside the half circle
  obtain ⟨m, hmH, hmr, hmC⟩ : ∃ m : ℂ, m ∈ H ∧ r < ‖m - (c : ℂ)‖ ∧ a (pt m) ∈ C := by
    let γ : ℝ → ℂ := fun t => c + t * Complex.I
    have hγn : ∀ t : ℝ, 0 < t → ‖γ t - (c : ℂ)‖ = t := by
      intro t ht
      simp [γ, abs_of_pos ht]
    have hγ : Tendsto γ atTop (cocompact ℂ) := by
      rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
      refine tendsto_atTop_mono' atTop ?_ tendsto_id
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have := Complex.abs_im_le_norm (γ t)
      simpa [γ, abs_of_pos ht] using this
    have hpos : ∀ᶠ t : ℝ in atTop, γ t ∈ H := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      show 0 < (γ t).im
      simpa [γ] using ht
    have hp : Tendsto (fun t => pt (γ t)) atTop (𝓝 pole) := by
      refine Tendsto.comp ?_ hγ
      rw [← coclosedCompact_eq_cocompact]
      exact OnePoint.tendsto_coe_infty
    have hpb : pole ∈ closure half :=
      mem_closure_of_tendsto hp (hpos.mono fun t h => ⟨_, h, rfl⟩)
    have ht : Tendsto (fun t => pt (γ t)) atTop (𝓝[closure half] pole) :=
      tendsto_nhdsWithin_iff.2 ⟨hp, hpos.mono fun t h => subset_closure ⟨_, h, rfl⟩⟩
    have h1 : ∀ᶠ t in atTop, a (pt (γ t)) ∈ C :=
      (Tendsto.comp (ha.2 _ hpb) ht).eventually (hCo.mem_nhds (hAC hpA))
    obtain ⟨t, ⟨h3, h4⟩, h5⟩ := ((hpos.and h1).and (eventually_gt_atTop r)).exists
    exact ⟨γ t, h3, by rw [hγn t (hr.trans h5)]; exact h5, h4⟩
  -- Janiszewski
  let x : Sph := a (pt n)
  let y : Sph := a (pt m)
  have hxV : x ∈ (V : Set Sph) := hbij.mapsTo ⟨n, hnH, rfl⟩
  have hyV : y ∈ (V : Set Sph) := hbij.mapsTo ⟨m, hmH, rfl⟩
  have hxL : x ∉ L := connectedComponentIn_subset _ _ hnC
  have hyL : y ∉ L := connectedComponentIn_subset _ _ hmC
  have h1 : y ∈ connectedComponentIn Lᶜ x := by
    have e : C = connectedComponentIn Lᶜ x := connectedComponentIn_eq hnC
    exact e ▸ hmC
  have h2 : y ∈ connectedComponentIn ((V : Set Sph)ᶜ)ᶜ x := by
    rw [compl_compl]
    exact ha.1.2.1.2.isPreconnected.subset_connectedComponentIn hxV subset_rfl hyV
  have hnot : ∀ p, p ∈ (V : Set Sph) → p ∉ L → p ∉ L ∪ (V : Set Sph)ᶜ :=
    fun p hV hL h => h.elim hL fun h' => h' hV
  have key := jan_gen M hM hLc ha.1.2.1.1.isClosed_compl hLV (hnot q hqV hqL)
    (hnot x hxV hxL) (hnot y hyV hyL) h1 h2
  -- the two sides of the half circle
  let N : Set ℂ := H ∩ ball (c : ℂ) r
  let F : Set ℂ := H ∩ (closedBall (c : ℂ) r)ᶜ
  have hNh : pt '' N ⊆ half := image_mono inter_subset_left
  have hFh : pt '' F ⊆ half := image_mono inter_subset_left
  have hNo : IsOpen (a '' (pt '' N)) :=
    hopen _ (OnePoint.isOpenMap_coe _ (QuantumZipper.isOpen_H.inter isOpen_ball)) hNh
  have hFo : IsOpen (a '' (pt '' F)) :=
    hopen _ (OnePoint.isOpenMap_coe _
      (QuantumZipper.isOpen_H.inter isClosed_closedBall.isOpen_compl)) hFh
  have hd : Disjoint (a '' (pt '' N)) (a '' (pt '' F)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, e⟩
    have e2 : t = s := hbij.injOn (hFh ht) (hNh hs) e
    obtain ⟨s', hs', rfl⟩ := hs
    obtain ⟨t', ht', rfl⟩ := ht
    have e3 : t' = s' := OnePoint.coe_injective e2
    exact ht'.2 (e3 ▸ ball_subset_closedBall hs'.2)
  have hsub : connectedComponentIn (L ∪ (V : Set Sph)ᶜ)ᶜ x ⊆ a '' (pt '' N) ∪ a '' (pt '' F) := by
    intro p hp
    have hp' := connectedComponentIn_subset _ _ hp
    have hpL : p ∉ L := fun h => hp' (Or.inl h)
    have hpV : p ∈ (V : Set Sph) := by
      by_contra h
      exact hp' (Or.inr h)
    obtain ⟨_, ⟨z, hz, rfl⟩, rfl⟩ := hbij.surjOn hpV
    rcases lt_trichotomy ‖z - (c : ℂ)‖ r with h | h | h
    · exact Or.inl ⟨pt z, ⟨z, ⟨hz, mem_ball_iff_norm.2 h⟩, rfl⟩, rfl⟩
    · exact (hpL ⟨pt z, ⟨z, ⟨mem_sphere_iff_norm.2 h, le_of_lt (show 0 < z.im from hz)⟩, rfl⟩,
        rfl⟩).elim
    · refine Or.inr ⟨pt z, ⟨z, ⟨hz, ?_⟩, rfl⟩, rfl⟩
      rw [mem_compl_iff, mem_closedBall_iff_norm, not_le]
      exact h
  have hxN : x ∈ a '' (pt '' N) := ⟨pt n, ⟨n, ⟨hnH, mem_ball_iff_norm.2 hnr⟩, rfl⟩, rfl⟩
  have hyF : y ∈ a '' (pt '' F) := by
    refine ⟨pt m, ⟨m, ⟨hmH, ?_⟩, rfl⟩, rfl⟩
    rw [mem_compl_iff, mem_closedBall_iff_norm, not_le]
    exact hmr
  have hx0 : x ∈ (L ∪ (V : Set Sph)ᶜ)ᶜ := hnot x hxV hxL
  have hfin := isPreconnected_connectedComponentIn.subset_left_of_subset_union hNo hFo hd hsub
    ⟨x, mem_connectedComponentIn hx0, hxN⟩
  exact Set.disjoint_left.1 hd (hfin key) hyF

end IGBlueprint.Lib.N11_4
