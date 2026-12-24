import IGBlueprint.Lib.N30_2FinCharts
import IGBlueprint.Lib.N46_1Band

/-!
The half disc chart on the image of the unit half disc by a homeomorphism of the plane, placed at the image of the
origin: its real edge lies on the image of the real segment, it sends `0` to the image of `0`, and the image of every
smaller half disc contains all points of the domain near that point.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.G19

open IGBlueprint

private theorem isOpen_halfDisk' : IsOpen (halfDisk 1) :=
  (isOpen_lt continuous_const Complex.continuous_im).inter isOpen_ball

private theorem convex_halfDisk' : Convex ℝ (halfDisk 1) :=
  (convex_halfSpace_im_gt 0).inter (convex_ball 0 1)

private theorem half_mem : (Complex.I / 2 : ℂ) ∈ halfDisk 1 := by
  refine ⟨show (0 : ℝ) < (Complex.I / 2 : ℂ).im by norm_num, ?_⟩
  rw [mem_ball, dist_zero_right, norm_div, Complex.norm_I]
  norm_num

private theorem zero_mem_frontier_halfDisk : (0 : ℂ) ∈ frontier (halfDisk 1) := by
  rw [isOpen_halfDisk'.frontier_eq]
  refine ⟨?_, fun h => lt_irrefl (0 : ℝ) h.1⟩
  have hc : Tendsto (fun k : ℝ => (k : ℂ) * (Complex.I / 2)) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous fun k : ℝ => (k : ℂ) * (Complex.I / 2) := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hc ?_
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (zero_lt_one' ℝ))] with k (hk : 0 < k) (hk1 : k < 1)
  refine ⟨show (0 : ℝ) < ((k : ℂ) * (Complex.I / 2)).im by simpa [Complex.mul_im] using hk, ?_⟩
  rw [mem_ball, dist_zero_right, norm_mul, Complex.norm_real, norm_div, Complex.norm_I,
    Real.norm_of_nonneg hk.le, Complex.norm_two]
  linarith

theorem half_chart_at (G : ℂ ≃ₜ ℂ) :
    ∃ (g : ℂ → ℂ) (R : ℝ), 0 < R ∧ ContinuousOn g (closure (halfDisk R)) ∧
      InjOn g (closure (halfDisk R)) ∧ DifferentiableOn ℂ g (halfDisk R) ∧
      MapsTo g (halfDisk R) (G '' halfDisk 1) ∧
      (∀ y ∈ Ioo (-R) R, ∃ v : ℝ, |v| < 1 ∧ g y = G v) ∧ g 0 = G 0 ∧
      ∀ s : ℝ, 0 < s → ∃ ε > (0:ℝ), G '' halfDisk 1 ∩ ball (G 0) ε ⊆ g '' halfDisk s := by
  set B := G '' halfDisk 1 with hB
  have hBo : IsOpen B := G.isOpenMap _ isOpen_halfDisk'
  have hBc : IsConnected B :=
    (convex_halfDisk'.isConnected ⟨_, half_mem⟩).image _ G.continuous.continuousOn
  have hBK : B ⊆ G '' closedBall 0 1 :=
    image_mono (inter_subset_right.trans ball_subset_closedBall)
  have hBb : Bornology.IsBounded B :=
    ((isCompact_closedBall (0 : ℂ) 1).image G.continuous).isBounded.subset hBK
  have hJ : LQGMetric.JordanMap.IsJordanCurve (frontier B) := by
    obtain ⟨h, -, -, hfr⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
      convex_halfDisk' (isOpen_halfDisk'.interior_eq.symm ▸ ⟨_, half_mem⟩)
      (isBounded_ball.subset inter_subset_right)
    refine ⟨fun w => G (h.symm w), (G.continuous.comp h.symm.continuous).continuousOn,
      (G.injective.comp h.symm.injective).injOn, ?_⟩
    rw [hB, ← G.image_frontier, ← image_image G h.symm, ← hfr]
    simp only [image_image, h.symm_apply_apply, image_id']
  obtain ⟨F, ⟨⟨-, -, hbij, -, hdiff⟩, hcont⟩, hinj⟩ := Lib.N46_1.jordanDisk_pt hBo hBc hBb hJ
  set φ : ℂ → ℂ := localCoord F with hφ
  have hcl : closure disc ⊆ pt '' closedBall (0 : ℂ) 1 :=
    closure_minimal (image_mono ball_subset_closedBall)
      ((isCompact_closedBall (0 : ℂ) 1).image OnePoint.continuous_coe).isClosed
  have hcl' : pt '' closedBall (0 : ℂ) 1 ⊆ closure disc := by
    rw [← closure_ball (0 : ℂ) one_ne_zero]
    exact image_closure_subset_closure_image OnePoint.continuous_coe
  have hval : ∀ w ∈ closedBall (0 : ℂ) 1, F (pt w) = pt (φ w) ∧ φ w ∈ closure B := by
    intro w hw
    have h1 : F (pt w) ∈ closure (pt '' B) := by
      rw [← hbij.image_eq]
      exact hcont.image_closure (mem_image_of_mem F (hcl' (mem_image_of_mem pt hw)))
    have h2 : closure (pt '' B) ⊆ pt '' closure B :=
      closure_minimal (image_mono subset_closure)
        (hBb.isCompact_closure.image OnePoint.continuous_coe).isClosed
    obtain ⟨b, hb, he⟩ := h2 h1
    have : φ w = b := by
      show value (F (pt w)) = b
      rw [← he]; rfl
    rw [this]; exact ⟨he.symm, hb⟩
  have hφc : ContinuousOn φ (closedBall 0 1) := by
    have h : ContinuousOn (fun w => F (pt w)) (closedBall (0 : ℂ) 1) :=
      hcont.comp OnePoint.continuous_coe.continuousOn fun w hw => hcl' (mem_image_of_mem pt hw)
    have h' : ContinuousOn (fun w => pt (φ w)) (closedBall (0 : ℂ) 1) :=
      h.congr fun w hw => (hval w hw).1.symm
    exact (OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_iff).2 h'
  have hφi : InjOn φ (closedBall 0 1) := fun a ha b hb hab => by
    have : F (pt a) = F (pt b) := by rw [(hval a ha).1, (hval b hb).1, hab]
    exact OnePoint.coe_injective
      (hinj (hcl' (mem_image_of_mem pt ha)) (hcl' (mem_image_of_mem pt hb)) this)
  have hφB : ∀ w ∈ ball (0 : ℂ) 1, φ w ∈ B := by
    intro w hw
    obtain ⟨b, hb, he⟩ := hbij.mapsTo (mem_image_of_mem pt hw : pt w ∈ disc)
    have : φ w = b := by
      show value (F (pt w)) = b
      rw [← he]; rfl
    rwa [this]
  have hφd : DifferentiableOn ℂ φ (ball 0 1) := by
    intro w hw
    refine (hdiff w (mem_image_of_mem pt hw) ?_).differentiableWithinAt
    rw [(hval w (ball_subset_closedBall hw)).1]
    exact OnePoint.coe_ne_infty _
  -- the boundary point over `G 0`
  have hG0 : G 0 ∈ frontier B := by
    rw [hB, ← G.image_frontier]; exact mem_image_of_mem G zero_mem_frontier_halfDisk
  obtain ⟨ω, hω, hω0⟩ : ∃ ω ∈ closedBall (0 : ℂ) 1, φ ω = G 0 := by
    have h1 : closure B ⊆ φ '' closedBall 0 1 :=
      closure_minimal (fun b hb => by
        obtain ⟨p, ⟨w, hw, rfl⟩, he⟩ := hbij.surjOn (mem_image_of_mem pt hb)
        refine ⟨w, ball_subset_closedBall hw, ?_⟩
        show value (F (pt w)) = b
        rw [he]; rfl) ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hφc).isClosed
    exact h1 (frontier_subset_closure hG0)
  have hω1 : ‖ω‖ = 1 := by
    refine le_antisymm (mem_closedBall_zero_iff.1 hω) (not_lt.1 fun h => ?_)
    have : G 0 ∈ B := hω0 ▸ hφB ω (mem_ball_zero_iff.2 h)
    exact (hBo.frontier_eq ▸ hG0 : G 0 ∈ closure B \ B).2 this
  have hW : φ ⁻¹' (G '' ball 0 (1 / 2)) ∈ 𝓝[closedBall 0 1] ω :=
    (hφc ω hω).preimage_mem_nhdsWithin ((G.isOpenMap _ isOpen_ball).mem_nhds
      (hω0 ▸ mem_image_of_mem G (mem_ball_self (by norm_num))))
  obtain ⟨δ, hδ, hδW⟩ := Metric.mem_nhdsWithin_iff.1 hW
  obtain ⟨a, ρ, w₀, hw₀, hwa, hmaps⟩ := Lib.N30_2Fin.exists_discChart hω1 (half_pos hδ)
  set c := Lib.N30_2Fin.discChart a with hc
  set R : ℝ := ((ρ : ℝ) - |w₀|) / 2 with hR
  have hR0 : 0 < R := by rw [hR]; linarith
  have hHc : closure (halfDisk R) ⊆ {w | 0 ≤ w.im ∧ ‖w‖ ≤ R} :=
    closure_minimal (fun w hw => ⟨le_of_lt hw.1, (mem_ball_zero_iff.1 hw.2).le⟩)
      ((isClosed_le continuous_const Complex.continuous_im).inter
        (isClosed_le continuous_norm continuous_const))
  have him0 : ∀ w : ℂ, 0 ≤ w.im → 0 ≤ ((w₀:ℂ) + w).im := fun w hw => by simpa using hw
  have hcc : ∀ w : ℂ, 0 ≤ w.im → ContinuousAt (fun v => c ((w₀:ℂ) + v)) w := fun w hw => by
    have h : ContinuousAt c ((w₀:ℂ) + w) :=
      continuousAt_const.mul (Lib.N30_2Fin.differentiableAt_cay (him0 w hw)).continuousAt
    exact h.comp (continuousAt_const.add continuousAt_id)
  have hin : ∀ v ∈ halfDisk R, (w₀:ℂ) + v ∈ halfDisk ρ := by
    intro v hv
    have h1 : 0 < v.im := hv.1
    have h2 : ‖v‖ < R := mem_ball_zero_iff.1 hv.2
    refine ⟨show 0 < ((w₀:ℂ) + v).im by simpa using h1, mem_ball_zero_iff.2 ?_⟩
    refine (norm_add_le _ _).trans_lt ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    linarith [hR, abs_nonneg w₀]
  have hcB : MapsTo (fun v => c ((w₀:ℂ) + v)) (closure (halfDisk R)) (closedBall 0 1) := by
    intro w hw
    have h1 : ContinuousOn (fun v => c ((w₀:ℂ) + v)) (closure (halfDisk R)) := fun v hv =>
      (hcc v (hHc hv).1).continuousWithinAt
    have h2 : MapsTo (fun v => c ((w₀:ℂ) + v)) (halfDisk R) (ball 0 1) := fun v hv =>
      (hmaps (hin v hv)).2
    exact closure_ball_subset_closedBall (h2.closure_of_continuousOn h1 hw)
  have hg0 : φ (c ((w₀:ℂ) + 0)) = G 0 := by rw [add_zero, hwa, hω0]
  refine ⟨fun v => φ (c ((w₀:ℂ) + v)), R, hR0, ?_, ?_, ?_, ?_, ?_, hg0, ?_⟩
  · exact hφc.comp (fun v hv => (hcc v (hHc hv).1).continuousWithinAt) hcB
  · intro u hu v hv huv
    have h1 := hφi (hcB hu) (hcB hv) huv
    have h2 : Lib.N30_2Fin.cay ((w₀:ℂ) + u) = Lib.N30_2Fin.cay ((w₀:ℂ) + v) :=
      mul_left_cancel₀ (Lib.N30_2Fin.cis_ne_zero a) h1
    have h3 : (w₀:ℂ) + u = (w₀:ℂ) + v := by
      rw [← Lib.N30_2Fin.cayInv_cay (him0 u (hHc hu).1), h2,
        Lib.N30_2Fin.cayInv_cay (him0 v (hHc hv).1)]
    exact add_left_cancel h3
  · refine hφd.comp ?_ fun v hv => (hmaps (hin v hv)).2
    exact (Lib.N30_2Fin.differentiableOn_discChart a).comp
      ((differentiableOn_const _).add differentiableOn_id) fun v hv => (hin v hv).1
  · exact fun v hv => hφB _ (hmaps (hin v hv)).2
  · intro y hy
    have hy' : (y : ℂ) ∈ closure (halfDisk R) := by
      have hc' : Tendsto (fun k : ℝ => (y : ℂ) + k * Complex.I) (𝓝[>] 0) (𝓝 y) := by
        have h : Continuous fun k : ℝ => (y : ℂ) + k * Complex.I := by fun_prop
        simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
      refine mem_closure_of_tendsto hc' ?_
      have hsmall : ∀ᶠ k : ℝ in 𝓝 0, ‖(y : ℂ) + k * Complex.I‖ < R := by
        have h : Continuous fun k : ℝ => ‖(y : ℂ) + k * Complex.I‖ := by fun_prop
        refine h.tendsto 0 |>.eventually_lt_const ?_
        simpa [Complex.norm_real] using abs_lt.2 hy
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hsmall] with k (hk : 0 < k) h2
      exact ⟨show (0 : ℝ) < ((y : ℂ) + k * Complex.I).im by simpa using hk, mem_ball_zero_iff.2 h2⟩
    have h1 : c ((w₀:ℂ) + y) ∈ closedBall ω (δ / 2) := by
      have h2 : MapsTo (fun v => c ((w₀:ℂ) + v)) (halfDisk R) (ball ω (δ / 2)) := fun v hv =>
        (hmaps (hin v hv)).1
      exact closure_ball_subset_closedBall
        (h2.closure_of_continuousOn (fun v hv => (hcc v (hHc hv).1).continuousWithinAt) hy')
    have h3 : φ (c ((w₀:ℂ) + y)) ∈ G '' ball 0 (1 / 2) :=
      hδW ⟨closedBall_subset_ball (half_lt_self hδ) h1, hcB hy'⟩
    have h4 : φ (c ((w₀:ℂ) + y)) ∈ frontier B := by
      rw [hBo.frontier_eq]
      refine ⟨(hval _ (hcB hy')).2, fun h => ?_⟩
      obtain ⟨p, ⟨w, hw, rfl⟩, he⟩ := hbij.surjOn (mem_image_of_mem pt h)
      have h5 : φ w = φ (c ((w₀:ℂ) + y)) := by
        show value (F (pt w)) = _
        rw [he]; rfl
      have h6 : w = c ((w₀:ℂ) + y) := hφi (ball_subset_closedBall hw) (hcB hy') h5
      have h7 : ‖c ((w₀:ℂ) + y)‖ = 1 := by
        rw [hc, Lib.N30_2Fin.discChart, norm_mul, Lib.N30_2Fin.norm_cis,
          ← Complex.ofReal_add, Lib.N30_2Fin.norm_cay_real, one_mul]
      rw [← h6] at h7
      exact (mem_ball_zero_iff.1 hw).ne h7
    obtain ⟨v, hv, he⟩ := h3
    rw [← he, hB, ← G.image_frontier, G.injective.mem_set_image,
      isOpen_halfDisk'.frontier_eq] at h4
    have him : v.im = 0 := by
      have h5 : closure (halfDisk 1) ⊆ {w : ℂ | 0 ≤ w.im} :=
        closure_minimal
          (fun w hw => show (0 : ℝ) ≤ w.im from le_of_lt (show (0 : ℝ) < w.im from hw.1))
          (isClosed_le continuous_const Complex.continuous_im)
      refine le_antisymm (not_lt.1 fun h => h4.2 ⟨h, ?_⟩) (h5 h4.1)
      exact ball_subset_ball (by norm_num) hv
    have hvr : (v.re : ℂ) = v := Complex.ext rfl (by simp [him])
    refine ⟨v.re, (Complex.abs_re_le_norm v).trans_lt ?_, ?_⟩
    · exact (mem_ball_zero_iff.1 hv).trans (by norm_num)
    · rw [hvr]; exact he.symm
  · intro s hs
    have hw0r : (0:ℝ) ≤ ((w₀:ℂ)).im := by simp
    have hcis := Lib.N30_2Fin.cis_ne_zero a
    have hω' : ω / cis a = Lib.N30_2Fin.cay (w₀:ℂ) := by
      rw [← hwa, hc, Lib.N30_2Fin.discChart, mul_div_cancel_left₀ _ hcis]
    have hcont : ContinuousAt (fun w => Lib.N30_2Fin.cayInv (w / cis a) - (w₀:ℂ)) ω := by
      have h1 : ContinuousAt Lib.N30_2Fin.cayInv (ω / cis a) := by
        rw [hω']
        unfold Lib.N30_2Fin.cayInv
        exact (continuousAt_const.mul (continuousAt_const.sub continuousAt_id)).div
          (continuousAt_const.add continuousAt_id) (Lib.N30_2Fin.cay_ne hw0r)
      exact (ContinuousAt.comp (g := Lib.N30_2Fin.cayInv) (f := fun w : ℂ => w / cis a) (x := ω) h1
        (continuousAt_id.div_const (cis a))).sub continuousAt_const
    have h0 : Lib.N30_2Fin.cayInv (ω / cis a) - (w₀:ℂ) = 0 := by
      rw [hω', Lib.N30_2Fin.cayInv_cay hw0r, sub_self]
    have hev : ∀ᶠ w in 𝓝 ω, Lib.N30_2Fin.cayInv (w / cis a) - (w₀:ℂ) ∈ ball (0:ℂ) s :=
      hcont.eventually_mem (by rw [h0]; exact ball_mem_nhds _ hs)
    obtain ⟨η, hη, hηs⟩ := Metric.eventually_nhds_iff_ball.1 hev
    have hK : IsCompact (φ '' (closedBall 0 1 \ ball ω η)) :=
      ((isCompact_closedBall (0:ℂ) 1).diff isOpen_ball).image_of_continuousOn
        (hφc.mono sdiff_subset)
    have hnot : G 0 ∉ φ '' (closedBall 0 1 \ ball ω η) := by
      rintro ⟨w, ⟨hw1, hw2⟩, hwe⟩
      have : w = ω := hφi hw1 hω (hwe.trans hω0.symm)
      exact hw2 (this ▸ mem_ball_self hη)
    obtain ⟨ε, hε, hεs⟩ := Metric.isOpen_iff.1 hK.isClosed.isOpen_compl _ hnot
    refine ⟨ε, hε, ?_⟩
    rintro x ⟨hxB, hxε⟩
    obtain ⟨p, ⟨w, hw, rfl⟩, he⟩ := hbij.surjOn (mem_image_of_mem pt hxB)
    have hwx : φ w = x := by
      show value (F (pt w)) = x
      rw [he]; rfl
    have hwη : w ∈ ball ω η := by
      by_contra h
      exact hεs hxε ⟨w, ⟨ball_subset_closedBall hw, h⟩, hwx⟩
    have hz1 : ‖w / cis a‖ < 1 := by
      rw [norm_div, Lib.N30_2Fin.norm_cis, div_one]
      exact mem_ball_zero_iff.1 hw
    refine ⟨Lib.N30_2Fin.cayInv (w / cis a) - (w₀:ℂ), ⟨?_, hηs w hwη⟩, ?_⟩
    · show 0 < (Lib.N30_2Fin.cayInv (w / cis a) - (w₀:ℂ)).im
      simpa using Lib.N30_2Fin.cayInv_im hz1
    · show φ (c ((w₀:ℂ) + (Lib.N30_2Fin.cayInv (w / cis a) - (w₀:ℂ)))) = x
      rw [add_sub_cancel, hc, Lib.N30_2Fin.discChart,
        Lib.N30_2Fin.cay_cayInv (Lib.N30_2Fin.one_add_ne hz1), mul_div_cancel₀ _ hcis, hwx]

end IGBlueprint.Lib.G19
