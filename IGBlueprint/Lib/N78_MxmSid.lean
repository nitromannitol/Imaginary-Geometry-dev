import IGBlueprint.Lib.N78_MxmEdg
import IGBlueprint.Lib.N78_MuaSidD
import IGBlueprint.Lib.N79_1RulWalCel

/-!
# Node 78.1, `terminal_limit`: the side domain above the lower lift

`exists_sd`: the component of the strip off the lower lift at a chamber at the outer edge is a side domain (`Sd`) above the height `Y` at which this lift lands. A
height with a half disc in the chamber is above `Y`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function
open scoped Real

namespace IGBlueprint.Lib.N78_Mxm

open IGBlueprint IGBlueprint.Lib.N78_Mhd IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N79_1RulHld IGBlueprint.Lib.N78_Mua
open IGBlueprint.E3 (HeldPath SideChart)
open IGBlueprint.Lib.N79_1Rul (IsLast)
open IGBlueprint.Lib.N29_5Fin (Gap)

/-- A half disc at the edge. -/
def Dsc (m y δ : ℝ) : Set ℂ := {w | dist w (ed m y) < δ ∧ w.re < m}

theorem dsc_conv (m y δ : ℝ) : IsPreconnected (Dsc m y δ) :=
  ((convex_ball (ed m y) δ).inter (convex_halfSpace_re_lt m)).isPreconnected

theorem dsc_sub {m y y' δ : ℝ} (h : |y' - y| < δ / 2) : Dsc m y' (δ / 2) ⊆ Dsc m y δ := fun w hw => by
  refine ⟨?_, hw.2⟩
  have h1 : dist (ed m y') (ed m y) < δ / 2 := by
    rw [ed_dist, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real]; exact h
  linarith [dist_triangle w (ed m y') (ed m y), hw.1]

theorem dsc_pt (m y : ℝ) {δ : ℝ} (hδ : 0 < δ) : ed m y - ((δ / 2 : ℝ) : ℂ) ∈ Dsc m y δ := by
  refine ⟨?_, ?_⟩
  · rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hδ)]; linarith
  · rw [Complex.sub_re, ed_re, Complex.ofReal_re]; simp; linarith

theorem dsc_mono {m y δ δ' : ℝ} (h : δ ≤ δ') : Dsc m y δ ⊆ Dsc m y δ' := fun _ hw => ⟨hw.1.trans_le h, hw.2⟩

variable {I : AnnularCut} {A : Curve} {second : Bool} {D : Chamber}

/-- **The side domain.** -/
theorem exists_sd (hI : I.marked) (hA : HeldPath I A second) (hD : IsLast I A second D) {Φ : ℂ → ℂ} {α : ℂ → ℝ}
    (hS : SideChart I (I.pieces A second).1 (localCoord D.chart Complex.I) Φ α) :
    ∃ Y M : ℝ, Sd I.modulus Y M (connectedComponentIn (I.openStrip \ pt ⁻¹' (I.pieces A second).1.trace) (localCoord D.chart Complex.I)) Φ ∧
      (∀ z : ℂ, pt z ∈ (I.pieces A second).1.trace → z.re = I.modulus → z.im = Y) ∧
      ∀ y δ : ℝ, 0 < δ → pt '' Dsc I.modulus y δ ⊆ D.U → Y < y := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  set E := (I.pieces A second).1 with hE
  set T : Set ℂ := I.openStrip \ pt ⁻¹' E.trace with hT
  set Ω : Set ℂ := connectedComponentIn T (localCoord D.chart Complex.I) with hΩ
  obtain ⟨f, g, e, e', s₀, s₀', H₀, Y, Y', ρ, σ, S⟩ := seat_of hI hA
  obtain ⟨V, -, hVo, hV, hU, hVG⟩ := N79_1RulWtr.last_region S hD
  have X := S.frame.X
  have K := side_dev X.D X.wide X.s1 X.re X.right
  have one : ∀ z : ℂ, pt z ∈ E.trace → z.re = I.modulus → z.im = Y := fun z hz hre => by
    obtain ⟨⟨t, rfl⟩, -⟩ := (S.frame.B.mem z).1 hz
    exact K.im_right (K.edge hre).ge
  have hΩT : Ω ⊆ T := connectedComponentIn_subset _ _
  have same : ∀ q ∈ Ω, Ω = connectedComponentIn T q := fun q hq => connectedComponentIn_eq hq
  -- the chamber is in the side domain
  have hDΩ : ∀ w : ℂ, pt w ∈ D.U → w ∈ Ω := fun w hw => by
    rw [← (N79_1Rul.chart_strip hD.1.2.1).1.1.1.2.2.1.image_eq] at hw
    obtain ⟨_, ⟨ζ, hζ, rfl⟩, e1⟩ := hw
    have h1 := E3.Piece.chart_mem I A second D hD.1 ζ hζ
    rwa [show localCoord D.chart ζ = w by show value (D.chart (pt ζ)) = w; rw [e1]; rfl] at h1
  -- half discs off the lift
  have disc : ∀ y : ℝ, Y < y → ∃ δ > 0, Dsc I.modulus y δ ⊆ T := fun y hy => by
    have h1 : ed I.modulus y ∉ pt ⁻¹' E.trace := fun h => by
      have := one _ h (by rw [ed_re]; simp)
      rw [ed_im] at this; simp at this; linarith
    have hc : IsClosed (pt ⁻¹' E.trace) := (E3.Piece.trace_closed E).preimage OnePoint.continuous_coe
    obtain ⟨δ, hδ, h2⟩ := Metric.isOpen_iff.1 hc.isOpen_compl _ h1
    refine ⟨min δ I.modulus, lt_min hδ hm, fun w hw => ⟨⟨?_, hw.2⟩, h2 (hw.1.trans_le (min_le_left _ _))⟩⟩
    have h3 := hw.1.trans_le (min_le_right _ _)
    rw [dist_eq_norm] at h3
    have h4 := (Complex.abs_re_le_norm _).trans_lt h3
    rw [Complex.sub_re, ed_re] at h4
    simp at h4
    linarith [neg_abs_le (w.re - I.modulus)]
  have full : ∀ y : ℝ, Y < y → ∃ δ > 0, Dsc I.modulus y δ ⊆ Ω := by
    have o1 : IsOpen {y : ℝ | ∃ δ > 0, Dsc I.modulus y δ ⊆ Ω} := Metric.isOpen_iff.2 fun y ⟨δ, hδ, h⟩ =>
      ⟨δ / 2, half_pos hδ, fun y' hy' => ⟨δ / 2, half_pos hδ, (dsc_sub hy').trans h⟩⟩
    have o2 : IsOpen {y : ℝ | ∃ δ > 0, Disjoint (Dsc I.modulus y δ) Ω} := Metric.isOpen_iff.2 fun y ⟨δ, hδ, h⟩ =>
      ⟨δ / 2, half_pos hδ, fun y' hy' => ⟨δ / 2, half_pos hδ, h.mono_left (dsc_sub hy')⟩⟩
    have d : Disjoint {y : ℝ | ∃ δ > 0, Dsc I.modulus y δ ⊆ Ω} {y : ℝ | ∃ δ > 0, Disjoint (Dsc I.modulus y δ) Ω} := by
      refine Set.disjoint_left.2 fun y ⟨δ, hδ, h⟩ ⟨δ', hδ', h'⟩ => ?_
      have h1 := dsc_pt I.modulus y (lt_min hδ hδ')
      exact Set.disjoint_left.1 h' (dsc_mono (min_le_right _ _) h1) (h (dsc_mono (min_le_left _ _) h1))
    have c : Ioi Y ⊆ {y : ℝ | ∃ δ > 0, Dsc I.modulus y δ ⊆ Ω} ∪ {y : ℝ | ∃ δ > 0, Disjoint (Dsc I.modulus y δ) Ω} := fun y hy => by
      obtain ⟨δ, hδ, h⟩ := disc y hy
      by_cases h1 : Disjoint (Dsc I.modulus y δ) Ω
      · exact .inr ⟨δ, hδ, h1⟩
      · obtain ⟨q, h2, h3⟩ := Set.not_disjoint_iff.1 h1
        refine .inl ⟨δ, hδ, ?_⟩
        rw [same q h3]
        exact (dsc_conv _ _ _).subset_connectedComponentIn h2 h
    obtain ⟨y₁, hy₁⟩ := exists_between X.ends
    have hz : ed I.modulus y₁ ∈ V := hV ⟨by rw [ed_re]; simp, by rw [ed_im]; simpa using hy₁⟩
    obtain ⟨δ, hδ, h1⟩ := Metric.isOpen_iff.1 hVo _ hz
    exact isPreconnected_Ioi.subset_left_of_subset_union o1 o2 d c
      ⟨y₁, hy₁.1, δ, hδ, fun w hw => hDΩ w (by rw [hU]; exact ⟨w, ⟨h1 hw.1, hw.2⟩, rfl⟩)⟩
  obtain ⟨M, hoff, hcomp⟩ := E3.Piece.sep I hI A second hA
  obtain ⟨q, hqΩ, hqM⟩ : ∃ q ∈ Ω, M < q.im := by
    obtain ⟨δ, hδ, h⟩ := full (max Y M + 1) (by linarith [le_max_left Y M])
    refine ⟨_, h (dsc_pt _ _ hδ), ?_⟩
    rw [Complex.sub_im, ed_im, Complex.ofReal_im]; simp; linarith [le_max_right Y M]
  refine ⟨Y, M, ⟨hm, fun w hw => (hΩT hw).1, hS.1, hS.2.1, fun w hw => hcomp q (hΩT hqΩ) hqM w (same q hqΩ ▸ hw), fun w h1 h2 h3 => ?_, fun y hy => ?_⟩,
    one, fun y δ hδ hsub => ?_⟩
  · have hP : {w : ℂ | 0 < w.re} ∩ ({w : ℂ | w.re < I.modulus} ∩ {w : ℂ | M < w.im}) ⊆ Ω := by
      rw [same q hqΩ]
      exact ((convex_halfSpace_re_gt 0).inter ((convex_halfSpace_re_lt I.modulus).inter (convex_halfSpace_im_gt M))).isPreconnected.subset_connectedComponentIn
        ⟨(hΩT hqΩ).1.1, (hΩT hqΩ).1.2, hqM⟩ (fun w hw => ⟨⟨hw.1, hw.2.1⟩, hoff w ⟨hw.1, hw.2.1⟩ (lt_of_lt_of_le hw.2.2 (le_abs_self _))⟩)
    exact hP ⟨h1, h2, h3⟩
  · obtain ⟨δ, hδ, h⟩ := full y hy
    exact ⟨δ, hδ, fun w h1 h2 => h ⟨h1, h2⟩⟩
  · -- a height with a half disc in the chamber
    have hG : ∀ w ∈ Dsc I.modulus y δ, w ∈ Gap (dev f s₀ H₀) (dev g s₀' H₀) := fun w hw => by
      have h1 := hsub ⟨w, hw, rfl⟩
      rw [hU] at h1
      obtain ⟨v, hv, e1⟩ := h1
      exact pt_emb.injective e1 ▸ hVG hv.1
    obtain ⟨-, dO, dis, cov, -⟩ := K.proper.sides'
    have near : ∀ {w : ℂ}, w ∈ Dsc I.modulus y δ → w ∉ downSet (dev f s₀ H₀) ∧ w ∉ range (dev f s₀ H₀) := fun hw =>
      ⟨fun h => Set.disjoint_left.1 dis (hG _ hw).1 h, fun h => (cov ▸ (.inl (hG _ hw).1) : _ ∈ (range (dev f s₀ H₀))ᶜ) h⟩
    by_contra hn
    rcases (not_lt.1 hn).lt_or_eq with h1 | h1
    · have h2 : ed I.modulus y ∈ downSet (dev f s₀ H₀) := N79_1RulWal.ray_down K.proper fun t ht => by
        have h3 : (dev f s₀ H₀ t).re = I.modulus := by rw [ht, ed_re]; simp
        rw [K.im_right (K.edge h3).ge, ed_im]; simpa using h1
      obtain ⟨δ', hδ', h3⟩ := Metric.isOpen_iff.1 dO _ h2
      have h4 := dsc_pt I.modulus y (lt_min hδ hδ')
      exact (near (dsc_mono (min_le_left _ _) h4)).1 (h3 (dsc_mono (min_le_right _ _) h4).1)
    · subst h1
      have h2 : Tendsto (dev f s₀ H₀) (𝓝[<] (2 - s₀)) (𝓝 (ed I.modulus y)) := by
        have h3 := (K.proper.1.tendsto (2 - s₀)).mono_left (nhdsWithin_le_nhds (s := Iio (2 - s₀)))
        refine h3.trans_eq ?_
        rw [K.right _ le_rfl]; congr 1; simp [ed]
      obtain ⟨t, h4, h5⟩ := ((h2.eventually (Metric.ball_mem_nhds _ hδ)).and self_mem_nhdsWithin).exists
      exact (near ⟨h4, K.re t h5⟩).2 ⟨t, rfl⟩

end IGBlueprint.Lib.N78_Mxm
