import IGBlueprint.Lib.N37_4FinBdb
import IGBlueprint.Geometry

/-!
# Node 72.8, `TubeExists`: the Riemann map along the flat pieces

`Flt U`: the real points near which the domain `U` of the half-plane is the half-plane. `exists_rm`: the Riemann map of `U` and its inverse extend to homeomorphisms between `U` with its
flat points and the open disc with an open part of the circle (`Rmp`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Tsn.Tte

open IGBlueprint IGBlueprint.Lib.N37_4Fin.Bd

/-- The flat points of the boundary. -/
def Flt (U : Set ℂ) : Set ℝ := {x | ∃ r > 0, H ∩ ball (x : ℂ) r ⊆ U}

/-- The domain with its flat points. -/
def Clo (U : Set ℂ) : Set ℂ := U ∪ Complex.ofReal '' Flt U

/-- **The extended Riemann map** `K` from the domain with its flat points to the disc, its inverse `G`, and its values `b` at the flat points. -/
structure Rmp (U : Set ℂ) (K G : ℂ → ℂ) (b : ℝ → ℂ) : Prop where
  bij : BijOn K U (ball 0 1)
  diff : DifferentiableOn ℂ G (ball 0 1)
  real : ∀ x ∈ Flt U, K x = b x
  norm : ∀ x ∈ Flt U, ‖b x‖ = 1
  left : ∀ z ∈ Clo U, G (K z) = z
  contK : ContinuousOn K (Clo U)
  contG : ContinuousOn G (K '' Clo U)
  opn : ∀ x ∈ Flt U, ∀ A ∈ 𝓝 x, b '' A ∈ 𝓝[sphere 0 1] (b x)

variable {U : Set ℂ}

theorem isOpen_flt (U : Set ℂ) : IsOpen (Flt U) := by
  refine Metric.isOpen_iff.2 fun x ⟨r, hr, h⟩ => ⟨r / 2, half_pos hr, fun y hy => ⟨r / 2, half_pos hr, fun z hz => h ⟨hz.1, ?_⟩⟩⟩
  have h1 : dist (y : ℂ) (x : ℂ) < r / 2 := by rw [Complex.dist_of_im_eq (by simp)]; simpa using hy
  rw [mem_ball]
  linarith [dist_triangle z (y : ℂ) (x : ℂ), mem_ball.1 hz.2]

theorem flt_notMem (hUH : U ⊆ H) (x : ℝ) : (x : ℂ) ∉ U := fun h => by
  have : 0 < ((x : ℝ) : ℂ).im := hUH h
  simp at this

theorem flt_ev {x : ℝ} (hx : x ∈ Flt U) : ∀ᶠ z in 𝓝[H] (x : ℂ), z ∈ U := by
  obtain ⟨r, hr, h⟩ := hx
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hr)] with z h1 h2 using h ⟨h1, h2⟩

/-- **The Riemann map along the flat pieces.** -/
theorem exists_rm (hU : IsOpen U) (hUc : IsPreconnected U) (hne : U.Nonempty) (hUH : U ⊆ H) (hsq : QuantumZipper.CA.RMT.HasHoloSqrt U) :
    ∃ K G b, Rmp U K G b := by
  have huniv : U ≠ univ := fun h => flt_notMem hUH 0 (h ▸ mem_univ _)
  obtain ⟨κ, hκ, hκd, G, hG, hGd, hl⟩ := QuantumZipper.CA.RMT.riemann_mapping_of_hasHoloSqrt hU hUc hne huniv hsq
  -- the modulus tends to one
  have hlim : ∀ x ∈ Flt U, Tendsto (fun z => ‖κ z‖) (𝓝[H] (x : ℂ)) (𝓝 1) := by
    intro x hx
    refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
    · have h0 : max a 0 < 1 := max_lt ha one_pos
      have hB : closedBall (0 : ℂ) (max a 0) ⊆ ball 0 1 := closedBall_subset_ball h0
      have hC : IsCompact (G '' closedBall 0 (max a 0)) := (isCompact_closedBall _ _).image_of_continuousOn (hGd.continuousOn.mono hB)
      have hx' : (x : ℂ) ∉ G '' closedBall 0 (max a 0) := by
        rintro ⟨w, hw, e⟩; exact flt_notMem hUH x (e ▸ hG.mapsTo (hB hw))
      filter_upwards [flt_ev hx, mem_nhdsWithin_of_mem_nhds (hC.isClosed.isOpen_compl.mem_nhds hx')] with z h2 h1
      by_contra! h3
      exact h1 ⟨κ z, mem_closedBall_zero_iff.2 (h3.trans (le_max_left _ _)), hl h2⟩
    · filter_upwards [flt_ev hx] with z h2 using (mem_ball_zero_iff.1 (hκ.mapsTo h2)).trans ha
  have hedge : ∀ x ∈ Flt U, ∃ Ψ : ℝ → ℂ, ∃ ρ > 0, Ioo (x - ρ) (x + ρ) ⊆ Flt U ∧ ContinuousOn Ψ (Ioo (x - ρ) (x + ρ)) ∧
      ∀ t ∈ Ioo (x - ρ) (x + ρ), ‖Ψ t‖ = 1 ∧ map κ (𝓝[H] (t : ℂ)) = 𝓝[ball 0 1] (Ψ t) ∧ 𝓝[sphere 0 1] (Ψ t) ≤ map Ψ (𝓝 t) := by
    intro x hx
    obtain ⟨δ, hδ, h1⟩ := Metric.isOpen_iff.1 (isOpen_flt U) x hx
    obtain ⟨r, hr, h2⟩ := hx
    have hs : H ∩ ball (x : ℂ) (min r δ) ⊆ U := (inter_subset_inter_right _ (ball_subset_ball (min_le_left _ _))).trans h2
    obtain ⟨Ψ, ρ, hρ, hρr, h3, h4, -⟩ := edge (ψ := κ) (x := x) (lt_min hr hδ) (hκd.mono hs) (fun z hz => mem_ball_zero_iff.1 (hκ.mapsTo (hs hz))) fun t ht =>
      hlim t (h1 (by
        rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real] at ht
        exact ht.trans_le (min_le_right _ _)))
    refine ⟨Ψ, ρ, hρ, fun t ht => h1 ?_, h3, h4⟩
    rw [mem_ball, Real.dist_eq, abs_lt]
    have := hρr.trans (min_le_right _ _)
    constructor <;> linarith [ht.1, ht.2]
  have hval : ∀ x ∈ Flt U, ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ map κ (𝓝[H] (x : ℂ)) = 𝓝[ball 0 1] ζ := fun x hx => by
    obtain ⟨Ψ, ρ, hρ, -, -, h⟩ := hedge x hx
    have := h x ⟨by linarith, by linarith⟩
    exact ⟨_, this.1, this.2.1⟩
  choose! b hb1 hb2 using hval
  have hb3 : ∀ x ∈ Flt U, ContinuousAt b x ∧ 𝓝[sphere 0 1] (b x) ≤ map b (𝓝 x) := fun x hx => by
    obtain ⟨Ψ, ρ, hρ, h1, h2, h3⟩ := hedge x hx
    have hN : Ioo (x - ρ) (x + ρ) ∈ 𝓝 x := Ioo_mem_nhds (by linarith) (by linarith)
    have e : b =ᶠ[𝓝 x] Ψ := by
      filter_upwards [hN] with t ht
      exact eq_of_D (hb1 t (h1 ht)) ((hb2 t (h1 ht)).symm.trans (h3 t ht).2.1)
    refine ⟨(h2.continuousAt hN).congr e.symm, ?_⟩
    rw [Filter.map_congr e, e.eq_of_nhds]
    exact (h3 x (mem_of_mem_nhds hN)).2.2
  -- the inverse near the boundary
  have hG1 : ∀ x ∈ Flt U, Tendsto G (𝓝[ball 0 1] (b x)) (𝓝[H] (x : ℂ)) := fun x hx => by
    rw [← hb2 x hx, tendsto_map'_iff]
    refine Tendsto.congr' ?_ tendsto_id
    filter_upwards [flt_ev hx] with z hz using (hl hz).symm
  have hbi : InjOn b (Flt U) := fun x hx y hy e => by
    have h1 := (hG1 x hx).mono_right nhdsWithin_le_nhds
    have h2 := (hG1 y hy).mono_right nhdsWithin_le_nhds
    rw [e] at h1
    have := neBot_D (hb1 y hy)
    exact Complex.ofReal_injective (tendsto_nhds_unique h1 h2)
  have hoff : ∀ x ∈ Flt U, b x ∉ ball (0 : ℂ) 1 := fun x hx h => by rw [mem_ball_zero_iff, hb1 x hx] at h; exact lt_irrefl _ h
  let K : ℂ → ℂ := fun z => if z ∈ U then κ z else b z.re
  let G' : ℂ → ℂ := fun w => if w ∈ ball (0 : ℂ) 1 then G w else (Function.invFunOn b (Flt U) w : ℝ)
  have hKU : ∀ z ∈ U, K z = κ z := fun z hz => ite_eq_left hz
  have hKr : ∀ x : ℝ, K x = b x := fun x => by show (if _ then _ else _) = _; rw [ite_eq_right (flt_notMem hUH x), Complex.ofReal_re]
  have hGD : ∀ w ∈ ball (0 : ℂ) 1, G' w = G w := fun w hw => ite_eq_left hw
  have hGb : ∀ x ∈ Flt U, G' (b x) = x := fun x hx => by
    show (if _ then _ else _) = _
    rw [ite_eq_right (hoff x hx), hbi.leftInvOn_invFunOn hx]
  have himg : K '' Clo U = ball 0 1 ∪ b '' Flt U := by
    rw [Clo, image_union]
    congr 1
    · rw [image_congr hKU, hκ.image_eq]
    · rw [image_image]; exact image_congr fun x _ => hKr x
  refine ⟨K, G', b, ?_, hGd.congr hGD, fun x _ => hKr x, hb1, ?_, ?_, ?_, fun x hx A hA => (hb3 x hx).2 (image_mem_map hA)⟩
  · exact hκ.congr fun z hz => (hKU z hz).symm
  · rintro z (hz | ⟨x, hx, rfl⟩)
    · rw [hKU z hz, hGD _ (hκ.mapsTo hz), hl hz]
    · rw [hKr, hGb x hx]
  · rintro z (hz | ⟨x, hx, rfl⟩)
    · refine ContinuousAt.continuousWithinAt ?_
      refine ((hκd.continuousOn.continuousAt (hU.mem_nhds hz))).congr ?_
      filter_upwards [hU.mem_nhds hz] with y hy using (hKU y hy).symm
    · refine ContinuousWithinAt.union ?_ ?_
      · show Tendsto K (𝓝[U] (x : ℂ)) (𝓝 (K x))
        rw [hKr]
        have h1 : Tendsto κ (𝓝[H] (x : ℂ)) (𝓝 (b x)) := (hb2 x hx).le.trans nhdsWithin_le_nhds
        refine (h1.mono_left (nhdsWithin_mono _ hUH)).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with y hy using (hKU y hy).symm
      · show Tendsto K (𝓝[Complex.ofReal '' Flt U] (x : ℂ)) (𝓝 (K x))
        rw [hKr]
        have h1 : Tendsto (fun z : ℂ => b z.re) (𝓝 (x : ℂ)) (𝓝 (b x)) := by
          refine Tendsto.comp (hb3 x hx).1 ?_
          simpa using Complex.continuous_re.tendsto (x : ℂ)
        refine (h1.mono_left nhdsWithin_le_nhds).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with y hy
        obtain ⟨t, -, rfl⟩ := hy
        rw [hKr, Complex.ofReal_re]
  · rw [himg]
    rintro w (hw | ⟨x, hx, rfl⟩)
    · refine ContinuousAt.continuousWithinAt ?_
      refine (hGd.continuousOn.continuousAt (isOpen_ball.mem_nhds hw)).congr ?_
      filter_upwards [isOpen_ball.mem_nhds hw] with y hy using (hGD y hy).symm
    · refine ContinuousWithinAt.union ?_ ?_
      · show Tendsto G' (𝓝[ball 0 1] (b x)) (𝓝 (G' (b x)))
        rw [hGb x hx]
        refine ((hG1 x hx).mono_right nhdsWithin_le_nhds).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with y hy using (hGD y hy).symm
      · show Tendsto G' (𝓝[b '' Flt U] (b x)) (𝓝 (G' (b x)))
        rw [hGb x hx]
        have h1 : 𝓝[b '' Flt U] (b x) ≤ map b (𝓝 x) := (nhdsWithin_mono _ (by rintro _ ⟨t, ht, rfl⟩; exact mem_sphere_zero_iff_norm.2 (hb1 t ht))).trans (hb3 x hx).2
        refine Tendsto.mono_left ?_ h1
        rw [tendsto_map'_iff]
        refine Tendsto.congr' ?_ (Complex.continuous_ofReal.tendsto x)
        filter_upwards [(isOpen_flt U).mem_nhds hx] with t ht using (hGb t ht).symm

end IGBlueprint.Lib.N72_8Fin.Tsn.Tte
