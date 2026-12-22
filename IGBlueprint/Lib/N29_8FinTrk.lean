import IGBlueprint.Lib.N29_8FinHyd
import IGBlueprint.Lib.N29_4FinEdge
import InteractingSLE.Spec.ZhanGT4.CrosscutInterior
import InteractingSLE.Spec.Dimension.TraceBridge
import InteractingSLE.Spec.Sec7.Lemma76EJunction

/-!
# Node 29.8: the hydrodynamic inverse of a half path at the boundary

`Fi a t` is the inverse map. It stays near the identity, takes the driver to the tip, the points between
the edges to the track and the points beyond the edges to real points beyond the extents.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N29_8Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_4Fin InteractingSLE
open SupercriticalConformalCovariance (IsConformalBijection)
open QuantumZipper (Hbar)
local notation "QH" => QuantumZipper.H

/-- The hydrodynamic inverse in finite coordinates. -/
def Fi (a : HalfPath) (t : ℝ≥0) : ℂ → ℂ := localCoord (a.f t)

variable {a : HalfPath} {s t T : ℝ≥0} {d : Side} {x y : ℝ}

section
variable (ha : a.valid)
include ha

theorem Fi_conf (t : ℝ≥0) : IsConformalBijection (Fi a t) QH (QH \ Kf a t) :=
  Hydro.isConformalBijection_localCoord (hydro ha t).1.1

theorem Gf_Fi {z : ℂ} (hz : z ∈ QH) : Gf a t (Fi a t z) = z :=
  (Hydro.isHydro_unique (hull ha t) rfl (hydro ha t)).2 _ (mapOut ha t) z hz

theorem Fi_Gf {z : ℂ} (hz : z ∈ QH \ Kf a t) : Fi a t (Gf a t z) = z := by
  obtain ⟨w, hw, rfl⟩ := (Fi_conf ha t).2.surjOn hz
  rw [Gf_Fi ha hw]

theorem Fi_near (t : ℝ≥0) : ∃ C, 0 < C ∧ ∀ z ∈ QH, ‖Fi a t z - z‖ ≤ C := by
  obtain ⟨M, hM⟩ := (mapOut ha t).exists_norm_sub_le (hull ha t)
  refine ⟨max M 1, by positivity, fun z hz => ?_⟩
  have := hM _ ((Fi_conf ha t).2.mapsTo hz)
  rw [Gf_Fi ha hz, norm_sub_rev] at this
  exact this.trans (le_max_left _ _)

theorem Fi_nearId (t : ℝ≥0) : NearId (Fi a t) := by
  obtain ⟨C, hC, hn⟩ := Fi_near ha t
  have hE := (hydro ha t).1
  have hfin : ∀ z : ℂ, 0 ≤ z.im → ∃ w : ℂ, a.f t (pt z) = pt w ∧
      Tendsto (Fi a t) (𝓝[QH] z) (𝓝 w) := fun z hz => by
    have hne : (𝓝[QH] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by
      have : z ∈ Hbar := hz
      rwa [← closure_H] at this)
    have h1 : Tendsto (fun v : ℂ => a.f t (pt v)) (𝓝[QH] z) (𝓝 (a.f t (pt z))) := by
      refine (hE.2 (pt z) (N4_5.pt_mem_closure_half hz)).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨(OnePoint.continuous_coe.tendsto z).mono_left nhdsWithin_le_nhds, ?_⟩)
      filter_upwards [self_mem_nhdsWithin] with v hv
      exact subset_closure ⟨v, hv, rfl⟩
    have h2 : ∀ᶠ v in 𝓝[QH] z, a.f t (pt v) ∈ pt '' closedBall z (C + 1) := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z one_pos)] with v hv hvb
      obtain ⟨w, hw, he⟩ := hE.1.2.2.1.mapsTo (show pt v ∈ half from ⟨v, hv, rfl⟩)
      refine ⟨w, ?_, he⟩
      have h3 := hn v hv
      rw [show Fi a t v = w from Hydro.localCoord_pt he.symm] at h3
      rw [mem_closedBall, dist_eq_norm]
      calc ‖w - z‖ = ‖(w - v) + (v - z)‖ := by ring_nf
        _ ≤ ‖w - v‖ + ‖v - z‖ := norm_add_le _ _
        _ ≤ C + 1 := add_le_add h3 (by rw [← dist_eq_norm]; exact (mem_ball.1 hvb).le)
    have hcl : IsClosed (pt '' closedBall z (C + 1)) :=
      ((isCompact_closedBall z (C + 1)).image OnePoint.continuous_coe).isClosed
    obtain ⟨w, -, hw⟩ := hcl.mem_of_tendsto h1 h2
    refine ⟨w, hw.symm, ?_⟩
    have h4 := (N4_5.continuousAt_value (p := a.f t (pt z)) (by rw [← hw]; exact OnePoint.coe_ne_infty w)).tendsto.comp h1
    have h5 : value (a.f t (pt z)) = w := by rw [← hw]; rfl
    rw [h5] at h4; exact h4
  have hcl0 : ContinuousOn (Fi a t) {z : ℂ | 0 ≤ z.im} := by
    intro z hz
    obtain ⟨w, hw, -⟩ := hfin z hz
    have h1 : ContinuousWithinAt (fun v : ℂ => a.f t (pt v)) {z : ℂ | 0 ≤ z.im} z :=
      ContinuousWithinAt.comp (hE.2 (pt z) (N4_5.pt_mem_closure_half hz))
        OnePoint.continuous_coe.continuousWithinAt fun v hv => N4_5.pt_mem_closure_half hv
    exact ContinuousAt.comp_continuousWithinAt (f := fun v : ℂ => a.f t (pt v)) (x := z)
      (N4_5.continuousAt_value (by rw [hw]; exact OnePoint.coe_ne_infty w)) h1
  refine ⟨(Fi_conf ha t).1, (Fi_conf ha t).2.injOn, hcl0, C, hC, fun z hz => ?_⟩
  have hne : (𝓝[QH] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by
    have : z ∈ Hbar := hz
    rwa [← closure_H] at this)
  have h1 : Tendsto (Fi a t) (𝓝[QH] z) (𝓝 (Fi a t z)) :=
    (hcl0 z hz).mono_left (nhdsWithin_mono z fun v (hv : 0 < v.im) => le_of_lt hv)
  refine le_of_tendsto (h1.sub (tendsto_id.mono_left nhdsWithin_le_nhds)).norm ?_
  filter_upwards [self_mem_nhdsWithin] with v hv using hn v hv

theorem Fi_lim (t : ℝ≥0) (y : ℝ) : Tendsto (Fi a t) (𝓝[QH] (y : ℂ)) (𝓝 (Fi a t y)) :=
  ((Fi_nearId ha t).cont y (by simp)).mono_left (nhdsWithin_mono _ fun v (hv : 0 < v.im) => le_of_lt hv)

theorem Fi_Bv (hx : a.extent d t < d.sign * x) : Fi a t (Bv a t x) = x := by
  obtain ⟨ρ, hρ, hd⟩ := N29_4Fin.free ha hx
  have h1 := N29_3R.tendsto_bv (hull ha t) (mapOut ha t) hρ hd
  have hre : N29_3R.bv (Gf a t) x = (Bv a t x : ℂ) :=
    Complex.ext (by simp [Bv]) (by rw [N29_3R.im_bv (hull ha t) (mapOut ha t) hρ hd]; simp)
  rw [hre] at h1
  have hev : ∀ᶠ z in 𝓝[QH] (x : ℂ), z ∈ QH \ Kf a t := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hρ)] with z hz hzb
    exact ⟨hz, fun hK => Set.disjoint_left.1 hd hzb hK⟩
  have h2 := (Fi_lim ha t (Bv a t x)).comp (tendsto_nhdsWithin_iff.2
    ⟨h1, hev.mono fun z hz => (mapOut ha t).1.2.mapsTo hz⟩)
  have := N29_3R.neBot x
  refine tendsto_nhds_unique h2 (Tendsto.congr' ?_ (tendsto_id.mono_left nhdsWithin_le_nhds))
  filter_upwards [hev] with z hz
  exact (Fi_Gf ha hz).symm

/-- Every point beyond the edge is the value of a point beyond the extent. -/
theorem exists_Bv (hy : d.sign * a.edge d t < d.sign * y) :
    ∃ x : ℝ, a.extent d t < d.sign * x ∧ Bv a t x = y := by
  have hσ := sign_or d
  obtain ⟨hmono, hbdd, -⟩ := N29_3M.tendsto_edge (hull ha t) (mapOut ha t) hσ
    (fun y hy => N29_4Fin.free ha (s := d) (t := t) hy)
  have hF : ∀ r, N29_3M.F (Gf a t) d.sign r = d.sign * Bv a t (d.sign * r) := fun r => rfl
  obtain ⟨_, ⟨r₁, hr₁, rfl⟩, h1⟩ := exists_lt_of_csInf_lt (nonempty_Ioi.image _)
    (by rw [← (edge_sInf ha).2]; exact hy)
  obtain ⟨M, hM⟩ := N29_3R.abs_bv_sub_le (hull ha t) (mapOut ha t)
  have hbd : ∀ r > a.extent d t, |d.sign * Bv a t (d.sign * r) - r| ≤ M := fun r hr => by
    have h2 := hM (d.sign * r) (N29_4Fin.free ha (s := d) (by rw [sgn_mul]; exact hr))
    have : d.sign * Bv a t (d.sign * r) - r = d.sign * (Bv a t (d.sign * r) - d.sign * r) := by
      rw [mul_sub, sgn_mul]
    rw [this, abs_mul, abs_sign, one_mul]; exact h2
  set r₂ := max r₁ (d.sign * y + M) with hr₂
  have hr₂' : a.extent d t < r₂ := lt_of_lt_of_le hr₁ (le_max_left _ _)
  have h3 : d.sign * y ≤ d.sign * Bv a t (d.sign * r₂) := by
    have := (abs_le.1 (hbd r₂ hr₂')).1
    linarith [le_max_right r₁ (d.sign * y + M)]
  have hcont : ContinuousOn (fun r => d.sign * Bv a t (d.sign * r)) (Icc r₁ r₂) := by
    intro r hr
    obtain ⟨ρ, hρ, hd⟩ := N29_4Fin.free ha (s := d) (t := t) (y := d.sign * r)
      (by rw [sgn_mul]; exact lt_of_lt_of_le hr₁ hr.1)
    obtain ⟨b, -, -, h⟩ := N29_3R.hasDerivAt_bv (hull ha t) (mapOut ha t) hρ hd
    have h4 : ContinuousAt (fun r => Bv a t (d.sign * r)) r :=
      ContinuousAt.comp (g := Bv a t) (f := fun r => d.sign * r) h.continuousAt
        (continuous_const.mul continuous_id).continuousAt
    exact (continuousAt_const.mul h4).continuousWithinAt
  obtain ⟨r, hr, he⟩ := intermediate_value_Icc (le_max_left _ _) hcont ⟨by rw [← hF]; exact h1.le, h3⟩
  refine ⟨d.sign * r, by rw [sgn_mul]; exact lt_of_lt_of_le hr₁ hr.1, ?_⟩
  have := congrArg (fun v => d.sign * v) he
  simpa only [sgn_mul] using this

/-- **Points beyond an edge** go to real points beyond the extent, off the track. -/
theorem Fi_out (hy : d.sign * a.edge d t < d.sign * y) :
    ∃ x : ℝ, a.extent d t < d.sign * x ∧ Fi a t y = x ∧ (x : ℂ) ∉ a.track t := by
  obtain ⟨x, hx, he⟩ := exists_Bv ha hy
  refine ⟨x, hx, by rw [← he]; exact Fi_Bv ha hx, fun h => ?_⟩
  refine absurd (le_csSup (N29_3M.bddAbove_S ha.1 (sign_or d) t) ?_) (not_le.2 hx)
  exact ⟨(extent_nonneg ha d t).trans hx.le, by rw [sgn_mul]; exact h⟩

/-- The edges go to the extents. -/
theorem Fi_edge : Fi a t (a.edge d t) = ((d.sign * a.extent d t : ℝ) : ℂ) := by
  have h1 := (Complex.continuous_ofReal.tendsto _).comp (tendsto_edge ha (s := d) (t := t))
  have h2 : Tendsto (Fi a t) (𝓝[{z : ℂ | 0 ≤ z.im}] (a.edge d t : ℂ)) (𝓝 (Fi a t (a.edge d t))) :=
    (Fi_nearId ha t).cont _ (by simp)
  have h3 := h2.comp (tendsto_nhdsWithin_iff.2 ⟨h1, Eventually.of_forall fun r => by simp⟩)
  have h4 : Tendsto (fun r : ℝ => ((d.sign * r : ℝ) : ℂ)) (𝓝[>] (a.extent d t))
      (𝓝 ((d.sign * a.extent d t : ℝ) : ℂ)) :=
    ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).tendsto _).mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique h3 (h4.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (Fi_Bv ha (d := d) (by rw [sgn_mul]; exact hr)).symm

/-- A real point goes to the closed set of the track and the real line, outside the exterior. -/
theorem Fi_bdry (y : ℝ) : Fi a t y ∈ closure (QH \ Kf a t) ∧ Fi a t y ∉ QH \ Kf a t ∧
    ((Fi a t y).im = 0 ∨ Fi a t y ∈ a.track t) := by
  have hc := Fi_lim ha t y
  have := N29_3R.neBot y
  have h1 : Fi a t y ∈ closure (QH \ Kf a t) := mem_closure_of_tendsto hc
    (by filter_upwards [self_mem_nhdsWithin] with z hz using (Fi_conf ha t).2.mapsTo hz)
  have hKb : IsCompact (a.η '' Icc 0 t) := N29_3.isCompact_image ha.1 t
  have ho : IsOpen (QH \ Kf a t) := isOpen_H_diff_fillH hKb.isBounded
  have h2 : Fi a t y ∉ QH \ Kf a t := fun h => by
    have h3 := ((mapOut ha t).1.1.continuousOn.continuousAt (ho.mem_nhds h)).tendsto.comp hc
    have h4 : Gf a t (Fi a t y) = (y : ℂ) := by
      refine tendsto_nhds_unique h3 (Tendsto.congr' ?_ (tendsto_id.mono_left nhdsWithin_le_nhds))
      filter_upwards [self_mem_nhdsWithin] with z hz using (Gf_Fi ha hz).symm
    have h5 : Gf a t (Fi a t y) ∈ QH := (mapOut ha t).1.2.mapsTo h
    rw [h4] at h5
    exact absurd (show 0 < (y : ℂ).im from h5) (by simp)
  refine ⟨h1, h2, ?_⟩
  have h3 := frontier_H_diff_fillH_subset hKb.isBounded (a := Fi a t y) ?_
  · rcases h3 with h | h
    · exact Or.inl h
    · rw [hKb.isClosed.closure_eq] at h; exact Or.inr h
  · exact ⟨h1, fun h => h2 (interior_subset h)⟩

end

end IGBlueprint.Lib.N29_8Fin
