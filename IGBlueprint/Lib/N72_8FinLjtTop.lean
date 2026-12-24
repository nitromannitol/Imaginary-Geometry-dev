import IGBlueprint.Lib.N11_3FinAft
import IGBlueprint.Lib.N64_8FinExt
import IGBlueprint.Lib.N72_8FinLstBnk

/-!
# Node 72.8, `LandJoinT`: the chart of the cut near the landing

`img_near`: a chart of a part of the half-plane which is a homeomorphism up to the boundary covers all points of the half-plane near the image of a boundary point around which
the boundary goes to the boundary. `off_near`: there the chart has a point which is not on a given compact part of the walk.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Ljt

open IGBlueprint IGBlueprint.Lib

/-- **The chart covers the half-plane near the image of a free boundary point.** -/
theorem img_near {f : SphereMap} {U : Region} (hf : IsUniformization f half U) (hU : U ⊆ half) (hc : ContinuousOn f (closure half)) (hi : InjOn f (closure half))
    {O : Region} (hO : IsOpen O) {y₀ : ℝ} (h0 : realPt y₀ ∈ O) (hb : ∀ y : ℝ, realPt y ∈ O → f (realPt y) ∉ half) :
    ∀ᶠ z in 𝓝[half] (f (realPt y₀)), z ∈ f '' (O ∩ half) := by
  have m0 : realPt y₀ ∈ closure half := N9_8.realPt_mem_closure_half y₀
  set O' : Region := O ∩ {pole}ᶜ with hO'
  have oO : IsOpen O' := hO.inter isOpen_compl_singleton
  have h0' : realPt y₀ ∈ O' := ⟨h0, OnePoint.coe_ne_infty _⟩
  have hK : IsCompact (closure half \ O') := (isClosed_closure.sdiff oO).isCompact
  have hKc : IsClosed (f '' (closure half \ O')) := (hK.image_of_continuousOn (hc.mono diff_subset)).isClosed
  have hn : f (realPt y₀) ∉ f '' (closure half \ O') := by
    rintro ⟨u, hu, e⟩
    rw [hi hu.1 m0 e] at hu; exact hu.2 h0'
  have hcl : IsClosed (f '' closure half) := (isClosed_closure.isCompact.image_of_continuousOn hc).isClosed
  obtain ⟨N, hN, Np, Nh, NP⟩ := N64_8Fin.half_conn (f (realPt y₀)) (fun z => z ∉ f '' (closure half \ O')) (nhdsWithin_le_nhds (hKc.isOpen_compl.mem_nhds hn))
  have hop : IsOpen (f '' (O' ∩ half)) := N11_3Fin.open_img hf hU (oO.inter N17_2Far.isOpen_half) inter_subset_right
  have hne : (𝓝[half] (realPt y₀)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 m0
  have ht : Tendsto f (𝓝[half] (realPt y₀)) (𝓝[half] (f (realPt y₀))) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(hc _ m0).mono_left (nhdsWithin_mono _ subset_closure), ?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz using hU (hf.2.2.1.mapsTo hz)
  obtain ⟨z, z1, z2, z3⟩ := ((ht.eventually hN).and ((eventually_mem_set.2 (nhdsWithin_le_nhds (oO.mem_nhds h0'))).and (eventually_mem_set.2 self_mem_nhdsWithin))).exists
  have hsub : N ⊆ f '' (O' ∩ half) := by
    refine Np.subset_of_closure_inter_subset hop ⟨f z, z1, z, ⟨z2, z3⟩, rfl⟩ ?_
    rintro w ⟨hw, hwN⟩
    obtain ⟨u, hu, rfl⟩ := closure_minimal (image_mono (inter_subset_right.trans subset_closure)) hcl hw
    have hu' : u ∈ O' := by by_contra h; exact NP _ hwN ⟨u, ⟨hu, h⟩, rfl⟩
    refine ⟨u, ⟨hu', ?_⟩, rfl⟩
    rcases N7_3Fin.closed_cases hu with h | rfl | ⟨y, rfl⟩
    · exact h
    · exact absurd rfl hu'.2
    · exact absurd (Nh hwN) (hb y hu'.1)
  filter_upwards [hN] with w hw
  obtain ⟨u, hu, e⟩ := hsub hw
  exact ⟨u, ⟨hu.1.1, hu.2⟩, e⟩

/-- **Near the landing the chart has points off the walk before and after the piece.** -/
theorem off_near {f : SphereMap} {U : Region} (hf : IsUniformization f half U) (hU : U ⊆ half) (hc : ContinuousOn f (closure half)) (hi : InjOn f (closure half))
    {O : Region} (hO : IsOpen O) (hb : ∀ y : ℝ, realPt y ∈ O → f (realPt y) ∉ half) {R : Curve} (hR : R.Simple) (hRc : R.trace ⊆ closure half) (hR1 : R.finish = pole)
    {q v w : ℝ} (hq : 0 ≤ q) (hv : v ∈ Ioo q w) (hw : w ≤ 1) (hvO : R.run v ∈ O) (hvn : f (R.run v) ∉ half) :
    ∀ᶠ z in 𝓝[half] (f (R.run v)), ∃ y ∈ O ∩ half, f y = z ∧ ∀ o ∈ Icc (0 : ℝ) 1, o ∉ Icc q w → R.run o ≠ y := by
  have mv : v ∈ Icc (0 : ℝ) 1 := ⟨hq.trans hv.1.le, hv.2.le.trans hw⟩
  have cv : R.run v ∈ closure half := hRc ⟨v, mv, rfl⟩
  obtain ⟨y₀, ey⟩ : ∃ y₀ : ℝ, R.run v = realPt y₀ := by
    rcases N7_3Fin.closed_cases cv with h | h | h
    · exact absurd (hU (hf.2.2.1.mapsTo h)) hvn
    · exact absurd (hR mv ⟨zero_le_one, le_rfl⟩ (h.trans hR1.symm)) (hv.2.trans_le hw).ne
    · exact h
  set I : Set ℝ := Icc 0 q ∪ Icc w 1 with hI
  have sI : I ⊆ Icc 0 1 := union_subset (Icc_subset_Icc le_rfl (hv.1.le.trans mv.2)) (Icc_subset_Icc (mv.1.trans hv.2.le) le_rfl)
  have hK : IsClosed ((fun o => f (R.run o)) '' I) := by
    refine ((isCompact_Icc.union isCompact_Icc).image_of_continuousOn ?_).isClosed
    exact hc.comp (N17_2Window.continuous_run R).continuousOn fun o ho => hRc ⟨o, sI ho, rfl⟩
  have hn : f (R.run v) ∉ (fun o => f (R.run o)) '' I := by
    rintro ⟨o, ho, e⟩
    have h1 : o = v := hR (sI ho) mv (hi (hRc ⟨o, sI ho, rfl⟩) cv e)
    rcases ho with h | h
    · exact absurd (h1 ▸ h.2) (not_le.2 hv.1)
    · exact absurd (h1 ▸ h.1) (not_le.2 hv.2)
  have h1 := img_near hf hU hc hi hO (y₀ := y₀) (ey ▸ hvO) hb
  rw [← ey] at h1
  filter_upwards [h1, nhdsWithin_le_nhds (hK.isOpen_compl.mem_nhds hn)] with z hz hz'
  obtain ⟨y, hy, e⟩ := hz
  refine ⟨y, hy, e, fun o ho hoI he => hz' ⟨o, ?_, by show f (R.run o) = z; rw [he, e]⟩⟩
  rcases le_or_gt o q with h | h
  · exact Or.inl ⟨ho.1, h⟩
  · exact Or.inr ⟨not_lt.1 fun h2 => hoI ⟨h.le, h2.le⟩, ho.2⟩

/-- A punctured statement near a boundary point, on a half disc. -/
theorem half_ball {E : SphereMap} (hE : ContinuousOn E (closure half)) (hEh : MapsTo E half half) (y : ℝ) {P : Sph → Prop} (hP : ∀ᶠ z in 𝓝[half] (E (realPt y)), P z) :
    ∃ r > 0, ∀ u : ℂ, 0 < u.im → ‖u - y‖ < r → P (E (pt u)) := by
  have m0 : realPt y ∈ closure half := N9_8.realPt_mem_closure_half y
  have ht : Tendsto E (𝓝[half] (realPt y)) (𝓝[half] (E (realPt y))) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(hE _ m0).mono_left (nhdsWithin_mono _ subset_closure), ?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz using hEh hz
  obtain ⟨W, hW, hy, h1⟩ := mem_nhdsWithin.1 (ht.eventually hP)
  obtain ⟨r, hr, h2⟩ := Metric.isOpen_iff.1 (hW.preimage OnePoint.continuous_coe) (y : ℂ) hy
  exact ⟨r, hr, fun u hu hur => h1 ⟨h2 (by rwa [mem_ball, dist_eq_norm]), ⟨u, hu, rfl⟩⟩⟩

variable {p : ConeProfile} {x : DiskPair} {d : IGBlueprint.ConeCollision}

/-- One turn more in the cover is over the same point. -/
theorem cone_cl (hd : d.record p x) {z : ℂ} (hz : 0 ≤ z.im) (n : ℕ) : coneProjection (d.embed (pt (z + n))) = coneProjection (d.embed (pt z)) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h2, -, -, -, h3, -⟩ := hd.1
  have h4 : ∀ w : ℂ, 0 ≤ w.im → coneProjection (d.embed (pt w)) = d.chart (pt (Complex.exp (fullTurn * Complex.I * w))) := fun w hw => by
    have := h3 (N4_5.pt_mem_closure_half hw)
    rw [h2] at this
    refine this.trans (congrArg d.chart ?_)
    unfold IGBlueprint.ConeCollision.raw
    rw [ite_eq_right (show pt w ≠ pole from OnePoint.coe_ne_infty _)]; rfl
  rw [h4 _ (by simpa using hz), h4 _ hz]
  congr 2
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨n, ?_⟩
  unfold fullTurn
  push_cast; ring

end IGBlueprint.Lib.N72_8Fin.Ljt
