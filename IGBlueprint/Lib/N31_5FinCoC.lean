import IGBlueprint.Lib.N31_5FinCoA

/-!
# Node 31.5, step `Common`: one canonical chart over two bank charts

`Nb K S p r σ`: a chart `σ` of the half disc of radius `r` onto a neighbourhood of `p` on the side `S` of the past `K`.
`cell_charts`: two such charts at one point, over two pasts which are equal near the point, are both read by one canonical
chart of a rational disc with a rational angle.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N31_5Fin.Com

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_1Fin (FlatAt shd half_shd half_sub shd_sub real_shd isOpen_H)
open IGBlueprint.Lib.N27_3Fin (DiskMap BkChart Mb diskMap_of lim_of_flat)
open IGBlueprint.Lib.N27_5FinHR (Pq one_bank)
open IGBlueprint.Lib.N30_2Fin (cell cell_subset isOpen_cell)
open IGBlueprint.Lib.N24_3Fin (E)
open IGBlueprint.Lib.N4_2 (dd)

/-- A chart at a bank of the closed set `K`, on the side `S`. -/
structure Nb (K S : Set ℂ) (p : ℂ) (r : ℝ) (σ : ℂ → ℂ) : Prop where
  rpos : 0 < r
  diff : DifferentiableOn ℂ σ (halfDisk r)
  cont : ContinuousOn σ (shd r)
  inj : InjOn σ (shd r)
  off : ∀ w ∈ halfDisk r, σ w ∉ K
  on : ∀ x ∈ Ioo (-r) r, σ x ∈ K
  zero : σ 0 = p
  side : ∀ w ∈ halfDisk r, σ w ∈ S
  near : ∀ ρ > 0, ∀ᶠ w in 𝓝 p, w ∈ S → w ∈ σ '' halfDisk ρ

section One

variable {K S : Set ℂ} {p : ℂ} {r r' : ℝ} {σ : ℂ → ℂ}

theorem Nb.shrink (h : Nb K S p r σ) (h0 : 0 < r') (h1 : r' ≤ r) : Nb K S p r' σ where
  rpos := h0
  diff := h.diff.mono (half_sub h1)
  cont := h.cont.mono (shd_sub h1)
  inj := h.inj.mono (shd_sub h1)
  off := fun w hw => h.off w (half_sub h1 hw)
  on := fun x hx => h.on x (Ioo_subset_Ioo (by linarith) h1 hx)
  zero := h.zero
  side := fun w hw => h.side w (half_sub h1 hw)
  near := h.near

/-- The compact half disc. -/
def chd (ρ : ℝ) : Set ℂ := {w | 0 ≤ w.im ∧ ‖w‖ ≤ ρ}

theorem isCompact_chd (ρ : ℝ) : IsCompact (chd ρ) := by
  have : chd ρ = closedBall 0 ρ ∩ {w | 0 ≤ w.im} := by
    ext w; simp [chd, and_comm]
  rw [this]
  exact (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)

theorem chd_shd {ρ : ℝ} (h : ρ < r) : chd ρ ⊆ shd r := fun _ hw => ⟨hw.1, hw.2.trans_lt h⟩
theorem half_chd {ρ : ℝ} : halfDisk ρ ⊆ chd ρ := fun _ hw => ⟨le_of_lt hw.1, (mem_ball_zero_iff.1 hw.2).le⟩

theorem half_open (r : ℝ) : IsOpen (halfDisk r) := isOpen_H.inter isOpen_ball

theorem half_conn (r : ℝ) : IsPreconnected (halfDisk r) :=
  ((convex_halfSpace_im_gt 0).inter (convex_ball _ _)).isPreconnected

/-- The inverse of the chart is continuous on a smaller compact half disc. -/
theorem Nb.back (h : Nb K S p r σ) {ρ : ℝ} (hρ : ρ < r) {X : Type*} {l : Filter X} {v : X → ℂ} {x : ℂ}
    (hx : x ∈ shd r) (hv : ∀ᶠ n in l, v n ∈ chd ρ) (ht : Tendsto (fun n => σ (v n)) l (𝓝 (σ x))) :
    Tendsto v l (𝓝 x) := by
  refine tendsto_def.2 fun O hO => ?_
  obtain ⟨V, hVO, hV, hxV⟩ := _root_.mem_nhds_iff.1 hO
  have hC : IsCompact (σ '' (chd ρ \ V)) :=
    ((isCompact_chd ρ).diff hV).image_of_continuousOn (h.cont.mono fun w hw => chd_shd hρ hw.1)
  have hn : σ x ∉ σ '' (chd ρ \ V) := by
    rintro ⟨w, hw, he⟩
    exact hw.2 (h.inj (chd_shd hρ hw.1) hx he ▸ hxV)
  filter_upwards [hv, ht (hC.isClosed.isOpen_compl.mem_nhds hn)] with n h1 h2
  by_contra h3
  exact h2 ⟨v n, ⟨h1, fun h4 => h3 (hVO h4)⟩, rfl⟩

/-- Points above a real point. -/
theorem half_point {x : ℝ} (hx : x ∈ Ioo (-r) r) : (𝓝[halfDisk r] (x : ℂ)).NeBot :=
  mem_closure_iff_nhdsWithin_neBot.1 (shd_closure (real_shd hx))

theorem nhds_half {x : ℝ} (hx : x ∈ Ioo (-r) r) : 𝓝[H] (x : ℂ) ≤ 𝓝[halfDisk r] (x : ℂ) := by
  refine le_of_eq ?_
  have h1 : ball (0 : ℂ) r ∈ 𝓝 (x : ℂ) := isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (real_shd hx).2)
  exact (nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds h1)).symm

theorem Nb.lim (h : Nb K S p r σ) {x : ℝ} (hx : x ∈ Ioo (-r) r) : Tendsto σ (𝓝[halfDisk r] (x : ℂ)) (𝓝 (σ x)) :=
  (h.cont _ (real_shd hx)).mono half_shd

theorem recentre {x : ℝ} {w : ℂ} (hw : w ∈ ball (x : ℂ) (r - |x|)) : w ∈ ball (0 : ℂ) r := by
  rw [mem_ball_zero_iff]
  rw [mem_ball, dist_eq_norm] at hw
  have h1 : ‖(x : ℂ)‖ = |x| := by rw [Complex.norm_real, Real.norm_eq_abs]
  linarith [norm_add_le (w - x) (x : ℂ), congrArg norm (sub_add_cancel w (x : ℂ))]

/-- The chart at a real point as a chart of a domain of the complement of `K`. -/
theorem Nb.bk (h : Nb K S p r σ) {Ω : Set ℂ} (hΩ : MapsTo σ (halfDisk r) Ω) (hd : Disjoint Ω K) {x : ℝ}
    (hx : x ∈ Ioo (-r) r) : BkChart Ω σ x (r - |x|) (σ x) := by
  have hsub : H ∩ ball (x : ℂ) (r - |x|) ⊆ halfDisk r := fun w hw => ⟨hw.1, recentre hw.2⟩
  have hreal : ∀ t : ℝ, (t : ℂ) ∈ ball (x : ℂ) (r - |x|) → t ∈ Ioo (-r) r := fun t ht => by
    have := mem_ball_zero_iff.1 (recentre ht)
    rw [Complex.norm_real, Real.norm_eq_abs] at this
    exact abs_lt.1 this
  refine ⟨by linarith [abs_lt.2 hx], h.diff.mono hsub, h.inj.mono (hsub.trans half_shd), hΩ.mono_left hsub,
    fun t ht L hL hLc => ?_, (h.lim hx).mono_left (nhds_half hx)⟩
  have h1 : σ t ∉ L := fun hh => disjoint_left.1 hd (hL hh) (h.on t (hreal t ht))
  exact ((h.lim (hreal t ht)).mono_left (nhds_half (hreal t ht))) (hLc.isClosed.isOpen_compl.mem_nhds h1)

/-- The chart maps small half discs into a neighbourhood of the point. -/
theorem Nb.small (h : Nb K S p r σ) {O : Set ℂ} (hO : O ∈ 𝓝 p) : ∃ r' ∈ Ioc 0 r, MapsTo σ (shd r') O := by
  have h0 : (0 : ℂ) ∈ shd r := ⟨by simp, by simpa using h.rpos⟩
  have h1 := h.cont 0 h0
  have h2 : σ ⁻¹' O ∈ 𝓝[shd r] (0 : ℂ) := h1 (by rw [h.zero]; exact hO)
  obtain ⟨η, hη, hb⟩ := Metric.mem_nhdsWithin_iff.1 h2
  exact ⟨min r η, ⟨lt_min h.rpos hη, min_le_left _ _⟩, fun w hw =>
    hb ⟨mem_ball_zero_iff.2 (hw.2.trans_le (min_le_right _ _)), shd_sub (min_le_left _ _) hw⟩⟩

end One

/-- **A boundary point of one chart in the other one.** -/
theorem transfer {K K' S : Set ℂ} {p : ℂ} {r r' : ℝ} {σ σ' : ℂ → ℂ} (h : Nb K S p r σ) (h' : Nb K' S p r' σ')
    {O : Set ℂ} (hO : O ∈ 𝓝 p) (hK : K ∩ O ⊆ K') : ∃ O' ∈ 𝓝 p, ∀ x ∈ Ioo (-r) r, σ x ∈ O' →
      ∃ x' ∈ Ioo (-r') r', σ' x' = σ x ∧ ∀ {φ : ℂ → ℂ} {q : ℂ}, Tendsto (fun w => φ (σ w)) (𝓝[H] (x : ℂ)) (𝓝 q) →
        Tendsto (fun w => φ (σ' w)) (𝓝[H] (x' : ℂ)) (𝓝 q) := by
  have hr := h.rpos
  have hr' := h'.rpos
  obtain ⟨V, hV, hVo, hpV⟩ := _root_.mem_nhds_iff.1 (inter_mem hO ((h.near (r / 2) (by linarith)).and
    (h'.near (r' / 2) (by linarith))))
  refine ⟨V, hVo.mem_nhds hpV, fun x hx hxV => ?_⟩
  have := half_point hx
  -- the point is in the image of the other chart
  have h1 : σ x ∈ σ' '' chd (r' / 2) := by
    have hc : IsCompact (σ' '' chd (r' / 2)) :=
      (isCompact_chd _).image_of_continuousOn (h'.cont.mono (chd_shd (by linarith)))
    refine hc.isClosed.mem_of_tendsto (h.lim hx) ?_
    filter_upwards [self_mem_nhdsWithin, (h.lim hx) (hVo.mem_nhds hxV)] with w hw hwV
    exact image_mono half_chd ((hV hwV).2.2 (h.side w hw))
  obtain ⟨v, hv, hve⟩ := h1
  have hvs : v ∈ shd r' := chd_shd (by linarith) hv
  have him : v.im = 0 := by
    by_contra h0
    refine h'.off v ⟨lt_of_le_of_ne hv.1 (Ne.symm h0), mem_ball_zero_iff.2 hvs.2⟩ ?_
    rw [hve]; exact hK ⟨h.on x hx, (hV hxV).1⟩
  have hvr : ((v.re : ℝ) : ℂ) = v := Complex.ext (by simp) (by simp [him])
  have hx' : v.re ∈ Ioo (-r') r' := by
    have := hvs.2
    rw [← hvr, Complex.norm_real, Real.norm_eq_abs] at this
    exact abs_lt.1 this
  refine ⟨v.re, hx', by rw [hvr, hve], fun {φ q} hq => ?_⟩
  -- the points of the other chart, read in the first one
  have h2 : ∀ᶠ w in 𝓝[H] ((v.re : ℝ) : ℂ), ∃ y ∈ halfDisk (r / 2), σ y = σ' w := by
    have h3 := (h'.lim hx').mono_left (nhds_half hx')
    rw [hvr, hve] at h3
    have h4 := nhds_half hx' self_mem_nhdsWithin
    rw [hvr] at h4 ⊢
    filter_upwards [h4, h3 (hVo.mem_nhds hxV)] with w hw hwV using (hV hwV).2.1 (h'.side w hw)
  let y : ℂ → ℂ := fun w => Classical.epsilon fun y => y ∈ halfDisk (r / 2) ∧ σ y = σ' w
  have h3 : ∀ᶠ w in 𝓝[H] ((v.re : ℝ) : ℂ), y w ∈ halfDisk (r / 2) ∧ σ (y w) = σ' w :=
    h2.mono fun w hw => Classical.epsilon_spec (p := fun y => y ∈ halfDisk (r / 2) ∧ σ y = σ' w) hw
  have h4 : Tendsto y (𝓝[H] ((v.re : ℝ) : ℂ)) (𝓝 (x : ℂ)) := by
    refine h.back (ρ := r / 2) (by linarith) (real_shd hx) (h3.mono fun w hw => half_chd hw.1) ?_
    have h5 := (h'.lim hx').mono_left (nhds_half hx')
    rw [hvr, hve] at h5
    rw [hvr] at h3 ⊢
    exact h5.congr' (h3.mono fun w hw => hw.2.symm)
  have h5 : Tendsto y (𝓝[H] ((v.re : ℝ) : ℂ)) (𝓝[H] (x : ℂ)) :=
    tendsto_nhdsWithin_iff.2 ⟨h4, h3.mono fun w hw => hw.1.1⟩
  refine (hq.comp h5).congr' (h3.mono fun w hw => ?_)
  show φ (σ (y w)) = _
  rw [hw.2]

end IGBlueprint.Lib.N31_5Fin.Com
