import IGBlueprint.Lib.N31_5FinCoC

/-!
# Node 31.5, step `Common`: one canonical chart over two bank charts

`cell_charts`: two bank charts at one point and on one side, over two pasts which are equal near the point, are both read
by one canonical chart of a rational disc with a rational angle.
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
open IGBlueprint.Lib.N30_2Fin (cell cell_subset isOpen_cell cellOK exists_cell_map)
open IGBlueprint.Lib.N24_3Fin (E)
open IGBlueprint.Lib.N4_2 (dd)

/-- The normalized disk map of a cell. -/
theorem exists_disk {K : Set ℂ} (hKc : IsClosed K) (hKp : IsPreconnected K) {c w : ℂ} {ρ : ℝ}
    (hw : w ∈ ball c ρ \ K) (hout : ¬ K ⊆ closedBall c ρ) :
    ∃ F φ, DiskMap (cell c ρ w K) F φ ∧ F 0 = w ∧ 0 < (deriv F 0).re ∧ (deriv F 0).im = 0 := by
  obtain ⟨F, -, hF⟩ := exists_cell_map (X := Unit) (K := fun _ => K) (fun _ => hKc) (fun _ => hKp)
    (fun _ _ => .of_discrete) c ρ w
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hF () ⟨hw, hout⟩
  have h5 := Complex.pos_iff.1 h4
  exact ⟨F (), Function.invFunOn (F ()) (ball 0 1), diskMap_of (isOpen_cell hKc) h1 h2 fun v hv =>
    h2.injOn.leftInvOn_invFunOn hv, h3, h5.1, h5.2.symm⟩

/-- A real point with a rational angle. -/
theorem exists_angle {Λ : ℂ → ℂ} {r η : ℝ} (hr : 0 < r) (hη : 0 < η) (hΛ : FlatAt Λ 0 r) :
    ∃ x ∈ Ioo (-r) r, |x| < η ∧ ∃ β : ℚ, (Λ x).re = β := by
  set y := min r η / 2 with hy
  have hm : 0 < min r η := lt_min hr hη
  have h0 : 0 < y := by rw [hy]; linarith
  have h1 : y < r := by rw [hy]; linarith [min_le_left r η]
  have h2 : y < η := by rw [hy]; linarith [min_le_right r η]
  have hmem : ∀ x ∈ uIcc (-y) y, (x : ℂ) ∈ ball ((0 : ℝ) : ℂ) r := fun x hx => by
    rw [uIcc_of_le (by linarith)] at hx
    rw [Complex.ofReal_zero, mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith [hx.1, hx.2]
  have hne : (Λ ((-y : ℝ) : ℂ)).re ≠ (Λ (y : ℂ)).re := fun h => by
    have m1 := hmem _ left_mem_uIcc
    have m2 := hmem _ right_mem_uIcc
    have := hΛ.inj m1 m2 (Complex.ext h (by
      rw [hΛ.real _ m1 (Complex.ofReal_im _), hΛ.real _ m2 (Complex.ofReal_im _)]))
    have := Complex.ofReal_injective this
    linarith
  obtain ⟨β, hβ1, hβ2⟩ := exists_rat_btwn (min_lt_max.2 hne)
  have hc : ContinuousOn (fun x : ℝ => (Λ x).re) (uIcc (-y) y) :=
    Complex.continuous_re.comp_continuousOn (hΛ.diff.continuousOn.comp (by fun_prop) fun x hx => hmem x hx)
  obtain ⟨x, hx, hxβ⟩ := intermediate_value_uIcc hc (show (β : ℝ) ∈ uIcc _ _ from ⟨hβ1.le, hβ2.le⟩)
  rw [uIcc_of_le (by linarith)] at hx
  exact ⟨x, ⟨by linarith [hx.1], by linarith [hx.2]⟩, by rw [abs_lt]; constructor <;> linarith [hx.1, hx.2], β, hxβ⟩

/-- A rational disc around a point. -/
theorem exists_disc (p : ℂ) {ε : ℝ} (hε : 0 < ε) : ∃ (c : ℚ × ℚ) (ρ : ℚ), p ∈ ball (rp c) ρ ∧
    closedBall (rp c) ρ ⊆ ball p ε := by
  obtain ⟨a, ha⟩ := exists_rat_near p.re (show (0 : ℝ) < ε / 16 by linarith)
  obtain ⟨b, hb⟩ := exists_rat_near p.im (show (0 : ℝ) < ε / 16 by linarith)
  obtain ⟨ρ, h1, h2⟩ := exists_rat_btwn (show ε / 4 < ε / 2 by linarith)
  have h3 : ‖p - rp (a, b)‖ ≤ ε / 8 := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have e1 : (p - rp (a, b)).re = p.re - a := rfl
    have e2 : (p - rp (a, b)).im = p.im - b := rfl
    rw [e1, e2]; linarith
  refine ⟨(a, b), ρ, by rw [mem_ball, dist_eq_norm]; linarith, fun w hw => ?_⟩
  rw [mem_closedBall, dist_eq_norm] at hw
  rw [mem_ball, dist_eq_norm]
  have : w - p = (w - rp (a, b)) - (p - rp (a, b)) := by ring
  rw [this]
  linarith [norm_sub_le (w - rp (a, b)) (p - rp (a, b))]

/-- A rational point in an open set. -/
theorem exists_rp {O : Set ℂ} (hO : IsOpen O) (hn : O.Nonempty) : ∃ w : ℚ × ℚ, rp w ∈ O := by
  obtain ⟨p, hp⟩ := hn
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hO p hp
  obtain ⟨c, ρ, h1, h2⟩ := exists_disc p hε
  exact ⟨c, hb (h2 (mem_closedBall_self (pos_of_mem_ball h1).le))⟩

/-- What the canonical chart `f` says about a bank chart. -/
def Over (f σ : ℂ → ℂ) (r δ : ℝ) (G : ℂ → ℂ) : Prop :=
  FlatAt G 0 δ ∧ (∃ x : ℝ, G 0 = x) ∧ MapsTo G (ball 0 δ) (ball 0 r) ∧
    (∀ u ∈ ball (0 : ℂ) δ, ∀ v ∈ ball (0 : ℂ) δ, 0 < (dd G u v).re) ∧ ∀ u ∈ H ∩ ball 0 δ, f u = σ (G u)

theorem Over.mono {f σ G : ℂ → ℂ} {r δ δ' : ℝ} (h : Over f σ r δ G) (hd : δ' ≤ δ) : Over f σ r δ' G := by
  have hs : ball (0 : ℂ) δ' ⊆ ball 0 δ := ball_subset_ball hd
  exact ⟨h.1.mono (ball_subset_ball hd), h.2.1, h.2.2.1.mono_left hs, fun u hu v hv => h.2.2.2.1 u (hs hu) v (hs hv),
    fun u hu => h.2.2.2.2 u ⟨hu.1, hs hu.2⟩⟩

theorem over_of {Ω K S : Set ℂ} {F φ σ : ℂ → ℂ} {p q : ℂ} {r x : ℝ} (hM : DiskMap Ω F φ) (h : Nb K S p r σ)
    (hΩ : MapsTo σ (halfDisk r) Ω) (hd : Disjoint Ω K) (hx : x ∈ Ioo (-r) r)
    (hq : Tendsto (fun w => φ (σ w)) (𝓝[H] (x : ℂ)) (𝓝 q)) :
    ∃ δ > 0, ∃ G, Over (F ∘ Mb (Pq q)) σ r δ G := by
  obtain ⟨-, -, G, δ, hδ, hG, hG0, hE⟩ := one_bank hM (h.bk hΩ hd hx) hq
  obtain ⟨δ', hδ', h1, h2⟩ := flat_small hδ (show 0 < r - |x| by linarith [abs_lt.2 hx]) hG
  refine ⟨δ', hδ'.1, G, hG.mono (ball_subset_ball hδ'.2), ⟨x, hG0⟩, fun u hu => ?_, h1, fun u hu =>
    hE ⟨hu.1, ball_subset_ball hδ'.2 hu.2⟩⟩
  have := h2 hu
  rw [hG0] at this
  exact recentre this

/-- **One canonical chart over two bank charts.** -/
theorem cell_charts {K K' S : Set ℂ} {p : ℂ} {r r' ε : ℝ} {σ σ' : ℂ → ℂ} (h : Nb K S p r σ) (h' : Nb K' S p r' σ')
    (hKc : IsClosed K) (hKp : IsPreconnected K) (hKn : K.Nontrivial) (hε : 0 < ε)
    (hKK : K ∩ ball p ε = K' ∩ ball p ε) :
    ∃ (c w : ℚ × ℚ) (ρ β : ℚ) (f : ℂ → ℂ), ball (rp c) ρ ⊆ ball p ε ∧ CellChart K (rp c) ρ (rp w) β f ∧
      CellChart K' (rp c) ρ (rp w) β f ∧ ∃ δ > 0, ∃ G G', Over f σ r δ G ∧ Over f σ' r' δ G' := by
  -- the disc
  obtain ⟨k₀, hk₀, hkp⟩ := hKn.exists_ne p
  obtain ⟨c, ρ, hpc, hcb⟩ := exists_disc p (lt_min hε (dist_pos.2 hkp))
  have hcε : ball (rp c) ρ ⊆ ball p ε :=
    ball_subset_closedBall.trans (hcb.trans (ball_subset_ball (min_le_left _ _)))
  have hout : ¬ K ⊆ closedBall (rp c) ρ := fun hh =>
    (lt_irrefl _) ((mem_ball.1 (hcb (hh hk₀))).trans_le (min_le_right _ _))
  have hOp : ball (rp c) (ρ : ℝ) ∈ 𝓝 p := isOpen_ball.mem_nhds hpc
  have hcut : ball (rp c) (ρ : ℝ) \ K = ball (rp c) ρ \ K' := by
    ext v
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun h3 => h2 (hKK.symm.subset ⟨h3, hcε h1⟩).1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun h3 => h2 (hKK.subset ⟨h3, hcε h1⟩).1⟩
  -- the small charts
  obtain ⟨r₁, hr₁, hm₁⟩ := h.small hOp
  obtain ⟨r₁', hr₁', hm₁'⟩ := h'.small hOp
  have hs := h.shrink hr₁.1 hr₁.2
  have hs' := h'.shrink hr₁'.1 hr₁'.2
  have ho : IsOpen (σ '' halfDisk r₁) :=
    SmallGammaGeodesics.CC.isOpen_image_conf (half_open r₁) hs.diff (hs.inj.mono half_shd)
  have hne : ∀ {t : ℝ}, 0 < t → (halfDisk t).Nonempty := fun ht =>
    closure_nonempty_iff.1 ⟨0, shd_closure ⟨by simp, by simpa using ht⟩⟩
  obtain ⟨w, hw⟩ := exists_rp ho ((hne hr₁.1).image σ)
  have hin : σ '' halfDisk r₁ ⊆ ball (rp c) ρ \ K := by
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨hm₁ (half_shd hv), hs.off v hv⟩
  have hin' : σ' '' halfDisk r₁' ⊆ ball (rp c) ρ \ K := by
    rw [hcut]
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨hm₁' (half_shd hv), hs'.off v hv⟩
  set Ω := cell (rp c) ρ (rp w) K with hΩ
  have hcell : cell (rp c) ρ (rp w) K' = Ω := by rw [hΩ]; unfold cell; rw [hcut]
  have hΩd : Disjoint Ω K := disjoint_left.2 fun v hv => (cell_subset _ _ _ _ hv).2
  have hΩd' : Disjoint Ω K' := by
    rw [← hcell]; exact disjoint_left.2 fun v hv => (cell_subset _ _ _ _ hv).2
  have hΩ₁ : σ '' halfDisk r₁ ⊆ Ω :=
    ((half_conn r₁).image σ (hs.cont.mono half_shd)).subset_connectedComponentIn hw hin
  have hΩ₁' : σ' '' halfDisk r₁' ⊆ Ω := by
    have h0 : (0 : ℝ) ∈ Ioo (-r₁') r₁' := ⟨by linarith [hr₁'.1], hr₁'.1⟩
    have := half_point h0
    have h1 := hs'.lim h0
    rw [Complex.ofReal_zero, hs'.zero] at h1
    have h2 : (𝓝[halfDisk r₁'] (0 : ℂ)).NeBot := by rwa [Complex.ofReal_zero] at this
    obtain ⟨v, hv, hvm⟩ := ((h1.eventually (hs.near r₁ hr₁.1)).and self_mem_nhdsWithin).exists
    have h3 : σ' v ∈ Ω := hΩ₁ (hv (hs'.side v hvm))
    have h4 : Ω = connectedComponentIn (ball (rp c) ρ \ K) (σ' v) := connectedComponentIn_eq h3
    rw [h4]
    exact ((half_conn r₁').image σ' (hs'.cont.mono half_shd)).subset_connectedComponentIn ⟨v, hvm, rfl⟩ hin'
  -- the disk map and the angle
  obtain ⟨F, φ, hM, hF0, hF1, hF2⟩ := exists_disk hKc hKp (hin hw) hout
  have h0 : (0 : ℝ) ∈ Ioo (-r₁) r₁ := ⟨by linarith [hr₁.1], hr₁.1⟩
  obtain ⟨r₂, hr₂, hr₂₁, Λ, hΛ, hE⟩ := (hs.bk (mapsTo_iff_image_subset.2 hΩ₁) hΩd h0).log_flat hM
  rw [abs_zero, sub_zero] at hr₂₁
  obtain ⟨O', hO', htr⟩ := transfer hs hs' (ball_mem_nhds p hε) (hKK.subset.trans inter_subset_left)
  obtain ⟨r₃, hr₃, hm₃⟩ := hs.small hO'
  obtain ⟨x, hx, hx₃, β, hβ⟩ := exists_angle hr₂ hr₃.1 hΛ
  have hx₁ : x ∈ Ioo (-r₁) r₁ := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hsub : ball (x : ℂ) (r₂ - |x|) ⊆ ball ((0 : ℝ) : ℂ) r₂ := fun v hv => by
    rw [Complex.ofReal_zero]; exact recentre hv
  have hq := lim_of_flat (σ := σ) (φ := φ) (by linarith [abs_lt.2 hx]) (hΛ.mono hsub) fun v hv =>
    hE v ⟨hv.1, hsub hv.2⟩
  rw [hβ] at hq
  obtain ⟨x', hx', -, htr'⟩ := htr x hx₁ (hm₃ (real_shd (abs_lt.1 hx₃)))
  obtain ⟨δ, hδ, G, hG⟩ := over_of hM hs (mapsTo_iff_image_subset.2 hΩ₁) hΩd hx₁ hq
  obtain ⟨δ', hδ', G', hG'⟩ := over_of hM hs' (mapsTo_iff_image_subset.2 hΩ₁') hΩd' hx' (htr' hq)
  have big : ∀ {f σ G : ℂ → ℂ} {r r' δ : ℝ}, r ≤ r' → Over f σ r δ G → Over f σ r' δ G := fun hr h =>
    ⟨h.1, h.2.1, fun u hu => ball_subset_ball hr (h.2.2.1 hu), h.2.2.2⟩
  refine ⟨c, w, ρ, β, _, hcε, ⟨F, φ, hM, hF0, hF1, hF2, fun u _ => rfl⟩,
    ⟨F, φ, by rw [hcell]; exact hM, hF0, hF1, hF2, fun u _ => rfl⟩, min δ δ', lt_min hδ hδ', G, G',
    big hr₁.2 (hG.mono (min_le_left _ _)), big hr₁'.2 (hG'.mono (min_le_right _ _))⟩

end IGBlueprint.Lib.N31_5Fin.Com
