import IGBlueprint.Lib.N28_2P5Ext
import IGBlueprint.Lib.N28_2P5Norm

/-!
# Node 28.2, the landing chart: a path in the closed cell, read in the normalized chart

`exists_chart`: the Riemann map of `C` extends to the free arc `φ ∘ κ`; a path in `C` and this arc is the image of
a path in a compact part of the closed half-plane.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function

namespace IGBlueprint.Lib.N28_2P5

open IGBlueprint IGBlueprint.Lib.N28_2FinPer
open IGBlueprint.Lib.N28_2Fin (ratC)

variable {φ G Θ Gh : ℂ → ℂ} {O C : Set ℂ} {κ : ℝ → ℂ}

/-- A compact part of the disc with the arc meets a compact part of the arc. -/
theorem Hat.exists_rho (h : Hat φ G Θ Gh O) (κc : ContinuousOn κ (Icc (-1) 1)) (κi : InjOn κ (Icc (-1) 1))
    (κO : ∀ r ∈ Ioo (-1 : ℝ) 1, κ r ∈ O ∩ sphere 0 1) {K : Set ℂ} (hK : IsCompact K)
    (hKs : K ⊆ ball 0 1 ∪ (Θ ∘ κ) '' Ioo (-1) 1) :
    ∃ ρ ∈ Ioo (0 : ℝ) 1, K ⊆ ball 0 1 ∪ (Θ ∘ κ) '' Icc (-ρ) ρ := by
  have key : ∃ ρ ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Ioo (-1 : ℝ) 1, Θ (κ r) ∈ K → r ∈ Icc (-ρ) ρ := by
    refine hK.induction_on (p := fun S => ∃ ρ ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Ioo (-1 : ℝ) 1, Θ (κ r) ∈ S → r ∈ Icc (-ρ) ρ)
      ⟨1 / 2, by norm_num, fun r _ hr => hr.elim⟩ ?_ ?_ ?_
    · rintro s t hst ⟨ρ, hρ, h1⟩
      exact ⟨ρ, hρ, fun r hr h2 => h1 r hr (hst h2)⟩
    · rintro s t ⟨ρ, hρ, h1⟩ ⟨ρ', hρ', h2⟩
      refine ⟨max ρ ρ', ⟨lt_max_of_lt_left hρ.1, max_lt hρ.2 hρ'.2⟩, fun r hr h3 => ?_⟩
      rcases h3 with h3 | h3
      · have := h1 r hr h3
        exact ⟨by linarith [this.1, le_max_left ρ ρ'], this.2.trans (le_max_left _ _)⟩
      · have := h2 r hr h3
        exact ⟨by linarith [this.1, le_max_right ρ ρ'], this.2.trans (le_max_right _ _)⟩
    · intro w hw
      rcases hKs hw with h1 | ⟨r', hr', rfl⟩
      · refine ⟨ball 0 1, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds h1), 1 / 2, by norm_num, fun r hr h2 => ?_⟩
        have h3 := mem_sphere_zero_iff_norm.1 (h.tsph _ (κO r hr))
        rw [mem_ball_zero_iff, h3] at h2
        exact absurd h2 (lt_irrefl _)
      · obtain ⟨ρ, h1, h2⟩ := exists_between (max_lt one_pos (abs_lt.2 ⟨hr'.1, hr'.2⟩) : max 0 |r'| < 1)
        have h3 : r' ∈ Ioo (-ρ) ρ := abs_lt.1 ((le_max_right _ _).trans_lt h1)
        have hρ0 : 0 < ρ := (le_max_left _ _).trans_lt h1
        have hsub : Icc (-1 : ℝ) 1 \ Ioo (-ρ) ρ ⊆ Icc (-1) 1 := sdiff_subset
        have hF : IsCompact (κ '' (Icc (-1 : ℝ) 1 \ Ioo (-ρ) ρ)) :=
          (isCompact_Icc.diff isOpen_Ioo).image_of_continuousOn (κc.mono hsub)
        have hnF : κ r' ∉ κ '' (Icc (-1 : ℝ) 1 \ Ioo (-ρ) ρ) := by
          rintro ⟨r, hr, he⟩
          exact hr.2 (κi hr.1 (Ioo_subset_Icc_self hr') he ▸ h3)
        have hx' : κ r' ∈ O ∩ closedBall 0 1 := ⟨(κO r' hr').1, sphere_subset_closedBall (κO r' hr').2⟩
        obtain ⟨M, hM, hMs⟩ := h.topn _ hx' _ (hF.isClosed.isOpen_compl.mem_nhds hnF)
        refine ⟨M, mem_nhdsWithin_of_mem_nhds hM, ρ, ⟨hρ0, h2⟩, fun r hr h4 => ?_⟩
        have hx : κ r ∈ O ∩ closedBall 0 1 := ⟨(κO r hr).1, sphere_subset_closedBall (κO r hr).2⟩
        obtain ⟨z, hz, hz1⟩ := hMs ⟨h4, h.tmem hx⟩
        have h5 := h.tinj hz.2 hx hz1
        rw [h5] at hz
        by_contra hcon
        exact hz.1 ⟨r, ⟨Ioo_subset_Icc_self hr, fun h6 => hcon (Ioo_subset_Icc_self h6)⟩, rfl⟩
  obtain ⟨ρ, hρ, h1⟩ := key
  refine ⟨ρ, hρ, fun z hz => ?_⟩
  rcases hKs hz with h2 | ⟨r, hr, rfl⟩
  · exact Or.inl h2
  · exact Or.inr ⟨r, h1 r hr hz, rfl⟩

/-- **The chart at a free arc, with a path.** -/
theorem exists_chart (h : Bdry φ G O C) (κc : ContinuousOn κ (Icc (-1) 1)) (κi : InjOn κ (Icc (-1) 1))
    (κO : ∀ r ∈ Ioo (-1 : ℝ) 1, κ r ∈ O ∩ sphere 0 1) (κs : ∀ x ∈ O ∩ sphere 0 1, ∃ r ∈ Ioo (-1 : ℝ) 1, κ r = x)
    {p : ℝ → ℂ} {τ b : ℝ} (hτ : τ < b) (pc : ContinuousOn p (Icc τ b)) (p0 : p τ = φ (κ 0))
    (hp : ∀ v ∈ Icc τ b, p v ∈ C ∨ p v ∈ (φ ∘ κ) '' Ioo (-1) 1)
    (hloc : ∀ x ∈ O ∩ sphere 0 1, ∀ N ∈ 𝓝 x, ∃ V ∈ 𝓝 (φ x), ∀ z ∈ V, z ∈ C ∨ z ∈ (φ ∘ κ) '' Ioo (-1) 1 →
      z ∈ φ '' (N ∩ (O ∩ closedBall 0 1))) :
    ∃ (i : ℚ × ℚ) (e : Side), ∃ N ∈ Kn, ∃ χ : ℂ → ℂ, DifferentiableOn ℂ χ H ∧ BijOn χ H C ∧ χ Complex.I = ratC i ∧
      ContinuousOn χ (closure (points N.outer.inside)) ∧ InjOn χ (closure (points N.outer.inside)) ∧
      (∀ w ∈ closure (points N.outer.inside), χ w ∈ C ∨ χ w ∈ (φ ∘ κ) '' Ioo (-1) 1) ∧
      (∀ x ∈ N.outer.flat, χ x ∈ (φ ∘ κ) '' Ioo (-1) 1) ∧
      (∃ x : ℝ → ℝ, ∃ ρ ∈ Ioo (0 : ℝ) 1, ContinuousOn x (Icc (-ρ) ρ) ∧ x 0 = 0 ∧
        (∀ r ∈ Ico (-ρ) 0, x r ∈ e.opp.ray) ∧ ∀ r ∈ Icc (-ρ) ρ, χ (x r) = φ (κ r)) ∧
      ∃ y : ℝ → ℂ, ContinuousOn y (Icc τ b) ∧ y τ = 0 ∧ ∀ v ∈ Icc τ b, 0 ≤ (y v).im ∧ χ (y v) = p v ∧
        y v ∈ closure (points N.inner.inside) ∧ y v ∉ value '' N.inner.edge.trace := by
  obtain ⟨Θ, Gh, hh⟩ := h.exists_hat
  have κO' : ∀ r ∈ Ioo (-1 : ℝ) 1, κ r ∈ O ∩ closedBall 0 1 := fun r hr =>
    ⟨(κO r hr).1, sphere_subset_closedBall (κO r hr).2⟩
  have hGd : DifferentiableOn ℂ Gh (ball 0 1) := h.gdiff.congr hh.eq
  have hGb : BijOn Gh (ball 0 1) C := h.gbij.congr hh.eq.symm
  set θ := Θ ∘ κ with hθ
  have θc : ContinuousOn θ (Ioo (-1) 1) := hh.tcont.comp (κc.mono Ioo_subset_Icc_self) κO'
  have θi : InjOn θ (Ioo (-1) 1) := hh.tinj.comp (κi.mono Ioo_subset_Icc_self) κO'
  have θs : ∀ r ∈ Ioo (-1 : ℝ) 1, θ r ∈ sphere (0 : ℂ) 1 := fun r hr => hh.tsph _ (κO r hr)
  have hSs : ball (0 : ℂ) 1 ∪ θ '' Ioo (-1) 1 ⊆ ball 0 1 ∪ Θ '' (O ∩ closedBall 0 1) :=
    union_subset_union_right _ (by rintro _ ⟨r, hr, rfl⟩; exact ⟨_, κO' r hr, rfl⟩)
  have hval : ∀ r ∈ Ioo (-1 : ℝ) 1, Gh (θ r) = φ (κ r) := fun r hr => hh.val _ (κO' r hr)
  have himg : (Gh ∘ θ) '' Ioo (-1) 1 = (φ ∘ κ) '' Ioo (-1) 1 := image_congr fun r hr => hval r hr
  set S := ball (0 : ℂ) 1 ∪ θ '' Ioo (-1) 1 with hS
  have hTS : ∀ z ∈ O ∩ closedBall 0 1, Θ z ∈ S := fun z hz => by
    rcases norm_cases hz.2 with h1 | h1
    · exact Or.inl (hh.tball z ⟨hz.1, h1⟩)
    · obtain ⟨r, hr, rfl⟩ := κs z ⟨hz.1, h1⟩
      exact Or.inr ⟨r, hr, rfl⟩
  have hinj : InjOn Gh S := hh.inj.mono hSs
  -- the lifted path
  let q : ℝ → ℂ := fun v => invFunOn Gh S (p v)
  have hex : ∀ v ∈ Icc τ b, ∃ w ∈ S, Gh w = p v := fun v hv => by
    rcases hp v hv with h1 | ⟨r, hr, h1⟩
    · obtain ⟨w, hw, h2⟩ := hGb.surjOn h1
      exact ⟨w, Or.inl hw, h2⟩
    · exact ⟨θ r, Or.inr ⟨r, hr, rfl⟩, (hval r hr).trans h1⟩
  have hqS : ∀ v ∈ Icc τ b, q v ∈ S ∧ Gh (q v) = p v := fun v hv => invFunOn_pos (hex v hv)
  have hqu : ∀ v ∈ Icc τ b, ∀ w ∈ S, Gh w = p v → q v = w := fun v hv w hw h1 =>
    hinj (hqS v hv).1 hw ((hqS v hv).2.trans h1.symm)
  have hqc : ContinuousOn q (Icc τ b) := by
    intro v₀ hv₀
    rcases hp v₀ hv₀ with h1 | ⟨r, hr, h1⟩
    · obtain ⟨w, hw, h2⟩ := hGb.surjOn h1
      have h3 := hqu v₀ hv₀ w (Or.inl hw) h2
      intro N hN
      rw [h3] at hN
      obtain ⟨U, hU, hUo, hwU⟩ := _root_.mem_nhds_iff.1 (inter_mem hN (isOpen_ball.mem_nhds hw))
      have h4 : IsOpen (Gh '' U) := QuantumZipper.CA.isOpen_image_of_injOn isOpen_ball hGd hGb.injOn hUo
        (hU.trans inter_subset_right)
      have h5 := pc v₀ hv₀ (h4.mem_nhds (h2 ▸ ⟨w, hwU, rfl⟩))
      rw [mem_map]
      filter_upwards [h5, self_mem_nhdsWithin] with v hv hv'
      obtain ⟨w', hw', he⟩ := hv
      rw [mem_preimage, hqu v hv' w' (Or.inl (hU hw').2) he]
      exact (hU hw').1
    · have h3 := hqu v₀ hv₀ (θ r) (Or.inr ⟨r, hr, rfl⟩) ((hval r hr).trans h1)
      intro N hN
      rw [h3] at hN
      have h4 := hh.tcont _ (κO' r hr) hN
      rw [mem_map, mem_nhdsWithin_iff_exists_mem_nhds_inter] at h4
      obtain ⟨N', hN', h4⟩ := h4
      obtain ⟨V, hV, h5⟩ := hloc _ (κO r hr) N' hN'
      have h6 := pc v₀ hv₀ (show V ∈ 𝓝 (p v₀) from h1 ▸ hV)
      rw [mem_map]
      filter_upwards [h6, self_mem_nhdsWithin] with v hv hv'
      obtain ⟨z, hz, he⟩ := h5 _ hv (hp v hv')
      rw [mem_preimage, hqu v hv' (Θ z) (hTS z hz.2) ((hh.val z hz.2).trans he)]
      exact h4 hz
  have hτm : τ ∈ Icc τ b := ⟨le_rfl, hτ.le⟩
  have h0m : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by norm_num
  have hq0 : q τ = θ 0 := hqu τ hτm _ (Or.inr ⟨0, h0m, rfl⟩) ((hval 0 h0m).trans p0.symm)
  have hK : IsCompact (q '' Icc τ b) := isCompact_Icc.image_of_continuousOn hqc
  obtain ⟨ρ, hρ, hKρ⟩ := hh.exists_rho κc κi κO hK (by rintro _ ⟨v, hv, rfl⟩; exact (hqS v hv).1)
  obtain ⟨i, e, N, hN, χ, n, x, hn⟩ := exists_norm hGd hGb θc θi θs (hh.cont.mono hSs) hinj hK hρ hKρ
  have hmem : ∀ v ∈ Icc τ b, q v ∈ q '' Icc τ b := fun v hv => ⟨v, hv, rfl⟩
  refine ⟨i, e, N, hN, χ, hn.holo, hn.bij, hn.base, hn.cont, hn.inj, himg ▸ hn.maps, himg ▸ hn.flat,
    ⟨x, ρ, hρ, hn.xcont, hn.xzero, hn.xside, fun r hr => (hn.xval r hr).trans
      (hval r ⟨by linarith [hr.1, hρ.2], by linarith [hr.2, hρ.2]⟩)⟩,
    n ∘ q, hn.ncont.comp hqc hmem, ?_, fun v hv => ⟨hn.nup _ (hmem v hv), ?_, hn.inner _ (hmem v hv)⟩⟩
  · change n (q τ) = 0
    rw [hq0]; exact hn.nzero
  · exact (hn.nval _ (hmem v hv)).trans (hqS v hv).2

end IGBlueprint.Lib.N28_2P5
