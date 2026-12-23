import IGBlueprint.Lib.N11_1FinStpHull
import IGBlueprint.Lib.N11_1FinStpBase
import IGBlueprint.Lib.N11_1FinStpRim

/-! # Node 11.1, `Step`: the experiments after a common trace

`P` is a connected compact set of the common domain with the extreme real points `l` and `r`. The maps
`F t = g_{E_t(P)} ∘ f_t ∘ g_P⁻¹` are conformal from the half-plane into itself and their imaginary part vanishes
at the real points of `J`: the closed interval of `P` and the images of the points of `G` outside `[l, r]`. -/

set_option autoImplicit false
noncomputable section

open Set Metric Filter Topology Complex
open InteractingSLE hiding isMapOut_mapOut
open InteractingSLE.ConformalImage InteractingSLE.Sec7 InteractingSLE.HalfPlaneSep
open QuantumZipper (H Hbar)
open IGBlueprint.Lib.N4_1Chain

namespace IGBlueprint.Lib.N11_1FinStpLeg

open IGBlueprint.Lib.N11_1FinDefs IGBlueprint.Lib.N11_1FinOne IGBlueprint.Lib.N11_1FinStpBase
open IGBlueprint.Lib.N11_1FinStpHull IGBlueprint.Lib.N11_1FinStpRim

variable {k : ℝ} {s : Twin} {P : Set ℂ} {l r : ℝ}

/-- The hull of the common trace, and of its image. -/
abbrev Kc (P : Set ℂ) : Set ℂ := fillH P
abbrev Kt (s : Twin) (P : Set ℂ) (t : Bool) : Set ℂ := fillH (s.E t '' P)

/-- The map after the trace. -/
def F (s : Twin) (P : Set ℂ) (t : Bool) (w : ℂ) : ℂ := mapOut (Kt s P t) (s.f t (inv (Kc P) w))

/-- The points outside `[l, r]`. -/
def Out (l r y : ℝ) : Prop := y < l ∨ r < y

/-- The genuine boundary points after the trace. -/
def J (s : Twin) (P : Set ℂ) (l r : ℝ) : Set ℝ :=
  Icc (lo (Kc P) l) (hi (Kc P) r) ∪ bv (Kc P) '' {y | y ∈ s.G ∧ Out l r y}

/-- No real point strictly between two points of the traces is free. -/
def Mid (s : Twin) (P : Set ℂ) (l r : ℝ) : Prop :=
  ∀ (t : Bool) (q : ℝ), s.b t l < q → q < s.b t r → (q : ℂ) ∉ s.E t '' P → ¬ IsFree (Kt s P t) q

theorem real_mem {y : ℝ} (hy : (y : ℂ) ∈ s.dom) : y ∈ s.G := by
  rcases dom_cases hy with h0 | ⟨x, hx, e⟩
  · simp at h0
  · rwa [show y = x by exact_mod_cast e]

/-- Real points of the image. -/
theorem real_image (h : s.Ok k) {t : Bool} {z : ℂ} (hz : z ∈ s.dom) (h0 : (s.E t z).im = 0) :
    ∃ y ∈ s.G, z = y ∧ s.E t z = s.b t y := by
  rcases dom_cases hz with h1 | ⟨x, hx, rfl⟩
  · exact absurd h0 (E_im_pos (t := t) h h1).ne'
  · exact ⟨x, hx, rfl, E_real x⟩

theorem isFree_of_isFreeAt {A : Set ℂ} {y : ℝ} (hy : IsFreeAt A y) : IsFree (fillH A) y := by
  obtain ⟨ε, hε, h1⟩ := hy
  exact ⟨ε, hε, disjoint_left.2 fun z hz hz' => (h1 ⟨hz, hz'.1⟩).2 hz'⟩

theorem near {f : ℂ → ℂ} {y : ℝ} {q : ℂ} (hf : Tendsto f (𝓝[H] (y : ℂ)) (𝓝 q)) {ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ z, z ∈ ball (y : ℂ) ρ ∧ f z ∈ ball q ε ∧ z ∈ H := by
  have hne : (𝓝[H] (y : ℂ)).NeBot := neBot y
  have h1 : ∀ᶠ z in 𝓝[H] (y : ℂ), z ∈ ball (y : ℂ) ρ := mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hρ)
  have h2 : ∀ᶠ z in 𝓝[H] (y : ℂ), f z ∈ ball q ε := hf (ball_mem_nhds _ hε)
  have h3 : ∀ᶠ z in 𝓝[H] (y : ℂ), z ∈ H := self_mem_nhdsWithin
  exact (h1.and (h2.and h3)).exists

theorem ultra_in {K : Set ℂ} (hK : IsHPHull K) {v : ℝ} {𝒰 : Ultrafilter ℂ} (hU : (𝒰 : Filter ℂ) ≤ 𝓝[H] (v : ℂ)) :
    ∀ᶠ w in (𝒰 : Filter ℂ), inv K w ∈ H \ K := by
  have h1 : ∀ᶠ w in (𝒰 : Filter ℂ), w ∈ H := hU self_mem_nhdsWithin
  exact h1.mono fun w hw => (inv_spec hK hw).1

theorem lG (hB : Blob P l r) (hP : P ⊆ s.dom) : l ∈ s.G := real_mem (hP hB.memL)
theorem rG (hB : Blob P l r) (hP : P ⊆ s.dom) : r ∈ s.G := real_mem (hP hB.memR)

section Leg

variable (h : s.Ok k) (hB : Blob P l r) (hP : P ⊆ s.dom)
include h hB hP

theorem blob (t : Bool) : Blob (s.E t '' P) (s.b t l) (s.b t r) where
  comp := hB.comp.image_of_continuousOn ((contE h).mono hP)
  conn := hB.conn.image _ ((contE h).mono hP)
  up := by rintro _ ⟨z, hz, rfl⟩; exact E_im_nonneg h (hP hz)
  memL := ⟨l, hB.memL, E_real l⟩
  memR := ⟨r, hB.memR, E_real r⟩
  bd := by
    rintro y ⟨z, hz, hzy⟩
    obtain ⟨u, hu, rfl, h2⟩ := real_image (t := t) h (hP hz) (by rw [hzy]; simp)
    have e : y = s.b t u := by exact_mod_cast hzy.symm.trans h2
    obtain ⟨h3, h4⟩ := hB.bd u hz
    rw [e]
    exact ⟨(h.mono t).monotoneOn (lG hB hP) hu h3, (h.mono t).monotoneOn hu (rG hB hP) h4⟩

theorem out_iff (t : Bool) {y : ℝ} (hy : y ∈ s.G) : Out (s.b t l) (s.b t r) (s.b t y) ↔ Out l r y :=
  or_congr ((h.mono t).lt_iff_lt hy (lG hB hP)) ((h.mono t).lt_iff_lt (rG hB hP) hy)

/-- A genuine point just beyond the trace. -/
theorem exists_beyond : ∃ l' r', l' < l ∧ r < r' ∧ Icc l' l ⊆ s.G ∧ Icc r r' ⊆ s.G := by
  obtain ⟨ε, hε, h1⟩ := Metric.isOpen_iff.1 h.op l (lG hB hP)
  obtain ⟨δ, hδ, h2⟩ := Metric.isOpen_iff.1 h.op r (rG hB hP)
  refine ⟨l - ε / 2, r + δ / 2, by linarith, by linarith, fun y hy => h1 ?_, fun y hy => h2 ?_⟩
  · rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2]
  · rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2]

theorem img_closed (t : Bool) : IsClosed (s.E t '' P) := (blob h hB hP t).comp.isClosed

/-- **The unbounded domain of the trace is mapped into the unbounded domain of its image.** -/
theorem maps (t : Bool) : MapsTo (s.f t) (H \ Kc P) (H \ Kt s P t) := by
  obtain ⟨-, r', -, hr', -, hG⟩ := exists_beyond h hB hP
  have hr'G : r' ∈ s.G := hG ⟨hr'.le, le_rfl⟩
  obtain ⟨ρ, hρ, hd⟩ := hB.edge.free r' (Or.inr hr')
  obtain ⟨σ, hσ, hd'⟩ := (blob h hB hP t).edge.free (s.b t r') ((out_iff h hB hP t hr'G).2 (Or.inr hr'))
  obtain ⟨z₀, h1, h2, h3⟩ := near (h.ext t r' hr'G) hρ hσ
  have hz₀ : z₀ ∈ H \ Kc P := ⟨h3, fun hh => disjoint_left.1 hd h1 hh⟩
  have hcl := img_closed h hB hP t
  have hsub : s.f t '' (H \ Kc P) ⊆ H \ (s.E t '' P) := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨h.maps t hz.1, ?_⟩
    rintro ⟨y, hy, hyz⟩
    rw [← E_up (s := s) (t := t) hz.1] at hyz
    have e := injE h (hP hy) (Or.inl hz.1) hyz
    subst e
    exact (H_diff_fillH_subset_H_diff hB.comp.isClosed hz).2 hy
  have hcon : IsPreconnected (s.f t '' (H \ Kc P)) :=
    hB.edge.hull.isConnected.isPreconnected.image _ ((h.diff t).continuousOn.mono sdiff_subset)
  have hm : s.f t z₀ ∈ H \ Kt s P t := ⟨h.maps t h3, fun hh => disjoint_left.1 hd' h2 hh⟩
  intro z hz
  exact connectedComponentIn_subset_H_diff_fillH hcl hm
    (hcon.subset_connectedComponentIn ⟨z₀, hz₀, rfl⟩ hsub ⟨z, hz, rfl⟩)

/-- A free genuine point has a free image. -/
theorem free_image (t : Bool) {y : ℝ} (hy : y ∈ s.G) (hyP : (y : ℂ) ∉ P) (hf : IsFree (Kc P) y) :
    IsFree (Kt s P t) (s.b t y) := by
  have hyd : (y : ℂ) ∈ s.dom := Or.inr ⟨y, hy, rfl⟩
  have h1 : ((s.b t y : ℝ) : ℂ) ∉ s.E t '' P := by
    rintro ⟨z, hz, hzy⟩
    rw [← E_real y] at hzy
    exact hyP (injE h (hP hz) hyd hzy ▸ hz)
  rcases isFreeAt_or_isTrappedAt (img_closed h hB hP t) h1 with h2 | ⟨ε, hε, h2⟩
  · exact isFree_of_isFreeAt h2
  · obtain ⟨ρ, hρ, hd⟩ := hf
    obtain ⟨z, h3, h4, h5⟩ := near (h.ext t y hy) hρ hε
    exact absurd (maps h hB hP t ⟨h5, fun hh => disjoint_left.1 hd h3 hh⟩) (disjoint_left.1 h2 h4)

/-- No real point strictly between two points of the common trace is free. -/
theorem mid (hM : Mid s P l r) {y : ℝ} (hl : l ≤ y) (hr : y ≤ r) (hyP : (y : ℂ) ∉ P) :
    ¬ IsFreeAt P y := by
  intro hf
  -- the left end of the interval of `y` in the complement of `P`
  have h1 : IsCompact {u : ℝ | (u : ℂ) ∈ P ∧ u ≤ y} :=
    (Complex.isometry_ofReal.isClosedEmbedding.isCompact_preimage hB.comp).inter_right isClosed_Iic
  obtain ⟨u, ⟨huP, huy⟩, hu⟩ := h1.exists_isGreatest ⟨l, hB.memL, hl⟩
  have huy' : u < y := huy.lt_of_ne fun e => hyP (e ▸ huP)
  obtain ⟨ε, hε, hG⟩ := Metric.isOpen_iff.1 h.op u (real_mem (hP huP))
  set q := min y (u + ε / 2) with hq
  have hq1 : u < q := lt_min huy' (by linarith)
  have hq2 : q ≤ y := min_le_left _ _
  have hqG : q ∈ s.G := hG (by
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [min_le_right y (u + ε / 2)])
  have hoff : ∀ v ∈ Icc q y, (v : ℂ) ∉ P := fun v hv hvP =>
    absurd (hu ⟨hvP, hv.2⟩) (not_le.2 (hq1.trans_le hv.1))
  have hX : IsPreconnected (Complex.ofReal '' Icc q y) :=
    isPreconnected_Icc.image _ continuous_ofReal.continuousOn
  have hqf : IsFreeAt P q := by
    rcases isFreeAt_or_isTrappedAt_of_isPreconnected hB.comp.isClosed hX (by
      rintro _ ⟨v, hv, rfl⟩
      exact ⟨by simp, hoff v hv⟩) with h2 | h2
    · exact h2 q ⟨q, ⟨le_rfl, hq2⟩, rfl⟩
    · exact absurd (h2 y ⟨y, ⟨hq2, le_rfl⟩, rfl⟩) (hf.not_isTrappedAt (by simp))
  have hqP := hoff q ⟨le_rfl, hq2⟩
  have hlq : l < q := lt_of_le_of_lt (hB.bd u huP).1 hq1
  have hqr : q < r := (hq2.trans hr).lt_of_ne fun e => hqP (e ▸ hB.memR)
  refine hM false (s.b false q) (h.mono false (lG hB hP) hqG hlq) (h.mono false hqG (rG hB hP) hqr) ?_
    (free_image h hB hP false hqG hqP (isFree_of_isFreeAt hqf))
  rintro ⟨z, hz, hzy⟩
  rw [← E_real q] at hzy
  exact hqP (injE h (hP hz) (Or.inr ⟨q, hqG, rfl⟩) hzy ▸ hz)

/-- **The inverse at the points of `J`** accumulates at the common domain. -/
theorem cluster (hM : Mid s P l r) {v : ℝ} (hv : v ∈ J s P l r) {𝒰 : Ultrafilter ℂ}
    (hU : (𝒰 : Filter ℂ) ≤ 𝓝[H] (v : ℂ)) : ∃ z ∈ s.dom, Tendsto (inv (Kc P)) 𝒰 (𝓝 z) ∧ (0 < z.im → z ∈ P) := by
  have hE := hB.edge
  obtain ⟨z, hz, h0, hzK, hzf⟩ := hE.cluster hU
  have hin : ∀ᶠ w in (𝒰 : Filter ℂ), inv (Kc P) w ∈ H \ Kc P := ultra_in hE.hull hU
  -- off `P` the point is not trapped
  have hft : z ∉ P → IsFreeAt P z := fun hzP => by
    rcases isFreeAt_or_isTrappedAt hB.comp.isClosed hzP with h1 | ⟨ε, hε, h1⟩
    · exact h1
    · have h2 : ∀ᶠ w in (𝒰 : Filter ℂ), inv (Kc P) w ∈ ball z ε := hz (ball_mem_nhds z hε)
      obtain ⟨w, h2, h3⟩ := (h2.and hin).exists
      exact absurd h3 (disjoint_left.1 h1 h2)
  rcases h0.lt_or_eq with h1 | h1
  · refine ⟨z, Or.inl h1, hz, fun _ => ?_⟩
    by_contra hzP
    obtain ⟨ε, hε, h2⟩ := hft hzP
    exact hzK (h2 ⟨mem_ball_self hε, h1⟩)
  · have e : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [← h1])
    refine ⟨z, ?_, hz, fun h2 => absurd h1 h2.ne⟩
    by_cases hzP : z ∈ P
    · exact hP hzP
    have h2 := hft hzP
    rw [e] at h2 hzP ⊢
    have h3 : IsFree (Kc P) z.re := isFree_of_isFreeAt h2
    have h4 := hzf z.re e h3
    have h5 : Out l r z.re := by
      by_contra hh
      simp only [Out, not_or, not_lt] at hh
      exact mid h hB hP hM hh.1 hh.2 hzP h2
    refine Or.inr ⟨z.re, ?_, rfl⟩
    rcases hv with ⟨h6, h7⟩ | ⟨y, ⟨hy, hy'⟩, hyv⟩
    · rcases h5 with h5 | h5
      · have := hE.lt_lo h5; linarith
      · have := hE.hi_lt h5; linarith
    · by_contra hne
      exact bv_ne_bv hE.hull (hE.free y hy') h3 (fun e => hne (e ▸ hy)) (hyv.trans h4.symm)

theorem F_diff (t : Bool) : DifferentiableOn ℂ (F s P t) H :=
  ((isMapOut_mapOut (blob h hB hP t).edge.hull).1.1.comp ((h.diff t).comp (differentiableOn_inv hB.edge.hull)
    fun _ hw => (inv_spec hB.edge.hull hw).1.1) fun _ hw => maps h hB hP t (inv_spec hB.edge.hull hw).1)

theorem F_maps (t : Bool) : MapsTo (F s P t) H H := fun _ hw =>
  mapOut_mem (blob h hB hP t).edge.hull (maps h hB hP t (inv_spec hB.edge.hull hw).1)

theorem F_inj (t : Bool) : InjOn (F s P t) H := by
  intro w hw w' hw' e
  obtain ⟨h1, h2⟩ := inv_spec hB.edge.hull hw
  obtain ⟨h3, h4⟩ := inv_spec hB.edge.hull hw'
  have e1 := (isMapOut_mapOut (blob h hB hP t).edge.hull).1.2.injOn (maps h hB hP t h1) (maps h hB hP t h3) e
  rw [← h2, ← h4, h.inj t h1.1 h3.1 e1]

/-- The imaginary part of the map after the trace vanishes at the points of `J`. -/
theorem F_im (hM : Mid s P l r) (t : Bool) {v : ℝ} (hv : v ∈ J s P l r) :
    Tendsto (fun w => (F s P t w).im) (𝓝[H] (v : ℂ)) (𝓝 0) := by
  have hE := hB.edge
  have hE' := (blob h hB hP t).edge
  refine (tendsto_iff_ultrafilter _ _ _).2 fun 𝒰 hU => ?_
  obtain ⟨z, hzd, hz, hzP⟩ := cluster h hB hP hM hv hU
  have hin : ∀ᶠ w in (𝒰 : Filter ℂ), inv (Kc P) w ∈ H \ Kc P := ultra_in hE.hull hU
  have hin' := hin.mono fun w hw => maps h hB hP t hw
  have h1 : Tendsto (fun w => s.f t (inv (Kc P) w)) 𝒰 (𝓝 (s.E t z)) :=
    (E_lim (t := t) h hzd).comp (tendsto_nhdsWithin_iff.2 ⟨hz, hin.mono fun w hw => hw.1⟩)
  have hpos : ∀ᶠ w in (𝒰 : Filter ℂ), 0 ≤ (F s P t w).im :=
    hin'.mono fun w hw => (show 0 < (F s P t w).im from mapOut_mem hE'.hull hw).le
  rcases (E_im_nonneg (t := t) h hzd).lt_or_eq with h2 | h2
  · -- the limit is on the image of the trace above the real line
    have hzH : 0 < z.im := by
      rcases dom_cases hzd with h3 | ⟨x, -, rfl⟩
      · exact h3
      · rw [E_real] at h2; simp at h2
    have hq : s.E t z ∈ Kt s P t := ⟨h2, Or.inl (subset_closure ⟨z, hzP hzH, rfl⟩)⟩
    obtain ⟨m, hm, hm', -⟩ := hE'.bound
    have h3 : ∀ᶠ w in (𝒰 : Filter ℂ), F s P t w ∈ closedBall (s.E t z) (m + 1) := by
      filter_upwards [hin', h1 (ball_mem_nhds _ one_pos)] with w hw hw1
      have h4 := hm' _ hw
      have h5 : ‖s.f t (inv (Kc P) w) - s.E t z‖ < 1 := by simpa [dist_eq_norm] using hw1
      rw [mem_closedBall, dist_eq_norm, show F s P t w - s.E t z = (F s P t w - s.f t (inv (Kc P) w)) +
        (s.f t (inv (Kc P) w) - s.E t z) by ring]
      exact (norm_add_le _ _).trans (by unfold F; linarith)
    obtain ⟨u, -, hu⟩ := (isCompact_closedBall (s.E t z) (m + 1)).ultrafilter_le_nhds (𝒰.map (F s P t))
      (le_principal_iff.2 h3)
    have hu : Tendsto (F s P t) 𝒰 (𝓝 u) := hu
    have hui := (continuous_im.tendsto u).comp hu
    have hu0 : 0 ≤ u.im := ge_of_tendsto hui hpos
    rcases hu0.lt_or_eq with h4 | h4
    · exfalso
      have hc : ContinuousAt (inv (Kt s P t)) u :=
        ((differentiableOn_inv hE'.hull).differentiableAt (N11_1FinStpRim.isOpen_H.mem_nhds h4)).continuousAt
      have h5 : Tendsto (fun w => s.f t (inv (Kc P) w)) 𝒰 (𝓝 (inv (Kt s P t) u)) :=
        (hc.tendsto.comp hu).congr' (hin'.mono fun w hw => inv_mapOut hE'.hull hw)
      rw [tendsto_nhds_unique h1 h5] at hq
      exact (inv_spec hE'.hull h4).1.2 hq
    · rw [h4]; exact hui
  · have h3 := (continuous_im.tendsto _).comp h1
    rw [← h2] at h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3 hpos ?_
    filter_upwards [hin'] with w hw
    exact (isMapOut_mapOut hE'.hull).im_le hE'.hull hw

end Leg

end IGBlueprint.Lib.N11_1FinStpLeg
