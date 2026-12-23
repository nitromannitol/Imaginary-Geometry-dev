import IGBlueprint.Lib.N37_4FinGeqViw
import IGBlueprint.Lib.N37_4FinGeqSch
import IGBlueprint.Lib.N4_1CapAnchor
import IGBlueprint.Lib.N28_2P2bMap

/-!
# Node 37.4: the chart of the family for a view

`cap_riemann`: the inside of a cap is the image of a chart with a base as wide and as flat as we want. `exists_frame`: the chart of `ChFam` which is
used for the view `v`, a cap `C` and a compact set `Q`: in the coordinate at the time `T` it is in the image of the cap, with room, it covers `Q`, and its base is small.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N37_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N24_3Fin (F J ext Hull hull_trace)
open IGBlueprint.Lib.N27_1Fin (CapChart hat hat_up FlatAt isOpen_H kcap closure_kcap kcap_region kcap_mono kcap_exhaust S0 isOpen_S0 ball_zero_cast BdChart)
open IGBlueprint.Lib.N27_3Fin (edgeS nhd_cap zero_mem_cap cap_mono im_hat_nonneg)
open IGBlueprint.Lib.N28_2P3 (seat)

variable {e : PlaneRay} {T S : ℝ} {v : SlitView} {C : Window} {r : ℝ}

theorem scale_chart {l δ : ℝ} (hl : 0 < l) (hδ : 0 < δ) : CapChart (fun z => (l : ℂ) * z) δ (fun z => (l : ℂ) * z) := by
  have hl' : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hl.ne'
  have him : ∀ z : ℂ, ((l : ℂ) * z).im = l * z.im := fun z => by simp
  have hi : ∀ s : Set ℂ, InjOn (fun z => (l : ℂ) * z) s := fun s z _ w _ h => mul_left_cancel₀ hl' h
  have hd : Differentiable ℂ (fun z => (l : ℂ) * z) := differentiable_id.const_mul _
  refine ⟨hδ, hd.differentiableOn, hi _, fun z hz => ?_, ⟨hd.differentiableOn, hi _, fun z _ hz => ?_, fun z _ hz => ?_,
    fun z _ hz => ?_, fun t _ => ?_⟩, by simp, fun z _ => rfl⟩
  · show 0 < ((l : ℂ) * z).im
    rw [him]; exact mul_pos hl hz
  · rw [him]; exact mul_pos hl hz
  · rw [him, hz, mul_zero]
  · rw [him]; exact mul_neg_of_pos_of_neg hl hz
  · have h1 : deriv (fun z => (l : ℂ) * z) t = l := by simp
    rw [h1]; exact ⟨Complex.ofReal_im l, by simp [hl]⟩

/-- **The Riemann map of a cap.** -/
theorem cap_riemann {A : Cap} (hA : A.valid) {r₀ : ℝ} (hr₀ : 0 < r₀) : ∃ G k : ℂ → ℂ, CapChart G 2 k ∧
    BijOn G H (points A.inside) ∧ MapsTo k (ball 0 2) (ball 0 r₀) := by
  have hsub : points A.inside ⊆ H := N4_1.inside_le_hWin hA
  have hop : IsOpen (points A.inside) := A.inside.isOpen
  have hsc := N4_1.cap_simplyConnected hA
  have hne : points A.inside ≠ univ := fun h => by
    have h1 : (0 : ℂ) ∈ points A.inside := by rw [h]; trivial
    have h2 : 0 < (0 : ℂ).im := hsub h1
    simp at h2
  have chart : ∀ x ∈ Ioo A.l A.r, ∃ ε, 0 < ε ∧ ε ≤ r₀ ∧ BdChart (points A.inside) id x ε := fun x hx => by
    obtain ⟨ε, hε, h1, -⟩ := N28_2P2b.base_ball hA hx
    refine ⟨min ε r₀, lt_min hε hr₀, min_le_right _ _, lt_min hε hr₀, differentiableOn_id, injOn_id _, fun z hz => ?_, fun t _ ht => ?_⟩
    · exact h1 z (ball_subset_ball (min_le_left _ _) hz.2) hz.1
    · have h2 : 0 < (id (t : ℂ)).im := hsub ht
      simp at h2
  have h0 := N28_2P2b.zero_mem_Ioo hA
  obtain ⟨ε₀, hε₀, hεr, c₀⟩ := chart 0 h0
  obtain ⟨ε₁, hε₁, -, c₁⟩ := chart (A.r / 2) ⟨by linarith [h0.1, h0.2], by linarith [h0.2]⟩
  have hd : id ((0 : ℝ) : ℂ) ≠ id ((A.r / 2 : ℝ) : ℂ) := fun h =>
    (half_pos h0.2).ne (Complex.ofReal_injective h)
  obtain ⟨G, k₀, k₁, δ, hδ, hGd, hGb, ⟨a1, a2, a3, a4⟩, -⟩ :=
    N27_1Fin.exists_two_flat hop hsc.isPathConnected.isConnected hsc hne c₀ c₁ hd (Or.inl rfl)
  have hG : CapChart G δ k₀ := ⟨hδ, hGd, hGb.injOn, fun z hz => hsub (hGb.mapsTo hz), a1, by simpa using a2, a4⟩
  have hl : 0 < δ / 2 := half_pos hδ
  have hsc := scale_chart (δ := 2) hl two_pos
  have hm : MapsTo (fun z => ((δ / 2 : ℝ) : ℂ) * z) (ball 0 2) (ball 0 δ) := fun z hz => by
    rw [mem_ball_zero_iff] at *
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hl.le]
    nlinarith
  refine ⟨_, _, hG.comp hsc hm, hGb.comp ⟨hsc.maps, hsc.inj, fun w hw => ?_⟩, fun z hz => ?_⟩
  · have hl' : ((δ / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hl.ne'
    refine ⟨((δ / 2 : ℝ) : ℂ)⁻¹ * w, ?_, mul_inv_cancel_left₀ hl' w⟩
    show 0 < (((δ / 2 : ℝ) : ℂ)⁻¹ * w).im
    rw [← Complex.ofReal_inv, Complex.im_ofReal_mul]
    exact mul_pos (inv_pos.2 hl) hw
  · have := a3 (hm hz)
    rw [Complex.ofReal_zero] at this
    exact ball_subset_ball hεr this

/-- A point of the half-plane in a closed smaller cap is inside the larger cap. -/
theorem mem_of_within {A B : Cap} (hB : B.valid) (h : A.within B) {q : ℂ} (hq : q ∈ closure (points A.inside)) (hqH : q ∈ H) :
    q ∈ points B.inside := by
  have h1 : pt q ∈ closure (onSphere A.inside) := map_mem_closure OnePoint.continuous_coe hq (mapsTo_image _ _)
  have h2 : pt q ∈ closure (onSphere B.inside) := closure_mono h.2.2.1 h1
  have ho : IsOpen (onSphere B.inside) := OnePoint.isOpenEmbedding_coe.isOpenMap _ B.inside.isOpen
  by_contra hn
  have h3 : pt q ∈ frontier (onSphere B.inside) := by
    rw [frontier, ho.interior_eq]
    exact ⟨h2, fun ⟨z, hz, he⟩ => hn (OnePoint.coe_injective he ▸ hz)⟩
  rw [hB.2.2.2.2.2.2.1] at h3
  rcases h3 with h3 | ⟨x, -, hx⟩
  · exact Set.disjoint_left.1 h.2.2.2 h1 h3
  · have h4 : (x : ℂ) = q := OnePoint.coe_injective hx
    have h5 : 0 < q.im := hqH
    rw [← h4] at h5; simp at h5

/-- A compact set over the root is in the image of a cap. -/
theorem compact_cap {G k : ℂ → ℂ} {δ : ℝ} (hG : CapChart G δ k) (hδ : 1 / 2 < δ) {Q : Set ℂ} (hQ : IsCompact Q) (h0 : Q ⊆ insert 0 (G '' H)) :
    ∃ h : ℝ, 0 < h ∧ Q ⊆ hat G k '' closure (kcap h (1 / 2)) := by
  let U : ℕ → Set ℂ := fun n => {w | ∃ ρ > 0, ∀ w', dist w' w < ρ → 0 ≤ w'.im → w' ∈ hat G k '' closure (kcap (n + 1) (1 / 2))}
  have hn : ∀ n : ℕ, (0 : ℝ) < n + 1 := fun n => by positivity
  have hUo : ∀ n, IsOpen (U n) := fun n => by
    rw [Metric.isOpen_iff]
    rintro w ⟨ρ, hρ, hw⟩
    refine ⟨ρ / 2, half_pos hρ, fun v hv => ⟨ρ / 2, half_pos hρ, fun w' hw' him => hw w' ?_ him⟩⟩
    have := dist_triangle w' v w
    rw [mem_ball] at hv
    linarith
  have hmono : Monotone U := fun m n hmn w ⟨ρ, hρ, hw⟩ => ⟨ρ, hρ, fun w' h1 h2 =>
    image_mono (cap_mono (hn m) (by norm_num) (by have : (m : ℝ) ≤ n := by exact_mod_cast hmn
                                                  linarith) le_rfl) (hw w' h1 h2)⟩
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hcov : Q ⊆ ⋃ n, U n := fun q hq => by
    rw [mem_iUnion]
    rcases h0 hq with h1 | ⟨y, hy, rfl⟩
    · obtain ⟨ρ, hρ, h2⟩ := nhd_cap hG (hn 0) hhalf hδ (zero_mem_cap (hn 0) hhalf) (fun h3 => by
        have := h3.2; norm_num at this)
      rw [hG.hat_zero, ← h1] at h2
      exact ⟨0, ρ, hρ, fun w h3 h4 => image_mono sdiff_subset (h2 w h3 h4)⟩
    · obtain ⟨n₀, hn₀⟩ := kcap_exhaust hy (1 / 2)
      obtain ⟨n, hnn⟩ := exists_nat_ge n₀
      have h1 := hn₀ (n + 1) (by linarith)
      obtain ⟨ρ, hρ, h2⟩ := nhd_cap hG (hn n) hhalf hδ (subset_closure h1) (fun h3 => h1.2.ne h3.2)
      rw [hat_up hy] at h2
      exact ⟨n, ρ, hρ, fun w h3 h4 => image_mono sdiff_subset (h2 w h3 h4)⟩
  obtain ⟨n, h1⟩ := hQ.elim_directed_cover U hUo hcov hmono.directed_le
  refine ⟨n + 1, hn n, fun q hq => ?_⟩
  obtain ⟨ρ, hρ, h2⟩ := h1 hq
  refine h2 q (by rwa [dist_self]) ?_
  rcases h0 hq with h1 | ⟨y, hy, rfl⟩
  · rw [h1]; simp
  · exact (hG.maps hy).le

/-- What the chart `(m, k)` with the cap `(h, a)` does for the view at the time `T`. -/
structure Frame (v : SlitView) (e : PlaneRay) (T r c : ℝ) (C : Set ℂ) (Q : Set ℂ) (m k : ℂ → ℂ) (h a M R : ℝ) : Prop where
  small : ∀ x : ℝ, |x| < 1 → |(k x).re| < c
  room : ∀ w ∈ Hi, ∀ p ∈ H, ‖p - hat m k w‖ < M → ∃ y ∈ C, co r e T (localCoord v.f y) = p
  bdd : ∀ w ∈ Hi, ‖hat m k w‖ ≤ R
  pole : ∀ w ∈ Hi, hat m k w ≠ seat r
  cover : ∀ q ∈ Q, q ∈ H → co r e T (localCoord v.f q) ∈ hat m k '' closure (kcap h a)

/-- **The choice of the chart.** -/
theorem exists_frame (hv : AtRay v C e T S) {N : Nest} (hN : N.valid) {Q : Set ℂ} (hQ : IsCompact Q) (hQ0 : Q ⊆ insert 0 H)
    (hQN : Q ⊆ closure (points N.inner.inside)) (r : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ (m k : ℂ → ℂ) (h a : ℚ) (M R : ℝ), (m, k) ∈ ChFam ∧ 0 < h ∧ 0 < a ∧ a < 1 ∧ 0 < M ∧
      Frame v e T r c (points N.middle.inside) Q m k h a M R := by
  obtain ⟨δ, kA, hA, hAc⟩ := view_chart hv r hc
  obtain ⟨G, kG, hG, hGb, hGm⟩ := cap_riemann hN.2.1 hA.pos
  have hB := hA.comp hG hGm
  set B := (co r e T ∘ localCoord v.f) ∘ G with hBd
  have hBH : ∀ y ∈ H, B y = co r e T (localCoord v.f (G y)) := fun y _ => rfl
  have hMH : points N.middle.inside ⊆ H := N4_1.inside_le_hWin hN.2.1
  obtain ⟨h₃, hh₃, hQ3⟩ := compact_cap hG (by norm_num) hQ fun q hq => by
    rcases hQ0 hq with h1 | h1
    · exact Or.inl h1
    · right; rw [hGb.image_eq]
      exact mem_of_within hN.2.1 hN.2.2.2.1 (hQN hq) h1
  obtain ⟨⟨m, k⟩, hmem, h, a, hh, ha, ha1, h1, h₁, hh₁, h2⟩ := chFam_spec.2.2 B _ 2 hB (by norm_num) (3 / 2) ⟨by norm_num, by norm_num⟩
    (closure (kcap h₃ (1 / 2))) (kcap_region hh₃ (by norm_num)).cpt (cap_hi hh₃ (by norm_num) (by norm_num))
  have hmk := chFam_spec.2.1 _ hmem
  simp only at h1 h2 hmk
  have hR := kcap_region hh₁ (show (0 : ℝ) < 3 / 2 by norm_num)
  set L := hat B (kA ∘ kG) '' closure (kcap h₁ (3 / 2)) with hL
  have hLc : IsCompact L := hR.cpt.image_of_continuousOn (hB.contOn hR (by norm_num) (by norm_num))
  have hdom : closure (kcap h₁ (3 / 2)) ⊆ S0 2 := fun z hz => hB.dom' hR (by norm_num) (by norm_num) hz
  have hOp : IsOpen (hat B (kA ∘ kG) '' S0 2) := QuantumZipper.CA.isOpen_image_of_injOn' (isOpen_S0 2)
    (fun z hz => (hB.analyticAt hz).differentiableAt.differentiableWithinAt) hB.injS0
  obtain ⟨M, hM, hML⟩ := hLc.exists_thickening_subset_open hOp (image_mono hdom)
  obtain ⟨R, hR'⟩ := hLc.isBounded.exists_norm_le
  have him : ∀ z ∈ closure (kcap h₁ (3 / 2)), ¬ 0 < z.im → z = (z.re : ℂ) ∧ |z.re| < 2 := fun z hz h3 => by
    rcases hB.dom hR (by norm_num) (by norm_num) hz with h4 | ⟨h4, h5⟩
    · exact absurd h4 h3
    · have h6 : z = (z.re : ℂ) := Complex.ext rfl (by simpa using h4)
      refine ⟨h6, ?_⟩
      rw [mem_ball_zero_iff, h6, Complex.norm_real] at h5
      exact h5
  refine ⟨m, k, h, a, M, R, hmem, hh, ha, ha1, hM, fun x hx => ?_, fun w hw p hp hd => ?_, fun w hw => hR' _ (h2 w hw), fun w hw he => ?_, fun q hq hqH => ?_⟩
  · have hxr : x ∈ Ioo (-1 : ℝ) 1 := abs_lt.1 hx
    have hxi : (x : ℂ) ∈ Hi := Or.inr ⟨Complex.ofReal_im x, by simpa using hx⟩
    obtain ⟨z, hz, hze⟩ := h2 x hxi
    have h3 := hmk.hat_real hxr
    have h4 : hat m k x = k x := hmk.hat_ball (hmk.real_mem hxr)
    have h5 : ¬ 0 < z.im := fun h5 => by
      have := (hB.im_pos (hdom hz)).2 h5
      rw [hze, h3, Complex.ofReal_im] at this; exact lt_irrefl _ this
    obtain ⟨h6, h7⟩ := him z hz h5
    have h8 : z ∈ ball (0 : ℂ) 2 := by rw [mem_ball_zero_iff, h6, Complex.norm_real]; exact h7
    rw [hB.hat_ball h8, h4] at hze
    rw [← hze]
    exact (Complex.abs_re_le_norm _).trans_lt (hAc _ (hGm h8))
  · obtain ⟨z, hz, hze⟩ := hML (mem_thickening_iff.2 ⟨_, h2 w hw, by rw [dist_eq_norm]; exact hd⟩)
    have h3 : 0 < z.im := (hB.im_pos hz).1 (by rw [hze]; exact hp)
    rw [hat_up h3] at hze
    exact ⟨G z, hGb.mapsTo h3, hze⟩
  · obtain ⟨z, hz, hze⟩ := h2 w hw
    rw [he] at hze
    have h3 : 0 < z.im := (hB.im_pos (hdom hz)).1 (by rw [hze]; exact one_pos)
    rw [hat_up h3, hBH z h3] at hze
    exact (co_mem (ρ := 0) (E := .left) (r := r) hv.geoT le_rfl (hv.off (hMH (hGb.mapsTo h3)))).2 hze
  · obtain ⟨y, hy, hye⟩ := hQ3 hq
    have hyi := cap_hi hh₃ (by norm_num) (by norm_num) hy
    have h3 : 0 < y.im := (hG.im_pos (by
      rcases hi_S0 hyi with h4 | h4
      exacts [Or.inl h4, Or.inr (ball_subset_ball (by norm_num) h4)])).1 (by rw [hye]; exact hqH)
    rw [hat_up h3] at hye
    rw [← hye, ← hBH y h3, ← hat_up (g := B) (k := kA ∘ kG) h3]
    exact image_mono sdiff_subset (h1 (mem_image_of_mem _ hy))

end IGBlueprint.Lib.N37_4Fin
