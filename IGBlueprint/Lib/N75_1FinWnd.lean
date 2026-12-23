import IGBlueprint.Lib.N73_1FinSym
import IGBlueprint.Lib.N76_9FinSign
import IGBlueprint.Lib.CurveRepMeasurable
import IGBlueprint.Lib.N15_1Screen
import IGBlueprint.S75WindingData

/-!
# Node 75.1: the winding between two visits of a circle

`wnd_compact`: on a compact set of curves from 0 to infinity the change of the argument between two visits of a fixed circle is bounded.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N75_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.N73_1Fin

attribute [-instance] curveTopology

local notation "I" => unitInterval

/-- The argument along a parametrized path, on the open interval. -/
def argOn (p : RawCurve) (ϑ : I → ℝ) : Prop :=
  ContinuousOn ϑ {u | u ≠ 0 ∧ u ≠ 1} ∧ ∀ u, u ≠ 0 → u ≠ 1 → ∃ z : ℂ, p u = pt z ∧ z ≠ 0 ∧ cis (ϑ u) = z / (‖z‖ : ℂ)

/-- The change of the argument between any two visits of the circle is at most `K`, for every parametrization. -/
def Wnd (c : Curve) (R K : ℝ) : Prop :=
  ∀ p : RawCurve, Curve.ofRaw p = c → ∀ ϑ, argOn p ϑ → ∀ u v, p u ∈ radiusSet R → p v ∈ radiusSet R → |ϑ u - ϑ v| ≤ K

theorem Wnd.mono {c : Curve} {R K K' : ℝ} (h : Wnd c R K) (hK : K ≤ K') : Wnd c R K' :=
  fun p hp ϑ hϑ u v hu hv => (h p hp ϑ hϑ u v hu hv).trans hK

/-! ### Two compactness facts on the sphere -/

theorem sep {F : Set (Sph × Sph)} (hF : IsCompact F) (h : ∀ x ∈ F, x.1 ≠ x.2) : ∃ ε > 0, ∀ x ∈ F, ε ≤ sdist x.1 x.2 := by
  rcases F.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, fun x hx => absurd hx (notMem_empty x)⟩
  · obtain ⟨x, hx, hm⟩ := hF.exists_isMinOn hne (IGBlueprint.Lib.CurveRepMeasurable.continuous_sdist).continuousOn
    exact ⟨_, N15_1.sdist_pos (h x hx), fun y hy => hm hy⟩

/-- The open annulus. -/
def ann (a b : ℝ) : Set Sph := pt '' {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b}

theorem isOpen_ann (a b : ℝ) : IsOpen (ann a b) :=
  OnePoint.isOpenEmbedding_coe.isOpenMap _ ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const))

/-- The closed annulus. -/
def cann (a b : ℝ) : Set Sph := pt '' {z : ℂ | a ≤ ‖z‖ ∧ ‖z‖ ≤ b}

theorem isCompact_cann (a b : ℝ) : IsCompact (cann a b) := by
  refine IsCompact.image ?_ OnePoint.continuous_coe
  refine (isCompact_closedBall (0 : ℂ) b).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)) fun z hz => ?_
  rw [mem_closedBall_zero_iff]
  exact hz.2

theorem isCompact_radius (R : ℝ) : IsCompact (radiusSet R) := by
  have h : radiusSet R = cann R R := by
    unfold radiusSet cann
    congr 1
    ext z
    exact ⟨fun h => ⟨h.ge, h.le⟩, fun h => le_antisymm h.2 h.1⟩
  rw [h]; exact isCompact_cann R R

theorem near_radius {R : ℝ} (hR : 0 < R) : ∃ ε > 0, ∀ x y, y ∈ radiusSet R → sdist x y < ε → x ∈ cann (R/2) (2*R) := by
  have hF : IsCompact ((ann (R/2) (2*R))ᶜ ×ˢ radiusSet R) := (isOpen_ann _ _).isClosed_compl.isCompact.prod (isCompact_radius R)
  obtain ⟨ε, hε, h⟩ := sep hF (by
    rintro ⟨x, y⟩ ⟨hx, z, hz, rfl⟩ (rfl : x = pt z)
    have hz' : ‖z‖ = R := hz
    exact hx ⟨z, ⟨by rw [hz']; linarith, by rw [hz']; linarith⟩, rfl⟩)
  refine ⟨ε, hε, fun x y hy hxy => ?_⟩
  by_contra hx
  refine absurd (h (x,y) ⟨fun hx' => hx ?_, hy⟩) (not_le.2 hxy)
  obtain ⟨z, hz, rfl⟩ := hx'
  exact ⟨z, ⟨hz.1.le, hz.2.le⟩, rfl⟩

theorem near_dir {A : Set Sph} (hA : IsCompact A) (h0 : pt 0 ∉ A) (h1 : pole ∉ A) :
    ∃ ε > 0, ∀ x ∈ A, ∀ y, sdist x y < ε → ∀ z w : ℂ, x = pt z → y = pt w → ‖w - z‖ < ‖z‖ := by
  let G : Set (Sph × Sph) := Prod.map pt pt '' {q : ℂ × ℂ | ‖q.2 - q.1‖ < ‖q.1‖}
  have hG : IsOpen G := (OnePoint.isOpenEmbedding_coe.prodMap OnePoint.isOpenEmbedding_coe).isOpenMap _
    (isOpen_lt (continuous_snd.sub continuous_fst).norm continuous_fst.norm)
  have hF : IsCompact ((A ×ˢ univ) \ G) := (hA.prod isCompact_univ).diff hG
  obtain ⟨ε, hε, h⟩ := sep hF (by
    rintro ⟨x, y⟩ ⟨⟨hx, -⟩, hy⟩ (rfl : x = y)
    induction x using OnePoint.rec with
    | infty => exact h1 hx
    | coe z =>
      have hz : z ≠ 0 := fun hz => h0 (hz ▸ hx)
      exact hy ⟨(z,z), by simpa using hz, rfl⟩)
  refine ⟨ε, hε, fun x hx y hxy z w hz hw => ?_⟩
  by_contra hn
  refine absurd (h (x,y) ⟨⟨hx, mem_univ _⟩, ?_⟩) (not_le.2 hxy)
  rintro ⟨⟨z', w'⟩, hq, he⟩
  have e1 : pt z' = pt z := (congrArg Prod.fst he).trans hz
  have e2 : pt w' = pt w := (congrArg Prod.snd he).trans hw
  obtain rfl : z' = z := OnePoint.coe_injective e1
  obtain rfl : w' = w := OnePoint.coe_injective e2
  exact hn hq

/-! ### Two near paths wind alike -/

/-- A continuous real function whose circle values stay in the right half plane varies by less than `π`. -/
theorem half_turn {g : ℝ → ℝ} {a b : ℝ} (hg : ContinuousOn g (Icc a b)) (h : ∀ t ∈ Icc a b, 0 < Real.cos (g t)) {s t : ℝ}
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) : |g s - g t| ≤ π := by
  by_contra hn
  have key : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, g s ≤ g t → g t - g s ≤ π := by
    intro s hs t ht hst
    by_contra hc
    rw [not_le] at hc
    -- a zero of the cosine in `[g s, g s + π]`
    let k : ℤ := ⌈(g s - π/2)/π⌉
    have h1 := Int.le_ceil ((g s - π/2)/π)
    have h2 := Int.ceil_lt_add_one ((g s - π/2)/π)
    have h3 : g s ≤ π/2 + k*π := by
      rw [div_le_iff₀ Real.pi_pos] at h1; linarith
    have h4 : π/2 + k*π ≤ g t := by
      have h5 : (k : ℝ) - 1 < (g s - π/2)/π := by linarith
      rw [lt_div_iff₀ Real.pi_pos] at h5
      linarith
    have hsub : uIcc s t ⊆ Icc a b := ordConnected_Icc.uIcc_subset hs ht
    obtain ⟨u, hu, he⟩ := intermediate_value_uIcc (hg.mono hsub) (show π/2 + k*π ∈ uIcc (g s) (g t) from mem_uIcc.2 (Or.inl ⟨h3,h4⟩))
    have h6 := h u (hsub hu)
    rw [he, Real.cos_add_int_mul_pi, Real.cos_pi_div_two, mul_zero] at h6
    exact lt_irrefl _ h6
  rcases le_total (g s) (g t) with h1 | h1
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h1)] at hn
    exact hn (key s hs t ht h1)
  · rw [abs_of_nonneg (sub_nonneg.2 h1)] at hn
    exact hn (key t ht s hs h1)

theorem cos_pos_of_near {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) (h : ‖w - z‖ < ‖z‖) {x y : ℝ} (hx : cis x = z / (‖z‖ : ℂ)) (hy : cis y = w / (‖w‖ : ℂ)) :
    0 < Real.cos (y - x) := by
  have hz' : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hw' : 0 < ‖w‖ := norm_pos_iff.2 hw
  have h1 : cis (y - x) = (w / z) * ((‖z‖ / ‖w‖ : ℝ) : ℂ) := by
    have e : cis (y - x) = cis y / cis x := by
      unfold cis; rw [← Complex.exp_sub]; congr 1; push_cast; ring
    rw [e, hx, hy]
    push_cast
    have : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast hz'.ne'
    have : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast hw'.ne'
    field_simp
  have h2 : 0 < (w / z).re := by
    have h3 : ‖w / z - 1‖ < 1 := by
      rw [div_sub_one hz, norm_div, div_lt_one hz']; exact h
    have h4 := (Complex.abs_re_le_norm (w / z - 1)).trans_lt h3
    rw [Complex.sub_re, Complex.one_re] at h4
    linarith [(abs_lt.1 h4).1]
  have h5 : Real.cos (y - x) = (cis (y - x)).re := by
    unfold cis; exact (Complex.exp_ofReal_mul_I_re _).symm
  rw [h5, h1, Complex.re_mul_ofReal]
  positivity

/-! ### The local bound -/

theorem wnd_local {c : Curve} (hc : c ∈ properCurves) {R : ℝ} (hR : 0 < R) : ∃ ε > 0, ∃ K, ∀ c', dist c c' < ε → Wnd c' R K := by
  obtain ⟨hs, hf, hd⟩ := hc
  let p₀ : RawCurve := c.rep
  have e0 : p₀ 0 = pt 0 := by rw [← hs]; exact (N17_2Chart.run_coe c 0).symm
  have e1 : p₀ 1 = pole := by rw [← hf]; exact (N17_2Chart.run_coe c 1).symm
  have hm (u : I) (h0 : u ≠ 0) (h1 : u ≠ 1) : p₀ u ≠ pt 0 ∧ p₀ u ≠ pole := by
    have hu : (u : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne u.2.1 fun h => h0 (Subtype.ext h.symm), lt_of_le_of_ne u.2.2 fun h => h1 (Subtype.ext h)⟩
    have h2 : p₀ u ∈ c.openTrace := ⟨u, hu, N17_2Chart.run_coe c u⟩
    exact ⟨fun h => disjoint_left.1 hd h2 (by rw [h]; exact mem_insert _ _), fun h => disjoint_left.1 hd h2 (by rw [h]; exact mem_insert_of_mem _ rfl)⟩
  -- the times near the circle
  let S : Set I := p₀ ⁻¹' cann (R/2) (2*R)
  have hS : IsClosed S := (isCompact_cann _ _).isClosed.preimage p₀.continuous
  have n0 : (0 : I) ∉ S := by
    rintro ⟨z, hz, he⟩
    have : z = 0 := OnePoint.coe_injective (he.trans e0)
    have h3 : R/2 ≤ ‖z‖ := hz.1
    rw [this, norm_zero] at h3
    linarith
  have n1 : (1 : I) ∉ S := by
    rintro ⟨z, -, he⟩
    exact OnePoint.coe_ne_infty z (he.trans e1)
  obtain ⟨δ₀, hδ₀, b0⟩ := Metric.isOpen_iff.1 hS.isOpen_compl 0 n0
  obtain ⟨δ₁, hδ₁, b1⟩ := Metric.isOpen_iff.1 hS.isOpen_compl 1 n1
  let δ : ℝ := min (min δ₀ δ₁) (1/2)
  have hδ : 0 < δ := lt_min (lt_min hδ₀ hδ₁) (by norm_num)
  have hδ2 : δ ≤ 1/2 := min_le_right _ _
  have hSI : ∀ u ∈ S, (u : ℝ) ∈ Icc δ (1-δ) := by
    intro u hu
    constructor
    · by_contra h
      refine b0 ?_ hu
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      show |(u : ℝ) - 0| < δ₀
      rw [sub_zero, abs_of_nonneg u.2.1]
      exact (not_le.1 h).trans_le ((min_le_left _ _).trans (min_le_left _ _))
    · by_contra h
      refine b1 ?_ hu
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      show |(u : ℝ) - 1| < δ₁
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 u.2.2)]
      have := (min_le_left (min δ₀ δ₁) (1/2)).trans (min_le_right δ₀ δ₁)
      have h' := not_le.1 h
      linarith
  -- the middle part of the path
  let q : ℝ → I := projIcc 0 1 zero_le_one
  let m : ℝ → I := fun t => q (max δ (min t (1-δ)))
  have hm1 : ∀ t, max δ (min t (1-δ)) ∈ Icc δ (1-δ) := fun t => ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have hmem (t : ℝ) (ht : t ∈ Icc δ (1-δ)) : q t ≠ 0 ∧ q t ≠ 1 ∧ (q t : ℝ) = t := by
    have h1 : t ∈ Icc (0:ℝ) 1 := ⟨hδ.le.trans ht.1, ht.2.trans (by linarith)⟩
    have h2 : (q t : ℝ) = t := by simp only [q, projIcc_of_mem _ h1]
    refine ⟨fun h => ?_, fun h => ?_, h2⟩
    · rw [h] at h2; have := ht.1; rw [← h2] at this; exact absurd this (not_le.2 hδ)
    · rw [h] at h2; have := ht.2; rw [← h2] at this
      have h3 : ((1 : I) : ℝ) = 1 := rfl
      rw [h3] at this; linarith
  have hmc : Continuous m := continuous_projIcc.comp (continuous_const.max (continuous_id.min continuous_const))
  have hmi (t : ℝ) : p₀ (m t) ≠ pt 0 ∧ p₀ (m t) ≠ pole := hm _ (hmem _ (hm1 t)).1 (hmem _ (hm1 t)).2.1
  let A : Set Sph := (fun t => p₀ (m t)) '' Icc δ (1-δ)
  have hA : IsCompact A := isCompact_Icc.image (p₀.continuous.comp hmc)
  obtain ⟨ε₂, hε₂, h2⟩ := near_dir hA (by rintro ⟨t, -, h⟩; exact (hmi t).1 h) (by rintro ⟨t, -, h⟩; exact (hmi t).2 h)
  obtain ⟨ε₁, hε₁, h1⟩ := near_radius hR
  -- the argument of the middle part
  have hval (t : ℝ) : pt (value (p₀ (m t))) = p₀ (m t) := N17_2Chart.pt_value (hmi t).2
  have hvc : Continuous fun t => value (p₀ (m t)) := by
    refine continuous_iff_continuousAt.2 fun t => ?_
    have h3 : ContinuousAt (fun t => p₀ (m t)) t := (p₀.continuous.comp hmc).continuousAt
    have h4 := OnePoint.isOpenEmbedding_coe (X := ℂ)
    refine (h4.isInducing.continuousAt_iff).2 ?_
    exact h3.congr (Eventually.of_forall fun t => (hval t).symm)
  obtain ⟨θ, hθc, hθ⟩ := N76_9Fin.exists_physicalArg (e := ⟨fun _ => 0, fun _ => 0, fun t => value (p₀ (m t))⟩) hvc fun t h => (hmi t).1 (by
    rw [← hval t]; exact congrArg pt h)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := δ) (b := 1-δ)).exists_bound_of_continuousOn hθc.continuousOn
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, 2*M+π, fun c' hc' p hp ϑ hϑ u v hu hv => ?_⟩
  rw [← hp, ← N17_2Chart.ofRaw_rep c, dist_ofRaw] at hc'
  obtain ⟨e, he⟩ := exists_mc_lt hc'
  have hed (u : I) : sdist (p₀ u) (p (e u)) < min ε₁ ε₂ := (le_mc _ _ e u).trans_lt he
  have visit (u : I) (hu : p u ∈ radiusSet R) : ((e.symm u : I) : ℝ) ∈ Icc δ (1-δ) :=
    hSI _ (h1 _ (p u) hu (by have := hed (e.symm u); rw [OrderIso.apply_symm_apply] at this; exact this.trans_le (min_le_left _ _)))
  let g : ℝ → ℝ := fun t => ϑ (e (q t)) - θ t
  have hmq (t : ℝ) (ht : t ∈ Icc δ (1-δ)) : m t = q t := by
    simp only [m]; rw [min_eq_left ht.2, max_eq_right ht.1]
  have he01 (t : ℝ) (ht : t ∈ Icc δ (1-δ)) : e (q t) ≠ 0 ∧ e (q t) ≠ 1 := by
    obtain ⟨a1, a2, -⟩ := hmem t ht
    refine ⟨fun h => a1 ?_, fun h => a2 ?_⟩
    · have : e (q t) = e ⊥ := h.trans e.map_bot.symm
      exact e.injective this
    · have : e (q t) = e ⊤ := h.trans e.map_top.symm
      exact e.injective this
  have hgc : ContinuousOn g (Icc δ (1-δ)) :=
    (hϑ.1.comp (e.continuous.comp continuous_projIcc).continuousOn fun t ht => he01 t ht).sub hθc.continuousOn
  have hcos : ∀ t ∈ Icc δ (1-δ), 0 < Real.cos (g t) := by
    intro t ht
    obtain ⟨w, hw, hw0, hw1⟩ := hϑ.2 _ (he01 t ht).1 (he01 t ht).2
    refine cos_pos_of_near (hθ t).1 hw0 ?_ (hθ t).2 hw1
    refine h2 (p₀ (m t)) ⟨t, ht, rfl⟩ (p (e (q t))) ?_ _ _ (hval t).symm hw
    rw [hmq t ht]
    exact (hed _).trans_le (min_le_right _ _)
  have hqs (u : I) : q ((e.symm u : I) : ℝ) = e.symm u := projIcc_val _ _
  have hu' := visit u hu
  have hv' := visit v hv
  have h3 := half_turn hgc hcos hu' hv'
  simp only [g, hqs, OrderIso.apply_symm_apply] at h3
  have h4 := hM _ hu'
  have h5 := hM _ hv'
  rw [Real.norm_eq_abs] at h4 h5
  rw [abs_le] at h3 h4 h5 ⊢
  constructor <;> linarith [h3.1, h3.2, h4.1, h4.2, h5.1, h5.2]

/-- **On a compact set of curves the winding between two visits is bounded.** -/
theorem wnd_compact {B : Set Curve} (hB : IsCompact B) (hs : B ⊆ properCurves) {R : ℝ} (hR : 0 < R) : ∃ K, ∀ c ∈ B, Wnd c R K := by
  refine hB.induction_on (p := fun S => ∃ K, ∀ c ∈ S, Wnd c R K) ⟨0, fun c hc => absurd hc (notMem_empty c)⟩ ?_ ?_ ?_
  · rintro S T hST ⟨K, hK⟩
    exact ⟨K, fun c hc => hK c (hST hc)⟩
  · rintro S T ⟨K, hK⟩ ⟨L, hL⟩
    refine ⟨max K L, ?_⟩
    rintro c (hc | hc)
    · exact (hK c hc).mono (le_max_left _ _)
    · exact (hL c hc).mono (le_max_right _ _)
  · intro c hc
    obtain ⟨ε, hε, K, hK⟩ := wnd_local (hs hc) hR
    refine ⟨Metric.ball c ε, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds c hε), K, fun c' hc' => hK c' ?_⟩
    rw [dist_comm]; exact hc'

end IGBlueprint.Lib.N75_1Fin
