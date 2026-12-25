import MoT.S28K1C
import MoT.S28K1B

/-!
# Piece 28.K1, proof, part 3: the left ray of a chart runs on the left wall

For a chart of a part of a lens the lifted left ray lies on the upper wall and the lifted right ray on the lower wall (`left_ray`,
`right_ray`): otherwise two walls would run through an arc in opposite directions.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Function Metric

namespace MoT.S28K1

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine)
open IGBlueprint.Lib.N29_5Fin (Below below_deck deck_zero_comp mem_range_of_notMem range_notMem_sides pk lineArc lineArc_mid Icc_cases)
open IGBlueprint.Lib.N29_7Fin (LiftOK Walls mem_clH ofReal_clH half_mem exists_walls)
open IGBlueprint.Lib.N48_4Fin
open IGBlueprint.Lib.N77_2Fin (below_trans proper_deck)

variable {a c : Passage} {F : SphereMap} {L : ℂ → ℂ} {l : Lens} {τ σ : ℝ → ℝ} {f : ℝ → ℂ} {w : ℝ → ℝ}

/-- **The open band meets no sheet of the walls.** -/
theorem Sec.gap_off (H : Sec a c) {z : ℂ} (hz : z ∈ a.gapRegion c) (n : ℤ) :
    z ∉ range (deck n ∘ a.pos) ∧ z ∉ range (deck n ∘ c.pos) := by
  have la := H.str.la
  have lc := H.str.lc
  have hU : z ∈ N29_1.upSet a.pos := hz.1
  have hD : z ∈ N29_1.downSet c.pos := hz.2
  have hcc : Below c.pos (deck 1 ∘ c.pos) := H.str.h2.trans (below_trans la lc H.str.h1 1)
  constructor
  · rintro ⟨t, rfl⟩
    rcases le_or_gt n 0 with h | h
    · have h1 : Below (deck n ∘ a.pos) a.pos := by
        have := below_deck la H.baa h; rwa [deck_zero_comp] at this
      exact h1.down (proper_deck la n) t hU
    · exact (H.str.h2.trans (below_deck la H.baa (show 1 ≤ n by omega))).up (proper_deck la n) t hD
  · rintro ⟨t, rfl⟩
    rcases le_or_gt 0 n with h | h
    · have h1 : Below c.pos (deck n ∘ c.pos) := by
        have := below_deck lc hcc h; rwa [deck_zero_comp] at this
      exact h1.up (proper_deck lc n) t hD
    · have h1 := below_trans lc (proper_deck la 1) H.str.h2 n
      rw [deck_deck] at h1
      have h2 : Below (deck (n+1) ∘ a.pos) a.pos := by
        have := below_deck la H.baa (show n + 1 ≤ 0 by omega); rwa [deck_zero_comp] at this
      exact (h1.trans h2).down (proper_deck lc n) t hU

theorem deck_exp {z z' : ℂ} (h : proj z = proj z') : ∃ n : ℤ, z = deck n z' := N29_5Fin.exp_eq_deck (OnePoint.coe_injective h)

theorem proj_deck (n : ℤ) (z : ℂ) : proj (deck n z) = proj z := congrArg pt (N29_5Fin.exp_deck n z)

theorem Sec.proj_off (H : Sec a c) {z : ℂ} (hz : z ∈ a.gapRegion c) : proj z ∉ proj '' range a.pos ∧ proj z ∉ proj '' range c.pos := by
  constructor
  · rintro ⟨_, ⟨t, rfl⟩, h⟩
    obtain ⟨n, e⟩ := deck_exp h.symm
    exact (H.gap_off hz n).1 ⟨t, e.symm⟩
  · rintro ⟨_, ⟨t, rfl⟩, h⟩
    obtain ⟨n, e⟩ := deck_exp h.symm
    exact (H.gap_off hz n).2 ⟨t, e.symm⟩

theorem inc_sub (hl : l.incident a c) : points l.dom ⊆ a.gapRegion c := by
  obtain ⟨-, ⟨z, hz, h⟩, -⟩ := hl
  rw [h]; exact connectedComponentIn_subset _ _

theorem trace_pt (ha : ProperLine a.pos) {z : ℂ} (h : pt (pk z) ∈ a.packedLine.trace) : z ∈ range a.pos := by
  obtain ⟨s, hs, e⟩ := N29_5Fin.packed_point ha h
  have e' : pk z = lineArc a.pos s := OnePoint.coe_injective e
  have hD := N29_5Fin.pk_mem z
  rcases Icc_cases hs with rfl | rfl | h'
  · rw [e', N29_5Fin.lineArc_zero] at hD
    have hD' : |(-1 : ℂ).re| + |(-1 : ℂ).im| < 1 := hD
    norm_num at hD'
  · rw [e', N29_5Fin.lineArc_one] at hD
    have hD' : |(1 : ℂ).re| + |(1 : ℂ).im| < 1 := hD
    norm_num at hD'
  · rw [lineArc_mid h'] at e'
    exact ⟨_, (N29_5Fin.pk_injective e').symm⟩

/-- A boundary value of a lifted chart is a boundary value of the lens, or a contact of the two walls. -/
theorem bdry_point (hS : Str a c) (hi : l.incident a c) (hl : LiftOK l) (hL : LiftC F (points l.dom) L) {x : ℝ} (hx : x ≠ 0)
    (hr : L x ∉ points l.dom) : (∃ y : ℝ, y ≠ 0 ∧ L x = l.liftMap y) ∨ (L x ∈ range a.pos ∧ L x ∈ range c.pos) := by
  have hv := hi.1
  have hx' : (x : ℂ) ∈ closure H \ {0} := ⟨ofReal_clH _, by simpa using hx⟩
  have h1 : L x ∈ closure (points l.dom) := by
    have : ContinuousWithinAt L H x := (hL.cont _ hx').mono fun w hw => H_sub hw
    exact this.mem_closure hx'.1 hL.maps
  have h2 : Continuous (fun w => pt (pk w)) := OnePoint.continuous_coe.comp N29_5Fin.continuous_pk
  have h3 : pt (pk (L x)) ∈ closure l.room := image_closure_subset_closure_image h2 (mem_image_of_mem _ h1)
  obtain ⟨p, hp, e⟩ := hv.2.2.2.1.surjOn h3
  induction p using OnePoint.rec with
  | infty =>
    right
    have e' : pt (pk (L x)) = l.exit := e.symm
    exact ⟨trace_pt hS.la (e' ▸ hi.2.2.1.2.1), trace_pt hS.lc (e' ▸ hi.2.2.2.1.2.1)⟩
  | coe z =>
    by_cases hz : z = 0
    · right
      have e' : pt (pk (L x)) = l.entry := by rw [← e, hz]; rfl
      exact ⟨trace_pt hS.la (e' ▸ hi.2.2.1.1), trace_pt hS.lc (e' ▸ hi.2.2.2.1.1)⟩
    · left
      have hz' : z ∈ closure H \ {0} := ⟨mem_clH.2 (N1_1.mem_closure_half hp), hz⟩
      have e1 : L x = l.liftMap z := by
        have := (hl.chart z hz').symm.trans e
        exact (N29_5Fin.pk_injective (OnePoint.coe_injective this)).symm
      rcases N29_7Fin.real_cases hz' with h | ⟨y, rfl, hy⟩
      · exact absurd (e1 ▸ hl.maps h) hr
      · exact ⟨y, hy.elim (fun h => h.ne') fun h => h.ne, e1⟩

/-- **The boundary map near a point which is no contact.** -/
theorem near_map (hv : l.valid) (hl : LiftOK l) (hL : LiftC F (points l.dom) L) (hr : ∀ x : ℝ, x ≠ 0 → L x ∉ points l.dom)
    {x₀ y₀ : ℝ} (hx : x₀ ≠ 0) (hy : y₀ ≠ 0) (he : L x₀ = l.liftMap y₀) : ∃ (δ : ℝ) (m : ℝ → ℝ), 0 < δ ∧
    StrictMonoOn m (Ioo (x₀ - δ) (x₀ + δ)) ∧ ContinuousOn m (Ioo (x₀ - δ) (x₀ + δ)) ∧ m x₀ = y₀ ∧
      ∀ x ∈ Ioo (x₀ - δ) (x₀ + δ), 0 < y₀ * m x ∧ L x = l.liftMap (m x) := by
  obtain ⟨δ, hδ, T, hT, hT0, h0, hTv⟩ := bdry_map hv hl hL hr hx hy he
  have hmono := InteractingSLE.Sec7.Aux37Side.strictMonoOn_re hT
  have hball : ∀ x ∈ Ioo (x₀ - δ) (x₀ + δ), (x : ℂ) ∈ ball (x₀ : ℂ) δ := fun x hx =>
    InteractingSLE.Sec7.Aux37Side.ofReal_mem_ball_iff.2 hx
  have hc : ContinuousOn (fun t : ℝ => (T t).re) (Ioo (x₀ - δ) (x₀ + δ)) := by
    refine Complex.continuous_re.comp_continuousOn (hT.2.1.comp Complex.continuous_ofReal.continuousOn fun x hx => ⟨?_, hball x hx⟩)
    show (0:ℝ) ≤ (x : ℂ).im; simp
  have hre : ∀ x ∈ Ioo (x₀ - δ) (x₀ + δ), T x = ((T x).re : ℂ) := fun x hx =>
    Complex.ext (by simp) (by simpa using hT.2.2.1 x (hball x hx) (by simp))
  have h00 : (T x₀).re = y₀ := by rw [hT0]; simp
  have hmem : x₀ ∈ Ioo (x₀ - δ) (x₀ + δ) := ⟨by linarith, by linarith⟩
  have hpos : ∀ᶠ x : ℝ in 𝓝 x₀, 0 < y₀ * (T x).re := by
    have h1 : ContinuousAt (fun t : ℝ => y₀ * (T t).re) x₀ := continuousAt_const.mul (hc.continuousAt (isOpen_Ioo.mem_nhds hmem))
    refine h1.eventually (isOpen_Ioi.mem_nhds ?_)
    show 0 < y₀ * (T x₀).re; rw [h00]; exact mul_self_pos.2 hy
  obtain ⟨ε, hε, hεB⟩ := Metric.eventually_nhds_iff.1 hpos
  have hsub : Ioo (x₀ - min δ ε) (x₀ + min δ ε) ⊆ Ioo (x₀ - δ) (x₀ + δ) := fun x hx =>
    ⟨by linarith [hx.1, min_le_left δ ε], by linarith [hx.2, min_le_left δ ε]⟩
  refine ⟨min δ ε, fun t => (T t).re, lt_min hδ hε, hmono.mono hsub, hc.mono hsub, h00, fun x hx => ⟨hεB ?_, ?_⟩⟩
  · rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2, min_le_right δ ε]
  · have := (hTv x ⟨ofReal_clH _, hball x (hsub hx)⟩).2
    rw [this]; congr 1; exact hre x (hsub hx)

/-- A ray of a lifted chart runs on one sheet of its wall. -/
theorem ray_sheet {U : Set ℂ} (hL : LiftC F U L) (hf : Continuous f) (hw : ContinuousOn w (Ioi 0)) {e : ℝ} (he : e ≠ 0)
    (h : ∀ x > 0, F (realPt (e * x)) = proj (f (w x))) : ∃ n : ℤ, ∀ x > 0, L ((e * x : ℝ) : ℂ) = deck n (f (w x)) := by
  have hp : ∀ x > (0:ℝ), ((e * x : ℝ) : ℂ) ∈ closure H \ {0} := fun x hx =>
    ⟨ofReal_clH _, by simpa using ⟨he, hx.ne'⟩⟩
  have hv : ∀ x > (0:ℝ), proj (L ((e * x : ℝ) : ℂ)) = proj (f (w x)) := fun x hx => by
    rw [← h x hx]; exact (hL.eq _ (hp x hx)).symm
  have hc : ContinuousOn (fun x : ℝ => L ((e * x : ℝ) : ℂ) - f (w x)) (Ioi 0) := by
    refine ContinuousOn.sub (hL.cont.comp (by fun_prop) fun x hx => hp x hx) (hf.comp_continuousOn hw)
  obtain ⟨n, hn⟩ := deck_exp (hv 1 one_pos)
  refine ⟨n, fun x hx => ?_⟩
  have := N29_5Fin.const_of_exp_one isPreconnected_Ioi hc (fun y hy => by
    rw [Complex.exp_sub, show Complex.exp (L ((e * y : ℝ) : ℂ)) = Complex.exp (f (w y)) from OnePoint.coe_injective (hv y hy),
      div_self (Complex.exp_ne_zero _)]) (mem_Ioi.2 hx) (mem_Ioi.2 one_pos)
  rw [hn] at this
  simp only [IGBlueprint.deck] at this ⊢
  linear_combination this

/-- **The left ray lies on the upper wall.** -/
theorem left_ray (hS : Str a c) (hi : l.incident a c) (hl : LiftOK l) (W : Walls l.liftMap a.pos c.pos τ σ)
    (hL : LiftC F (points l.dom) L) (hr : ∀ x : ℝ, x ≠ 0 → L x ∉ points l.dom) (hwc : ContinuousOn w (Ioi 0))
    (hwm : StrictMonoOn w (Ioi 0)) (h : ∀ x > 0, L ((-1 * x : ℝ) : ℂ) = f (w x)) (hn : ¬ Opp f a.pos) :
    ∀ x > 0, L ((-1 * x : ℝ) : ℂ) ∈ range c.pos := by
  intro x hx
  by_contra hc
  have hx0 : -1 * x ≠ 0 := by simpa using hx.ne'
  rcases bdry_point hS hi hl hL hx0 (hr _ hx0) with ⟨y, hy, e⟩ | ⟨-, h2⟩
  swap; · exact hc h2
  have hy0 : 0 < y := by
    refine lt_of_le_of_ne (not_lt.1 fun h' => hc ?_) (Ne.symm hy)
    rw [e, W.left y h']; exact ⟨_, rfl⟩
  obtain ⟨δ, m, hδ, m1, m2, m3, m4⟩ := near_map hi.1 hl hL hr hx0 hy e
  have hm : MapsTo (fun t : ℝ => -1 * t) (Ioo (max 0 (x - δ)) (x + δ)) (Ioo (-1 * x - δ) (-1 * x + δ)) := fun t ht => by
    have := (le_max_right 0 (x - δ)).trans_lt ht.1
    exact ⟨by linarith [ht.2], by linarith⟩
  have hp : ∀ t ∈ Ioo (max 0 (x - δ)) (x + δ), 0 < t := fun t ht => (le_max_left _ _).trans_lt ht.1
  have hq : ∀ t ∈ Ioo (max 0 (x - δ)) (x + δ), 0 < m (-1 * t) := fun t ht => (mul_pos_iff_of_pos_left hy0).1 (m4 _ (hm ht)).1
  refine hn ⟨max 0 (x - δ), x + δ, w, fun t => τ (m (-1 * t)), max_lt (by linarith) (by linarith), hwm.mono hp, ?_, hwc.mono hp, ?_, ?_⟩
  · intro t ht t' ht' htt
    exact W.rm (hq t' ht') (hq t ht) (m1 (hm ht') (hm ht) (by linarith))
  · exact W.rc.comp (m2.comp (by fun_prop) hm) hq
  · intro t ht
    rw [← h t (hp t ht), (m4 _ (hm ht)).2, W.right _ (hq t ht)]

/-- **The right ray lies on the lower wall.** -/
theorem right_ray (hS : Str a c) (hi : l.incident a c) (hl : LiftOK l) (W : Walls l.liftMap a.pos c.pos τ σ)
    (hL : LiftC F (points l.dom) L) (hr : ∀ x : ℝ, x ≠ 0 → L x ∉ points l.dom) (hwc : ContinuousOn w (Ioi 0))
    (hwm : StrictMonoOn w (Ioi 0)) (h : ∀ x > 0, L ((1 * x : ℝ) : ℂ) = f (w x)) (hn : ¬ Opp f c.pos) :
    ∀ x > 0, L ((1 * x : ℝ) : ℂ) ∈ range a.pos := by
  intro x hx
  by_contra hc
  have hx0 : 1 * x ≠ 0 := by simpa using hx.ne'
  rcases bdry_point hS hi hl hL hx0 (hr _ hx0) with ⟨y, hy, e⟩ | ⟨h2, -⟩
  swap; · exact hc h2
  have hy0 : y < 0 := by
    refine lt_of_le_of_ne (not_lt.1 fun h' => hc ?_) hy
    rw [e, W.right y h']; exact ⟨_, rfl⟩
  obtain ⟨δ, m, hδ, m1, m2, m3, m4⟩ := near_map hi.1 hl hL hr hx0 hy e
  have hm : MapsTo (fun t : ℝ => 1 * t) (Ioo (max 0 (x - δ)) (x + δ)) (Ioo (1 * x - δ) (1 * x + δ)) := fun t ht => by
    have := (le_max_right 0 (x - δ)).trans_lt ht.1
    exact ⟨by linarith, by linarith [ht.2]⟩
  have hp : ∀ t ∈ Ioo (max 0 (x - δ)) (x + δ), 0 < t := fun t ht => (le_max_left _ _).trans_lt ht.1
  have hq : ∀ t ∈ Ioo (max 0 (x - δ)) (x + δ), m (1 * t) < 0 := fun t ht => by
    have := (m4 _ (hm ht)).1
    by_contra hh; push Not at hh; nlinarith
  refine hn ⟨max 0 (x - δ), x + δ, w, fun t => σ (m (1 * t)), max_lt (by linarith) (by linarith), hwm.mono hp, ?_, hwc.mono hp, ?_, ?_⟩
  · intro t ht t' ht' htt
    exact W.la (hq t ht) (hq t' ht') (m1 (hm ht) (hm ht') (by linarith))
  · exact W.lc.comp (m2.comp (by fun_prop) hm) hq
  · intro t ht
    rw [← h t (hp t ht), (m4 _ (hm ht)).2, W.left _ (hq t ht)]

end MoT.S28K1
