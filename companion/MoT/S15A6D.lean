import MoT.S15A6C
import MoT.S08AC
import MoT.S28C3A

/-!
# 15.A62, part D: the pieces beside the reversed arm are the excursions of the path

A piece on the left of the reversed arm is the image under `J_x` of the inside of exactly one excursion `k` of the path before the contact
time `T`; its opening mark is the image of the closing point `k.q`, its other mark that of the opening point `k.p` (`piece_gap`, `gap_piece`).
The order along the wall is the reverse order of time (`piece_order`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal

namespace MoT.S15A6

open MoT.Anc MoT.Sk15 MoT.Anc8 MoT.S08A MoT.S12E1 MoT.S28C3 MoT.S28C1
open IGBlueprint.Lib.N3_2 (heightOf)

variable {a : Stage} {T : ℝ≥0}

/-- The walls of the beads between the reversed arm and the interval. -/
def armWalls (a : Stage) (T : ℝ≥0) : Side → Curve := walls (0 : Fin 2) fun _ : Fin 1 => armOf (a.η T).re (a.segment T)

theorem armWalls_left (a : Stage) (T : ℝ≥0) : armWalls a T .left = rayCurve .left := wall_out .left _

theorem armWalls_right (a : Stage) (T : ℝ≥0) : armWalls a T .right = armOf (a.η T).re (a.segment T) := wall_in .left _

/-! ### Real points -/

theorem pt_real (r : ℝ) : pt (r : ℂ) = realPt r := rfl

theorem real_not_half (r : ℝ) : realPt r ∉ half := (N4_5B.realPt_mem_frontier r).2

theorem gap_p_nonneg (h : Chord a) (k : ArcGap a T) : 0 ≤ k.p := h.re_nonneg (gap_im₀ k h)

theorem gap_q_pos (h : Chord a) (k : ArcGap a T) : 0 < k.q := (gap_p_nonneg h k).trans_lt (gap_lt k h)

theorem gap_q_le (h : Chord a) (hT : T ∈ zeros a) (k : ArcGap a T) : k.q ≤ (a.η T).re := by
  rcases k.2.2.eq_or_lt with e | e
  · unfold ArcGap.q; rw [e]
  · exact (h.re_lt e (gap_im₁ k h) ((mem_zeros h).1 hT)).le

/-- The real points of the path on the boundary of an excursion are its two ends. -/
theorem loop_real (h : Chord a) (k : ArcGap a T) {t : ℝ≥0} (ht : (a.η t).im = 0) (hl : a.η t ∈ k.loop) :
    a.η t = k.p ∨ a.η t = k.q := by
  rcases hl with ⟨s, hs, e⟩ | ⟨r, hr, e⟩
  · obtain rfl := h.inj e
    rcases hs.1.eq_or_lt with e1 | e1
    · left; rw [← e1]; exact real_eq (gap_im₀ k h)
    rcases hs.2.eq_or_lt with e2 | e2
    · right; rw [e2]; exact real_eq (gap_im₁ k h)
    exact absurd ((mem_zeros h).2 ht) (k.2.1.empty s ⟨e1, e2⟩)
  · have e' : a.η t = r := e.symm
    rcases hr.1.eq_or_lt with e1 | e1
    · left; rw [e', e1]
    rcases hr.2.eq_or_lt with e2 | e2
    · right; rw [e', e2]
    exact absurd e' (gap_free k h ⟨e1, e2⟩ t)

theorem inside_sub (h : Chord a) (k : ArcGap a T) : k.inside ⊆ H := by
  obtain ⟨z, -, e⟩ := isComp_inside h k
  rw [e]; exact fun w hw => (connectedComponentIn_subset _ _ hw).1

theorem pt_inj : Function.Injective pt := OnePoint.coe_injective

theorem mem_closure_pt {B : Set ℂ} {z : ℂ} : pt z ∈ closure (pt '' B) ↔ z ∈ closure B := by
  have h := OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image B
  exact (iff_of_eq (congrArg (z ∈ ·) h)).symm

theorem bounded_of {B : Set ℂ} (h : pole ∉ closure (pt '' B)) : Bornology.IsBounded B := by
  have h1 : (closure (pt '' B))ᶜ ∈ 𝓝 pole := isClosed_closure.isOpen_compl.mem_nhds h
  have h2 : pt ⁻¹' (closure (pt '' B))ᶜ ∈ comap ((↑) : ℂ → OnePoint ℂ) (𝓝 pole) := preimage_mem_comap h1
  rw [show (𝓝 pole : Filter Sph) = 𝓝 (OnePoint.infty) from rfl, OnePoint.comap_coe_nhds_infty, coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact] at h2
  have h3 : Bornology.IsBounded (pt ⁻¹' (closure (pt '' B))ᶜ)ᶜ := Bornology.isBounded_def.2 (by rwa [compl_compl])
  exact h3.subset fun z hz h' => h' (subset_closure (mem_image_of_mem _ hz))

/-! ### Pieces -/

variable {p p' : Piece} {k k' : ArcGap a T}

/-- The piece `p` is the image of the excursion `k`. -/
structure Match (p : Piece) (k : ArcGap a T) : Prop where
  dom : p.U = turn (a.η T).re '' (pt '' k.inside)
  zero : p.F (pt 0) = turn (a.η T).re (pt k.q)
  top : p.F pole = turn (a.η T).re (pt k.p)

theorem piece_comp (hp : IsPiece half (armWalls a T) p) : IsComp (half \ (armOf (a.η T).re (a.segment T)).trace) p.U := by
  have h1 := hp.1
  rwa [show armWalls a T = walls (sideOf .left) fun _ : Fin 1 => armOf (a.η T).re (a.segment T) from rfl, half_walls] at h1

theorem chart_closure {F : SphereMap} {U : Region} {x y : Sph} (hF : ChordChart F U x y) : MapsTo F (closure half) (closure U) := fun z hz => by
  have h1 := hF.1.2.image_closure (mem_image_of_mem F hz)
  rwa [hF.1.1.2.2.1.image_eq] at h1

theorem turn_q (h : Chord a) (h0 : 0 < T) (hT : T ∈ zeros a) (k : ArcGap a T) :
    turn (a.η T).re (pt k.q) = realPt (1 - (a.η T).re / k.q) := by
  rw [turn_pt (tip_pos h h0 hT) (by exact_mod_cast (gap_q_pos h k).ne')]
  show _ = pt _
  congr 1; push_cast; rfl

theorem abs_turn {x r : ℝ} (h0 : 0 < r) (h1 : r ≤ x) : |1 - x / r| = x / r - 1 := by
  rw [abs_of_nonpos, neg_sub]
  have := (one_le_div h0).2 h1
  linarith

/-- Every piece beside the arm is an excursion. -/
theorem piece_gap (h : Chord a) (h0 : 0 < T) (hT : T ∈ zeros a) (hp : IsPiece half (armWalls a T) p) : ∃ k : ArcGap a T, Match p k := by
  have hx := tip_pos h h0 hT
  have hc := arm_good h h0 hT
  have h1 := piece_comp hp
  have htr := arm_trace h h0 hx
  obtain ⟨B, hB, hU⟩ := (comp_turn h h0 hx).1 h1
  have hcl : closure p.U = turn (a.η T).re '' closure (pt '' B) := by rw [hU]; exact ((turnH hx).image_closure _).symm
  have hbd : Bornology.IsBounded B := by
    refine bounded_of fun hm => ?_
    have hm' : pt 1 ∈ closure p.U := by rw [hcl]; exact ⟨_, hm, turn_pole _⟩
    obtain ⟨q, hq, hqU⟩ := comp_pocket hc h1
    have hs : q.side = .left := (outer_pocket hq).1 (hqU ▸ (outer_iff_piece hc).2 ⟨p, hp, rfl⟩)
    rw [← hqU] at hm'
    rcases N6_6Region.closed_cases hq hm' with h2 | h2 | ⟨t, ht, h2⟩
    · have h3 := (N6_6Region.dom_in hq h2).1
      exact real_not_half 1 (by simpa [realPt] using h3)
    · obtain ⟨b, hb, e⟩ := hq.2.2.2.2.2.1 h2
      have e1 : (b : ℂ) = 1 := OnePoint.coe_injective e
      have e2 : b = 1 := by exact_mod_cast e1
      rw [hs, e2] at hb
      simp [Side.ray, Side.sign] at hb
      linarith
    · have h3 : pt 1 ∈ (armOf (a.η T).re (a.segment T)).trace := h2 ▸ N9_8.run_mem_trace _ t
      rw [htr] at h3
      obtain ⟨_, ⟨z, -, rfl⟩, e⟩ := h3
      exact OnePoint.coe_ne_infty _ ((turn_bij hx).1 (e.trans (turn_pole _).symm))
  obtain ⟨k, rfl⟩ := exists_gap h hB hbd
  have key : ∀ w ∈ closure p.U, w ∈ (armOf (a.η T).re (a.segment T)).trace → w ∉ half →
      w = turn (a.η T).re (pt k.p) ∨ w = turn (a.η T).re (pt k.q) := by
    intro w hw hwt hwh
    rw [htr] at hwt
    obtain ⟨_, ⟨_, ⟨t, ht, rfl⟩, rfl⟩, rfl⟩ := hwt
    rw [hcl] at hw
    have hw' := mem_closure_pt.1 ((turn_bij hx).1.mem_set_image.1 hw)
    have him : (a.η t).im = 0 := by
      by_contra hne
      exact hwh (turn_half hx ▸ mem_image_of_mem _ ⟨_, lt_of_le_of_ne (h.im_nonneg t) (Ne.symm hne), rfl⟩)
    have hni : a.η t ∉ k.inside := fun h' => by
      have : 0 < (a.η t).im := inside_sub h k h'
      exact this.ne' him
    have hl : a.η t ∈ k.loop := by
      rw [← frontier_inside h k]
      exact ⟨hw', fun h' => hni (interior_subset h')⟩
    exact (loop_real h k him hl).imp (fun e => by rw [e]) fun e => by rw [e]
  have hl := hp.2 .left
  have hr := hp.2 .right
  rw [armWalls_left] at hl
  rw [armWalls_right] at hr
  obtain ⟨hla, hlab, hlb, -⟩ := hl.2
  have ia : p.a .left ∈ Icc (0 : ℝ) 1 := ⟨hla, hlab.le.trans hlb⟩
  have ib : p.b .left ∈ Icc (0 : ℝ) 1 := ⟨hla.trans hlab.le, hlb⟩
  have k0 := key (p.F (pt 0)) (chart_closure hl.1 (N9_8.realPt_mem_closure_half 0)) (hr.1.2.1 ▸ N9_8.run_mem_trace _ _)
    (hl.1.2.1 ▸ S12G.shore_not_half (ray_mem_shore .left ia))
  have k1 := key (p.F pole) (chart_closure hl.1 N1_1.pole_mem_closure_half) (hr.1.2.2 ▸ N9_8.run_mem_trace _ _)
    (hl.1.2.2 ▸ S12G.shore_not_half (ray_mem_shore .left ib))
  have hh : heightOf (p.F (pt 0)) < heightOf (p.F pole) := by
    rw [hl.1.2.1, hl.1.2.2]; exact ray_height .left ia ib hlab
  rcases k0 with e0 | e0 <;> rcases k1 with e1 | e1
  · rw [e0, e1] at hh; exact absurd hh (lt_irrefl _)
  · exfalso
    rcases (gap_p_nonneg h k).eq_or_lt with e | e
    · rw [← e, Complex.ofReal_zero, turn_zero hx, ← ray_one .left] at e0
      rw [hl.1.2.1] at e0
      have := (ray_height .left).injOn ia (right_mem_Icc.2 zero_le_one) (congrArg heightOf e0)
      linarith
    · rw [e0, e1, turn_q h h0 hT, turn_pt hx (by exact_mod_cast e.ne'),
        show pt (1 - ((a.η T).re : ℂ) / k.p) = realPt (1 - (a.η T).re / k.p) from congrArg pt (by push_cast; rfl), S12G.height_iff,
        abs_turn e ((gap_lt k h).le.trans (gap_q_le h hT k)), abs_turn (gap_q_pos h k) (gap_q_le h hT k)] at hh
      have := div_lt_div_of_pos_left hx e (gap_lt k h)
      linarith
  · exact ⟨k, hU, e0, e1⟩
  · rw [e0, e1] at hh; exact absurd hh (lt_irrefl _)

/-- Every excursion is a piece beside the arm. -/
theorem gap_piece (h : Chord a) (h0 : 0 < T) (hT : T ∈ zeros a) (k : ArcGap a T) :
    ∃ p, IsPiece half (armWalls a T) p ∧ p.U = turn (a.η T).re '' (pt '' k.inside) := by
  have hx := tip_pos h h0 hT
  have hc := arm_good h h0 hT
  have hU : IsComp (half \ (armOf (a.η T).re (a.segment T)).trace) (turn (a.η T).re '' (pt '' k.inside)) :=
    (comp_turn h h0 hx).2 ⟨_, isComp_inside h k, rfl⟩
  obtain ⟨q, hq, hqU⟩ := comp_pocket hc hU
  suffices hs : q.side = .left by
    obtain ⟨p, hp, e⟩ := pocket_piece hc hq
    rw [hs] at hp
    exact ⟨p, hp, e.trans hqU⟩
  by_contra hs
  obtain ⟨b, hb⟩ := S12G.base_nonempty q
  have h1 := N6_6Region.base_closure hq hb
  have h2 := disjoint_left.1 hq.2.2.2.2.2.2.1 hb
  obtain ⟨r, hr, rfl⟩ := hq.2.2.2.2.2.1 hb
  have hr0 : 0 < r := by
    cases e : q.side
    · exact absurd e hs
    · rw [e] at hr; simpa [Side.ray, Side.sign] using hr
  rw [hqU, show closure (turn (a.η T).re '' (pt '' k.inside)) = turn (a.η T).re '' closure (pt '' k.inside) from
    ((turnH hx).image_closure _).symm] at h1
  obtain ⟨z, hz, e⟩ := h1
  have hcp : IsClosed (pt '' closure k.inside) :=
    ((bounded_inside h k).isCompact_closure.image OnePoint.continuous_coe).isClosed
  obtain ⟨z, hz', rfl⟩ := closure_minimal (image_mono subset_closure) hcp hz
  have hzn : pt z ∉ half := fun h' => real_not_half r (e ▸ turn_half hx ▸ mem_image_of_mem _ h')
  have hl : z ∈ k.loop := by
    rw [← frontier_inside h k]
    exact ⟨hz', fun h' => hzn ⟨z, inside_sub h k (interior_subset h'), rfl⟩⟩
  rw [arm_trace h h0 hx, ← e, (turn_bij hx).1.mem_set_image, pt_inj.mem_set_image] at h2
  rcases hl with ⟨s, hs', e'⟩ | ⟨u, hu, e'⟩
  · exact h2 ⟨s, ⟨bot_le, hs'.2.trans k.2.2⟩, e'⟩
  · have e2 : z = u := e'.symm
    have hu0 : 0 < u := by
      refine lt_of_le_of_ne ((gap_p_nonneg h k).trans hu.1) fun e3 => h2 ⟨0, ⟨le_rfl, bot_le⟩, ?_⟩
      rw [h.start, e2, ← e3, Complex.ofReal_zero]
    rw [e2, turn_pt hx (by exact_mod_cast hu0.ne')] at e
    have e3 : (1 - ((a.η T).re : ℂ) / u) = r := OnePoint.coe_injective e
    have e4 : 1 - (a.η T).re / u = r := by exact_mod_cast e3
    have := (one_le_div hu0).2 (hu.2.trans (gap_q_le h hT k))
    linarith

theorem match_unique (h : Chord a) (h0 : 0 < T) (hT : T ∈ zeros a) (hk : Match p k) (hk' : Match p' k') (e : p.U = p'.U) : k = k' := by
  have hx := tip_pos h h0 hT
  rw [hk.dom, hk'.dom, (turn_bij hx).1.image_injective.eq_iff, pt_inj.image_injective.eq_iff] at e
  exact inside_inj h e

theorem before_iff (h : Chord a) : ArcGap.before k k' ↔ k'.q < k.q := by
  have e1 : k'.q < k.q ↔ k'.1.2 < k.1.2 :=
    ⟨fun h1 => not_le.1 fun h2 => by
      rcases h2.eq_or_lt with e | e
      · unfold ArcGap.q at h1; rw [e] at h1; exact lt_irrefl _ h1
      · exact lt_asymm h1 (h.re_lt e (gap_im₁ k h) (gap_im₁ k' h)), fun h1 => h.re_lt h1 (gap_im₁ k' h) (gap_im₁ k h)⟩
  rw [e1]
  constructor
  · intro h1
    have h1 : k'.1.1 < k.1.1 := h1
    refine lt_of_le_of_lt (not_lt.1 fun h2 => ?_) k.2.1.lt
    exact k'.2.1.empty _ ⟨h1, h2⟩ k.2.1.left
  · intro h1
    refine lt_of_lt_of_le k'.2.1.lt (not_lt.1 fun h2 => ?_)
    exact k.2.1.empty _ ⟨h2, h1⟩ k'.2.1.right

/-- **The order along the wall is the reverse order of time.** -/
theorem piece_order (h : Chord a) (h0 : 0 < T) (hT : T ∈ zeros a) (hp : IsPiece half (armWalls a T) p) (hp' : IsPiece half (armWalls a T) p')
    (hk : Match p k) (hk' : Match p' k') : p.a .left < p'.a .left ↔ ArcGap.before k k' := by
  have hl := hp.2 .left
  have hl' := hp'.2 .left
  rw [armWalls_left] at hl hl'
  have ia : p.a .left ∈ Icc (0 : ℝ) 1 := ⟨hl.2.1, hl.2.2.1.le.trans hl.2.2.2.1⟩
  have ia' : p'.a .left ∈ Icc (0 : ℝ) 1 := ⟨hl'.2.1, hl'.2.2.1.le.trans hl'.2.2.2.1⟩
  have hx := tip_pos h h0 hT
  rw [before_iff h, ← (ray_height .left).lt_iff_lt ia ia']
  show heightOf _ < heightOf _ ↔ _
  rw [← hl.1.2.1, ← hl'.1.2.1, hk.zero, hk'.zero, turn_q h h0 hT, turn_q h h0 hT, S12G.height_iff,
    abs_turn (gap_q_pos h k) (gap_q_le h hT k), abs_turn (gap_q_pos h k') (gap_q_le h hT k'), sub_lt_sub_iff_right,
    div_lt_div_iff_of_pos_left hx (gap_q_pos h k) (gap_q_pos h k')]

end MoT.S15A6
