import IGBlueprint.Lib.N72_3FinCfgPst
import IGBlueprint.Lib.N72_3FinCfgSin

/-!
# Node 72.3, `CfgStep`: the walls in the half-plane

`Ei`: the inverse of the chart. `Fw`: its limits from below the upper wall. On the new parts `Nw` of the two walls they exist, they are continuous there (`fw_cont`), and every
visit of the later path is at this limit (`fw_visit`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function

namespace IGBlueprint.Lib.N72_3Fin.Cfg

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N72_3Fin.Roo
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin (Below)
open IGBlueprint.Lib.N55_1Fin (Bd Wl)
open IGBlueprint.Lib.N77_2Fin (deck_cancel)

/-- The inverse of the chart and its limits from below the upper wall. -/
def Ei (E : ℂ → ℂ) : ℂ → ℂ := invFunOn E Hl
def Fw (b : Passage) (E : ℂ → ℂ) : ℂ → ℂ := extendFrom (downSet b.pos) (Ei E)

/-- The new wall points. -/
def Nw (a b : Passage) (y₁ x₀ : ℝ) : Set ℂ := a.pos '' Iio y₁ ∪ b.pos '' Iio x₀

theorem open_Hl : IsOpen Hl := isOpen_lt Complex.continuous_re continuous_const

/-- The data of a collision with the times of the tip on the walls. -/
structure Cx (e : Prop) (a b : Passage) (T : Set Lens) (d : InwardLift) (s : ℝ) (E : ℂ → ℂ) (Y : ℝ → ℂ) (x₀ y₀ y₁ : ℝ) : Prop extends Cg e a b T d s E Y where
  hx : d.L s = b.pos x₀
  hy : b.pos x₀ = deck 1 (a.pos y₀)
  lt : y₁ < y₀
  old_a : ∀ y, Old d s (a.pos y) ↔ y₁ ≤ y

variable {e : Prop} {a b : Passage} {T : Set Lens} {d : InwardLift} {s : ℝ} {E : ℂ → ℂ} {Y : ℝ → ℂ} {x₀ y₀ y₁ : ℝ}

theorem Cg.exists_cx (h : Cg e a b T d s E Y) : ∃ x₀ y₀ y₁, Cx e a b T d s E Y x₀ y₀ y₁ := by
  obtain ⟨x₀, y₀, h1, h2, -⟩ := h.tip
  obtain ⟨y₁, h3, h4⟩ := h.exists_y₁ h1 h2
  exact ⟨x₀, y₀, y₁, h, h1, h2, h3, h4⟩

namespace Cx

variable (h : Cx e a b T d s E Y x₀ y₀ y₁)
include h

theorem old_b' (x : ℝ) : Old d s (b.pos x) ↔ x₀ ≤ x := h.old_b h.hx h.hy

theorem ei {z : ℂ} (hz : z ∈ Hl) : Ei E (E z) = z := by
  have h1 : E z ∈ E '' Hl := ⟨z, hz, rfl⟩
  exact h.inj _ (invFunOn_mem h1) _ (le_of_lt hz) (invFunOn_eq h1)
theorem ei_mem {u : ℂ} (hu : u ∈ E '' Hl) : Ei E u ∈ Hl := invFunOn_mem hu
theorem ei_eq {u : ℂ} (hu : u ∈ E '' Hl) : E (Ei E u) = u := invFunOn_eq hu
theorem ei_of {z : ℂ} (hz : z.re ≤ 0) (hu : E z ∈ E '' Hl) : Ei E (E z) = z := h.inj _ (h.ei_mem hu) _ hz (h.ei_eq hu)

theorem ei_cont : ContinuousOn (Ei E) (E '' Hl) := by
  intro u hu
  obtain ⟨z, hz, rfl⟩ := hu
  rw [ContinuousWithinAt, h.ei hz]
  refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
  intro V hV
  obtain ⟨V', v1, v2, v3⟩ := _root_.mem_nhds_iff.1 (inter_mem hV (open_Hl.mem_nhds hz))
  have h1 : IsOpen (E '' V') := QuantumZipper.CA.isOpen_image_of_injOn open_Hl h.hol (fun z hz w hw e1 => h.inj z hz w (le_of_lt hw) e1) v2 fun w hw => (v1 hw).2
  refine mem_map.2 (mem_of_superset (h1.mem_nhds ⟨z, v3, rfl⟩) ?_)
  rintro _ ⟨w, hw, rfl⟩
  rw [mem_preimage, h.ei (v1 hw).2]; exact (v1 hw).1

theorem deck_U {u : ℂ} (hu : u ∈ E '' Hl) (n : ℤ) : deck n u ∈ E '' Hl ∧ Ei E (deck n u) = deck n (Ei E u) := by
  have h1 := h.ei_mem hu
  have h2 : deck n (Ei E u) ∈ Hl := by show (deck n (Ei E u)).re < 0; rw [deck_re]; exact h1
  have h3 : E (deck n (Ei E u)) = deck n u := by rw [h.per, h.ei_eq hu]
  exact ⟨⟨_, h2, h3⟩, by rw [← h3, h.ei h2]⟩

/-! ### The lower side of a new wall point -/

/-- A new point has a neighborhood whose part below the upper wall is new. -/
theorem free_down {u : ℂ} (hu : u ∈ Bd a b) (h1 : ¬ Old d s u) : ∃ O, IsOpen O ∧ u ∈ O ∧ Disjoint (O ∩ downSet b.pos) (Pj d s univ) :=
  ⟨(Pj d s (Iic 0))ᶜ, (h.closed_P _).isOpen_compl, h.new_low h.hx h.hy hu h1, Set.disjoint_left.2 fun z hz h2 =>
    ((h.split_P z).1 h2).elim hz.1 (h.down_free hz.2)⟩

theorem max' {G : Set ℂ} (h1 : IsPreconnected G) (h2 : Disjoint G (Pj d s univ)) (h3 : (G ∩ E '' Hl).Nonempty) : G ⊆ E '' Hl :=
  h.max G h1 (fun z hz j t ht e1 => Set.disjoint_left.1 h2 hz ⟨j, trivial, t, ht, e1⟩) h3

theorem a_bd (y : ℝ) : a.pos y ∈ Bd a b := by obtain ⟨t, e1⟩ := h.sf.wall _ (Or.inl ⟨y, rfl⟩); exact e1 ▸ h.bd t
theorem b_bd (x : ℝ) : b.pos x ∈ Bd a b := by obtain ⟨t, e1⟩ := h.sf.wall _ (Or.inr ⟨x, rfl⟩); exact e1 ▸ h.bd t

/-- A low translate of a point. -/
theorem low (f : ℝ → ℂ) (hf : ProperLine f) : (E '' Hl \ upSet f).Nonempty ∧ (E '' Hl \ downSet f).Nonempty := by
  obtain ⟨R, hR⟩ := h.far
  have h1 : ∀ n : ℤ, deck n (((R - 1 : ℝ) : ℂ)) ∈ E '' Hl := fun n => hR _ (by rw [deck_re]; simp)
  obtain ⟨N, hN⟩ := N55_1Fin.low_down hf ((R - 1 : ℝ) : ℂ)
  obtain ⟨M, hM⟩ := N55_1Fin.high_up hf ((R - 1 : ℝ) : ℂ)
  have h2 := hf.sides.2.2.1
  exact ⟨⟨_, h1 N, fun h3 => Set.disjoint_left.1 h2 h3 (hN N le_rfl)⟩, _, h1 M, fun h3 => Set.disjoint_left.1 h2 (hM M le_rfl) h3⟩

theorem side_b : (∀ x < x₀, ∃ O, IsOpen O ∧ b.pos x ∈ O ∧ O ∩ downSet b.pos ⊆ E '' Hl) ∧ IsPreconnected (E '' Hl ∩ downSet b.pos) := by
  obtain ⟨R, hR⟩ := h.far
  refine side_inner h.lb (Or.inr ⟨rfl, rfl⟩) (sch_down h.lb) h.open_U h.conn_U (fun G h1 h2 h3 => h.max' h1 h2 h3) h.disj_U hR (fun x hx => ?_) (fun x hx => ?_) (h.low _ h.lb).2
  · obtain ⟨t, ht, e1⟩ := (h.old_b' x).2 hx
    exact ⟨0, trivial, t, ht, by rw [dz, e1]⟩
  · exact h.free_down (h.b_bd x) fun h1 => absurd ((h.old_b' x).1 h1) (not_le.2 hx)

theorem side_a : (∀ y < y₁, ∃ O, IsOpen O ∧ a.pos y ∈ O ∧ O ∩ downSet a.pos ⊆ E '' Hl) ∧ IsPreconnected (E '' Hl ∩ downSet a.pos) := by
  obtain ⟨R, hR⟩ := h.far
  refine side_inner h.la (Or.inr ⟨rfl, rfl⟩) (sch_down h.la) h.open_U h.conn_U (fun G h1 h2 h3 => h.max' h1 h2 h3) h.disj_U hR (fun x hx => ?_) (fun x hx => ?_) (h.low _ h.la).2
  · obtain ⟨t, ht, e1⟩ := (h.old_a x).2 hx
    exact ⟨0, trivial, t, ht, by rw [dz, e1]⟩
  · obtain ⟨O, o1, o2, o3⟩ := h.free_down (h.a_bd x) fun h1 => absurd ((h.old_a x).1 h1) (not_le.2 hx)
    exact ⟨O, o1, o2, o3.mono_left (inter_subset_inter_right _ h.below1.1)⟩

/-- A new point of the lower wall below the upper wall is in the domain. -/
theorem a_in {y : ℝ} (hy : y < y₁) (h1 : a.pos y ∈ downSet b.pos) : a.pos y ∈ E '' Hl := by
  obtain ⟨O, o1, o2, o3⟩ := h.free_down (h.a_bd y) fun h1 => absurd ((h.old_a y).1 h1) (not_le.2 hy)
  obtain ⟨O', p1, p2, p3⟩ := h.side_a.1 y hy
  obtain ⟨ε, hε, h2⟩ := Metric.isOpen_iff.1 ((o1.inter h.lb.sides.2.1).inter p1) _ ⟨⟨o2, h1⟩, p2⟩
  refine h.max' (convex_ball (a.pos y) ε).isPreconnected (o3.mono_left fun z hz => (h2 hz).1) ?_ (mem_ball_self hε)
  obtain ⟨z, z1, z2⟩ := _root_.mem_closure_iff.1 (h.la.subset_closure_sides ⟨y, rfl⟩).2 _ isOpen_ball (mem_ball_self hε)
  exact ⟨z, z1, p3 ⟨(h2 z1).2, z2⟩⟩

theorem wall_cl {u : ℂ} (hu : u ∈ Bd a b) : u ∈ closure (downSet b.pos) := (N29_5Fin.mem_closure_downSet h.lb).2 hu.2

theorem nw_bd {u : ℂ} (hu : u ∈ Nw a b y₁ x₀) : u ∈ Bd a b := by
  rcases hu with ⟨y, -, rfl⟩ | ⟨x, -, rfl⟩; exacts [h.a_bd y, h.b_bd x]
theorem nw_new {u : ℂ} (hu : u ∈ Nw a b y₁ x₀) : ¬ Old d s u := by
  rcases hu with ⟨y, hy, rfl⟩ | ⟨x, hx, rfl⟩
  · exact fun h1 => absurd ((h.old_a y).1 h1) (not_le.2 hy)
  · exact fun h1 => absurd ((h.old_b' x).1 h1) (not_le.2 hx)

/-- **The limits exist.** -/
theorem lim_ex {u : ℂ} (hu : u ∈ Nw a b y₁ x₀) : ∃ v : ℂ, v.re ≤ 0 ∧ E v = u ∧ Tendsto (Ei E) (𝓝[downSet b.pos] u) (𝓝 v) := by
  have key : ∀ x < x₀, ∃ v : ℂ, v.re ≤ 0 ∧ E v = b.pos x ∧ Tendsto (Ei E) (𝓝[downSet b.pos] (b.pos x)) (𝓝 v) := fun x hx => by
    obtain ⟨O, o1, o2, o3⟩ := h.side_b.1 x hx
    obtain ⟨φ, p1, p2, p3, p4⟩ := sch_down h.lb x
    obtain ⟨ε, hε, h6⟩ := Metric.mem_nhdsWithin_iff.1 (p3 (o1.mem_nhds o2))
    obtain ⟨v, v1, v2, g, g1, g2⟩ := h.acc φ ε _ hε (p1.mono inter_subset_left) (fun z hz => o3 ⟨h6 ⟨hz.2, hz.1⟩, p2 hz.1⟩) p3
    refine ⟨v, v1, v2, fun V hV => ?_⟩
    obtain ⟨δ, hδ, h7⟩ := Metric.mem_nhdsWithin_iff.1 (g2 hV)
    obtain ⟨O', q1, q2, q3⟩ := p4 (min ε δ) (lt_min hε hδ)
    refine mem_nhdsWithin.2 ⟨O', q1, q2, fun z hz => ?_⟩
    obtain ⟨w, ⟨w1, w2⟩, rfl⟩ := q3 hz
    have w3 := g1 w ⟨w1, ball_subset_ball (min_le_left _ _) w2⟩
    rw [mem_preimage, ← w3.2, h.ei w3.1]
    exact h7 ⟨ball_subset_ball (min_le_right _ _) w2, w1⟩
  rcases hu with ⟨y, hy, rfl⟩ | ⟨x, hx, rfl⟩
  · by_cases h1 : a.pos y ∈ range b.pos
    · obtain ⟨x, hx⟩ := h1
      rw [← hx]
      refine key x (not_le.1 fun h2 => ?_)
      have h3 := (h.old_b' x).2 h2
      rw [hx, h.old_a] at h3
      exact absurd hy (not_lt.2 h3)
    · have h2 : a.pos y ∈ downSet b.pos := by_contra fun h3 => h1 (N29_5Fin.mem_range_of_notMem h.lb (h.a_bd y).2 h3)
      have h3 := h.a_in hy h2
      exact ⟨Ei E (a.pos y), le_of_lt (h.ei_mem h3), h.ei_eq h3, (h.ei_cont.continuousAt (h.open_U.mem_nhds h3)).tendsto.mono_left nhdsWithin_le_nhds⟩
  · exact key x hx

theorem down_ne {u : ℂ} (hu : u ∈ Bd a b) : (𝓝[downSet b.pos] u).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (h.wall_cl hu)

theorem fw_lim {u : ℂ} (hu : u ∈ Nw a b y₁ x₀) : Tendsto (Ei E) (𝓝[downSet b.pos] u) (𝓝 (Fw b E u)) := by
  obtain ⟨v, -, -, h1⟩ := h.lim_ex hu
  exact tendsto_extendFrom ⟨v, h1⟩

theorem fw_spec {u : ℂ} (hu : u ∈ Nw a b y₁ x₀) : (Fw b E u).re ≤ 0 ∧ E (Fw b E u) = u := by
  obtain ⟨v, h1, h2, h3⟩ := h.lim_ex hu
  have := h.down_ne (h.nw_bd hu)
  rw [show Fw b E u = v from tendsto_nhds_unique (h.fw_lim hu) h3]
  exact ⟨h1, h2⟩

theorem fw_cont : ContinuousOn (Fw b E) (Nw a b y₁ x₀) :=
  continuousOn_extendFrom (fun u hu => h.wall_cl (h.nw_bd hu)) fun u hu => ⟨_, h.fw_lim hu⟩

/-- Near a new wall point the lower side of the upper wall is in the domain. -/
theorem nw_U {u : ℂ} (hu : u ∈ Nw a b y₁ x₀) : ∀ᶠ z in 𝓝[downSet b.pos] u, z ∈ E '' Hl := by
  rcases hu with ⟨y, hy, rfl⟩ | ⟨x, hx, rfl⟩
  · by_cases h1 : a.pos y ∈ range b.pos
    · obtain ⟨x, hx⟩ := h1
      have h4 : x < x₀ := not_le.1 fun h2 => by
        have h3 := (h.old_b' x).2 h2
        rw [hx, h.old_a] at h3
        exact absurd hy (not_lt.2 h3)
      obtain ⟨O, o1, o2, o3⟩ := h.side_b.1 x h4
      rw [← hx]
      exact mem_nhdsWithin.2 ⟨O, o1, o2, o3⟩
    · have h2 : a.pos y ∈ downSet b.pos := by_contra fun h3 => h1 (N29_5Fin.mem_range_of_notMem h.lb (h.a_bd y).2 h3)
      exact nhdsWithin_le_nhds (h.open_U.mem_nhds (h.a_in hy h2))
  · obtain ⟨O, o1, o2, o3⟩ := h.side_b.1 x hx
    exact mem_nhdsWithin.2 ⟨O, o1, o2, o3⟩

/-- The times at which the path is below the upper wall are dense. -/
theorem off_ne (t : ℝ) : (𝓝 t ⊓ 𝓟 {q | d.L q ∈ upSet a.pos ∩ downSet b.pos}).NeBot := by
  show ClusterPt t (𝓟 {q | d.L q ∈ upSet a.pos ∩ downSet b.pos})
  rw [← mem_closure_iff_clusterPt, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨q, hq, h1⟩ := h.sf.off (t - ε) (t + ε) (by linarith)
  exact ⟨q, h1, by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hq.1, hq.2]⟩

/-- **Every later visit of a new wall point is at the limit.** -/
theorem fw_visit {u : ℂ} (hu : u ∈ Nw a b y₁ x₀) {t : ℝ} (e1 : d.L t = u) : s < t ∧ Y t = Fw b E u := by
  have h1 : s < t := not_le.1 fun h2 => h.nw_new hu ⟨t, h2, e1⟩
  refine ⟨h1, ?_⟩
  have hl := h.off_ne t
  set l := 𝓝 t ⊓ 𝓟 {q | d.L q ∈ upSet a.pos ∩ downSet b.pos}
  have h2 : Tendsto d.L l (𝓝[downSet b.pos] u) := by
    refine tendsto_nhdsWithin_iff.2 ⟨e1 ▸ h.cL.continuousAt.tendsto.mono_left inf_le_left, ?_⟩
    exact Filter.mem_inf_of_right (mem_principal.2 fun q hq => hq.2)
  have h3 : Tendsto Y l (𝓝 (Y t)) := h.cY.continuousAt.tendsto.mono_left inf_le_left
  refine tendsto_nhds_unique h3 (((h.fw_lim hu).comp h2).congr' ?_)
  have h4 : ∀ᶠ q in l, s < q := Filter.mem_inf_of_left (Ioi_mem_nhds h1)
  filter_upwards [h4, h2.eventually (h.nw_U hu)] with q q1 q2
  rw [comp_apply, ← h.tim q q1.le]
  exact h.ei_of (h.Yre q) (by rw [h.tim q q1.le]; exact q2)

end Cx

end IGBlueprint.Lib.N72_3Fin.Cfg
