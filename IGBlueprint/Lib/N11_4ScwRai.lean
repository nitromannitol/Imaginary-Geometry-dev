import IGBlueprint.Lib.N11_4ScwPar
import IGBlueprint.Lib.N11_4ScwLft
import IGBlueprint.Lib.N11_4ScwOrd
import IGBlueprint.Lib.N11_4TfrLft

/-! # Node 11.4, the middle of a walk: the rails of a gate in the chart

A lift `G` of the gate has its rails on the line, at points which are no marks (`LiftOf.real`); near a point of a rail all points of the line are on the rail
(`LiftOf.cover`); a gate which does not separate the launch point from the goal has both rails on one side (`LiftOf.one_side`). -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Scw
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4

variable {far : Bool} {δ : ℝ} {d : ChordData} {g : ℂ → Sph} {G : Gate}

theorem LiftOf.inj (h : LiftOf d g G) (hc : Cuts far δ d g) : InjOn G withRails := fun x hx y hy e =>
  hc.inj (withRails_sub_long hx) (withRails_sub_long hy) (by rw [← h.pic hx, ← h.pic hy]; exact congrArg d.f e)

/-- The rails are on the line, off the marks. -/
theorem LiftOf.real (h : LiftOf d g G) (hc : Cuts far δ d g) {q : ℂ} (hq : q ∈ withRails) (hi : q.im = 0 ∨ q.im = 1) :
    ∃ v : ℝ, G q = realPt v ∧ v ≠ 0 ∧ v ∉ d.w.marks ∧ d.f (realPt v) = g q := by
  have hl := withRails_sub_long hq
  have h1 := h.closed hq
  have e : d.f (G q) = g q := h.pic hq
  have h2 : G q ∉ half := fun k => hc.rails q hl hi (by rw [← e]; exact mem_image_of_mem _ k)
  have key : ∃ v : ℝ, G q = realPt v := by
    generalize hw : G q = w at h1 h2 e
    induction w using OnePoint.rec with
    | infty => exact absurd ⟨q, hl, e.symm⟩ hc.goal
    | coe z =>
      have h0 : 0 ≤ z.im := N1_1.mem_closure_half h1
      have h3 : z.im = 0 := le_antisymm (not_lt.1 fun k => h2 ⟨z, k, rfl⟩) h0
      have hz : (z.re : ℂ) = z := Complex.ext (by simp) (by simp [h3])
      exact ⟨z.re, by show (z : Sph) = pt _; rw [hz]; rfl⟩
  obtain ⟨v, hv⟩ := key
  rw [hv] at e
  refine ⟨v, hv, ?_, fun k => hc.marks v k ⟨q, hl, e.symm⟩, e⟩
  rintro rfl
  exact hc.launch ⟨q, hl, by rw [← e]; rfl⟩

/-- The place of the points of one rail on the line. -/
def spot (G : Gate) (c x : ℝ) : ℝ := (value (G ⟨x, c⟩)).re

theorem rail_mem {c x : ℝ} (hc : c = 0 ∨ c = 1) (hx : x ∈ Ioo (-4 : ℝ) 4) : (⟨x, c⟩ : ℂ) ∈ withRails :=
  ⟨abs_lt.2 hx, by rcases hc with rfl | rfl <;> simp⟩

theorem LiftOf.spot_eq (h : LiftOf d g G) (hc : Cuts far δ d g) {c x : ℝ} (hi : c = 0 ∨ c = 1) (hx : x ∈ Ioo (-4 : ℝ) 4) :
    G ⟨x, c⟩ = realPt (spot G c x) := by
  obtain ⟨v, hv, -⟩ := h.real hc (rail_mem hi hx) hi
  rw [spot, hv]; rfl

theorem LiftOf.spot_cont (h : LiftOf d g G) (hc : Cuts far δ d g) {c : ℝ} (hi : c = 0 ∨ c = 1) : ContinuousOn (spot G c) (Ioo (-4) 4) := by
  have h1 : ContinuousOn (fun x : ℝ => (⟨x, c⟩ : ℂ)) (Ioo (-4) 4) := by
    have : (fun x : ℝ => (⟨x, c⟩ : ℂ)) = fun x : ℝ => (x : ℂ) + (c : ℂ) * Complex.I := by funext x; apply Complex.ext <;> simp
    rw [this]; fun_prop
  refine Complex.continuous_re.comp_continuousOn ((N10_8Fin.Wc.value_cont (K := {p | p ≠ pole}) (fun h => h rfl)).comp
    (h.cont.comp h1 fun x hx => rail_mem hi hx) fun x hx => ?_)
  show G _ ≠ pole
  rw [h.spot_eq hc hi hx]; exact OnePoint.coe_ne_infty _

theorem LiftOf.spot_inj (h : LiftOf d g G) (hc : Cuts far δ d g) {c : ℝ} (hi : c = 0 ∨ c = 1) : InjOn (spot G c) (Ioo (-4) 4) := fun x hx y hy e => by
  have := h.inj hc (rail_mem hi hx) (rail_mem hi hy) (by rw [h.spot_eq hc hi hx, h.spot_eq hc hi hy, e])
  exact congrArg Complex.re this

theorem LiftOf.spot_ne (h : LiftOf d g G) (hc : Cuts far δ d g) {c x : ℝ} (hi : c = 0 ∨ c = 1) (hx : x ∈ Ioo (-4 : ℝ) 4) : spot G c x ≠ 0 := by
  obtain ⟨v, hv, h0, -⟩ := h.real hc (rail_mem hi hx) hi
  rwa [spot, hv]

/-- Near a point of a rail all points of the line are on the rail. -/
theorem LiftOf.cover (h : LiftOf d g G) (hc : Cuts far δ d g) {c x : ℝ} (hi : c = 0 ∨ c = 1) (hx : x ∈ Ioo (-4 : ℝ) 4) :
    ∃ a b : ℝ, a < spot G c x ∧ spot G c x < b ∧ ∀ r ∈ Ioo a b, ∃ p ∈ long, p.im = c ∧ d.f (realPt r) = g p := by
  obtain ⟨a, ha⟩ := exists_between hx.1
  obtain ⟨b, hb⟩ := exists_between hx.2
  have hab : a < b := ha.2.trans hb.1
  have hs : Icc a b ⊆ Ioo (-4 : ℝ) 4 := fun y hy => ⟨ha.1.trans_le hy.1, hy.2.trans_lt hb.2⟩
  have ct := (h.spot_cont hc hi).mono hs
  have hin : ∀ r ∈ spot G c '' Icc a b, ∃ p ∈ long, p.im = c ∧ d.f (realPt r) = g p := by
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨⟨y, c⟩, withRails_sub_long (rail_mem hi (hs hy)), rfl, ?_⟩
    rw [← h.spot_eq hc hi (hs hy)]; exact h.pic (rail_mem hi (hs hy))
  rcases ct.strictMonoOn_of_injOn_Icc' hab.le ((h.spot_inj hc hi).mono hs) with m | m
  · exact ⟨spot G c a, spot G c b, m (left_mem_Icc.2 hab.le) ⟨ha.2.le, hb.1.le⟩ ha.2, m ⟨ha.2.le, hb.1.le⟩ (right_mem_Icc.2 hab.le) hb.1,
      fun r hr => hin r (intermediate_value_Icc hab.le ct ⟨hr.1.le, hr.2.le⟩)⟩
  · exact ⟨spot G c b, spot G c a, m ⟨ha.2.le, hb.1.le⟩ (right_mem_Icc.2 hab.le) hb.1, m (left_mem_Icc.2 hab.le) ⟨ha.2.le, hb.1.le⟩ ha.2,
      fun r hr => hin r (intermediate_value_Icc' hab.le ct ⟨hr.1.le, hr.2.le⟩)⟩

/-- The points of one rail lie on one side. -/
theorem LiftOf.spot_sign (h : LiftOf d g G) (hc : Cuts far δ d g) {c x y : ℝ} (hi : c = 0 ∨ c = 1) (hx : x ∈ Ioo (-4 : ℝ) 4) (hy : y ∈ Ioo (-4 : ℝ) 4) :
    0 < spot G c x * spot G c y := by
  have ct := h.spot_cont hc hi
  have no : (0 : ℝ) ∉ spot G c '' Ioo (-4) 4 := by rintro ⟨w, hw, e⟩; exact h.spot_ne hc hi hw e
  have key : ∀ x ∈ Ioo (-4 : ℝ) 4, ∀ y ∈ Ioo (-4 : ℝ) 4, spot G c x < 0 → ¬ 0 < spot G c y := fun x hx y hy k k' =>
    no (isPreconnected_Ioo.intermediate_value hx hy ct ⟨k.le, k'.le⟩)
  rcases lt_or_gt_of_ne (h.spot_ne hc hi hx) with k | k <;> rcases lt_or_gt_of_ne (h.spot_ne hc hi hy) with k' | k'
  · exact mul_pos_of_neg_of_neg k k'
  · exact absurd k' (key x hx y hy k)
  · exact absurd k (key y hy x hx k')
  · exact mul_pos k k'

/-- **A gate which does not separate the launch point from the goal has both rails on one side.** -/
theorem LiftOf.one_side (hd : d.good) (h : LiftOf d g G) (hc : Cuts false δ d g) {c c' x x' : ℝ} (hi : c = 0 ∨ c = 1) (hi' : c' = 0 ∨ c' = 1)
    (hx : x ∈ Ioo (-4 : ℝ) 4) (hx' : x' ∈ Ioo (-4 : ℝ) 4) : 0 < spot G c x * spot G c' x' := by
  have hf : Extended d.f half d.region := hd.2.1
  have z0 : (0 : ℝ) ∈ Ioo (-4 : ℝ) 4 := by norm_num
  have sub : frontOf d.region g ⊆ d.region \ g '' transverse := connectedComponentIn_subset _ _
  have main : 0 < spot G 0 0 * spot G 1 0 := by
    refine same_side h.cont (h.inj hc) h.maps (S := half ∩ d.f ⁻¹' frontOf d.region g)
      (N11_4Tfr.ret_conn hf hd.2.2 isPreconnected_connectedComponentIn (sub.trans sdiff_subset)) ?_ hc.front (hc.side.2 rfl) ?_ ?_
      (h.spot_ne hc (.inl rfl) z0) (h.spot_ne hc (.inr rfl) z0)
    · rintro p ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rintro ⟨t, ht, rfl⟩
      exact (sub h2).2 ⟨t, ht, (h.pic ht.1).symm⟩
    · rw [← h.spot_eq hc (.inl rfl) z0]; congr 1
    · rw [← h.spot_eq hc (.inr rfl) z0]; congr 1
  have pick : ∀ c x : ℝ, (c = 0 ∨ c = 1) → x ∈ Ioo (-4 : ℝ) 4 → 0 < spot G c x * spot G 0 0 := by
    rintro c x (rfl | rfl) hx
    · exact h.spot_sign hc (.inl rfl) hx z0
    · have h1 := h.spot_sign hc (.inr rfl) hx z0
      by_contra k
      nlinarith [mul_pos h1 main, sq_nonneg (spot G 1 0), mul_nonneg (sq_nonneg (spot G 1 0)) (neg_nonneg.2 (not_lt.1 k))]
  have h1 := pick c x hi hx
  have h2 := pick c' x' hi' hx'
  by_contra k
  nlinarith [mul_pos h1 h2, mul_nonneg (sq_nonneg (spot G 0 0)) (neg_nonneg.2 (not_lt.1 k))]

end IGBlueprint.Lib.N11_4Scw
