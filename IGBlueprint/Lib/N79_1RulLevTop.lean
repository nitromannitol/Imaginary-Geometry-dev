import IGBlueprint.Lib.N79_1RulLevCor
import IGBlueprint.Lib.N79_1RulBay
import IGBlueprint.Lib.N79_1RulGau
import IGBlueprint.Lib.N7_3Pocket

/-!
# Node 79.1: `LevelStep` from its parts

`level_of`: **`LevelStep` from `WallStep`, `RailStepOf`, `EdgeStep`, `GrowStep`.**
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Rul

open IGBlueprint

variable {p : PairParameters} {I : AnnularCut} {A : Curve} {second : Bool} {D : Chamber}

theorem value_off {x : ℝ} (h : D.chart (realPt x) ∉ I.oneEdge) :
    wallValue p I A second D x = (AnnularCut.word p second I A D).heights p.q x := ite_eq_right h

theorem value_on {x : ℝ} (h : D.chart (realPt x) ∈ I.oneEdge) :
    wallValue p I A second D x = I.rightHeight p (place D x) + lift p second - chi p.q * edgeTurn x := ite_eq_left h

theorem edge_pt {x y : ℝ} (h : D.chart (realPt x) = pt ((I.modulus : ℂ) + y * Complex.I)) :
    D.chart (realPt x) ∈ I.oneEdge ∧ place D x = y := by
  refine ⟨h ▸ ⟨_, by simp, rfl⟩, ?_⟩
  unfold place
  rw [h]
  show ((I.modulus : ℂ) + y * Complex.I).im = y
  simp

/-- Along the outer edge the height is locally constant, among the places on the edge. -/
theorem value_edge_near (hI : I.marked) (hD : D.marked) (hp : pole ∉ closure D.U) {x : ℝ} (hx : x ≠ 0) (h : D.chart (realPt x) ∈ I.oneEdge)
    (hy : place D x - fullTurn * (⌊place D x / fullTurn⌋ : ℤ) ∉ I.rightBank.changes) :
    ∀ᶠ t in 𝓝 x, D.chart (realPt t) ∈ I.oneEdge → wallValue p I A second D t = wallValue p I A second D x := by
  obtain ⟨e, he⟩ := ray_or hx
  filter_upwards [(place_cont hD hp x).eventually (right_near (p := p) hI hy), ray_near he] with t h1 h2 h3
  rw [value_on h3, value_on h, h1, edgeTurn_ray h2, edgeTurn_ray he]

/-- **One disk.** -/
theorem core (hp : p.good) (hI : I.marked) (hs : I.separated) (hD : D ∈ I.disks A second) {P : Measure (Fld I.window)} {a m : ℂ → ℝ}
    (hM : IsMean p I second P D a m) (hW : Walls I A second D a)
    (hr : ∀ e : Side, ∀ x ∈ e.ray, RailAt I A second D e x → Tendsto m (𝓝[H] (x : ℂ)) (𝓝 (railHeight p second e)))
    (hE : ∀ x y : ℝ, x ≠ 0 →
      (BaseAt I D x y → (∀ j : ℤ, y ≠ I.driver + fullTurn*j ∧ y ≠ I.force + fullTurn*j) →
        Tendsto (fun z => m z + chi p.q * a z) (𝓝[H] (x : ℂ)) (𝓝 (I.leftHeight p y + lift p second))) ∧
      (EdgeAt I D x y → y - fullTurn*(⌊y/fullTurn⌋ : ℤ) ∉ I.rightBank.changes →
        Tendsto (fun z => m z + chi p.q * a z) (𝓝[H] (x : ℂ)) (𝓝 (I.rightHeight p y + lift p second))))
    (hG : ∀ r : ℝ, chartBound m r ∧ chartBound (fun z => m (-z⁻¹)) r) :
    ∃ w : Word, rightWord p I A second D w ∧ HasLawOn P (readDisk p I second D a) (w.field p.q) := by
  obtain ⟨-, hp1, hen, hn, hcl, E, hw⟩ := hW
  have hDm : D.marked := hD.2.1
  have hq := hp.1.1
  have hT := turn_pos
  have hmod : 0 < I.modulus := hI.2.2.2.1
  set v := AnnularCut.word p second I A D with hv
  have hvr : v.ready := word_ready hp hn
  set C : Finset ℝ := insert 0 (E ∪ v.breaks ∪ (places_finite (I := I) hDm hp1).toFinset) with hC
  have c0 : ∀ {x : ℝ}, x ∉ C → x ≠ 0 ∧ x ∉ E ∧ x ∉ v.breaks ∧ (D.chart (realPt x) ∈ I.oneEdge →
      place D x - fullTurn * (⌊place D x / fullTurn⌋ : ℤ) ∉ I.rightBank.changes) := fun {x} hx => by
    simp only [hC, Finset.mem_insert, Finset.mem_union, Finite.mem_toFinset, not_or] at hx
    exact ⟨hx.1, hx.2.1.1, hx.2.1.2, fun h1 h2 => hx.2.2 ⟨h1, h2⟩⟩
  have base_off : ∀ x : ℝ, D.chart (realPt x) ∈ I.base → D.chart (realPt x) ∉ I.oneEdge := by
    rintro x ⟨z, hz, h1⟩ ⟨z', hz', h2⟩
    have h3 : z = z' := OnePoint.coe_injective (h1.trans h2.symm)
    have h4 : z.re = 0 := hz
    have h5 : z'.re = I.modulus := hz'
    rw [h3, h5] at h4; exact hmod.ne' h4
  -- the limits
  have lim : ∀ x : ℝ, x ∉ C → Tendsto m (𝓝[H] (x : ℂ)) (𝓝 (wallValue p I A second D x)) := fun x hx => by
    obtain ⟨c1, c2, -, c4⟩ := c0 hx
    obtain ⟨e, he⟩ := ray_or c1
    rcases hw e x he c2 with ⟨h1, h2⟩ | ⟨y, h1, h2, h3, h4⟩ | ⟨y, h1, h2, -⟩
    · rw [value_off h1.self_of_nhds.1, word_rail hp hn he h2]
      exact hr e x he h1
    · rw [value_off (base_off x h2.2.self_of_nhds), word_base hp hs he h1 h4]
      have hy : ∀ j : ℤ, y ≠ I.driver + fullTurn*j ∧ y ≠ I.force + fullTurn*j := fun j => by
        obtain ⟨s1, s2⟩ := hs
        have key : ∀ c : ℝ, (∃ n : ℤ, c + fullTurn * n < y ∧ y < c + fullTurn * (n + 1)) → y ≠ c + fullTurn * j := by
          rintro c ⟨n, n1, n2⟩ rfl
          have n3 : (n : ℝ) < j := by nlinarith
          have n4 : (j : ℝ) < n + 1 := by nlinarith
          have n5 : n < j := by exact_mod_cast n3
          have n6 : j < n + 1 := by exact_mod_cast n4
          omega
        have h5 : (y ∈ Ioo I.driver I.force) ∨ (y ∈ Ioo I.force (I.driver + fullTurn)) ∨ y ∈ Ioo (I.force - fullTurn) I.driver := by
          unfold baseRange at h1
          cases second <;> cases e <;> simp only [Side.select, Bool.false_eq_true, reduceCtorEq, ite_true, ite_false] at h1
          exacts [Or.inl h1, Or.inr (Or.inr h1), Or.inr (Or.inl h1), Or.inl h1]
        rcases h5 with h5 | h5 | h5
        · exact ⟨key _ ⟨0, by push_cast; linarith [h5.1], by push_cast; linarith [h5.2]⟩,
            key _ ⟨-1, by push_cast; linarith [h5.1], by push_cast; linarith [h5.2]⟩⟩
        · exact ⟨key _ ⟨0, by push_cast; linarith [h5.1], by push_cast; linarith [h5.2]⟩,
            key _ ⟨0, by push_cast; linarith [h5.1], by push_cast; linarith [h5.2]⟩⟩
        · exact ⟨key _ ⟨-1, by push_cast; linarith [h5.1], by push_cast; linarith [h5.2]⟩,
            key _ ⟨-1, by push_cast; linarith [h5.1], by push_cast; linarith [h5.2]⟩⟩
      refine (((hE x y c1).1 h2 hy).sub (h3.const_mul (chi p.q))).congr' (Eventually.of_forall fun z => by ring) |>.trans_eq ?_
      congr 1; ring
    · obtain ⟨h5, h6⟩ := edge_pt h1.1
      have h7 := c4 h5
      rw [value_on h5, h6, edgeTurn_ray he]
      rw [h6] at h7
      exact (((hE x y c1).2 h1 h7).sub (h2.const_mul (chi p.q))).congr' (Eventually.of_forall fun z => by ring)
  -- the step function
  set b : Steps := ⟨wallValue p I A second D, C⟩ with hb
  have hbv : b.valid := fun x hx => by
    obtain ⟨c1, c2, c3, c4⟩ := c0 (show x ∉ C from hx)
    by_cases h1 : D.chart (realPt x) ∈ I.oneEdge
    · obtain ⟨e, he⟩ := ray_or c1
      have h2 : ∀ᶠ t in 𝓝 x, D.chart (realPt t) ∈ I.oneEdge := by
        rcases hw e x he c2 with ⟨h3, -⟩ | ⟨y, -, h3, -⟩ | ⟨y, h3, -⟩
        · exact absurd h1 h3.self_of_nhds.1
        · exact absurd h1 (base_off x h3.2.self_of_nhds)
        · exact h3.2
      filter_upwards [h2, value_edge_near hI hDm hp1 c1 h1 (c4 h1)] with t h3 h4 using h4 h3
    · filter_upwards [off_near hDm hp1 h1, heights_near v p.q c3] with t h2 h3
      show wallValue p I A second D t = wallValue p I A second D x
      rw [value_off h2, value_off h1, h3]
  have beyond : ∀ (s : Side) (r : ℝ), D.chart (realPt (s.sign * r)) ∉ I.oneEdge →
      ∀ᶠ t in 𝓝[>] r, b.value (s.sign * t) = v.heights p.q (s.sign * t) := fun s r h => by
    have h1 : Tendsto (fun t : ℝ => s.sign * t) (𝓝 r) (𝓝 (s.sign * r)) := (continuous_const.mul continuous_id).tendsto _
    filter_upwards [nhdsWithin_le_nhds (h1.eventually (off_near hDm hp1 h))] with t ht
    exact value_off ht
  have h00 : D.chart (realPt 0) ∉ I.oneEdge := by
    rw [show realPt 0 = pt 0 from congrArg pt Complex.ofReal_zero, chart_zero hDm]; exact hen
  obtain ⟨w, w1, w2, w3⟩ := exists_word hq hvr hbv fun s => beyond s 0 (by rw [mul_zero]; exact h00)
  -- the mean is the mean of a word with these heights
  have fin : ∀ u : Word, (∀ x : ℝ, x ∉ C → u.heights p.q x = wallValue p I A second D x) →
      HasLawOn P (readDisk p I second D a) (u.field p.q) := fun u hu => by
    refine ⟨hM.2.2.1, hM.2.2.2.trans (N7_3Pocket.gffLaw_congr ?_)⟩
    exact mean_eq hM.2.1 (fun r => (hG r).1) (fun r => (hG r).2) (C := C) fun x hx => by rw [hu x hx]; exact lim x hx
  by_cases hc : D ∈ complete I A second
  · have off : ∀ x : ℝ, D.chart (realPt x) ∉ I.oneEdge := fun x h => disjoint_left.1 hc.2 (wall_mem hDm x) h
    exact ⟨v, ⟨hvr, fun _ => rfl, fun h => absurd h.2 (disjoint_left.1 hc.2 (leave_mem hDm))⟩, fin v fun x _ => (value_off (off x)).symm⟩
  · refine ⟨w, ⟨w1, fun h => absurd h hc, fun _ => ⟨w1, fun s r hr h => w3 s r hr (beyond s r h), ?_⟩⟩, fin w fun x hx => w2 x (c0 hx).1 hx⟩
    intro x hx y hxy hy
    have hx0 : x ≠ 0 := fun h => hx (h ▸ Finset.mem_insert_self _ _)
    obtain ⟨h1, h2⟩ := edge_pt hxy
    obtain ⟨e, he⟩ := ray_or hx0
    have hy' : place D x - fullTurn * (⌊place D x / fullTurn⌋ : ℤ) ∉ I.rightBank.changes := by rw [h2]; exact hy
    -- a place of the edge near `x` which is not in `C`
    have near := ((heights_near w p.q hx).and (value_edge_near (p := p) (A := A) (second := second) hI hDm hp1 hx0 h1 hy')).eventually_nhds
    obtain ⟨t, h3, h4, y', h5⟩ := mem_closure_iff_nhds.1 (hcl e x he h1) _ near
    have h6 : ∀ᶠ u in 𝓝[≠] t, u ∉ C ∧ D.chart (realPt u) ∈ I.oneEdge ∧ (w.heights p.q u = w.heights p.q x ∧
        (D.chart (realPt u) ∈ I.oneEdge → wallValue p I A second D u = wallValue p I A second D x)) := by
      have h7 : ∀ᶠ u in 𝓝[≠] t, u ∉ C := by
        have h8 := (C.finite_toSet.subset (sdiff_subset (t := {t}))).isClosed.isOpen_compl.mem_nhds fun h : t ∈ _ \ _ => h.2 rfl
        filter_upwards [nhdsWithin_le_nhds h8, self_mem_nhdsWithin] with u h9 h10 h11
        exact h9 ⟨h11, h10⟩
      have h12 : ∀ᶠ u in 𝓝[≠] t, D.chart (realPt u) ∈ I.oneEdge := nhdsWithin_le_nhds h5.2
      exact h7.and (h12.and (nhdsWithin_le_nhds h3))
    obtain ⟨u, u1, u2, u3, u4⟩ := h6.exists
    rw [← u3, w2 u (c0 u1).1 u1]
    show wallValue p I A second D u = _
    rw [u4 u2, value_on h1, h2]
    unfold edgeTurn lift
    ring

/-- **`LevelStep` from its parts.** -/
theorem level_of (hW : WallStep) (hR : ∀ second : Bool, RailStepOf second) (hE : EdgeStep) (hG : GrowStep) : LevelStep := by
  intro p hp hL I hI hs hm second K hK
  have hP := gaussStep p I hp hI
  have hfin : IsFiniteMeasure (onHeld p I second) := by unfold onHeld; infer_instance
  have hW' : ∀ᵐ A ∂(onHeld p I second).map (fun h => held second (I.experiment p h)),
      ∀ D ∈ I.disks A second, ∀ a : ℂ → ℝ, Lift H (localCoord D.chart) a →
        ∃ (k : ℤ) (T : ℂ → ℂ → ℝ), Fits I A second D T (fun z => a z + fullTurn*k) ∧ Walls I A second D (fun z => a z + fullTurn*k) :=
    push (T := fun A => ∀ D ∈ I.disks A second, ∀ a : ℂ → ℝ, Lift H (localCoord D.chart) a →
      ∃ (k : ℤ) (T : ℂ → ℂ → ℝ), Fits I A second D T (fun z => a z + fullTurn*k) ∧ Walls I A second D (fun z => a z + fullTurn*k))
      hK.1 (hW p hp hL I hI hs hm second)
  filter_upwards [hW', hR second p hp hL I hI hs hm K hK, hE p hp hL I hI hs hm second K hK, hG p hp hL I hI hs hm second K hK]
    with A h1 h2 h3 h4 D hD a m ha hm1 hm2
  obtain ⟨k, T, h5, h6⟩ := h1 D hD a ha
  have h7 := isMean_turn hI hD h6.1 (show IsMean p I second (K A) D a m from ⟨ha, hm1, hm2⟩) k
  obtain ⟨w, w1, w2⟩ := core hp hI hs hD h7 h6 (h2 D hD _ _ T h7 h5) (h3 D hD _ _ h7) (h4 D hD _ _ h7)
  exact ⟨k, w, w1, h7.1, w2⟩

end IGBlueprint.Lib.N79_1Rul
