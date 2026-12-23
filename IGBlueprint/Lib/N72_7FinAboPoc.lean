import IGBlueprint.Lib.N72_7FinAboLin
import QuantumZipper.Proofs.Complex.TopoJaniszewski

/-!
# Node 72.7, `AbkOld`: the part of the pocket below the line is connected

`pocket`: `E` is a component of the half-plane off the set `Tr` of the path and its copies, with a free real point `c`; the part of `Tr` below the line of the wall is in a compact set `P`
which meets the line in at most one point. Then the part of `E` below the line is connected (Janiszewski's theorem and `conn`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N72_7Fin.Abo

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1
open IGBlueprint.Lib.N72_7Fin.Ccb (Lw lwl lwl_lo)

variable {A : ℝ → ℂ} {c : ℝ}

theorem line_dn (W : Lw A c) {z : ℂ} (hz : z ∈ range (lwl A c)) : z ∉ downSet (lwl A c) := fun hu => by
  obtain ⟨-, -, -, e1, -⟩ := W.line.sides
  have h1 : z ∈ (range (lwl A c))ᶜ := by rw [← e1]; exact Or.inr hu
  exact h1 hz

/-- The points deep below, and the points below the segment. -/
theorem low_down (W : Lw A c) : IsPreconnected ({z : ℂ | z.im < -1} ∪ {z | z.re ∈ Ioo 0 c ∧ z.im < 0}) ∧
    {z : ℂ | z.im < -1} ∪ {z | z.re ∈ Ioo 0 c ∧ z.im < 0} ⊆ downSet (lwl A c) := by
  obtain ⟨o1, o2, d, e, -, -, -, ⟨Y, hY⟩⟩ := W.line.sides
  have hc := W.pos
  set S : Set ℂ := {z | z.im < -1} with hS
  set S' : Set ℂ := {z | z.re ∈ Ioo 0 c ∧ z.im < 0} with hS'
  have c1 : IsPreconnected S := (convex_halfSpace_im_lt (-1)).isPreconnected
  have c2 : IsPreconnected S' := (((convex_Ioo 0 c).is_linear_preimage Complex.reLm.isLinear).inter (convex_halfSpace_im_lt 0)).isPreconnected
  have hm1 : (⟨c / 2, -2⟩ : ℂ) ∈ S := show (-2 : ℝ) < -1 by norm_num
  have hm2 : (⟨c / 2, -2⟩ : ℂ) ∈ S' := ⟨⟨half_pos hc, half_lt_self hc⟩, show (-2 : ℝ) < 0 by norm_num⟩
  have c3 := c1.union _ hm1 hm2 c2
  have hoff : S ∪ S' ⊆ upSet (lwl A c) ∪ downSet (lwl A c) := by
    rw [e]
    rintro _ hz ⟨s, rfl⟩
    rcases le_total s 0 with h0 | h0
    · rw [lwl_lo h0] at hz
      rcases hz with hz | hz
      · exact absurd (show max (-1) s < -1 from hz) (not_lt.2 (le_max_left _ _))
      · exact absurd (show 0 < s from hz.1.1) (not_lt.2 h0)
    · rcases le_total s 1 with h1 | h1
      · rw [W.lwl_mid ⟨h0, h1⟩] at hz
        have h2 := W.im (1 - s) ⟨by linarith, by linarith⟩
        rcases hz with hz | hz
        · have : (A (1 - s)).im < -1 := hz; linarith
        · have : (A (1 - s)).im < 0 := hz.2; linarith
      · rw [W.lwl_hi h1] at hz
        rcases hz with hz | hz
        · exact absurd (show max (-1) (1 - s) < -1 from hz) (not_lt.2 (le_max_left _ _))
        · have : c + (s - 1) < c := hz.1.2; linarith
  refine ⟨c3, c3.subset_right_of_subset_union o1 o2 d hoff ⟨((min Y (-2) : ℝ) : ℂ) * Complex.I, Or.inl ?_, hY _ (min_le_left _ _)⟩⟩
  show (((min Y (-2) : ℝ) : ℂ) * Complex.I).im < -1
  simp

/-- Far away the lower side is deep below. -/
theorem far_down (W : Lw A c) : ∃ R : ℝ, ∀ z ∈ downSet (lwl A c), R < ‖z‖ → z.im < -1 := by
  obtain ⟨M, hM, -, -, h1, h2, h3⟩ := up_reg W
  have hc := W.pos
  have hd : ∀ z ∈ downSet (lwl A c), z ∉ upSet (lwl A c) := fun z hz => W.not_up (subset_closure hz)
  refine ⟨2 * M, fun z hz hR => ?_⟩
  by_contra! h4
  have i1 : z.im ≤ M := not_lt.1 fun h => hd z hz (h3 z h)
  have key : |z.re| ≤ M := by
    rcases h4.eq_or_lt with h5 | h5
    · rw [abs_le]
      constructor
      · by_contra! h6
        refine line_dn W ⟨z.re, ?_⟩ hz
        rw [lwl_lo (by linarith), max_eq_left (by linarith)]; exact Complex.ext rfl h5
      · by_contra! h6
        refine line_dn W ⟨z.re - c + 1, ?_⟩ hz
        rw [W.lwl_hi (by linarith), max_eq_left (by linarith)]; exact Complex.ext (by ring) h5
    · rw [abs_le]
      exact ⟨not_lt.1 fun h => hd z hz (h1 z h h5), not_lt.1 fun h => hd z hz (h2 z h h5)⟩
  have h7 : |z.im| ≤ M := abs_le.2 ⟨by linarith, i1⟩
  linarith [Complex.norm_le_abs_re_add_abs_im z]

/-- **The part of the pocket below the line.** -/
theorem pocket (W : Lw A c) {E Tr P : Set ℂ} (oE : IsOpen E) (pE : IsPreconnected E) (eH : E ⊆ QuantumZipper.H) (eT : Disjoint E Tr)
    (eC : ∀ z ∈ closure E, 0 < z.im → z ∉ Tr → z ∈ E) (hc : (c : ℂ) ∈ closure E) (hcT : (c : ℂ) ∉ Tr) (hT0 : ∀ z ∈ Tr, 0 ≤ z.im)
    (hP : IsCompact P) (hPT : P ⊆ Tr) (hP1 : (P ∩ range (lwl A c)).Subsingleton) (hP2 : ∀ z ∈ Tr, z ∈ downSet (lwl A c) → z ∈ P)
    (hr : ∀ y ∈ Ioo 0 c, ((y : ℝ) : ℂ) ∈ range (lwl A c) → (y : ℂ) ∈ Tr)
    (up : ∀ y ∈ Ioo 0 c, ((y : ℝ) : ℂ) ∈ closure E → (y : ℂ) ∉ Tr → ∀ y' ∈ Ico y c, (y' : ℂ) ∈ closure E ∧ (y' : ℂ) ∉ Tr) :
    IsPreconnected (downSet (lwl A c) ∩ E) ∧ ∀ y ∈ Ioo 0 c, ((y : ℝ) : ℂ) ∈ closure E → (y : ℂ) ∉ Tr → ∃ ρ > 0, ball (y : ℂ) ρ ∩ QuantumZipper.H ⊆ downSet (lwl A c) ∩ E := by
  obtain ⟨o1, o2, d, e, -, pD, -, -⟩ := W.line.sides
  obtain ⟨l1, l2⟩ := low_down W
  obtain ⟨R, hR⟩ := far_down W
  set U := upSet (lwl A c)
  set Dn₀ := downSet (lwl A c) with hDn₀
  set LH : Set ℂ := {z | z.im < -1} ∪ {z | z.re ∈ Ioo 0 c ∧ z.im < 0} with hLH
  set Y := P ∩ Uᶜ with hY
  have cY : IsCompact Y := hP.inter_right o1.isClosed_compl
  have Y0 : ∀ z ∈ Y, 0 ≤ z.im := fun z hz => hT0 z (hPT hz.1)
  set q₀ : ℂ := ⟨0, -2⟩ with hq₀
  have hq1 : q₀ ∈ LH := Or.inl (show (-2 : ℝ) < -1 by norm_num)
  have LHim : ∀ z ∈ LH, z.im < 0 := by
    rintro z (hz | hz)
    · exact lt_trans hz (by norm_num)
    · exact hz.2
  have LHY : LH ⊆ Dn₀ \ Y := fun z hz => ⟨l2 hz, fun h => absurd (LHim z hz) (not_lt.2 (Y0 z h))⟩
  have oM : IsOpen (Dn₀ \ Y) := o2.sdiff cY.isClosed
  set Dn := connectedComponentIn (Dn₀ \ Y) q₀ with hDn
  have hDs : Dn ⊆ Dn₀ \ Y := connectedComponentIn_subset _ _
  have LHD : LH ⊆ Dn := l1.subset_connectedComponentIn hq1 LHY
  -- the pocket below the line is in the outer component
  have key : Dn₀ ∩ E ⊆ Dn := fun x hx => by
    have hxY : x ∉ Y := fun h => disjoint_left.1 eT hx.2 (hPT h.1)
    set K := Dn₀ᶜ ∩ closedBall (0 : ℂ) R with hK
    have cK : IsCompact K := (isCompact_closedBall _ _).inter_left o2.isClosed_compl
    have hKY : (K ∩ Y).Subsingleton := hP1.anti fun z hz => ⟨hz.2.1, by
      by_contra h
      have : z ∈ U ∪ Dn₀ := by rw [e]; exact h
      exact this.elim hz.2.2 hz.1.1⟩
    have m1 : x ∉ K ∪ Y := fun h => h.elim (fun h => h.1 hx.1) hxY
    have m2 : q₀ ∉ K ∪ Y := fun h => h.elim (fun h => h.1 (l2 hq1)) (LHY hq1).2
    have h1 : q₀ ∈ connectedComponentIn Kᶜ x := pD.subset_connectedComponentIn hx.1 (show Dn₀ ⊆ Kᶜ from fun z hz h => h.1 hz) (l2 hq1)
    have h2 : q₀ ∈ connectedComponentIn Yᶜ x := by
      set S₀ : Set ℂ := {z | z.im < 0} with hS₀
      have c0 : IsPreconnected S₀ := (convex_halfSpace_im_lt 0).isPreconnected
      have c1 : IsPreconnected (insert (c : ℂ) S₀) := c0.subset_closure (subset_insert _ _) (insert_subset (by
        refine Metric.mem_closure_iff.2 fun ε hε => ⟨⟨c, -(ε / 2)⟩, show -(ε / 2) < 0 by linarith, ?_⟩
        rw [dist_eq_norm, show (c : ℂ) - ⟨c, -(ε / 2)⟩ = ((ε / 2 : ℝ) : ℂ) * Complex.I from Complex.ext (by simp) (by simp), norm_mul, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
        linarith) subset_closure)
      have c2 : IsPreconnected (insert (c : ℂ) E) := pE.subset_closure (subset_insert _ _) (insert_subset hc subset_closure)
      refine (c2.union (c : ℂ) (mem_insert _ _) (mem_insert _ _) c1).subset_connectedComponentIn (Or.inl (Or.inr hx.2)) ?_ (Or.inr (Or.inr (show (-2 : ℝ) < 0 by norm_num)))
      rintro z ((rfl | hz) | (rfl | hz)) h
      · exact hcT (hPT h.1)
      · exact disjoint_left.1 eT hz (hPT h.1)
      · exact hcT (hPT h.1)
      · exact absurd (Y0 z h) (not_le.2 hz)
    have h3 := QuantumZipper.CA.Topo.janiszewski cK cY hKY.isPreconnected m1 m2 h1 h2
    set Q := connectedComponentIn (Dn₀ \ Y) x with hQ
    have hxM : x ∈ Dn₀ \ Y := ⟨hx.1, hxY⟩
    have hqQ : q₀ ∈ Q := by
      by_contra hno
      have hQL : ∀ z ∈ Q, z ∉ LH := fun z hz hz' => hno (by
        rw [hQ, connectedComponentIn_eq hz]; exact l1.subset_connectedComponentIn hz' LHY hq1)
      refine hno (isPreconnected_connectedComponentIn.subset_of_closure_inter_subset oM.connectedComponentIn
        ⟨x, mem_connectedComponentIn m1, mem_connectedComponentIn hxM⟩ (fun z hz => ?_) h3)
      have hzM := connectedComponentIn_subset _ _ hz.2
      by_cases h4 : z ∈ Dn₀
      · have h5 : IsPreconnected (insert z Q) := isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _) (insert_subset hz.1 subset_closure)
        have h6 : insert z Q ⊆ Dn₀ \ Y := insert_subset ⟨h4, fun h => hzM (Or.inr h)⟩ (connectedComponentIn_subset _ _)
        exact h5.subset_connectedComponentIn (Or.inr (mem_connectedComponentIn hxM)) h6 (mem_insert _ _)
      · have h5 : R < ‖z‖ := by
          by_contra! h6
          exact hzM (Or.inl ⟨h4, mem_closedBall_zero_iff.2 h6⟩)
        obtain ⟨w, w1, w2⟩ := mem_closure_iff.1 hz.1 {w : ℂ | R < ‖w‖} (isOpen_lt continuous_const continuous_norm) h5
        exact absurd (Or.inl (hR w (connectedComponentIn_subset _ _ w2).1 w1)) (hQL w w2)
    rw [hDn, ← connectedComponentIn_eq hqQ]
    exact mem_connectedComponentIn hxM
  have hDE : Dn ∩ E = Dn₀ ∩ E := Subset.antisymm (fun z hz => ⟨(hDs hz.1).1, hz.2⟩) fun z hz => ⟨key hz, hz.2⟩
  have dT : Disjoint Dn Tr := disjoint_left.2 fun z hz hzT => (hDs hz).2 ⟨hP2 z hzT (hDs hz).1, W.not_up (subset_closure (hDs hz).1)⟩
  -- the real points
  have real : ∀ y : ℝ, (y : ℂ) ∈ Dn₀ → y ∈ Ioo 0 c := fun y hy => by
    have h1 : (y : ℂ) ∉ range (lwl A c) := fun h => line_dn W h hy
    have h2 : (y : ℂ) ∉ U := W.not_up (subset_closure hy)
    refine ⟨not_le.1 fun h3 => ?_, not_le.1 fun h3 => ?_⟩
    · rcases h3.eq_or_lt with h4 | h4
      · exact h1 ⟨0, by rw [lwl_lo le_rfl, h4]; exact Complex.ext (by simp) (by simp)⟩
      · exact h2 (real_up W (Or.inl h4) h1)
    · rcases h3.eq_or_lt with h4 | h4
      · exact h1 ⟨1, by rw [W.lwl_hi le_rfl, h4]; exact Complex.ext (by simp) (by simp)⟩
      · exact h2 (real_up W (Or.inr h4) h1)
  have mem : ∀ y ∈ Ioo 0 c, ((y : ℝ) : ℂ) ∉ Tr → (y : ℂ) ∈ Dn := fun y hy hyT => by
    have h1 := W.real_down hy fun h => hyT (hr y hy h)
    have h2 : IsPreconnected (insert (y : ℂ) LH) := l1.subset_closure (subset_insert _ _) (insert_subset (by
      refine Metric.mem_closure_iff.2 fun ε hε => ⟨⟨y, -(ε / 2)⟩, Or.inr ⟨hy, show -(ε / 2) < 0 by linarith⟩, ?_⟩
      rw [dist_eq_norm, show (y : ℂ) - ⟨y, -(ε / 2)⟩ = ((ε / 2 : ℝ) : ℂ) * Complex.I from Complex.ext (by simp) (by simp), norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
      linarith) subset_closure)
    have h3 : insert (y : ℂ) LH ⊆ Dn₀ \ Y := insert_subset ⟨h1, fun h => hyT (hPT h.1)⟩ LHY
    exact h2.subset_connectedComponentIn (Or.inr hq1) h3 (mem_insert _ _)
  obtain ⟨c1, c2⟩ := conn (b := c) oM.connectedComponentIn isPreconnected_connectedComponentIn (mem_connectedComponentIn (LHY hq1))
    (show (-2 : ℝ) < 0 by norm_num) dT oE eH eC (fun y hy => (real y (hDs hy).1).2) fun y hy hyE y' hy' => by
      have h1 := real y (hDs hy).1
      obtain ⟨a1, a2⟩ := up y h1 hyE (disjoint_left.1 dT hy) y' hy'
      exact ⟨mem y' ⟨h1.1.trans_le hy'.1, hy'.2⟩ a2, a1⟩
  rw [← hDn, hDE] at c1 c2
  exact ⟨c1, fun y hy h1 h2 => c2 y (mem y hy h2) h1⟩

end IGBlueprint.Lib.N72_7Fin.Abo
