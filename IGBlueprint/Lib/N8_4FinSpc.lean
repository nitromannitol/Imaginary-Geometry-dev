import IGBlueprint.Lib.N8_4FinSplit
import IGBlueprint.Lib.N8_4FinStep

/-!
# Node 8.4: the coupling at a point with an opened window

`split_cp`: the chords of `w` are coupled with those of words that are `w`, moved, off short windows that
close at a point `y` which the chords of `w` avoid. In the windows the partial sum is zero, and next to
`y`, on the side of the root, that of `w` is `-β`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N8_4Fin

open IGBlueprint IGBlueprint.Lib.N8_1Fin
open IGBlueprint.Lib.N7_3Fin (spots mem_spots heights_cum not_spot sign_ne lam_pos)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

variable {k : ℝ} {σ : Side} {y β : ℝ} {w : Word}

theorem abs_of_side {s : Side} {r : ℝ} (h : 0 ≤ s.sign * r) : |r| = s.sign * r := by
  cases s
  · simp only [Side.sign, neg_mul, one_mul] at h ⊢
    exact abs_of_nonpos (neg_nonneg.1 h)
  · simp only [Side.sign, one_mul] at h ⊢
    exact abs_of_nonneg h

/-- The heights of the word with the opened window. -/
theorem Gw_heights (hw : w.ordered) {T : ℝ ≃o ℝ} (h0 : T 0 = 0) {n t : ℝ}
    (hn : 0 < σ.sign * n) (hnt : σ.sign * n ≤ σ.sign * t) (ho : (Gw σ y β w T n t).ordered) :
    ∃ S : Set ℝ, S.Finite ∧ ∀ q ∉ S, (Gw σ y β w T n t).heights k q = (mvW T w).heights k q +
      if σ.sign * n ≤ σ.sign * q ∧ σ.sign * q < σ.sign * t then σ.sign * lam k * β else 0 := by
  have hm := mvW_ordered (T := T) h0 hw
  refine ⟨insert 0 (((spots (mvW T w) .left ∪ spots (mvW T w) .right : Set ℝ)) ∪
    (spots (Gw σ y β w T n t) .left ∪ spots (Gw σ y β w T n t) .right : Set ℝ)),
    (((Finset.finite_toSet _).union (Finset.finite_toSet _)).union
      ((Finset.finite_toSet _).union (Finset.finite_toSet _))).insert 0, fun q hq => ?_⟩
  simp only [mem_insert_iff, mem_union, not_or] at hq
  obtain ⟨hq0, ⟨h1, h2⟩, h3, h4⟩ := hq
  obtain ⟨τ, hτ⟩ : ∃ τ : Side, 0 < τ.sign * q := by
    rcases lt_or_gt_of_ne hq0 with h | h
    · exact ⟨.left, by simp only [Side.sign]; linarith⟩
    · exact ⟨.right, by simp only [Side.sign]; linarith⟩
  have e1 : ∀ m ∈ (mvW T w).atSide τ, m.1 ≠ q := by cases τ; exacts [not_spot h1, not_spot h2]
  have e2 : ∀ m ∈ (Gw σ y β w T n t).atSide τ, m.1 ≠ q := by cases τ; exacts [not_spot h3, not_spot h4]
  rw [heights_cum ho τ hτ e2, heights_cum hm τ hτ e1, Gw_cum]
  have ht : 0 < σ.sign * t := hn.trans_le hnt
  rw [abs_of_side hn.le, abs_of_side ht.le]
  rcases side_cases σ τ with rfl | rfl
  · rw [ite_eq_left rfl]
    by_cases a1 : τ.sign * n ≤ τ.sign * q <;> by_cases a2 : τ.sign * t ≤ τ.sign * q
    · rw [ite_eq_left a1, ite_eq_left a2, ite_eq_right fun h => absurd h.2 (not_lt.2 a2)]; ring
    · rw [ite_eq_left a1, ite_eq_right a2, ite_eq_left ⟨a1, not_le.1 a2⟩]; ring
    · exact absurd (hnt.trans a2) a1
    · rw [ite_eq_right a1, ite_eq_right a2, ite_eq_right fun h => a1 h.1]; ring
  · rw [N7_3Fin.sign_opp] at hτ
    have hne : σ.opp ≠ σ := by cases σ <;> simp [Side.opp]
    rw [ite_eq_right hne, ite_eq_right fun h => by linarith [h.1], add_zero, add_zero]

/-- **The coupling at a point with an opened window.** -/
theorem split_cp (hk : ordinary k) (hw : w.ready) (hy : 0 < σ.sign * y) {T : ℕ → ℝ ≃o ℝ}
    (hT : ∀ y, Tendsto (T · y) atTop (𝓝 y)) (h0 : ∀ j, T j 0 = 0) {n : ℕ → ℝ}
    (hn : Tendsto n atTop (𝓝 y)) (hnp : ∀ j, 0 < σ.sign * n j) (hnT : ∀ j, σ.sign * n j < σ.sign * T j y)
    (hlo : ∀ j, ∀ m ∈ lo σ y (w.atSide σ), σ.sign * T j m.1 ≤ σ.sign * n j)
    (hav : ∀ᵐ c ∂chordal k w, y ∉ c.realTrace) {W : ℕ → Word} (hWo : ∀ j, (W j).ordered)
    (hW : ∀ j, ∃ S : Set ℝ, S.Finite ∧ ∀ q ∉ S, (W j).heights k q = (mvW (T j) w).heights k q +
      if σ.sign * n j ≤ σ.sign * q ∧ σ.sign * q < σ.sign * T j y then σ.sign * lam k * β else 0) :
    Cp k w T (fun j => chordal k (W j)) fun _ c c' => c' = c := by
  have hhi : ∀ (S : ℝ ≃o ℝ), ∀ m ∈ hi σ y (w.atSide σ), σ.sign * S y ≤ σ.sign * S m.1 := fun S m hm => by
    have := (List.mem_filter.1 hm).2
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at this
    exact (sign_mv σ y m.1).2 this
  set w' := Gw σ y β w (OrderIso.refl ℝ) y y with hw'
  set v : ℕ → Word := fun j => Gw σ y β w (T j) (n j) (T j y) with hv
  have hwo' : w'.ordered := Gw_ordered hw.1 rfl hy.le le_rfl
    (fun m hm => (of_decide_eq_true (List.mem_filter.1 hm).2 : σ.sign * m.1 < σ.sign * y).le)
    (hhi (OrderIso.refl ℝ))
  have hvo : ∀ j, (v j).ordered := fun j => Gw_ordered hw.1 (h0 j) (hnp j).le (hnT j).le (hlo j) (hhi (T j))
  have hmr : mvW (OrderIso.refl ℝ) w = w := mvW_id w
  have hc' : ∀ s r, w'.cum s r = w.cum s r := fun s r => by
    rw [hw', Gw_cum, hmr, sub_self, ite_self, add_zero]
  have hchw : chordal k w' = chordal k w := N14_1.chordal_eq_of_cum hk.1 hwo' hw.1 fun s r _ => hc' s r
  have hchv : ∀ j, chordal k (W j) = chordal k (v j) := fun j => by
    obtain ⟨S1, hS1, h1⟩ := hW j
    obtain ⟨S2, hS2, h2⟩ := Gw_heights (k := k) (β := β) (y := y) hw.1 (h0 j) (hnp j) (hnT j).le (hvo j)
    refine N14_1.chordal_eq_of_cum hk.1 (hWo j) (hvo j) (cum_of_heights hk.1 (hWo j) (hvo j)
      (hS1.union hS2) fun q hq => ?_)
    simp only [mem_union, not_or] at hq
    rw [h1 q hq.1, h2 q hq.2]
  have hwr : w'.ready := N5_2Fin.ready_of_cum hwo' fun s => by rw [hc']; exact cum_of_ready hw s
  have hvr : ∀ j, (v j).ready := fun j => N5_2Fin.ready_of_cum (hvo j) fun s => by
    rw [hv, Gw_cum]
    have h1 := cum_of_ready ((mvW_ready (h0 j) hw.1).2 hw) s
    have h2 : ¬ |n j| ≤ 0 := fun h => by
      rw [abs_nonpos_iff] at h
      have := hnp j
      rw [h, mul_zero] at this
      exact lt_irrefl _ this
    have h3 : ¬ |T j y| ≤ 0 := fun h => by
      rw [abs_nonpos_iff] at h
      have := (hnp j).trans (hnT j)
      rw [h, mul_zero] at this
      exact lt_irrefl _ this
    rw [ite_eq_right h2, ite_eq_right h3, sub_self, ite_self, add_zero]
    exact h1
  have hy0 : y ≠ 0 := by rintro rfl; simp at hy
  have hn0 : ∀ j, n j ≠ 0 := fun j e => by have := hnp j; rw [e, mul_zero] at this; exact lt_irrefl _ this
  have hTz : ∀ j z, T j z = 0 ↔ z = 0 := fun j z =>
    ⟨fun h => (T j).injective (h.trans (h0 j).symm), fun h => by rw [h, h0 j]⟩
  have hpw : ∀ s i, position w' s i = pl id y y ((lb σ y β w s).getD i (.inl 0, 0)).1 := fun s i =>
    Gw_position rfl y y s i
  have hpv : ∀ j s i, position (v j) s i = pl (T j) (n j) (T j y) ((lb σ y β w s).getD i (.inl 0, 0)).1 :=
    fun j s i => Gw_position (h0 j) _ _ s i
  have hM : Moving w' v := by
    refine ⟨hwr, hvr, fun j s => ?_, fun j s i => ?_, fun s i => ?_⟩
    · rw [hw', hv, Gw_side, Gw_side, List.map_map, List.map_map]
      rfl
    · rw [hpw, hpv]
      rcases ((lb σ y β w s).getD i (.inl 0, 0)).1 with m | (_ | _)
      · exact (hTz j m).symm
      · exact iff_of_false hy0 (hn0 j)
      · exact iff_of_false hy0 ((hTz j y).not.2 hy0)
    · simp only [hpw, hpv]
      rcases ((lb σ y β w s).getD i (.inl 0, 0)).1 with m | (_ | _)
      · exact hT m
      · exact hn
      · exact hT y
  -- only the point `y` is split
  have hsp : ∀ {x : ℝ} {s : Side} {i : ℕ}, position w' s i = x → x ≠ y → ∀ j, position (v j) s i = T j x :=
    fun {x s i} h1 h2 j => by
      rw [hpw] at h1
      rw [hpv]
      revert h1
      rcases ((lb σ y β w s).getD i (.inl 0, 0)).1 with m | (_ | _) <;> intro h1
      · exact congrArg (T j) h1
      · exact absurd h1.symm h2
      · exact absurd h1.symm h2
  have hA : AllowedSplits k w' v := by
    rintro x ⟨-, s, i, j, h1, h2, m, h3⟩
    have hx : x = y := by
      by_contra hx
      exact h3 ((hsp h1 hx m).trans (hsp h2 hx m).symm)
    rw [hx, hchw]
    exact hav
  obtain ⟨J, hJ, hJl⟩ := shift_coupling hk hM hA
  have hfp : ∀ j p, 0 < fac w' (v j) p := fun j =>
    fac_pos hwo' (hvo j) (hM.2.2.2.1 j)
  refine ⟨J, fun _ j => Bad w' (v j), fun _ _ => True, fun j => ⟨(hJ j).1.trans hchw, (hJ j).2.trans
    (hchv j).symm⟩, fun _ => hJl, fun _ => .of_forall fun _ => trivial, ?_⟩
  filter_upwards [hav] with c hc ns hns c' _ hB
  have h1 : ∀ᶠ i in atTop, c' i = c.map (dilation (fac w' (v (ns i)) c.finish)) :=
    (hB 0).mono fun i hi => not_not.1 hi
  constructor
  · intro hf
    refine ⟨fun i => ⟨fac w' (v (ns i)) c.finish, (hfp _ _).le⟩, fun i => hfp _ _,
      (fac_tendsto hM.2.2.2.2 c.finish).comp hns, h1, fun x hx he => .of_forall fun i => ?_⟩
    show T (ns i) x = fac w' (v (ns i)) c.finish * x
    rcases eq_or_ne x 0 with rfl | hx0
    · rw [h0, mul_zero]
    have hxy : x ≠ y := by
      rintro rfl
      exact hc (by show realPt x ∈ c.trace; rw [← he]; exact N7_3Fin.finish_mem c)
    obtain ⟨s, hs⟩ := (breaks_spot hx).resolve_left hx0
    obtain ⟨b, hb⟩ := mem_spots.1 hs
    obtain ⟨i', hi', e⟩ := List.mem_iff_getElem.1 (lb_mem (σ := σ) (y := y) (β := β).2 hb)
    have h2 : position w' s i' = x := by
      rw [hpw, List.getD_eq_getElem _ _ hi', e]
      rfl
    have h3 := fac_mul (v := v (ns i)) hwo' (by rw [h2]; exact hx0) fun j hj =>
      (hsp (hj.trans h2) hxy _).trans (hsp h2 hxy _).symm
    rw [h2, hsp h2 hxy, ← he] at h3
    exact h3
  · intro hf
    have h2 : ∀ᶠ i in atTop, c' i = c := by
      filter_upwards [h1] with i hi
      rw [hi, hf, fac_pole, show dilation 1 = id from funext dilation_one, N1_1.map_id]
    exact ⟨tendsto_const_nhds.congr' (h2.mono fun i hi => hi.symm), h2⟩

end IGBlueprint.Lib.N8_4Fin
