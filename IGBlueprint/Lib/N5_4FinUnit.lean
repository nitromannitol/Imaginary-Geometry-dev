import IGBlueprint.Lib.N5_4FinBase
import IGBlueprint.Lib.N14_1Cum
import IGBlueprint.Lib.N6_1Final
import IGBlueprint.Lib.Koebe
import IGBlueprint.Lib.N1_1Join
import IGBlueprint.Lib.N6_1C9M
import IGBlueprint.Lib.N19_2Geo
import IGBlueprint.Lib.N7_1Check

/-!
# Node 5.4: the landing for a cluster near `1`

`unit_land`: the landing of `base_land` keeps positive probability for every word whose marks are
clustered at `1` with total weight `r`, up to marks of any weight beyond `5 R + 1`. The far weights
are switched on by `land_reweight`; the cluster is spread by node 6.1 with one box about `1`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N5_4Fin

open IGBlueprint

/-- One box about `1`. -/
def oneBox (r : ℝ) : Boxes := ⟨1, fun _ => 1, fun _ => r⟩

theorem disjoint_ann_oneBox {ε R : ℝ} (hε : 0 < ε) :
    Disjoint (pt '' ann ε R) (oneBox (4 * ε)).union := by
  rw [Set.disjoint_left]
  rintro _ ⟨z, hz, rfl⟩ ⟨-, -, i, hi⟩
  have h1 : ‖z - ((1 : ℝ) : ℂ)‖ ≤ 4 * ε := hi
  have h2 := hz.2.2
  rw [Complex.ofReal_one] at h1
  linarith

theorem sum_split {ε M : ℝ} (hε1 : ε < 1) (hM : 2 < M) {l : Marks}
    (hl : ∀ p ∈ l, |p.1 - 1| ≤ ε ∨ M ≤ p.1) {x : ℝ} (hx : 1 + ε ≤ x) :
    (l.map fun p => if |p.1| ≤ x then p.2 else 0).sum =
      (l.map fun p => if |p.1| ≤ 2 then p.2 else 0).sum +
        ((l.filter fun p => M ≤ p.1).map fun p => if |p.1| ≤ x then p.2 else 0).sum := by
  induction l with
  | nil => simp
  | cons p l ih =>
    have ih' := ih fun q hq => hl q (List.mem_cons_of_mem _ hq)
    rcases hl p List.mem_cons_self with h | h
    · have h1 := abs_le.1 h
      have h2 : |p.1| ≤ x := abs_le.2 ⟨by linarith, by linarith⟩
      have h3 : |p.1| ≤ 2 := abs_le.2 ⟨by linarith, by linarith⟩
      have h4 : ¬ M ≤ p.1 := by linarith
      simp only [List.map_cons, List.sum_cons, h2, h3, ite_true, h4, decide_false,
        List.filter_cons, Bool.false_eq_true, ite_false, ih']
      ring
    · have h3 : ¬ |p.1| ≤ 2 := by
        rw [abs_of_pos (by linarith)]; linarith
      simp only [List.map_cons, List.sum_cons, h3, ite_false, h, decide_true, List.filter_cons,
        ite_true, ih']
      ring

theorem sum_zero {l : Marks} {x : ℝ} : ((l.map fun p : ℝ × ℝ => ((p.1, 0) : ℝ × ℝ)).map
    fun p => if |p.1| ≤ x then p.2 else 0).sum = 0 := by
  induction l with
  | nil => simp
  | cons p l ih => simpa using ih

/-- **The landing for a cluster near `1`.** -/
theorem unit_land {k r : ℝ} (hk : flowing k) (hr : r ∈ Ioo (crit k) (avoid k)) :
    ∃ ε R : ℝ, 0 < ε ∧ 8 * ε < 1 ∧ 2 ≤ R ∧ ∀ u : Word, u.ordered →
      (∀ p ∈ u.left, p.1 ≤ -(5 * R + 1)) →
      (∀ p ∈ u.right, |p.1 - 1| ≤ ε ∨ 5 * R + 1 ≤ p.1) → u.cum .right 2 = r →
      0 < chordal k u (Land (Icc (1 + 8 * ε) R) (ann ε R)) := by
  obtain ⟨ε, R, hε, hε1, hR, hbase⟩ := base_land hk hr
  refine ⟨ε, R, hε, hε1, hR, fun u hu hL hRt hcum => ?_⟩
  have hk' : ordinary k := ⟨hk.1, hk.2.le⟩
  set M : ℝ := 5 * R + 1 with hM
  have hM2 : 2 < M := by linarith
  set far : Marks := u.right.filter fun p => M ≤ p.1 with hfar
  have hfarM : ∀ p ∈ far, M ≤ p.1 := fun p hp => by simpa using (List.mem_filter.1 hp).2
  obtain ⟨⟨oL, -⟩, ⟨oR, -⟩⟩ := (N7_1K.ordered_iff u).1 hu
  -- the word `v` and its version `v₀` with zero far weights
  set v : Word := ⟨u.left, (1, r) :: far⟩ with hv
  set v₀ : Word := ⟨u.left.map fun p => (p.1, 0), (1, r) :: far.map fun p => (p.1, 0)⟩ with hv₀
  have hvo : v.ordered := by
    refine (N7_1K.ordered_iff v).2 ⟨⟨oL, fun p hp => by linarith [hL p hp]⟩, ?_, ?_⟩
    · refine List.pairwise_cons.2 ⟨fun p hp => ?_, oR.filter _⟩
      show (1 : ℝ) ≤ p.1
      linarith [hfarM p hp]
    · intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact zero_le_one
      · linarith [hfarM p hp]
  have hv₀o : v₀.ordered := by
    refine (N7_1K.ordered_iff v₀).2 ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · exact List.pairwise_map.2 oL
    · intro p hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      show q.1 ≤ 0
      linarith [hL q hq]
    · refine List.pairwise_cons.2 ⟨fun p hp => ?_, List.pairwise_map.2 (oR.filter _)⟩
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      show (1 : ℝ) ≤ q.1
      linarith [hfarM q hq]
    · intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact zero_le_one
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
        show 0 ≤ q.1
        linarith [hfarM q hq]
  have hur := N4_6.ready_of_away hu fun s p hp => by
    cases s
    · have := hL p hp
      linarith
    · rcases hRt p hp with h | h
      · have := (abs_le.1 h).1; linarith
      · linarith
  have hvr := N4_6.ready_of_away hvo fun s p hp => by
    cases s
    · have := hL p hp
      linarith
    · rcases List.mem_cons.1 hp with rfl | hp
      · exact one_ne_zero
      · linarith [hfarM p hp]
  have hv₀r := N4_6.ready_of_away hv₀o fun s p hp => by
    cases s
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      show q.1 ≠ 0
      linarith [hL q hq]
    · rcases List.mem_cons.1 hp with rfl | hp
      · exact one_ne_zero
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
        show q.1 ≠ 0
        linarith [hfarM q hq]
  have hJ : IsCompact (Icc (1 + 8 * ε) R) := isCompact_Icc
  have hJne : (Icc (1 + 8 * ε) R).Nonempty := nonempty_Icc.2 (by linarith)
  have hJ0 : (0 : ℝ) ∉ Icc (1 + 8 * ε) R := fun h => by linarith [h.1]
  -- the word `v₀` has the law of the single mark
  have hone : (N2_4.w1 1 r).ordered := N2_4.ordered_one zero_le_one
  have e0 : chordal k (Word.one .right 1 r) = chordal k v₀ := by
    refine N14_1.chordal_eq_of_cum hk.1 hone hv₀o fun s x _ => ?_
    rw [N14_1.cum_list', N14_1.cum_list']
    cases s
    · show (([] : Marks).map _).sum = ((u.left.map fun p : ℝ × ℝ => ((p.1, 0) : ℝ × ℝ)).map _).sum
      rw [sum_zero]; simp
    · show (([(1, r)] : Marks).map _).sum =
        (((1, r) :: far.map fun p : ℝ × ℝ => ((p.1, 0) : ℝ × ℝ)).map _).sum
      rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, sum_zero]; simp
  rw [e0] at hbase
  -- switch on the far weights
  have h1 : 0 < chordal k v (Land (Icc (1 + 8 * ε) R) (ann ε R)) := by
    have hl : v₀.left.length = v.left.length := by simp [hv, hv₀]
    have hr' : v₀.right.length = v.right.length := by simp [hv, hv₀]
    refine land_reweight hk' hv₀r.1 hvr.1 hl hr' ?_ ?_ (R := R) (by linarith) ?_ ?_ hJ hJne hJ0
      (isCompact_ann ε R) (fun z hz => by simpa using hz.2.1) hbase
    · intro i
      simp [hv, hv₀, Word.xL]
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [hv, hv₀, Word.xR]
      · simp [hv, hv₀, Word.xR]
    · intro i _
      have := hL _ (List.get_mem u.left (Fin.cast hl i))
      have e : v₀.xL i = (u.left.get (Fin.cast hl i)).1 := by simp [hv₀, Word.xL]
      rw [e]; exact this
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · intro hi
        exact absurd (by simp [hv, hv₀, Word.ρR]) hi
      · intro _
        have hj : (j : ℕ) < far.length := by simpa using j.2
        have := hfarM _ (List.getElem_mem hj)
        simpa [hv₀, Word.xR] using this
  -- spread the cluster
  obtain ⟨K, -, hK⟩ := IGBlueprint.Lib.Koebe.norm_ratio_sub_one_le
  have hcomp : (oneBox (4 * ε)).comparison v u (1 / 4) := by
    refine ⟨⟨fun i => ⟨?_, ?_⟩, fun i j hij => absurd (Subsingleton.elim (α := Fin 1) i j) hij⟩, by norm_num,
      le_rfl, hvr.1, hur.1, ?_, ?_, fun s => (hvr.2 s).trans (hur.2 s).symm, ?_⟩
    · show 0 < 4 * ε; linarith
    · show 4 * ε < |(1 : ℝ)|; rw [abs_one]; linarith
    · intro x hx i hi
      change |x - 1| ≤ 4 * ε at hi
      show |x - 1| ≤ 1 / 4 * (4 * ε)
      have hi' := abs_le.1 hi
      rcases (N7_1H.mem_marks _ _).1 hx with rfl | ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩
      · linarith
      · linarith [hL m hm]
      · rcases List.mem_cons.1 hm with rfl | hm
        · show |(1 : ℝ) - 1| ≤ _
          rw [sub_self, abs_zero]; linarith
        · linarith [hfarM m hm]
    · intro x hx i hi
      change |x - 1| ≤ 4 * ε at hi
      show |x - 1| ≤ 1 / 4 * (4 * ε)
      have hi' := abs_le.1 hi
      rcases (N7_1H.mem_marks _ _).1 hx with rfl | ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩
      · linarith
      · linarith [hL m hm]
      · rcases hRt m hm with h | h
        · linarith
        · linarith
    · intro s x hx hxU
      rw [N14_1.cum_list', N14_1.cum_list']
      cases s
      · rfl
      · have hx0 : 0 < x := by
          have h0 : 0 < Side.right.sign * x := hx
          simpa [Side.sign] using h0
        have hx1 : 4 * ε < |x - 1| := by
          by_contra hle
          refine hxU ⟨N19_2.realPt_mem_closure x, OnePoint.coe_ne_infty _, (0 : Fin 1), ?_⟩
          show ‖((x : ℝ) : ℂ) - ((1 : ℝ) : ℂ)‖ ≤ 4 * ε
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
          exact not_lt.1 hle
        show (((1, r) :: far).map _).sum = (u.right.map _).sum
        rcases lt_abs.1 hx1 with h | h
        · have h3 := sum_split (ε := ε) (by linarith) hM2 hRt (x := |x|)
            (by rw [abs_of_pos hx0]; linarith)
          rw [h3, List.map_cons, List.sum_cons]
          have h4 : (u.right.map fun p => if |p.1| ≤ 2 then p.2 else 0).sum = r := by
            rw [← hcum, N14_1.cum_list']; rfl
          rw [h4, abs_one, ite_eq_left (by rw [abs_of_pos hx0]; linarith)]
        · have hx3 : |x| < 1 - 4 * ε := by rw [abs_of_pos hx0]; linarith
          have hz1 : ∀ p ∈ (1, r) :: far, ¬ |p.1| ≤ |x| := by
            intro p hp hle
            rcases List.mem_cons.1 hp with rfl | hp
            · rw [abs_one] at hle; linarith
            · have := hfarM p hp
              linarith [le_abs_self p.1]
          have hz2 : ∀ p ∈ u.right, ¬ |p.1| ≤ |x| := by
            intro p hp hle
            rcases hRt p hp with h | h
            · linarith [le_abs_self p.1, (abs_le.1 h).1]
            · linarith [le_abs_self p.1]
          rw [List.map_congr_left (g := fun _ => (0 : ℝ)) fun p hp => ite_eq_right (hz1 p hp),
            List.map_congr_left (g := fun _ => (0 : ℝ)) fun p hp => ite_eq_right (hz2 p hp)]
          simp
  have hst := ((N6_1.n6_1_of_distortion k hk.1 hK).1 _ _ _ _ hcomp).1
  have hU : IsClosed (oneBox (4 * ε)).union := N6_1.isClosed_union _
  have hmt := N6_1C.measurable_through hU
  have : BorelSpace Sph := ⟨rfl⟩
  have key : ∀ y : Word, y.ready → (oneBox (4 * ε)).stopped k y (Land (Icc (1 + 8 * ε) R) (ann ε R)) =
      chordal k y (Land (Icc (1 + 8 * ε) R) (ann ε R)) := by
    intro y hy
    have h0 : ∀ᵐ c ∂(oneBox (4 * ε)).stopped k y, c.run 0 = pt 0 := by
      refine (ae_map_iff hmt.aemeasurable ((N1_1.measurable_run 0)
        (isClosed_singleton (x := pt 0)).measurableSet)).2 ?_
      filter_upwards [N4_5ZY.ae_rooted_noPole hk' hy] with c hc
      have h2 : (c.through (oneBox (4 * ε)).union).start = c.run 0 := N1_1J.part_start c 0 _
      exact h2.trans hc.1
    have hnull := nullMeasurableSet_land hJ hJne hJ0 (isCompact_ann ε R) h0
    refine (Measure.map_apply₀ hmt.aemeasurable hnull).trans ?_
    exact congrArg _ (Set.ext fun c => mem_land_through hU (disjoint_ann_oneBox hε) c)
  rw [← key v hvr.1] at h1
  rw [← key u hur.1]
  exact pos_iff_ne_zero.2 fun h0 => h1.ne' (hst h0)

end IGBlueprint.Lib.N5_4Fin
