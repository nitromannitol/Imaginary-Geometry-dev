import IGBlueprint.Lib.N31_7FinTr

/-!
# Node 31.7: a point of one ray which the other ray does not reach

`sim_of_once`: a point which is visited once is far from the other times. `pick`: if two rays do not meet before their exits
from the larger disc, one of them has, before its merger with the other one and outside the smaller disc, a point visited once
which is not on the other ray (Baire: two lifts of one ray, and two rays before their merger, have no common arc).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N31_7Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N31_2Fin (dy)
open IGBlueprint.Lib.N31_6Fin (Hub no_run turn)
open IGBlueprint.Lib.N29_1 (ProperLine)

variable {x y : ℝ → ℂ} {z w : ℂ}

theorem sim_of_once (hx : Ridge x z) {s : ℝ} (hz : x s ≠ z) (h : ∀ r, r ≠ s → x r ≠ x s) : Sim x s := by
  intro N hN hcl
  obtain ⟨V, hVN, hVo, hsV⟩ := _root_.mem_nhds_iff.1 hN
  have h1 : IsClosed (tr x z) := tr_closed hx
  -- the times far away
  have hd : 0 < dist (x s) z / 2 := by have := dist_pos.2 hz; positivity
  obtain ⟨A, hA⟩ := eventually_atBot.1 (hx.bot.eventually (Metric.closedBall_mem_nhds z hd))
  have h2 : ∀ᶠ r in atTop, ‖x s‖ + 1 ≤ ‖x r‖ := (tendsto_norm_cobounded_atTop.comp hx.top).eventually_ge_atTop _
  obtain ⟨B, hB⟩ := eventually_atTop.1 h2
  have hc : IsClosed (closedBall z (dist (x s) z / 2) ∪ {p : ℂ | ‖x s‖ + 1 ≤ ‖p‖} ∪ x '' (Icc A B \ V)) :=
    (isClosed_closedBall.union (isClosed_le continuous_const continuous_norm)).union
      ((isCompact_Icc.diff hVo).image hx.cont).isClosed
  have hsub : x '' Nᶜ ⊆ closedBall z (dist (x s) z / 2) ∪ {p : ℂ | ‖x s‖ + 1 ≤ ‖p‖} ∪ x '' (Icc A B \ V) := by
    rintro _ ⟨r, hr, rfl⟩
    rcases le_total r A with h3 | h3
    · exact Or.inl (Or.inl (hA r h3))
    rcases le_total B r with h4 | h4
    · exact Or.inl (Or.inr (hB r h4))
    · exact Or.inr ⟨r, ⟨⟨h3, h4⟩, fun h5 => hr (hVN h5)⟩, rfl⟩
  rcases closure_minimal hsub hc hcl with (h3 | h3) | ⟨r, ⟨-, hr⟩, he⟩
  · rw [mem_closedBall] at h3; linarith
  · have h4 : ‖x s‖ + 1 ≤ ‖x s‖ := h3
    linarith
  · exact h r (fun h => hr (h ▸ hsV)) he

/-- In an interval there is a time off countably many closed sets without interior. -/
theorem exists_off {ι : Type} [Countable ι] {N : ι → Set ℝ} (hN : ∀ i, IsClosed (N i)) {a b : ℝ} (hab : a < b)
    (h : ∀ i p q, a < p → p < q → q < b → ¬ Icc p q ⊆ N i) : ∃ t ∈ Ioo a b, ∀ i, t ∉ N i := by
  have hd : Dense (⋂ i, (N i ∩ Icc ((3 * a + b) / 4) ((a + 3 * b) / 4))ᶜ) := by
    refine dense_iInter_of_isOpen (fun i => ((hN i).inter isClosed_Icc).isOpen_compl) fun i => ?_
    rw [← interior_eq_empty_iff_dense_compl, eq_empty_iff_forall_notMem]
    intro r hr
    obtain ⟨ε, hε, hs⟩ := Metric.isOpen_iff.1 isOpen_interior r hr
    have hs' : Icc (r - ε / 2) (r + ε / 2) ⊆ N i ∩ Icc ((3 * a + b) / 4) ((a + 3 * b) / 4) := fun q hq =>
      interior_subset (hs (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hq.1, hq.2]))
    have h1 := (hs' ⟨le_rfl, by linarith⟩).2.1
    have h2 := (hs' ⟨by linarith, le_rfl⟩).2.2
    exact h i _ _ (by linarith) (by linarith) (by linarith) (hs'.trans inter_subset_left)
  obtain ⟨t, ht, htI⟩ := hd.exists_mem_open isOpen_Ioo
    (nonempty_Ioo.2 (show (3 * a + b) / 4 < (a + 3 * b) / 4 by linarith))
  refine ⟨t, ⟨by linarith [htI.1], by linarith [htI.2]⟩, fun i hi => ?_⟩
  exact mem_iInter.1 ht i ⟨hi, Ioo_subset_Icc_self htI⟩

variable {E : ℂ → PlaneRay} {M : ℂ → ℝ → ℂ}

/-- The part of a path before its exit from a disc has an interval of times outside a smaller disc. -/
theorem exists_interval (hx : Ridge x z) {o : ℂ} {r R : ℝ} (hz : z ∈ ball o r) (hR : r < R) :
    ∃ a b, a < b ∧ ∀ t ∈ Ioo a b, x t ∉ closedBall o r ∧ ∀ q < t, x q ∈ ball o R := by
  have hc : Continuous fun t => dist (x t) o := hx.cont.dist continuous_const
  let A := {t | R ≤ dist (x t) o}
  have hAc : IsClosed A := isClosed_le continuous_const hc
  have hAn : A.Nonempty := by
    have h2 : ∀ᶠ t in atTop, ‖o‖ + R ≤ ‖x t‖ := (tendsto_norm_cobounded_atTop.comp hx.top).eventually_ge_atTop _
    obtain ⟨t, ht⟩ := h2.exists
    refine ⟨t, ?_⟩
    have h3 := norm_sub_norm_le (x t) o
    show R ≤ dist (x t) o
    rw [dist_eq_norm]; linarith
  have hAb : BddBelow A := by
    obtain ⟨B, hB⟩ := eventually_atBot.1 (hx.bot.eventually (isOpen_ball.mem_nhds hz))
    refine ⟨B, fun t ht => ?_⟩
    by_contra hcon
    have h1 : dist (x t) o < r := hB t (not_le.1 hcon).le
    have h2 : R ≤ dist (x t) o := ht
    linarith
  set T := sInf A with hT
  have hTA : R ≤ dist (x T) o := hAc.csInf_mem hAn hAb
  have hlt : ∀ q < T, dist (x q) o < R := fun q hq => by
    by_contra hcon
    exact absurd (csInf_le hAb (show q ∈ A from not_lt.1 hcon)) (not_le.2 hq)
  obtain ⟨ε, hε, h1⟩ := Metric.eventually_nhds_iff.1 ((hc.tendsto T).eventually (lt_mem_nhds (hR.trans_le hTA)))
  refine ⟨T - ε, T, by linarith, fun t ht => ⟨fun h2 => ?_, fun q hq => hlt q (hq.trans ht.2)⟩⟩
  have h3 : r < dist (x t) o := h1 (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])
  exact absurd (mem_closedBall.1 h2) (not_le.2 h3)

/-- If the first ray leaves the larger disc before it merges with the second one. -/
theorem pick_one (W : Wld E M) {i j : ℂ} (hi : i ∈ dy) (hj : j ∈ dy) (hij : i ≠ j) {o : ℂ} {r R : ℝ} (hio : i ∈ ball o r)
    (hjo : j ∈ ball o r) (hR : r < R)
    (h : ∀ s t, Mat (pos (E i) i) (pos (E j) j) s t → ¬ ∀ q < s, pos (E i) i q ∈ ball o R) :
    ∃ t, Sim (pos (E i) i) t ∧ pos (E i) i t ∉ closedBall o r ∧ pos (E i) i t ∉ tr (pos (E j) j) j := by
  have Hi := W.hub i hi
  have Hj := W.hub j hj
  have hx := Hi.nice.ridge i
  obtain ⟨a, b, hab, hI⟩ := exists_interval hx hio hR
  obtain ⟨β, hβc, hβ⟩ := exists_log hx.cont (W.off i hi j hj hij)
  let N : ℤ × Bool → Set ℝ := fun m => if m.2 then β ⁻¹' range (line (E j) m.1) else
    if m.1 = 0 then ∅ else line (E i) 0 ⁻¹' range (line (E i) m.1)
  have hcl : ∀ {e : PlaneRay}, Nice e → ∀ m, IsClosed (range (line e m)) := fun he m => by
    have h1 := (properLine he m).sides
    rw [← isOpen_compl_iff, ← h1.2.2.2.1]
    exact h1.1.union h1.2.1
  obtain ⟨t, ht, htN⟩ := exists_off (N := N) (fun m => by
    simp only [N]
    split_ifs
    · exact (hcl Hj.nice _).preimage hβc
    · exact isClosed_empty
    · exact (hcl Hi.nice _).preimage (properLine Hi.nice 0).cont) hab (fun m p q hp hpq hq hsub => by
    simp only [N] at hsub
    split_ifs at hsub with h1 h2
    · obtain ⟨t, ht, s, hs, hco⟩ := exists_run (z := j) (properLine Hj.nice m.1) hβc (fun t => by rw [hβ]; exact hx.arc t) hpq
        (image_subset_iff.2 hsub)
      have h3 := prj_eq (z := j) hs
      rw [prj_line Hj.nice, hβ] at h3 hco
      have hcr := W.cr j hj i hi
      have h4 := mat_of_rule (Hj.nice.ridge j) hx hcr (hco.resolve_right (hcr s t h3).norev)
      exact h t s h4.symm (hI t ⟨hp.trans_le ht.1, ht.2.trans_lt hq⟩).2
    · exact hsub ⟨le_rfl, hpq.le⟩
    · exact no_run Hi (Ne.symm h2) hpq (image_subset_iff.2 hsub))
  have hout := (hI t ht).1
  refine ⟨t, sim_of_once hx (fun he => hout (by rw [he]; exact ball_subset_closedBall hio)) (fun q hq he => ?_), hout, ?_⟩
  · -- another time of the same point is another lift
    have h1 : Complex.exp (line (E i) 0 q) = Complex.exp (line (E i) 0 t) := by
      have h2 := congrFun (prj_line Hi.nice 0 i) q
      have h3 := congrFun (prj_line Hi.nice 0 i) t
      exact add_right_cancel (b := i) (h2.trans (he.trans h3.symm))
    obtain ⟨n, hn⟩ := N31_6Fin.exists_turn h1.symm
    have h2 : line (E i) 0 t = line (E i) n q := by rw [hn, ← N31_6Fin.line_turn, zero_add]
    by_cases h0 : n = 0
    · rw [h0] at h2; exact hq ((properLine Hi.nice 0).inj h2.symm)
    · refine htN (n, false) ?_
      simp only [N, h0, ite_false, Bool.false_eq_true]
      exact ⟨q, h2.symm⟩
  · rintro (he | ⟨q, hq⟩)
    · exact hout (he ▸ ball_subset_closedBall hjo)
    · have h1 : Complex.exp (β t) = Complex.exp (line (E j) 0 q) := by
        have h2 := congrFun hβ t
        have h3 := congrFun (prj_line Hj.nice 0 j) q
        exact add_right_cancel (b := j) (h2.trans (hq.symm.trans h3.symm))
      obtain ⟨n, hn⟩ := N31_6Fin.exists_turn h1
      refine htN (n, true) ?_
      simp only [N, ite_true]
      exact ⟨q, by rw [hn, ← N31_6Fin.line_turn, zero_add]⟩

/-- **The point.** -/
theorem pick (W : Wld E M) {i j : ℂ} (hi : i ∈ dy) (hj : j ∈ dy) {o : ℂ} {r R : ℝ} (hio : i ∈ ball o r)
    (hjo : j ∈ ball o r) (hR : r < R) (h : ¬ (pst (pos (E i) i) i o R ∩ pst (pos (E j) j) j o R).Nonempty) :
    (∃ t, Sim (pos (E i) i) t ∧ pos (E i) i t ∉ closedBall o r ∧ pos (E i) i t ∉ tr (pos (E j) j) j) ∨
      ∃ t, Sim (pos (E j) j) t ∧ pos (E j) j t ∉ closedBall o r ∧ pos (E j) j t ∉ tr (pos (E i) i) i := by
  have hij : i ≠ j := fun he => h (by subst he; exact meets_self)
  have Hi := (W.hub i hi).nice.ridge i
  have Hj := (W.hub j hj).nice.ridge j
  by_cases hc : ∀ s t, Mat (pos (E i) i) (pos (E j) j) s t → ¬ ∀ q < s, pos (E i) i q ∈ ball o R
  · exact Or.inl (pick_one W hi hj hij hio hjo hR hc)
  · refine Or.inr (pick_one W hj hi hij.symm hjo hio hR fun s' t' hm' hs' => ?_)
    push Not at hc
    obtain ⟨s₀, t₀, hm, hs₀⟩ := hc
    refine h ?_
    rcases le_total t₀ s' with h1 | h1
    · exact ⟨pos (E i) i s₀, mem_insert_of_mem _ ⟨s₀, hs₀, rfl⟩,
        mem_insert_of_mem _ ⟨t₀, fun q hq => hs' q (hq.trans_le h1), hm.pos.symm⟩⟩
    · obtain ⟨t₁, ht₁, h2, -⟩ := hm'.later h1
      obtain rfl := mat_unique Hi h2 hm.symm
      exact ⟨pos (E j) j s', mem_insert_of_mem _ ⟨t', fun q hq => hs₀ q (hq.trans_le ht₁), hm'.pos.symm⟩,
        mem_insert_of_mem _ ⟨s', hs', rfl⟩⟩

end IGBlueprint.Lib.N31_7Fin
