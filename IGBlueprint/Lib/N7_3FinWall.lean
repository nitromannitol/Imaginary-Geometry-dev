import IGBlueprint.Lib.N7_3FinSeen
import IGBlueprint.Lib.N7_1Check
import IGBlueprint.Walk

/-!
# Node 7.3: walls and the word of a pass

`exists_wall`: a wall without zero steps for every piecewise constant function on the half-line.
`passWord_heights`: the boundary values of the word of a pass.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N7_3Fin

open IGBlueprint

theorem val_eq (u : Wall) (r : ℝ) :
    u.val r = u.bottom + (u.steps.map fun m => if m.1 ≤ r then m.2 else 0).sum := by
  unfold Wall.val
  congr 1
  rw [← List.sum_ofFn]
  congr 1
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp only [List.getElem_ofFn, List.getElem_map, Wall.pos, Wall.diff, List.get_eq_getElem]
  exact if_congr Iff.rfl rfl rfl

theorem prior_eq (u : Wall) (r : ℝ) :
    u.prior r = u.bottom + (u.steps.map fun m => if m.1 < r then m.2 else 0).sum := by
  unfold Wall.prior
  congr 1
  rw [← List.sum_ofFn]
  congr 1
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp only [List.getElem_ofFn, List.getElem_map, Wall.pos, Wall.diff, List.get_eq_getElem]
  exact if_congr Iff.rfl rfl rfl

theorem valid_iff (u : Wall) :
    u.valid ↔ u.steps.Pairwise (fun a b => a.1 < b.1) ∧ ∀ m ∈ u.steps, 0 < m.1 := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨List.pairwise_iff_get.2 fun i j hij => h1 hij, fun m hm => ?_⟩
    obtain ⟨i, rfl⟩ := List.get_of_mem hm
    exact h2 i
  · rintro ⟨h1, h2⟩
    exact ⟨fun i j hij => List.pairwise_iff_get.1 h1 i j hij, fun i => h2 _ (List.get_mem _ i)⟩

theorem diff_iff (u : Wall) : (∀ i, u.diff i ≠ 0) ↔ ∀ m ∈ u.steps, m.2 ≠ 0 := by
  constructor
  · intro h m hm
    obtain ⟨i, rfl⟩ := List.get_of_mem hm
    exact h i
  · exact fun h i => h _ (List.get_mem _ i)

/-- A locally constant function on an interval is constant. -/
theorem const_of_locally {g : ℝ → ℝ} {A : Set ℝ} (hA : IsPreconnected A)
    (h : ∀ y ∈ A, ∀ᶠ z in 𝓝 y, g z = g y) {x y : ℝ} (hx : x ∈ A) (hy : y ∈ A) : g x = g y := by
  have h1 : IsOpen {z | ∀ᶠ w in 𝓝 z, g w = g x} := by
    refine isOpen_iff_mem_nhds.2 fun z hz => ?_
    exact eventually_eventually_nhds.2 hz
  have h2 : A ⊆ {z | ∀ᶠ w in 𝓝 z, g w = g x} := by
    refine hA.subset_of_closure_inter_subset h1 ⟨x, hx, h x hx⟩ ?_
    rintro z ⟨hz, hzA⟩
    obtain ⟨w, hw, hw'⟩ := mem_closure_iff_nhds.1 hz _ (h z hzA)
    have h3 : g w = g x := (show ∀ᶠ v in 𝓝 w, g v = g x from hw').self_of_nhds
    have h4 : g w = g z := hw
    filter_upwards [h z hzA] with v hv
    rw [hv, ← h4, h3]
  exact ((h2 hy).self_of_nhds).symm

theorem exists_wall (J : Finset ℝ) : ∀ g : ℝ → ℝ,
    (∀ y, 0 < y → y ∉ J → ∀ᶠ z in 𝓝 y, g z = g y) →
    ∃ w : Wall, w.valid ∧ (∀ i, w.diff i ≠ 0) ∧ (∀ m ∈ w.steps, m.1 ∈ J) ∧
      ∀ r, 0 < r → r ∉ J → w.val r = g r := by
  induction J using Finset.induction_on_max with
  | empty =>
    intro g hg
    refine ⟨⟨g 1, []⟩, (valid_iff _).2 ⟨List.Pairwise.nil, by simp⟩, (diff_iff _).2 (by simp),
      by simp, fun r hr _ => ?_⟩
    rw [val_eq]
    simp only [List.map_nil, List.sum_nil, add_zero]
    exact const_of_locally (A := Ioi 0) isPreconnected_Ioi
      (fun y hy => hg y hy (by simp)) (by norm_num) hr
  | insert a J hmax ih =>
    intro g hg
    by_cases ha : 0 < a
    swap
    · -- no break on the half-line
      refine ⟨⟨g 1, []⟩, (valid_iff _).2 ⟨List.Pairwise.nil, by simp⟩, (diff_iff _).2 (by simp),
        by simp, fun r hr _ => ?_⟩
      rw [val_eq]
      simp only [List.map_nil, List.sum_nil, add_zero]
      refine const_of_locally (A := Ioi 0) isPreconnected_Ioi (fun y hy => hg y hy ?_)
        (by norm_num) hr
      intro hm
      rcases Finset.mem_insert.1 hm with rfl | hm
      · exact ha hy
      · exact ha (lt_trans hy (hmax y hm))
    obtain ⟨m, hm0, hma, hmJ⟩ : ∃ m, 0 < m ∧ m < a ∧ ∀ x ∈ J, x < m := by
      have hf : ∀ x ∈ insert 0 J, x < a := by
        intro x hx
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact ha
        · exact hmax x hx
      have h1 : (insert 0 J).sup' ⟨0, Finset.mem_insert_self _ _⟩ id < a :=
        (Finset.sup'_lt_iff _).2 hf
      obtain ⟨m, hm1, hm2⟩ := exists_between h1
      have h2 : ∀ x ∈ insert 0 J, x < m := fun x hx =>
        lt_of_le_of_lt (Finset.le_sup' id hx) hm1
      exact ⟨m, h2 0 (Finset.mem_insert_self _ _), hm2, fun x hx =>
        h2 x (Finset.mem_insert_of_mem hx)⟩
    have haJ : a ∉ J := fun h => lt_irrefl a (hmax a h)
    have hconst : ∀ x ∈ Ico m a, g x = g m := fun x hx =>
      const_of_locally isPreconnected_Ico (fun y hy => hg y (hm0.trans_le hy.1) (by
        rw [Finset.mem_insert, not_or]
        exact ⟨hy.2.ne, fun h => absurd (hmJ y h) (not_lt.2 hy.1)⟩)) hx ⟨le_rfl, hma⟩
    have htail : ∀ x, a < x → g x = g (a + 1) := fun x hx =>
      const_of_locally (A := Ioi a) isPreconnected_Ioi (fun y hy => hg y (ha.trans hy) (by
        rw [Finset.mem_insert, not_or]
        exact ⟨(show a < y from hy).ne', fun h => absurd (hmax y h) (not_lt.2 (le_of_lt hy))⟩))
        hx (show a < a + 1 by linarith)
    set g' : ℝ → ℝ := fun z => if z < a then g z else g m with hg'
    obtain ⟨w, h1, h2, h3, h4⟩ := ih g' (by
      intro y hy hyJ
      rcases lt_trichotomy y a with h | rfl | h
      · have h5 := hg y hy (by
          rw [Finset.mem_insert, not_or]
          exact ⟨h.ne, hyJ⟩)
        filter_upwards [h5, gt_mem_nhds h] with z hz hz'
        simp only [hg', hz', h, ite_true, hz]
      · filter_upwards [lt_mem_nhds hma] with z hz
        simp only [hg', lt_irrefl, ite_false]
        split_ifs with h6
        · exact hconst z ⟨le_of_lt hz, h6⟩
        · rfl
      · filter_upwards [lt_mem_nhds h] with z hz
        simp only [hg', not_lt.2 (le_of_lt hz), not_lt.2 h.le, ite_false])
    rw [valid_iff] at h1
    rw [diff_iff] at h2
    have hv1 : ∀ r, 0 < r → r ∉ insert a J → r < a → w.val r = g r := by
      intro r hr hrJ hra
      rw [Finset.mem_insert, not_or] at hrJ
      rw [h4 r hr hrJ.2]
      simp only [hg', hra, ite_true]
    have hv2 : ∀ r, a < r → w.val r = g m := by
      intro r hra
      rw [h4 r (ha.trans hra) (fun h => absurd (hmax r h) (not_lt.2 hra.le))]
      simp only [hg', not_lt.2 hra.le, ite_false]
    by_cases he : g (a + 1) = g m
    · refine ⟨w, (valid_iff _).2 h1, (diff_iff _).2 h2, fun m hm =>
        Finset.mem_insert_of_mem (h3 m hm), fun r hr hrJ => ?_⟩
      rcases lt_trichotomy r a with h | h | h
      · exact hv1 r hr hrJ h
      · exact absurd (Finset.mem_insert.2 (Or.inl h)) hrJ
      · rw [hv2 r h, htail r h, he]
    · refine ⟨⟨w.bottom, w.steps ++ [(a, g (a + 1) - g m)]⟩, (valid_iff _).2 ⟨?_, ?_⟩,
        (diff_iff _).2 ?_, ?_, fun r hr hrJ => ?_⟩
      · refine List.pairwise_append.2 ⟨h1.1, List.pairwise_singleton _ _, ?_⟩
        intro x hx y hy
        rw [List.mem_singleton] at hy
        rw [hy]
        exact hmax _ (h3 x hx)
      · intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · exact h1.2 x hx
        · rw [List.mem_singleton] at hx
          rw [hx]
          exact ha
      · intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · exact h2 x hx
        · rw [List.mem_singleton] at hx
          rw [hx]
          exact sub_ne_zero.2 he
      · intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · exact Finset.mem_insert_of_mem (h3 x hx)
        · rw [List.mem_singleton] at hx
          rw [hx]
          exact Finset.mem_insert_self _ _
      · have h5 : (⟨w.bottom, w.steps ++ [(a, g (a + 1) - g m)]⟩ : Wall).val r =
            w.val r + if a ≤ r then g (a + 1) - g m else 0 := by
          rw [val_eq, val_eq]
          simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil, add_zero]
          ring
        rw [h5]
        rcases lt_trichotomy r a with h | h | h
        · rw [hv1 r hr hrJ h]
          simp only [not_le.2 h, ite_false, add_zero]
        · exact absurd (Finset.mem_insert.2 (Or.inl h)) hrJ
        · rw [hv2 r h, htail r h]
          simp only [h.le, ite_true]
          ring

/-! ### The word of a pass -/

theorem change_steps {u : Wall} (hu : u.valid) :
    (u.change fun x => -2 + x) = ⟨-2 + u.bottom, u.steps⟩ := by
  rw [valid_iff] at hu
  unfold Wall.change
  congr 1
  refine (List.map_congr_left (g := id) fun m hm => ?_).trans (List.map_id _)
  refine Prod.ext rfl ?_
  show -2 + u.val m.1 - (-2 + u.prior m.1) = m.2
  rw [val_eq, prior_eq]
  obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hm
  have hp := hu.1
  rw [hl] at hp ⊢
  obtain ⟨-, h2, h3⟩ := List.pairwise_append.1 hp
  have h4 : ∀ x ∈ l₁, x.1 < m.1 := fun x hx => h3 x hx m (by simp)
  have h5 : ∀ x ∈ l₂, m.1 < x.1 := (List.pairwise_cons.1 h2).1
  have e1 : (l₁.map fun x => if x.1 ≤ m.1 then x.2 else 0) =
      l₁.map fun x => if x.1 < m.1 then x.2 else 0 := List.map_congr_left fun x hx => by
    simp only [(h4 x hx).le, h4 x hx, ite_true]
  have e2 : (l₂.map fun x => if x.1 ≤ m.1 then x.2 else 0) =
      l₂.map fun x => if x.1 < m.1 then x.2 else 0 := List.map_congr_left fun x hx => by
    simp only [not_le.2 (h5 x hx), not_lt.2 (h5 x hx).le, ite_false]
  simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons, e1, e2, le_refl,
    lt_irrefl, ite_true, ite_false]
  ring

theorem lam_eq (k : ℝ) : lam k = Real.pi / Real.sqrt k := rfl

/-- **The boundary values of the word of a pass.** -/
theorem passWord_heights {k : ℝ} {s : Side} {u : Wall} (hu : u.valid) {y : ℝ} (hy : y ≠ 0)
    (hs : ∀ m ∈ u.steps, m.1 ≠ |y|) :
    (0 < s.sign * y → (passWord k s u).heights k y = s.sign * lam k * (u.val |y| - 1)) ∧
      (s.sign * y < 0 → (passWord k s u).heights k y = -(s.sign * lam k * (1 + avoid k))) := by
  unfold passWord
  rw [change_steps hu, N7_1H.heights_eq, lam_eq]
  have hpos := ((valid_iff u).1 hu).2
  cases s
  · simp only [Side.sign, Side.select, ite_true, Wall.marks, neg_mul, one_mul]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h1 : y < 0 := by linarith
      have h2 : |y| = -y := abs_of_neg h1
      rw [ite_eq_left h1, val_eq, List.map_cons, List.sum_cons, List.map_map]
      have e : (u.steps.map ((fun m : ℝ × ℝ => if y < m.1 then m.2 else 0) ∘
          fun x : ℝ × ℝ => (-x.1, x.2))) = u.steps.map fun m => if m.1 ≤ |y| then m.2 else 0 := by
        refine List.map_congr_left fun m hm => ?_
        have h3 := hs m hm
        rw [h2] at h3 ⊢
        simp only [Function.comp_apply]
        refine if_congr ⟨fun h => by linarith, fun h => ?_⟩ rfl rfl
        have := lt_of_le_of_ne h h3
        linarith
      rw [e]
      simp only [h1, ite_true]
      ring
    · have h1 : ¬ y < 0 := by linarith
      have h2 : (0 : ℝ) ≤ y := not_lt.1 h1
      rw [ite_eq_right h1]
      simp [h2]
  · simp only [Side.sign, Side.select, Wall.marks, one_mul, reduceCtorEq, ite_false]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h1 : ¬ y < 0 := not_lt.2 h.le
      have h2 : |y| = y := abs_of_pos h
      rw [ite_eq_right h1, val_eq, List.map_cons, List.sum_cons, List.map_map]
      have e : (u.steps.map ((fun m : ℝ × ℝ => if m.1 ≤ y then m.2 else 0) ∘
          fun x : ℝ × ℝ => (1 * x.1, x.2))) = u.steps.map fun m => if m.1 ≤ |y| then m.2 else 0 := by
        rw [h2]
        refine List.map_congr_left fun m hm => ?_
        simp only [Function.comp_apply, one_mul]
      simp only [one_mul] at e
      rw [e]
      simp only [h.le, ite_true]
      ring
    · rw [ite_eq_left h]
      simp [h]

theorem hgt_begin {k : ℝ} {s : Side} {u : Wall} (hu : u.valid) :
    Hgt k s u id ((passWord k s u).heights k) := by
  refine ⟨insert 0 ((u.steps.map Prod.fst).toFinset ∪ (u.steps.map fun m => -m.1).toFinset : Set ℝ),
    (Set.Finite.union (Finset.finite_toSet _) (Finset.finite_toSet _)).insert 0, fun y hy => ?_⟩
  rw [mem_insert_iff, mem_union, not_or, not_or] at hy
  obtain ⟨hy0, hy1, hy2⟩ := hy
  have hy' : ∀ m ∈ u.steps, m.1 ≠ |y| := by
    intro m hm e
    rcases abs_choice y with h | h
    · exact hy1 (by simpa using ⟨m.2, by rw [← h, ← e]; exact hm⟩)
    · refine hy2 (by simpa using ⟨m.1, ⟨m.2, hm⟩, by rw [e, h, neg_neg]⟩)
  obtain ⟨h1, h2⟩ := passWord_heights (k := k) (s := s) hu hy0 hy'
  refine ⟨fun h => h2 (mem_opp.1 h), fun h => ?_, fun h hn => absurd (mem_opp.2 h) hn⟩
  have h3 : 0 < s.sign * y := by
    rcases lt_trichotomy (s.sign * y) 0 with h4 | h4 | h4
    · exact absurd (mem_opp.2 h4) h
    · exact absurd ((mul_eq_zero.1 h4).resolve_left (sign_ne s)) hy0
    · exact h4
  have h5 : near s id y := by
    have h6 : ∀ᶠ x in 𝓝 y, 0 < s.sign * x :=
      (continuous_const.mul continuous_id).continuousAt.eventually (lt_mem_nhds h3)
    exact h6.mono fun x hx => ⟨x, hx, rfl⟩
  rw [h1 h3]
  unfold seen
  rw [ite_eq_left h5]
  congr 3

end IGBlueprint.Lib.N7_3Fin
