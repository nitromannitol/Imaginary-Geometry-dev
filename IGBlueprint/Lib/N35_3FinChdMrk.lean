import IGBlueprint.Lib.N35_3FinChdOpn

/-!
# Node 35.3: the marks of the opening with the pole at `e`
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N35_3

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N24_1Fin

variable {K : ℝ} {w : Word} {v : ℂ} {e R x : ℝ}

theorem cis_turn_one35 : cis fullTurn = 1 := by
  unfold cis fullTurn
  push_cast
  exact Complex.exp_two_pi_mul_I

theorem cis_add_turn35 (y : ℝ) : cis (y + fullTurn) = cis y := by
  have h : cis (y + fullTurn) = cis y * cis fullTurn := by
    unfold cis
    rw [← Complex.exp_add]
    congr 1; push_cast; ring
  rw [h, cis_turn_one35, mul_one]

/-- Every mark of the circle word is over infinity or over a mark of the word. -/
theorem index_mark35 (hv : v ∈ H) (i : (w.circular K v).Idx) :
    cis ((w.circular K v).v i) = 1 ∨ ∃ y ∈ w.marks, cis ((w.circular K v).v i) = halfChart v (y:ℝ) := by
  have hm : (w.circular K v).data.get i ∈ (w.circular K v).data := List.get_mem _ _
  have hz : (0:ℝ) ∈ w.marks := (N7_1H.mem_marks w 0).2 (Or.inl rfl)
  show cis ((w.circular K v).data.get i).1 = 1 ∨ ∃ y ∈ w.marks, cis ((w.circular K v).data.get i).1 = _
  generalize (w.circular K v).data.get i = d at hm
  rw [circ_data] at hm
  rcases List.mem_append.1 hm with hm | hm
  · rcases List.mem_append.1 hm with hm | hm
    · obtain ⟨m, h1, rfl⟩ := List.mem_map.1 hm
      refine Or.inr ⟨m.1, ?_, cis_loc35 hv m.1⟩
      rcases List.mem_cons.1 h1 with rfl | h1
      · exact hz
      · exact (N7_1H.mem_marks w _).2 (Or.inr (Or.inr ⟨m, h1, rfl⟩))
    · rw [List.mem_singleton.1 hm]
      exact Or.inl cis_turn_one35
  · obtain ⟨m, h1, rfl⟩ := List.mem_map.1 hm
    refine Or.inr ⟨m.1, ?_, (cis_add_turn35 _).trans (cis_loc35 hv m.1)⟩
    rcases List.mem_cons.1 (List.mem_reverse.1 h1) with rfl | h1
    · exact hz
    · exact (N7_1H.mem_marks w _).2 (Or.inr (Or.inl ⟨m, h1, rfl⟩))

/-- Every mark of the word is a mark of the circle word. -/
theorem mark_index35 (hv : v ∈ H) {y : ℝ} (hy : y ∈ w.marks) :
    ∃ i : (w.circular K v).Idx, cis ((w.circular K v).v i) = halfChart v (y:ℝ) := by
  have key : ∀ d ∈ (w.circular K v).data, ∃ i : (w.circular K v).Idx, (w.circular K v).v i = d.1 := fun d hd => by
    obtain ⟨i, hi⟩ := List.mem_iff_get.1 hd
    exact ⟨i, by show ((w.circular K v).data.get i).1 = _; rw [hi]⟩
  have hR : ∀ m ∈ ((0,0) :: w.right : Marks), ∃ i : (w.circular K v).Idx,
      cis ((w.circular K v).v i) = halfChart v (m.1:ℝ) := fun m hm => by
    obtain ⟨i, hi⟩ := key (loc v m.1, m.2, 0) (by
      rw [circ_data]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2 ⟨m, hm, rfl⟩)))
    exact ⟨i, by rw [hi]; exact cis_loc35 hv m.1⟩
  rcases (N7_1H.mem_marks w y).1 hy with rfl | ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩
  · exact hR (0,0) (List.mem_cons_self ..)
  · obtain ⟨i, hi⟩ := key (loc v m.1 + fullTurn, m.2, 0) (by
      rw [circ_data]
      exact List.mem_append_right _ (List.mem_map.2 ⟨m, List.mem_reverse.2 (List.mem_cons_of_mem _ hm), rfl⟩))
    exact ⟨i, by rw [hi]; exact (cis_add_turn35 _).trans (cis_loc35 hv m.1)⟩
  · exact hR m (List.mem_cons_of_mem _ hm)

theorem halfChart_ne_one35 (hv : v ∈ H) (y : ℝ) : halfChart v (y:ℝ) ≠ 1 := fun h => by
  unfold halfChart at h
  rw [div_eq_one_iff_eq (ofReal_sub_star_ne35 hv y)] at h
  exact sub_conj_ne hv (by linear_combination -h)

theorem halfChart_inj35 (hv : v ∈ H) {y y' : ℝ} (h : halfChart v (y:ℝ) = halfChart v (y':ℝ)) : y = y' := by
  unfold halfChart at h
  rw [div_eq_div_iff (ofReal_sub_star_ne35 hv y) (ofReal_sub_star_ne35 hv y')] at h
  have h1 : ((y:ℂ) - y')*(v - star v) = 0 := by linear_combination h
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exact Complex.ofReal_injective (sub_eq_zero.1 h2)
  · exact absurd h2 (sub_conj_ne hv)

/-- No mark lies at the pole. -/
theorem marks_ne_pole35 (hv : v ∈ H) (he : 0 < e) (hem : e ∉ w.marks) (i : (opn35 K w v e R x).a.Idx) :
    cis ((opn35 K w v e R x).a.v i) ≠ (opn35 K w v e R x).poleImage := by
  rw [pole35 hv he]
  rcases index_mark35 (K := K) hv i with h | ⟨y, hy, h⟩
  · intro h1
    exact halfChart_ne_one35 hv e (h1.symm.trans h)
  · intro h1
    exact hem (halfChart_inj35 hv (h.symm.trans h1) ▸ hy)

/-- The place of a mark of the opening. -/
theorem location35 (hv : v ∈ H) (he : 0 < e) (hz : 0 < (pt35 e v).im) (i : (opn35 K w v e R x).a.Idx) {y : ℝ}
    (hy : y ≠ e) (h : cis ((opn35 K w v e R x).a.v i) = halfChart v (y:ℝ)) :
    (opn35 K w v e R x).location i = e*y/(e-y) := by
  have h1 : e - y ≠ 0 := sub_ne_zero.2 hy.symm
  have h2 : e + e*y/(e-y) = e^2/(e-y) := by field_simp; ring
  have h3 : e + e*y/(e-y) ≠ 0 := by rw [h2]; exact div_ne_zero (pow_ne_zero 2 he.ne') h1
  have h4 : e*(e*y/(e-y))/(e + e*y/(e-y)) = y := by rw [h2]; field_simp
  have h5 := chart35 (K := K) (w := w) (R := R) (x := x) hv he hz (y := ((e*y/(e-y) : ℝ):ℂ))
    (by rw [Complex.ofReal_im]) (by exact_mod_cast h3)
  have h6 : (e:ℂ)*((e*y/(e-y) : ℝ):ℂ)/((e:ℂ)+((e*y/(e-y) : ℝ):ℂ)) = (y:ℂ) := by
    have := congrArg (fun t : ℝ => (t:ℂ)) h4
    push_cast at this ⊢
    exact this
  rw [h6, ← h] at h5
  show ((opn35 K w v e R x).inv (cis ((opn35 K w v e R x).a.v i))).re = _
  rw [← h5, inv_f (o := opn35 K w v e R x) hz (by rw [Complex.ofReal_im]), Complex.ofReal_re]

theorem location_pole35 (hv : v ∈ H) (he : 0 < e) (hz : 0 < (pt35 e v).im) (i : (opn35 K w v e R x).a.Idx)
    (h : cis ((opn35 K w v e R x).a.v i) = 1) : (opn35 K w v e R x).location i = -e := by
  have h5 := chart_pole35 (K := K) (w := w) (R := R) (x := x) hv he
  show ((opn35 K w v e R x).inv (cis ((opn35 K w v e R x).a.v i))).re = _
  rw [h, ← h5, inv_f (o := opn35 K w v e R x) hz (by simp)]
  simp

/-- A mark of the word of an opening is `0` or the place of a mark. -/
theorem word_mark35 {o : Opening} {y : ℝ} (hy : y ∈ o.word.marks) : y = 0 ∨ ∃ i, o.location i = y := by
  rcases (N7_1H.mem_marks _ y).1 hy with h | ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩
  · exact Or.inl h
  · unfold Opening.word at hm
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hm
    exact Or.inr ⟨i, rfl⟩
  · unfold Opening.word at hm
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hm
    exact Or.inr ⟨i, rfl⟩

/-- **The marks correspond**, away from the pole. -/
theorem marks_iff35 (hv : v ∈ H) (he : 0 < e) (hem : e ∉ w.marks) (hg : Geo (opn35 K w v e R x)) {y : ℝ}
    (hy : -e < y) : e*y/(e+y) ∈ w.marks ↔ y ∈ (opn35 K w v e R x).word.marks := by
  have hz : 0 < (pt35 e v).im := hg.z_pos
  have h1 : e + y ≠ 0 := by linarith
  have h2 : e - e*y/(e+y) = e^2/(e+y) := by field_simp; ring
  have h3 : e*(e*y/(e+y))/(e - e*y/(e+y)) = y := by rw [h2]; field_simp
  constructor
  · intro h
    obtain ⟨i, hi⟩ := mark_index35 (K := K) hv h
    have h4 := location35 (R := R) (x := x) hv he hz i (fun h' => hem (h' ▸ h)) hi
    rw [h3] at h4
    exact h4 ▸ mem_marks hg i
  · intro h
    rcases word_mark35 h with rfl | ⟨i, hi⟩
    · rw [mul_zero, zero_div]
      exact (N7_1H.mem_marks w 0).2 (Or.inl rfl)
    · rcases index_mark35 (K := K) hv i with h4 | ⟨y', hy', h4⟩
      · rw [location_pole35 hv he hz i h4] at hi
        linarith
      · have hne : y' ≠ e := fun h' => hem (h' ▸ hy')
        rw [location35 hv he hz i hne h4] at hi
        have h5 : e - y' ≠ 0 := sub_ne_zero.2 hne.symm
        have h6 : e*y/(e+y) = y' := by
          rw [div_eq_iff h1, ← hi]
          field_simp
          ring
        rwa [h6]

end IGBlueprint.Lib.N35_3
