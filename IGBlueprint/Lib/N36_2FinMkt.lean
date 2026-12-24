import IGBlueprint.Lib.N36_2FinMks

/-!
# Node 36.2, step `BlockStep`: the clauses about the marks

`at_later`, `at_iff`: the times of the coordinates of a mark. `mark_once`, `mark_order`, `mark_uniq`, `mark_dense`, `mark_times`:
the clauses 3 to 6 of `BlockStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N36_2Fin

open IGBlueprint IGBlueprint.Lib.N34_5Fin

local notation "I" => unitInterval

variable {k : ℝ} {u : ℂ} {q : ℕ → ℂ} {L R : ℕ → Ray} {c : Contour} {i m n : ℕ} {l : Lens} {g : I → I} {y y' : ℂ}

/-- The traversal of the disk of the mark `i`. -/
abbrev tvl (c : Contour) (q : ℕ → ℂ) (i : ℕ) (l : Lens) : Curve := l.traversalOf (q i) (c.side (q i) .right)

theorem at_mem (h : At l (q i) (q m) y) (K : Lnk (tvl c q i l) (l.chartAt (q i)) (fw c (q i)) (vis l (q i)) g) :
    q m ∈ points (l.window (q i)) := by
  have h1 := K.bij.mapsTo (half_mem.2 h.1)
  rw [h.2] at h1
  obtain ⟨w, hw, e⟩ := h1
  rwa [← OnePoint.coe_injective e]

theorem um_mem (h : c.through (q i) ≤ c.through (q m)) : um c (q i) (q m) ∈ I := (usr_mem (sub_nonneg.2 h)).1

/-- **The time of the coordinate of a mark.** -/
theorem at_iff (hS : Sites q u) (G : Geo k q L R c) (hl : l.atWalls k (wls (L i) (R i)) .right)
    (K : Lnk (tvl c q i l) (l.chartAt (q i)) (fw c (q i)) (vis l (q i)) g) (h : At l (q i) (q m) y) (s : I) :
    (s : ℝ) ∈ (tvl c q i l).times (pt y) ↔ (g s : ℝ) = um c (q i) (q m) := by
  rw [← fw_iff G (later hS G hl (at_mem h K)) (g s), ← h.2, ← K.run_iff (half_mem.2 h.1) s]
  exact ⟨fun h => h.2, fun h => ⟨s.2, h⟩⟩

theorem at_time (hS : Sites q u) (G : Geo k q L R c) (hl : l.atWalls k (wls (L i) (R i)) .right)
    (K : Lnk (tvl c q i l) (l.chartAt (q i)) (fw c (q i)) (vis l (q i)) g) (h : At l (q i) (q m) y) :
    ∃ s : I, (tvl c q i l).times (pt y) = {(s : ℝ)} ∧ (g s : ℝ) = um c (q i) (q m) := by
  have hlt := later hS G hl (at_mem h K)
  obtain ⟨s, hs, -⟩ := K.hit (half_mem.2 h.1) (u := ⟨_, um_mem hlt.le⟩) (((fw_iff G hlt ⟨_, um_mem hlt.le⟩).2 rfl).trans h.2.symm)
  have hs' : (g s : ℝ) = um c (q i) (q m) := congrArg Subtype.val hs
  refine ⟨s, Set.eq_singleton_iff_unique_mem.2 ⟨(at_iff hS G hl K h s).2 hs', fun t ht => ?_⟩, hs'⟩
  have h1 := (at_iff hS G hl K h ⟨t, ht.1⟩).1 ht
  exact congrArg Subtype.val (K.mono.injective (Subtype.ext (h1.trans hs'.symm)))

theorem mark_once (hS : Sites q u) (G : Geo k q L R c) (hl : l.atWalls k (wls (L i) (R i)) .right)
    (K : Lnk (tvl c q i l) (l.chartAt (q i)) (fw c (q i)) (vis l (q i)) g) (h : At l (q i) (q m) y) : Once (tvl c q i l) y := by
  obtain ⟨s, hs, -⟩ := at_time hS G hl K h
  exact once_of_times hs

theorem mark_uniq (K : Lnk (tvl c q i l) (l.chartAt (q i)) (fw c (q i)) (vis l (q i)) g) (h : At l (q i) (q m) y)
    (h' : At l (q i) (q m) y') : y' = y :=
  OnePoint.coe_injective (K.bij.injOn (half_mem.2 h'.1) (half_mem.2 h.1) (h'.2.trans h.2.symm))

theorem mark_order (hS : Sites q u) (G : Geo k q L R c) (hl : l.atWalls k (wls (L i) (R i)) .right)
    (K : Lnk (tvl c q i l) (l.chartAt (q i)) (fw c (q i)) (vis l (q i)) g) (h : At l (q i) (q m) y) (h' : At l (q i) (q n) y') :
    Prior (tvl c q i l) y y' ↔ c.through (q m) < c.through (q n) := by
  obtain ⟨s, hs, e⟩ := at_time hS G hl K h
  obtain ⟨s', hs', e'⟩ := at_time hS G hl K h'
  have h1 := later hS G hl (at_mem h K)
  have h2 := later hS G hl (at_mem h' K)
  unfold Prior
  rw [first_eq hs, first_eq hs']
  have h3 : (s : ℝ) < s' ↔ (g s : ℝ) < g s' := (K.mono.lt_iff_lt (a := s) (b := s')).symm
  rw [h3, e, e']
  unfold um
  rw [usr_lt_iff (sub_nonneg.2 h1.le) (sub_nonneg.2 h2.le)]
  constructor <;> intro h <;> linarith

/-- The marks are dense in the half-plane of the coordinates. -/
theorem mark_dense (hS : Sites q u) (K : Lnk (tvl c q i l) (l.chartAt (q i)) (fw c (q i)) (vis l (q i)) g)
    (hu : IsUniformization (l.chartAt (q i)) half (vis l (q i))) : H ⊆ closure {y | ∃ m, At l (q i) (q m) y} := by
  intro w hw
  refine mem_closure_iff.2 fun O hO hwO => ?_
  have h1 := open_img hu (pole_vis _) (hO.inter openH) inter_subset_right
  have h2 : IsOpen {v : ℂ | pt v ∈ l.chartAt (q i) '' (pt '' (O ∩ H))} := h1.preimage OnePoint.continuous_coe
  have h3 : {v : ℂ | pt v ∈ l.chartAt (q i) '' (pt '' (O ∩ H))}.Nonempty := by
    obtain ⟨v, -, hv⟩ := K.bij.mapsTo (half_mem.2 hw)
    exact ⟨v, by show pt v ∈ (_ : Set Sph); rw [show pt v = _ from hv]; exact ⟨_, ⟨w, ⟨hwO, hw⟩, rfl⟩, rfl⟩⟩
  obtain ⟨m, _, ⟨v, hv, rfl⟩, e⟩ := hS.dense.1.exists_mem_open h2 h3
  exact ⟨v, hv.1, m, hv.2, e⟩

/-- The times of the marks are dense. -/
theorem mark_times (G : Geo k q L R c)
    (K : Lnk (tvl c q i l) (l.chartAt (q i)) (fw c (q i)) (vis l (q i)) g) :
    unitInterval ⊆ closure {t | ∃ m y, At l (q i) (q m) y ∧ t ∈ (tvl c q i l).times (pt y)} := by
  have key : ∀ a b : I, a < b → ∃ s : I, a < s ∧ s < b ∧ ∃ m y, At l (q i) (q m) y ∧ (s : ℝ) ∈ (tvl c q i l).times (pt y) := by
    intro a b hab
    obtain ⟨s, h1, h2, h3⟩ := K.dns hab
    have h4 : IsOpen half := OnePoint.isOpenEmbedding_coe.isOpenMap _ openH
    have h5 : ∀ᶠ t : I in 𝓝 s, (tvl c q i l).run t ∈ half ∧ a < t ∧ t < b :=
      (((N36_2Fin.cont _).comp continuous_subtype_val).continuousAt.eventually_mem (h4.mem_nhds h3)).and
        ((lt_mem_nhds h1).and (gt_mem_nhds h2))
    obtain ⟨a₀, b₀, ⟨h6, h7⟩, h8⟩ := (mem_nhds_iff_exists_Ioo_subset' ⟨a, h1⟩ ⟨b, h2⟩).1 h5
    obtain ⟨b₁, h9, h10⟩ := exists_between h7
    have h11 : g s < g b₁ := K.mono h9
    have h12 : (g b₁ : ℝ) < 1 := lt_of_lt_of_le (show (g b₁ : ℝ) < g b from K.mono (h8 ⟨h6.trans h9, h10⟩).2.2) (g b).2.2
    have h13 : (g s : ℝ) < 1 := lt_trans h11 h12
    obtain ⟨m, m1, m2⟩ := time_dense G (add_lt_add_right (inv_lt h11 h12) (c.through (q i)))
    have m0 := inv_nonneg (g s).2.1 h13
    have hlt : c.through (q i) < c.through (q m) := by linarith
    have h14 : 0 ≤ c.through (q m) - c.through (q i) := by linarith
    have m3 : (g s : ℝ) < um c (q i) (q m) := by
      rw [← inv_usr h13]; exact usr_lt m0 (by linarith)
    have m4 : um c (q i) (q m) < g b₁ := by
      rw [← inv_usr h12]; exact usr_lt h14 (by linarith)
    obtain ⟨t, ⟨t1, t2⟩, t3⟩ := intermediate_value_Icc h9.le K.cont.continuousOn
      (show (⟨_, um_mem hlt.le⟩ : I) ∈ Icc (g s) (g b₁) from ⟨m3.le, m4.le⟩)
    obtain ⟨⟨y, hy, e⟩, t4, t5⟩ := h8 ⟨h6.trans_le t1, t2.trans_lt h10⟩
    have h15 : At l (q i) (q m) y := ⟨hy, by
      rw [show pt y = _ from e, K.eq, t3]; exact (fw_iff G hlt ⟨_, um_mem hlt.le⟩).2 rfl⟩
    exact ⟨t, t4, t5, m, y, h15, t.2, e.symm⟩
  have hd : Dense {s : I | ∃ m y, At l (q i) (q m) y ∧ (s : ℝ) ∈ (tvl c q i l).times (pt y)} :=
    dense_of_exists_between fun a b hab => by
      obtain ⟨s, h1, h2, h3⟩ := key a b hab
      exact ⟨s, h3, h1, h2⟩
  intro t ht
  have h1 := closure_subtype.1 (hd ⟨t, ht⟩)
  refine closure_mono ?_ h1
  rintro _ ⟨s, hs, rfl⟩
  exact hs

end IGBlueprint.Lib.N36_2Fin
