import IGBlueprint.Lib.N48_4FinSeq
import IGBlueprint.Lib.N48_4FinSht

/-!
# Node 48.4: times of a wall at which it is on no other sheet

`exists_free`: in each time interval there is a time at which the first ray is on no other sheet of itself and on no sheet of the second ray.
`sheet_pt`: near such a point no other sheet of the closed gap is present. `loc_cell`: near a point of the open boundary arc of a lens the gap is
in this lens.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Function Metric

namespace IGBlueprint.Lib.N48_4Fin

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_2 IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N31_6Fin IGBlueprint.Lib.N32_1Fin
open IGBlueprint.Lib.N29_5Fin hiding exists_incident cell_of_incident Below.refl Gap
open IGBlueprint.Lib.N48_1Fin (near_line near_time lt_between)
open InteractingSLE.WangWu (jordanIn jordanOut)

variable {k : ℝ} {e e' : ℂ → PlaneRay} {S : Set ℂ} {v : ℂ}

/-- **A time at which the ray is on no other sheet.** -/
theorem exists_free (W : World k e e' S) (hv : v ∈ S) {x₁ x₂ : ℝ} (hx : x₁ < x₂) : ∃ s ∈ Icc x₁ x₂,
    (∀ j : ℤ, j ≠ 0 → line (e v) 0 s ∉ range (line (e v) j)) ∧ ∀ j : ℤ, line (e v) 0 s ∉ range (line (e' v) j) := by
  by_contra hn
  push Not at hn
  have nL := W.nL v hv
  have nR := W.nR v hv
  have hc0 := (properLine nL 0).cont
  let F : {j : ℤ // j ≠ 0} ⊕ ℤ → ℝ → ℂ := Sum.elim (fun j => line (e v) j) fun j => line (e' v) j
  have hF : ∀ i, ProperLine (F i) := by rintro (j | j); exacts [properLine nL _, properLine nR _]
  have hno : ∀ i, ∀ p q : ℝ, p < q → ¬ line (e v) 0 '' Icc p q ⊆ range (F i) := by
    rintro (j | j) p q hpq h
    · exact no_run (W.hub hv) j.2.symm hpq h
    · exact W.sw.noRun hv hv _ hc0 (prj_line nL 0 v) j p q hpq h
  have : Nonempty (Icc x₁ x₂) := ⟨⟨x₁, left_mem_Icc.2 hx.le⟩⟩
  obtain ⟨i, x₀, hx₀⟩ := nonempty_interior_of_iUnion_of_closed (f := fun i => {s : Icc x₁ x₂ | line (e v) 0 s ∈ range (F i)})
    (fun i => (N29_9Fin.line_embedding (hF i)).isClosed_range.preimage (hc0.comp continuous_subtype_val)) (by
      refine eq_univ_of_forall fun s => ?_
      by_cases h : ∀ j : ℤ, j ≠ 0 → line (e v) 0 s ∉ range (line (e v) j)
      · obtain ⟨j, hj⟩ := hn s s.2 h
        exact mem_iUnion.2 ⟨.inr j, hj⟩
      · push Not at h
        obtain ⟨j, hj, h⟩ := h
        exact mem_iUnion.2 ⟨.inl ⟨j, hj⟩, h⟩)
  obtain ⟨U, hU, hUE⟩ := isOpen_induced_iff.1 (isOpen_interior (s := {s : Icc x₁ x₂ | line (e v) 0 s ∈ range (F i)}))
  have h0 : x₀.1 ∈ U := by have : x₀ ∈ Subtype.val ⁻¹' U := hUE ▸ hx₀; exact this
  obtain ⟨ε, hε, hB⟩ := Metric.isOpen_iff.1 hU _ h0
  have key : ∀ x ∈ Icc x₁ x₂, |x - x₀.1| < ε → line (e v) 0 x ∈ range (F i) := fun x hx hxe => by
    have h1 : (⟨x, hx⟩ : Icc x₁ x₂) ∈ interior {s : Icc x₁ x₂ | line (e v) 0 s ∈ range (F i)} :=
      hUE ▸ (hB (by rwa [mem_ball, Real.dist_eq]) : x ∈ U)
    exact (interior_subset h1 : (⟨x, hx⟩ : Icc x₁ x₂) ∈ {s : Icc x₁ x₂ | line (e v) 0 s ∈ range (F i)})
  rcases lt_or_ge x₀.1 x₂ with h2 | h2
  · refine hno i x₀ (min x₂ (x₀ + ε / 2)) (lt_min h2 (by linarith)) (image_subset_iff.2 fun x hx =>
      key x ⟨x₀.2.1.trans hx.1, hx.2.trans (min_le_left _ _)⟩ ?_)
    have := hx.2.trans (min_le_right _ _)
    rw [abs_lt]; constructor <;> linarith [hx.1]
  · have h3 : x₁ < x₀.1 := hx.trans_le h2
    refine hno i (max x₁ (x₀ - ε / 2)) x₀ (max_lt h3 (by linarith)) (image_subset_iff.2 fun x hx =>
      key x ⟨(le_max_left _ _).trans hx.1, hx.2.trans x₀.2.2⟩ ?_)
    have := (le_max_right _ _).trans hx.1
    rw [abs_lt]; constructor <;> linarith [hx.2]

variable {a c : Passage} {l : Lens} {s₀ s₁ t₀ t₁ : ℝ}

/-- **A point of the first wall which is on no other sheet is far from the other sheets of the closed gap.** -/
theorem sheet_pt (H : Str a c) {s : ℝ} (ha : a.pos s ∉ range (deck 1 ∘ a.pos)) (hc : a.pos s ∉ range (deck (-1) ∘ c.pos)) :
    ∃ N, IsOpen N ∧ a.pos s ∈ N ∧ ∀ w, w ∉ downSet a.pos → w ∉ upSet c.pos → ∀ j : ℤ, deck j w ∈ N → j = 0 := by
  obtain ⟨la, lc, h1, h2, -, -⟩ := H
  have la1 := properLine_deck la 1
  have lc1 := properLine_deck lc (-1)
  have haa : Below a.pos (deck 1 ∘ a.pos) := h1.trans h2
  have hcc : Below c.pos (deck 1 ∘ c.pos) := h2.trans (N29_9Fin.below_shift la lc h1 1)
  have hca : Below (deck (-1) ∘ c.pos) a.pos := by
    have := N29_9Fin.below_shift lc la1 h2 (-1)
    rwa [← comp_assoc, show deck (-1) ∘ deck 1 = id by funext z; simp [deck], id_comp] at this
  refine ⟨downSet (deck 1 ∘ a.pos) ∩ upSet (deck (-1) ∘ c.pos), ?_, ⟨?_, ?_⟩, ?_⟩
  · exact la1.sides'.2.1.inter lc1.sides'.1
  · by_contra hn
    exact ha (mem_range_of_notMem la1 (haa.down la s) hn)
  · by_contra hn
    exact hc (mem_range_of_notMem lc1 hn (hca.up la s))
  · rintro w hw1 hw2 j ⟨h3, h4⟩
    rcases lt_trichotomy j 0 with hj | hj | hj
    · exfalso
      have h5 := (N48_1Fin.below_all lc hcc (show j ≤ -1 by omega)).2 h4
      have h6 := (side_deck lc 0 j w).1
      rw [zero_add, deck_zero_comp] at h6
      exact hw2 (h6.1 h5)
    · exact hj
    · exfalso
      have h5 := (N48_1Fin.below_all la haa (show 1 ≤ j by omega)).1 h3
      have h6 := (side_deck la 0 j w).2
      rw [zero_add, deck_zero_comp] at h6
      exact hw1 (h6.1 h5)

/-- **Near the boundary arc of a lens the gap is in the lens.** -/
theorem loc_cell (H : Str a c) (hC : Cof a c l s₀ s₁ t₀ t₁) {s : ℝ} (hs : Real.sigmoid s ∈ Ioo s₀ s₁) :
    ∃ N, IsOpen N ∧ a.pos s ∈ N ∧ ∀ w ∈ N, w ∈ upSet a.pos ∩ downSet c.pos → w ∈ points l.dom := by
  have hoff : a.pos s ∉ range c.pos := by
    rintro ⟨x, e⟩
    refine hC.cell.free _ hs (Real.sigmoid x) ⟨(sig_mem x).1.le, (sig_mem x).2.le⟩ ?_
    rw [arc_sig, arc_sig, e]
  have hdn : a.pos s ∈ downSet c.pos := by
    by_contra hn
    exact hoff (mem_range_of_notMem H.lc (H.h1.down H.la s) hn)
  obtain ⟨η, hη, hη'⟩ := Metric.continuousAt_iff.1 (continuous_sigmoid.continuousAt (x := s)) _
    (show (0:ℝ) < min (Real.sigmoid s - s₀) (s₁ - Real.sigmoid s) from lt_min (by linarith [hs.1]) (by linarith [hs.2]))
  have hsig : ∀ s', |s' - s| < η → Real.sigmoid s' ∈ Ioo s₀ s₁ := fun s' h => by
    have h1 := hη' (by rwa [Real.dist_eq])
    rw [Real.dist_eq, abs_lt] at h1
    have h2 := min_le_left (Real.sigmoid s - s₀) (s₁ - Real.sigmoid s)
    have h3 := min_le_right (Real.sigmoid s - s₀) (s₁ - Real.sigmoid s)
    constructor <;> linarith [h1.1, h1.2]
  obtain ⟨ρ, hρ, hρ'⟩ := near_line H.la (t := s) hη
  obtain ⟨ε, hε, hB⟩ := Metric.isOpen_iff.1 H.lc.sides'.2.1 _ hdn
  refine ⟨ball (a.pos s) (min ρ ε), isOpen_ball, mem_ball_self (lt_min hρ hε), fun w hw hwG => ?_⟩
  -- the first point off the upper side on the segment
  set γ : ℝ → ℂ := fun t => w + t * (a.pos s - w) with hγ
  have cγ : Continuous γ := by fun_prop
  have hγB : ∀ t ∈ Icc (0:ℝ) 1, γ t ∈ ball (a.pos s) (min ρ ε) := fun t ht => by
    have h1 : γ t - a.pos s = ((1 - t : ℝ) : ℂ) * (w - a.pos s) := by simp only [hγ]; push_cast; ring
    rw [mem_ball, dist_eq_norm] at hw ⊢
    rw [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.2])]
    nlinarith [norm_nonneg (w - a.pos s), ht.1]
  set K : Set ℝ := Icc 0 1 ∩ γ ⁻¹' (upSet a.pos)ᶜ with hK
  have hKc : IsCompact K := isCompact_Icc.inter_right (H.la.sides'.1.isClosed_compl.preimage cγ)
  obtain ⟨m, hm, hmin⟩ := hKc.exists_isLeast ⟨1, ⟨zero_le_one, le_rfl⟩, by
    show γ 1 ∈ (upSet a.pos)ᶜ
    have : γ 1 = a.pos s := by simp [hγ]
    rw [this]; exact (range_notMem_sides H.la s).1⟩
  have hin : ∀ t ∈ Ico 0 m, γ t ∈ upSet a.pos := fun t ht => by
    by_contra hn
    exact absurd (hmin ⟨⟨ht.1, ht.2.le.trans hm.1.2⟩, hn⟩) (not_le.2 ht.2)
  have hγ0 : γ 0 = w := by simp [hγ]
  have hm0 : 0 < m := lt_of_le_of_ne hm.1.1 fun h => hm.2 (by rw [← h, hγ0]; exact hwG.1)
  have hcl : γ m ∈ closure (γ '' Ico 0 m) := by
    have : m ∈ closure (Ico 0 m) := by rw [closure_Ico hm0.ne]; exact right_mem_Icc.2 hm0.le
    exact image_closure_subset_closure_image cγ ⟨m, this, rfl⟩
  have hsubU : γ '' Ico 0 m ⊆ upSet a.pos ∩ downSet c.pos := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨hin t ht, hB (ball_subset_ball (min_le_right _ _) (hγB t ⟨ht.1, ht.2.le.trans hm.1.2⟩))⟩
  obtain ⟨s', hs'⟩ : γ m ∈ range a.pos :=
    mem_range_of_notMem H.la hm.2 ((mem_closure_upSet H.la).1 (closure_mono (hsubU.trans inter_subset_left) hcl))
  have hs'm : Real.sigmoid s' ∈ Ioo s₀ s₁ := by
    refine hsig s' (hρ' s' ?_)
    rw [hs']; exact ball_subset_ball (min_le_left _ _) (hγB m hm.1)
  -- the cell of `w`
  obtain ⟨σ₀, σ₁, τ₀, τ₁, Z, hZ, -⟩ := N29_5Fin.exists_cell H.la H.lc H.h1 hwG
  have h1 : γ '' Ico 0 m ⊆ pk ⁻¹' jordanIn (loop a.pos c.pos σ₀ σ₁ τ₀ τ₁) := by
    rw [← Z.comp_eq H.la H.lc H.h1 hZ]
    exact (isPreconnected_Ico.image _ cγ.continuousOn).subset_connectedComponentIn ⟨0, ⟨le_rfl, hm0⟩, hγ0⟩ hsubU
  have h2 : lineArc a.pos (Real.sigmoid s') ∈ closure (jordanIn (loop a.pos c.pos σ₀ σ₁ τ₀ τ₁)) := by
    rw [arc_sig, hs']
    exact continuous_pk.closure_preimage_subset _ (closure_mono h1 hcl)
  have h3 : lineArc a.pos (Real.sigmoid s') ∈ closure (jordanIn (loop a.pos c.pos s₀ s₁ t₀ t₁)) :=
    InteractingSLE.WangWu.mem_closure_jordanIn (H.jor hC.cell) (.inl ⟨_, Ioo_subset_Icc_self hs'm, rfl⟩)
  obtain ⟨rfl, rfl, rfl, rfl⟩ := H.meet_cell Z hC.cell h2 h3 (by
    rintro ⟨-, x, hx, ex⟩
    exact hC.cell.free _ hs'm x hx ex.symm)
  rw [hC.dom_eq H]; exact hZ

end IGBlueprint.Lib.N48_4Fin
