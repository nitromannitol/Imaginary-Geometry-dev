import IGBlueprint.Lib.N39_2FinQ

/-!
# Node 39.2: a bounded component around the origin is the pocket of a cell

`KT z f g T`: the two rays up to time `T` with their seed `z`. `cell_of_bounded`: if the origin is in a bounded component of
the complement of `KT z f g T`, and the rays up to a time `T' > T` stay outside the closed unit disc, then this
component is the pocket of a cell which is closed before time `T`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open InteractingSLE.WangWu (jordanIn jordanOut)

namespace IGBlueprint.Lib.N39_2Fin

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_2 IGBlueprint.Lib.N29_5Fin
open IGBlueprint.Lib.N29_8Geo (il il_mem lt_il il_lt il_mono)

variable {f g : ℝ → ℂ} {s₀ s₁ t₀ t₁ : ℝ} {z : ℂ}

/-- The two rays up to time `T`. -/
def KT (z : ℂ) (f g : ℝ → ℂ) (T : ℝ) : Set ℂ :=
  insert z ((fun s => Complex.exp (f s) + z) '' Iic T) ∪ insert z ((fun s => Complex.exp (g s) + z) '' Iic T)

/-- The two whole rays. -/
def KA (z : ℂ) (f g : ℝ → ℂ) : Set ℂ :=
  insert z (range (fun s => Complex.exp (f s) + z) ∪ range fun t => Complex.exp (g t) + z)

theorem KT_sub (T : ℝ) : KT z f g T ⊆ KA z f g := by
  rintro v ((h | ⟨s, -, rfl⟩) | (h | ⟨s, -, rfl⟩))
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨s, rfl⟩)
  · exact Or.inl h
  · exact Or.inr (Or.inr ⟨s, rfl⟩)

/-- A line has no interior. -/
theorem dense_line (hf : ProperLine f) (n : ℤ) : Dense (range (deck n ∘ f))ᶜ := by
  have h := properLine_deck hf n
  rw [← h.sides'.2.2.2.1]
  intro w
  by_cases hw : w ∈ range (deck n ∘ f)
  · exact closure_mono subset_union_left (h.sides'.2.2.2.2.2.2.2.2 hw).1
  · rw [h.sides'.2.2.2.1]; exact subset_closure hw

theorem closed_line' (hf : ProperLine f) (n : ℤ) : IsClosed (range (deck n ∘ f)) := by
  have h := properLine_deck hf n
  rw [← isOpen_compl_iff, ← h.sides'.2.2.2.1]
  exact h.sides'.1.union h.sides'.2.1

/-- Every open set has a point off the two rays. -/
theorem exists_free (hf : ProperLine f) (hg : ProperLine g) {U : Set ℂ} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ c ∈ U, c ∉ KA z f g := by
  set V : Set ℂ := (fun w => Complex.exp w + z) ⁻¹' U with hV
  have hVo : IsOpen V := hU.preimage (Complex.continuous_exp.add continuous_const)
  have hVn : V.Nonempty := by
    obtain ⟨u, hu⟩ := hne
    have hd : Dense ({z}ᶜ : Set ℂ) := dense_compl_singleton z
    obtain ⟨v, hv, hvz⟩ := hd.inter_open_nonempty U hU ⟨u, hu⟩
    refine ⟨Complex.log (v - z), ?_⟩
    rw [hV, mem_preimage, Complex.exp_log (sub_ne_zero.2 hvz), sub_add_cancel]; exact hv
  have hd : Dense (⋂ n : ℤ, (range (deck n ∘ f))ᶜ ∩ (range (deck n ∘ g))ᶜ) :=
    dense_iInter_of_isOpen (fun n => (closed_line' hf n).isOpen_compl.inter (closed_line' hg n).isOpen_compl)
      fun n => (dense_line hf n).inter_of_isOpen_right (dense_line hg n) (closed_line' hg n).isOpen_compl
  obtain ⟨w, hwV, hw⟩ := hd.inter_open_nonempty V hVo hVn
  rw [mem_iInter] at hw
  refine ⟨_, hwV, ?_⟩
  rintro (h | ⟨s, h⟩ | ⟨s, h⟩)
  · exact Complex.exp_ne_zero w (add_eq_right.1 h)
  · obtain ⟨n, hn⟩ := exp_eq_deck (add_right_cancel h).symm
    exact (hw n).1 ⟨s, hn.symm⟩
  · obtain ⟨n, hn⟩ := exp_eq_deck (add_right_cancel h).symm
    exact (hw n).2 ⟨s, hn.symm⟩

theorem Em_contAt {w : ℂ} (hw : w ∈ Diam) : ContinuousAt (Em z) w :=
  (Complex.continuous_exp.continuousAt.comp (continuousOn_unpk.continuousAt (isOpen_Diam.mem_nhds hw))).add
    continuousAt_const

theorem Em_closure {R : Set ℂ} {w : ℂ} (hw : pk w ∈ closure R) : Complex.exp w + z ∈ closure (Em z '' R) := by
  rw [← Em_pk]
  exact mem_closure_image (Em_contAt (pk_mem w)) hw

section
variable (D : Duo f g)
include D

/-- The cell on the other side of the two lines. -/
theorem farCell : Cell g (deck 1 ∘ f) 0 1 0 1 where
  s0 := le_rfl
  slt := one_pos
  s1 := le_rfl
  t0 := le_rfl
  tlt := one_pos
  t1 := le_rfl
  opening := by rw [lineArc_zero, lineArc_zero]
  closing := by rw [lineArc_one, lineArc_one]
  free s hs t ht he := by
    have h2 := mem_Ioo_of_Diam ht (he ▸ lineArc_mem hs)
    rw [lineArc_mid hs, lineArc_mid h2] at he
    exact D.far _ _ (pk_injective he)

theorem farCell_eq (C : Cell g (deck 1 ∘ f) s₀ s₁ t₀ t₁) : s₀ = 0 ∧ s₁ = 1 ∧ t₀ = 0 ∧ t₁ = 1 := by
  have key : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, lineArc g s = lineArc (deck 1 ∘ f) t → s ∉ Ioo (0 : ℝ) 1 :=
    fun s _ t ht he hs' => (farCell D).free s hs' t ht he
  have key' : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, lineArc g s = lineArc (deck 1 ∘ f) t → t ∉ Ioo (0 : ℝ) 1 :=
    fun s hs t ht he ht' => key s hs t ht he (mem_Ioo_of_Diam hs (he ▸ lineArc_mem ht'))
  have a0 := key _ C.s0I _ C.t0I C.opening
  have a1 := key _ C.s1I _ C.t1I C.closing
  have b0 := key' _ C.s0I _ C.t0I C.opening
  have b1 := key' _ C.s1I _ C.t1I C.closing
  have e : ∀ {x : ℝ}, x ∈ Icc (0 : ℝ) 1 → x ∉ Ioo (0 : ℝ) 1 → x = 0 ∨ x = 1 := fun hx h => by
    rcases Icc_cases hx with h' | h' | h'
    · exact Or.inl h'
    · exact Or.inr h'
    · exact absurd h' h
  have := C.slt
  have := C.tlt
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases e C.s0I a0 with h | h <;> linarith [C.s1]
  · rcases e C.s1I a1 with h | h <;> linarith [C.s0]
  · rcases e C.t0I b0 with h | h <;> linarith [C.t1]
  · rcases e C.t1I b1 with h | h <;> linarith [C.t0]

/-- The other side of the two rays. -/
def Q2 (z : ℂ) (f g : ℝ → ℂ) : Set ℂ := Qs z g (deck 1 ∘ f) 0 1 0 1

theorem Q2_pre : IsPreconnected (Q2 z f g) :=
  (InteractingSLE.WangWu.isPreconnected_jordanIn ((farCell D).jordan D.pg D.p1)).image _ fun _ hw =>
    (Em_contAt ((farCell D).inside_Diam hw)).continuousWithinAt

theorem Q2_off : Disjoint (Q2 z f g) (KA z f g) := by
  rw [Set.disjoint_left]
  rintro _ ⟨u, hu, rfl⟩ hv'
  obtain ⟨w, hw, rfl⟩ := (farCell D).inside_gap D.pg D.p1 D.b2 hu
  rw [Em_pk] at hv'
  have hw1 : w ∈ Gap f (deck 1 ∘ f) := ⟨D.b1.2 hw.1, hw.2⟩
  have h3 := (bijOn_gap D.pf D.bb).mapsTo hw1
  rcases hv' with h | ⟨s, h⟩ | ⟨s, h⟩
  · exact h3 (Or.inl (add_eq_right.1 h))
  · exact h3 (Or.inr ⟨_, ⟨s, rfl⟩, add_right_cancel h⟩)
  · obtain ⟨n, hn⟩ := exp_eq_deck (add_right_cancel h).symm
    rcases lt_trichotomy n 0 with h4 | h4 | h4
    · -- `w` would be below `f`
      have h5 := (side_deck D.pf 1 n (g s)).1
      have h6 : w ∉ upSet (deck (1 + n) ∘ f) := by
        rw [hn]; exact fun h => D.b2.down D.pg s (h5.1 h)
      have h7 := below_deck D.pf D.bb (show 1 + n ≤ 0 by omega)
      rw [deck_zero_comp] at h7
      exact h6 (h7.2 hw1.1)
    · rw [h4] at hn
      have : w = g s := by rw [hn]; simp [deck]
      exact (range_notMem_sides D.pg s).1 (this ▸ hw.1)
    · have h5 := (side_deck D.pf 0 n (g s)).2
      rw [zero_add, deck_zero_comp, ← hn] at h5
      exact D.b1.up D.pg s (h5.1 ((below_deck D.pf D.bb (show (1 : ℤ) ≤ n from h4)).1 hw.2))

theorem Q2_f (s : ℝ) : Complex.exp (f s) + z ∈ closure (Q2 z f g) := by
  rw [← N29_5Fin.exp_deck 1 (f s)]
  refine Em_closure ((farCell D).loop_closure D.pg D.p1 (Or.inr ⟨il s, ⟨(il_mem s).1.le, (il_mem s).2.le⟩, ?_⟩))
  rw [lineArc_mid (il_mem s), lt_il]; rfl

theorem Q2_g (s : ℝ) : Complex.exp (g s) + z ∈ closure (Q2 z f g) := by
  refine Em_closure ((farCell D).loop_closure D.pg D.p1 (Or.inl ⟨il s, ⟨(il_mem s).1.le, (il_mem s).2.le⟩, ?_⟩))
  rw [lineArc_mid (il_mem s), lt_il]

theorem Q2_unbounded : ¬ IsBounded (Q2 z f g) := by
  intro hb
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 hb
  have h1 : (1 : ℂ) ∈ closure (jordanIn (loop g (deck 1 ∘ f) 0 1 0 1)) :=
    (farCell D).loop_closure D.pg D.p1 (Or.inl ⟨1, ⟨zero_le_one, le_rfl⟩, lineArc_one⟩)
  have h2 : (𝓝[jordanIn (loop g (deck 1 ∘ f) 0 1 0 1)] (1 : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 h1
  have h3 := tendsto_unpk_one.mono_left (nhdsWithin_mono 1 (farCell D).inside_Diam)
  obtain ⟨u, hu, hu'⟩ := ((h3.eventually (eventually_gt_atTop (M + ‖z‖))).and self_mem_nhdsWithin).exists
  have h4 := hM _ ⟨u, hu', rfl⟩
  have h5 : ‖Complex.exp (unpk u)‖ ≤ M + ‖z‖ := by
    calc _ = ‖Em z u - z‖ := by rw [Em, add_sub_cancel_right]
      _ ≤ ‖Em z u‖ + ‖z‖ := norm_sub_le _ _
      _ ≤ _ := by gcongr
  rw [Complex.norm_exp] at h5
  linarith [Real.add_one_le_exp (unpk u).re]

/-- Two parts of the complement which are joined through a point of one ray. -/
theorem leak {K S : Set ℂ} (hK : K ⊆ KA z f g) (hS : IsPreconnected S) (hS' : Disjoint S (KA z f g)) {P c : ℂ}
    (hP : P ∉ K) (h1 : P ∈ closure S) (h2 : P ∈ closure (Q2 z f g)) (hc : c ∈ S) :
    ¬ IsBounded (connectedComponentIn Kᶜ c) := by
  have a1 : IsPreconnected (insert P S) := hS.subset_closure (subset_insert _ _) (insert_subset h1 subset_closure)
  have a2 : IsPreconnected (insert P (Q2 z f g)) :=
    (Q2_pre D).subset_closure (subset_insert _ _) (insert_subset h2 subset_closure)
  have a3 := a1.union P (mem_insert _ _) (mem_insert _ _) a2
  intro hb
  refine Q2_unbounded (z := z) D (hb.subset ?_)
  refine Subset.trans ?_ (a3.subset_connectedComponentIn (Or.inl (Or.inr hc)) ?_)
  · exact (subset_insert _ _).trans subset_union_right
  · rintro v ((h | h) | (h | h))
    · exact h ▸ hP
    · exact fun h' => Set.disjoint_left.1 hS' h (hK h')
    · exact h ▸ hP
    · exact fun h' => Set.disjoint_left.1 (Q2_off D) h (hK h')

end
end IGBlueprint.Lib.N39_2Fin
