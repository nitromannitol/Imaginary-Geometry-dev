import IGBlueprint.Lib.N42_3FinChord
import InteractingSLE.Spec.LightConeAllQ.Main
import InteractingSLE.Frozen.Spec.exists_isStagedHistory

/-!
# Node 42.3: the light cone from a root, and the extra programs

`cone_step`: `SchedStep` and the light-cone theorem of the first paper for every prescribed set of times give `ConeStep`.
`extra_step`: the extra programs stay on the chord. The field there is only almost everywhere measurable by assumption; it is
measurable because the first piece of a staged history has a measurable field (`measurable_of_histories`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N42_3Fin

open IGBlueprint IGBlueprint.Lib.N40_1Fin

variable {k K : ℝ} {w : Word} {ℓ : ℝ}

/-! ### Absolute times -/

/-- The absolute times of durations. -/
def absT : ℝ≥0 → List (ℝ × ℝ≥0) → List (ℝ × ℝ≥0)
  | _, [] => []
  | s, (θ, t) :: l => (θ, s + t) :: absT (s + t) l

theorem durs_absT (l : List (ℝ × ℝ≥0)) : ∀ s, durs s (absT s l) = l := by
  induction l with
  | nil => exact fun _ => rfl
  | cons i l ih =>
    intro s
    obtain ⟨θ, t⟩ := i
    show (θ, s + t - s) :: durs (s + t) (absT (s + t) l) = _
    rw [ih, add_tsub_cancel_left]

theorem absT_lt (l : List (ℝ × ℝ≥0)) : ∀ s, (∀ i ∈ l, 0 < i.2) → (∀ i ∈ absT s l, s < i.2) ∧
    (absT s l).Pairwise fun p q => p.2 < q.2 := by
  induction l with
  | nil => exact fun _ _ => ⟨by simp [absT], List.Pairwise.nil⟩
  | cons i l ih =>
    intro s h
    obtain ⟨θ, t⟩ := i
    have ht : s < s + t := lt_add_of_pos_right s (h _ List.mem_cons_self)
    obtain ⟨h1, h2⟩ := ih (s + t) fun i hi => h i (List.mem_cons_of_mem _ hi)
    refine ⟨fun i hi => ?_, List.pairwise_cons.2 ⟨h1, h2⟩⟩
    rcases List.mem_cons.1 hi with rfl | hi
    · exact ht
    · exact ht.trans (h1 i hi)

theorem absT_fst (l : List (ℝ × ℝ≥0)) : ∀ s, ∀ i ∈ absT s l, ∃ j ∈ l, j.1 = i.1 := by
  induction l with
  | nil => exact fun _ i hi => absurd hi (by simp [absT])
  | cons j l ih =>
    intro s i hi
    obtain ⟨θ, t⟩ := j
    rcases List.mem_cons.1 hi with rfl | hi
    · exact ⟨_, List.mem_cons_self, rfl⟩
    · obtain ⟨j, hj, e⟩ := ih _ i hi
      exact ⟨j, List.mem_cons_of_mem _ hj, e⟩

theorem absT_ne {l : List (ℝ × ℝ≥0)} (h : l ≠ []) (s : ℝ≥0) : absT s l ≠ [] := by
  cases l with
  | nil => exact absurd rfl h
  | cons i l => exact List.cons_ne_nil _ _

/-- A program with a cut at time zero has no interior tip. -/
theorem al_pos (l : List (ℝ × ℝ≥0)) : ∀ c, Al k c (cs l) → ∀ i ∈ l, 0 < i.2 := by
  induction l with
  | nil => exact fun _ _ i hi => absurd hi (by simp)
  | cons j l ih =>
    intro c h i hi
    rcases List.mem_cons.1 hi with rfl | hi
    · have h1 : (0 : ℝ≥0∞) < (i.2 : ℝ≥0∞) := h.1.2.1
      exact_mod_cast h1
    · exact ih _ h.2 i hi

/-! ### The set of times -/

theorem ratT_dense : Dense ratT := by
  refine dense_iff_inter_open.2 fun U hU hne => ?_
  obtain ⟨x, hx⟩ := hne
  have hU' : IsOpen (Real.toNNReal ⁻¹' U) := hU.preimage continuous_real_toNNReal
  have h1 : ∃ y ∈ Real.toNNReal ⁻¹' U, 0 < y := by
    have h2 : (Real.toNNReal ⁻¹' U) ∈ 𝓝 (x : ℝ) := hU'.mem_nhds (by simpa using hx)
    obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 h2
    refine ⟨x + ε / 2, hb ?_, by positivity⟩
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]
    linarith
  obtain ⟨y, hy, hy0⟩ := h1
  obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open (hU'.inter isOpen_Ioi) ⟨y, hy, hy0⟩
  exact ⟨(q : ℝ).toNNReal, hq.1, Real.toNNReal_pos.2 hq.2, q, Real.coe_toNNReal _ (le_of_lt hq.2)⟩

theorem dat_valid : (dat k w ℓ).valid := fun y hy => (wall_valid (w := w) (K := k) y hy).mono fun z hz => by
  show (w.wallData k).value z + _ = (w.wallData k).value y + _
  rw [hz]

theorem ratAngles : ∃ Θ : Set ℝ, Θ.Countable ∧ Θ ⊆ ordinaryAngles ∧ ordinaryAngles ⊆ closure Θ := by
  refine ⟨ordinaryAngles ∩ range ((↑) : ℚ → ℝ), (countable_range _).mono inter_subset_right, inter_subset_left, ?_⟩
  exact Rat.denseRange_cast.open_subset_closure_inter isOpen_Ioo

theorem pt_continuous : Continuous (pt : ℂ → Sph) := OnePoint.continuous_coe

theorem cone_step (hS : SchedStep) : ConeStep := by
  intro k w ℓ hk hw Ω _ _ P _ f W ζ hf hcf hζ
  obtain ⟨E, hE⟩ := InteractingSLE.exists_isStagedHistory hk.1 hk.2 (dat k w ℓ).value (dat k w ℓ).changes dat_valid hf
  constructor
  · intro l hl hA
    by_cases hp : ∀ i ∈ l, 0 < i.2
    · obtain ⟨Θ, h1, h2, h3⟩ := ratAngles
      obtain ⟨g1, g2⟩ := absT_lt l 0 hp
      have h4 := hS k w ℓ hk hw P f E hf hE (absT 0 l) (absT_ne hl 0) (fun i hi => ⟨by
        obtain ⟨j, hj, e⟩ := absT_fst l 0 i hi
        exact e ▸ hA j hj, g1 i hi⟩) g2
      have h5 := (InteractingSLE.LightConeAllQ.lightConeAllSchedule_holds hk.1 hk.2 (dat k w ℓ).value (dat k w ℓ).changes
        dat_valid hf hcf hζ (Θ ∪ {θ | ∃ i ∈ absT 0 l, i.1 = θ})
        (union_subset h2 (by
          rintro _ ⟨i, hi, rfl⟩
          obtain ⟨j, hj, e⟩ := absT_fst l 0 i hi
          exact e ▸ hA j hj))
        (h1.union (((List.finite_toSet (absT 0 l)).image Prod.fst).countable.mono (by
          rintro _ ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩)))
        (h3.trans (closure_mono subset_union_left)) (ratT ∪ {t | ∃ i ∈ absT 0 l, i.2 = t})
        (ratT_countable.union (((List.finite_toSet (absT 0 l)).image Prod.snd).countable.mono (by
          rintro _ ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩)))
        (ratT_dense.mono subset_union_left) (by
          rintro q (hq | ⟨i, hi, rfl⟩)
          · exact hq.1
          · exact g1 i hi) E (fun s hs => (hE s hs).1) fun s hs => (hE s hs).2).1
      filter_upwards [h4, h5] with ω a1 a2
      intro c hAl
      have a3 := a1.1
      rw [durs_absT] at a3
      obtain ⟨z, hz, e⟩ := a3 hAl
      refine ⟨z, ?_, e⟩
      rw [← a2]
      refine subset_closure (Or.inl (Or.inl ?_))
      exact mem_iUnion₂.2 ⟨absT 0 l, ⟨fun i hi => ⟨Or.inr ⟨i, hi, rfl⟩, Or.inr ⟨i, hi, rfl⟩⟩, g2⟩, hz⟩
    · exact ae_of_all _ fun ω h => absurd (al_pos l _ h) hp
  · intro hroots A hA hi hc
    have h5 := (InteractingSLE.LightConeAllQ.lightConeAllSchedule_holds hk.1 hk.2 (dat k w ℓ).value (dat k w ℓ).changes
        dat_valid hf hcf hζ A hi hA hc ratT ratT_countable ratT_dense (fun q hq => hq.1) E (fun s hs => (hE s hs).1)
        fun s hs => (hE s hs).2).1
    have h6 : ∀ᵐ ω ∂P, ∀ l ∈ {l : List (ℝ × ℝ≥0) | ∀ i ∈ l, i.1 ∈ A ∧ i.2 ∈ ratT}, l ≠ [] →
        l.Pairwise (fun p q => p.2 < q.2) → schedSet k (dat k w ℓ) l E ω ⊆
          closure (insert (pt 0) (Tips k {θ | ∃ i ∈ l, i.1 = θ} ratT (root w ℓ (f ω)))) := by
      refine (ae_ball_iff (countable_lists hA ratT_countable)).2 fun l hl => ?_
      by_cases h1 : l = []
      · exact ae_of_all _ fun _ h => absurd h1 h
      by_cases h2 : l.Pairwise (fun p q => p.2 < q.2)
      · filter_upwards [hS k w ℓ hk hw P f E hf hE l h1 (fun i hi' => ⟨hi (hl i hi').1, (hl i hi').2.1⟩) h2] with ω a _ _
        exact a.2 fun i hi' => (hl i hi').2
      · exact ae_of_all _ fun _ _ h => absurd h h2
    filter_upwards [h5, h6] with ω a1 a2
    set Z := closure (insert (pt 0) (Tips k A ratT (root w ℓ (f ω))))
    have hZ : IsClosed (pt ⁻¹' Z) := isClosed_closure.preimage pt_continuous
    show pt '' _ ⊆ Z
    rw [image_subset_iff, ← a1]
    refine closure_minimal (union_subset ?_ ?_) hZ
    · unfold InteractingSLE.boundaryLightConeFamily
      rw [hroots]
      refine union_subset (iUnion₂_subset fun l hl => ?_) (by simp)
      by_cases h1 : l = []
      · subst h1
        have e : InteractingSLE.ExplState.physSet k (dat k w ℓ).value (dat k w ℓ).changes
            (0, true, InteractingSLE.scheduleProgram 0 []) (fun n => E (0, true, InteractingSLE.scheduleProgram 0 []) n ω) =
            {0} := by
          simp [InteractingSLE.ExplState.physSet, InteractingSLE.ExplState.run, InteractingSLE.scheduleProgram,
            InteractingSLE.ExplState.init]
        rw [e]
        rintro _ rfl
        exact subset_closure (mem_insert _ _)
      · have h3 := a2 l hl.1 h1 hl.2
        refine image_subset_iff.1 (h3.trans (closure_mono (insert_subset_insert ?_)))
        rintro z ⟨m, b1, b2, b3, b4⟩
        refine ⟨m, b1, fun i hi' => ⟨?_, (b2 i hi').2⟩, b3, b4⟩
        obtain ⟨j, hj, e⟩ := (b2 i hi').1
        exact e ▸ (hl.1 j hj).1
    · rintro _ rfl
      exact subset_closure (mem_insert _ _)

/-! ### The extra programs -/

/-- The program with one piece of angle `0`. -/
def oneP : List InteractingSLE.Instr := [Sum.inl (0, 1)]

theorem oneP_ok : InteractingSLE.IsBoundaryContinuedProgram oneP := by
  intro θ t h
  have h1 : θ = 0 := by
    have h2 := List.mem_singleton.1 h
    exact (Prod.mk.inj (Sum.inl.inj h2)).1
  rw [h1]
  constructor <;> linarith [Real.pi_pos]

open Classical in
theorem launch_one (κ : ℝ) (b : ℝ → ℝ) (J : Finset ℝ) (D : ℕ → (ℝ≥0 → ℝ) × ℝ≥0∞) :
    (InteractingSLE.ExplState.run κ b J (0, false, oneP) D (0 + 1)).2.2.2.1 0 =
      some (InteractingSLE.Chart.id.recenter 0, 0) := by
  show (InteractingSLE.ExplState.launch (InteractingSLE.ExplState.init 0) 0 (D 0) 0 1).2.2.2.1 0 = _
  unfold InteractingSLE.ExplState.launch InteractingSLE.ExplState.init
  dsimp only
  split_ifs <;> simp

/-- The field of the histories is measurable. -/
theorem measurable_of_histories {b : Steps} {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h : Ω → HField} {E : History Ω} (hE : IGHistories k b P h E) : Measurable h := by
  have h1 := (hE (0, false, oneP) oneP_ok).1.2.2.2 0
  obtain ⟨ω₀, h2⟩ := h1.exists
  obtain ⟨b', J', h', -, h3, h''⟩ := h2 _ _ (launch_one k b.value b.changes _)
  obtain ⟨g, 𝓕, VL, VR, B, h4, h5⟩ := h''
  have hg : Measurable g := h5.2.1
  refine N25_2.measurable_fld_iff.2 fun φ => ?_
  have e : ∀ ω, h ω φ = g ω φ - QuantumZipper.chiC k *
      ∫ w, (InteractingSLE.Chart.id.recenter 0).2.2 ((InteractingSLE.Chart.id.recenter 0).2.1 w) * φ w := by
    intro ω
    have e1 := h4 ω φ φ fun z => by simp
    have e2 := h3 ω φ φ (by
      have e3 : (InteractingSLE.Chart.id.recenter 0).2.1 '' QuantumZipper.H = QuantumZipper.H := by
        simp [InteractingSLE.Chart.recenter, InteractingSLE.Chart.id]
      rw [e3]; exact φ.tsupport_subset) fun z _ => by
        simp [InteractingSLE.Chart.recenter, InteractingSLE.Chart.id]
    rw [e1, e2]
    ring
  simp only [e]
  exact ((N25_2.measurable_eval φ).comp hg).sub_const _

theorem extra_step : ExtraStep := by
  intro K w hK hw Ω _ _ P _ h E hh hE p hp
  have hk := hK_dual hK
  have hm := measurable_of_histories hE
  have hf : HasData P h (w.outerSteps K) := by
    have h1 := hasData_law (w := w) (K := K) outer_valid
    rw [← hh.2] at h1
    refine ⟨hm, fun u hu => ?_⟩
    exact InteractingSLE.Restart.isZBGFFProcess_comp hm (h1.2 u hu)
  obtain ⟨W, ζ, a1, a2, a3⟩ := chord_step K w hK hw P h hf
  obtain ⟨Θ, h1, h2, h3⟩ := ratAngles
  have h5 := (InteractingSLE.LightConeAllQ.lightConeAllSchedule_holds hk.1 hk.2 (w.outerSteps K).value (w.outerSteps K).changes
    outer_valid hf a1 a2 Θ h2 h1 h3 ratT ratT_countable ratT_dense (fun q hq => hq.1) E (fun s hs => (hE s hs).1)
    fun s hs => (hE s hs).2).2 {p} (countable_singleton p) (by rintro _ rfl; exact hp)
  filter_upwards [a3, h5] with ω b1 b2
  rw [b1]
  refine Subset.trans (image_mono ?_) (subset_insert _ _)
  rw [← b2]
  refine Subset.trans ?_ subset_closure
  refine Subset.trans ?_ subset_union_left
  refine Subset.trans ?_ subset_union_right
  exact fun z hz => mem_iUnion₂.2 ⟨p, rfl, hz⟩

end IGBlueprint.Lib.N42_3Fin
