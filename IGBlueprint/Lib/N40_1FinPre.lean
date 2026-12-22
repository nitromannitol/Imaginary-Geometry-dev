import IGBlueprint.Lib.N40_1FinRep

/-!
# Node 40.1: the state after a prefix

After every list of valid switches whose cuts are all at interior tips, the shifted field has, given the
marks and the record, the law of the current word.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N40_1Fin

open IGBlueprint IGBlueprint.Lib.N42_1Fin

/-! ### The record at a test -/

section Rec

variable {w : Word} {a : Stage}

theorem recT_cut (h : Reg w a) (hl : 0 < a.life) {T : Stage → ℝ≥0∞} (hT : T a < a.life) :
    (recT T a).1 = RootData.stopped a (T a).toNNReal ∧
      nextW w (recT T a).1 = a.reword w (T a).toNNReal ∧ (recT T a).1.life < ⊤ := by
  have h1 : (recT T a).1 = cutStage a (T a) := by
    rw [recT_reg h hl]
    show cutStage a (min (T a) a.life) = _
    rw [min_eq_left hT.le]
  have h2 : cutStage a (T a) = RootData.stopped a (T a).toNNReal := by
    unfold cutStage; rw [ite_eq_right hT.ne_top]
  refine ⟨h1.trans h2, ?_, ?_⟩
  · rw [h1, nextW_cut (cont_of_reg h hl) hT.le hT.ne_top]
  · rw [h1, cutStage_life hT.le]; exact hT.lt_top

/-- The interior tips, read from the record. -/
def Ev : Set (Stage × Bool) :=
  {b | b.2 = false ∧ 0 < b.1.life ∧ ∃ m : ℕ, ∀ n ≥ m, 0 < (b.1.η (n : ℝ≥0)).im}

theorem measurableSet_Ev : MeasurableSet Ev := by
  refine (measurable_snd (measurableSet_singleton false)).inter
    (((PathMeasurable.measurable_life.comp measurable_fst) measurableSet_Ioi).inter ?_)
  have e : {b : Stage × Bool | ∃ m : ℕ, ∀ n ≥ m, 0 < (b.1.η (n : ℝ≥0)).im} =
      ⋃ m : ℕ, ⋂ n : ℕ, ⋂ (_ : n ≥ m), {b : Stage × Bool | 0 < (b.1.η (n : ℝ≥0)).im} := by
    ext b; simp
  change MeasurableSet {b : Stage × Bool | ∃ m : ℕ, ∀ n ≥ m, 0 < (b.1.η (n : ℝ≥0)).im}
  rw [e]
  refine MeasurableSet.iUnion fun m => MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ => ?_
  exact (Complex.measurable_im.comp ((measurable_η (n : ℝ≥0)).comp measurable_fst)) measurableSet_Ioi

theorem mem_Ev (h : Reg w a) (hl : 0 < a.life) {T : Stage → ℝ≥0∞} :
    recT T a ∈ Ev ↔ 0 < T a ∧ T a < a.life ∧ 0 < (a.η (T a).toNNReal).im := by
  have h1 : (recT T a).2 = false ↔ T a < a.life := by
    rw [recT_reg h hl]
    unfold core
    simp only [decide_eq_false_iff_not, le_min_iff, le_refl, and_true, not_le]
  have h2 : T a < a.life → ∀ n : ℕ, (T a).toNNReal ≤ n → (recT T a).1.η (n : ℝ≥0) = a.η (T a).toNNReal :=
    fun hT n hn => by
      rw [(recT_cut h hl hT).1]
      show a.η (min _ _) = _
      first
        | rw [min_eq_right hn]
        | rw [min_eq_left hn]
  have h3 : T a < a.life → (recT T a).1.life = T a := fun hT => by rw [recT_life, min_eq_left hT.le]
  constructor
  · rintro ⟨e1, e2, m, e3⟩
    have hT := h1.1 e1
    rw [h3 hT] at e2
    refine ⟨e2, hT, ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_ge (T a).toNNReal
    have e4 := e3 (max m n) (le_max_left _ _)
    rwa [h2 hT _ (hn.trans (by exact_mod_cast le_max_right m n))] at e4
  · rintro ⟨e1, hT, e2⟩
    refine ⟨h1.2 hT, by rw [h3 hT]; exact e1, ?_⟩
    obtain ⟨m, hm⟩ := exists_nat_ge (T a).toNNReal
    exact ⟨m, fun n hn => by rw [h2 hT n (hm.trans (by exact_mod_cast hn))]; exact e2⟩

end Rec

/-! ### The start -/

section Start

variable {k : ℝ} {b : Steps}

theorem law_eq (hk : 0 < k) (hb : b.valid) : b.law = (b.word k 0 0).field k := (field_word hk hb).symm

theorem mean_at (hk : 0 < k) (hb : b.valid) (x : ℝ) :
    EqOn ((b.word k x 0).mean k) (fun z => b.mean (z + (x : ℂ))) IGBlueprint.H := by
  have hS : {y | y + x ∈ (b.changes : Set ℝ)}.Finite :=
    b.changes.finite_toSet.preimage (add_left_injective x).injOn
  refine mean_eq hS (mean_shift x (N25_6Fin.mean_spec hb)) fun y hy hy' => ?_
  have h0 : y ≠ 0 := fun h => hy' ((N7_1H.mem_marks _ y).2 (Or.inl h))
  rw [N5_2Fin.heights_value hk hb x 0 h0 hy, zero_mul, add_zero]

/-- The law of the translated field. -/
theorem map_start (hk : 0 < k) (hb : b.valid) (x : ℝ) :
    b.law.map (fun h => pullAdd hWin (fun z => z + (x : ℂ)) (fun _ => 0) h) = (b.word k x 0).field k := by
  have : IsProbabilityMeasure b.law := by rw [law_eq hk hb]; exact N7_1F.isProb_word _ _
  have hc := conf_shift x
  have h0 : b.law.map (id : HField → HField) = (b.word k 0 0).field k := by
    rw [Measure.map_id, law_eq hk hb]
  refine map_eq_field ((hc.meas_pull continuousOn_const).comp measurable_id) fun φ => ?_
  simp only [hc.pull continuousOn_const, zero_mul, integral_zero, add_zero]
  have h3 := char_of_map measurable_id h0 (hc.push φ)
  simp only [id] at h3
  rw [h3, hc.push_int]
  have h1 := hc.push_cov QuantumZipper.isOpen_H subset_rfl φ φ
  rw [show (fun z : ℂ => z + (x : ℂ)) '' QuantumZipper.H = IGBlueprint.H from image_shift x] at h1
  rw [h1]
  congr 1
  refine N37_3K0.integral_eq_of_eqOn (fun z hz => ?_) φ
  rw [mean_at hk hb x hz]
  exact mean_word hk hb (hc.maps hz)

end Start

/-! ### Prefixes -/

theorem prob_b {k : ℝ} (hk : 0 < k) {b : Steps} (hb : b.valid) : IsProbabilityMeasure b.law := by
  rw [law_eq hk hb]; exact N7_1F.isProb_word _ _

variable {k : ℝ} {b : Steps} {x₀ : ℝ} {u : List Switch} {ρ : Side → List ℝ} {ℓ : ℝ}

/-- The state after a prefix. -/
def ct (k : ℝ) (b : Steps) (x₀ : ℝ) (u : List Switch) (h : HField) : SwitchState :=
  (SwitchState.start k b x₀ h).run k u

/-- All cuts of the prefix are at interior tips. -/
def AV (k : ℝ) (b : Steps) (x₀ : ℝ) (u : List Switch) : Set HField :=
  {h | Al k (SwitchState.start k b x₀ h) u}

/-- The observation of a prefix: the marks and the record. -/
abbrev Obs : Type := Mks × SwitchRecord

/-- The state after a prefix. -/
structure Pre (k : ℝ) (b : Steps) (x₀ : ℝ) (u : List Switch) (ρ : Side → List ℝ) (ℓ : ℝ)
    (R : HField → Obs) (G : HField → ℂ → ℂ) (A : HField → ℂ → ℝ) : Prop where
  ms : NullMeasurableSet (AV k b x₀ u) b.law
  rep : ∀ᵐ h ∂b.law, h ∈ AV k b x₀ u → Rep k ρ h (ct k b x₀ u h) (R h).1 (G h) (A h) ∧
    (ct k b x₀ u h).record = (R h).2 ∧ (ct k b x₀ u h).last = ℓ
  fr : Fresh (b.law.restrict (AV k b x₀ u)) k R (fun r => wo ρ r.1)
    (fun h => shift (ct k b x₀ u h).h (ℓ * chi k))
  mks : u ≠ [] → ∀ᵐ h ∂b.law, h ∈ AV k b x₀ u → (∀ δ, (wd δ ρ (R h).1).ordered) ∧
    ∀ s, ∀ i : Fin (ρ s).length, (R h).1 s i ≠ 0

theorem pre_nil (hk : flowing k) (hb : b.valid) :
    Pre k b x₀ [] (lb (b.word k x₀ 0)) 0 (fun _ => (ps (b.word k x₀ 0), []))
      (fun _ z => z + (x₀ : ℂ)) fun _ _ => 0 := by
  have := prob_b hk.1 hb
  have h1 : AV k b x₀ [] = univ := eq_univ_of_forall fun _ => trivial
  have hc := conf_shift x₀
  have hm := hc.meas_pull (m := fun _ => (0 : ℝ)) continuousOn_const
  have e : ∀ h, (ct k b x₀ [] h).h = pullAdd hWin (fun z => z + (x₀ : ℂ)) (fun _ => 0) h := fun h => rfl
  have e' : ∀ h, shift (ct k b x₀ [] h).h (0 * chi k) =
      pullAdd hWin (fun z => z + (x₀ : ℂ)) (fun _ => 0) h := fun h => by
    rw [zero_mul, N25_2Pin.shift_zero, e]
  refine ⟨by rw [h1]; exact MeasurableSet.univ.nullMeasurableSet, ae_of_all _ fun h _ =>
    ⟨⟨rfl, (wo_eq _).symm, fun z _ => rfl, rfl, hc, continuousOn_const⟩, rfl, rfl⟩, ?_, fun h => absurd rfl h⟩
  rw [h1, Measure.restrict_univ]
  simp only [e']
  refine fresh_of_char aemeasurable_const ((measurable_wo _).comp measurable_fst) hm.aemeasurable
    fun B _ φ => ?_
  by_cases hB : ((ps (b.word k x₀ 0), []) : Obs) ∈ B
  · rw [preimage_const_of_mem hB, Measure.restrict_univ]
    simp only [wo_eq, integral_const, probReal_univ, one_smul]
    exact char_of_map hm (map_start hk.1 hb x₀) φ
  · rw [preimage_const_of_notMem hB]
    simp

theorem measurableSet_ready_wd (δ : ℝ) (ρ : Side → List ℝ) :
    MeasurableSet {r : Obs | (wd δ ρ r.1).ready} :=
  measurableSet_ready ((measurable_wd δ ρ).comp measurable_fst)

/-- The turned field after a prefix. -/
theorem Pre.first {R : HField → Obs} {G : HField → ℂ → ℂ} {A : HField → ℂ → ℝ}
    (h : Pre k b x₀ u ρ ℓ R G A) (hk : flowing k) (hb : b.valid) (θ : ℝ) :
    Fresh (b.law.restrict (AV k b x₀ u)) k R (fun r => wd ((θ - ℓ) * chi k / lam k) ρ r.1)
      (fun ω => shift (ct k b x₀ u ω).h (θ * chi k)) := by
  have := prob_b hk.1 hb
  have h1 := h.fr.turn hk (θ - ℓ)
  have e : (fun ω => shift (shift (ct k b x₀ u ω).h (ℓ * chi k)) ((θ - ℓ) * chi k)) =
      fun ω => shift (ct k b x₀ u ω).h (θ * chi k) := by
    funext ω
    rw [shift_shift, ← add_mul, add_sub_cancel]
  rw [e] at h1
  exact h1

/-- The strand after a prefix is almost surely regular and avoids the marks. -/
theorem Pre.good {R : HField → Obs} {G : HField → ℂ → ℂ} {A : HField → ℂ → ℝ}
    (h : Pre k b x₀ u ρ ℓ R G A) (hk : flowing k) (hb : b.valid) (θ : ℝ) :
    ∀ᵐ ω ∂b.law, ω ∈ AV k b x₀ u → (ct k b x₀ u ω).runs k θ →
      Ok ((ct k b x₀ u ω).turn k θ) ((ct k b x₀ u ω).strand k θ) := by
  have := prob_b hk.1 hb
  have : StandardBorelSpace (ℕ → ℝ) := StandardBorelSpace.pi_countable
  have : StandardBorelSpace Mks := StandardBorelSpace.pi_countable
  have f2 := (h.first hk hb θ).restrict (measurableSet_ready_wd ((θ - ℓ) * chi k / lam k) ρ)
  have f3 := f2.comp (ψ := Prod.fst) measurable_fst (measurable_wd ((θ - ℓ) * chi k / lam k) ρ)
    (ae_of_all _ fun _ => rfl)
  have hn := (h.first hk hb θ).mR.nullMeasurable (measurableSet_ready_wd ((θ - ℓ) * chi k / lam k) ρ)
  have h1 := f3.ae_ok hk (ae_restrict_mem₀ hn)
  have h2 := (ae_restrict_iff'₀ h.ms).1 ((ae_restrict_iff'₀ hn).1 h1)
  filter_upwards [h2, h.rep] with ω a1 a2 hω hr
  obtain ⟨b1, b2, b3⟩ := a2 hω
  have e : dl k (ct k b x₀ u ω) θ = (θ - ℓ) * chi k / lam k := by unfold dl; rw [b3]
  have h3 := a1 hω (by have h4 := hr.2; rw [b1.turn θ, e] at h4; exact h4)
  rw [b1.strand θ, b1.turn θ, e]
  exact h3

end IGBlueprint.Lib.N40_1Fin
