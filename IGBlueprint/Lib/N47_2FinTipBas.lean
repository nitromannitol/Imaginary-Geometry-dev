import IGBlueprint.Lib.N47_2FinTipPts
import IGBlueprint.Lib.N47_2FinTipNxt
import IGBlueprint.Lib.N5_3FinSide
import IGBlueprint.Lib.N9_5FinField
import InteractingSLE.Spec.LightConeAllQ.PieceTip
import InteractingSLE.Spec.Sec5.Aux61CptThm
import InteractingSLE.Spec.Supplement.AbsMergeFlow

/-!
# Node 47.2, schedules of the first paper: the pieces

`Hist`: a history of the first paper for a list of flow instructions with constant times. `cn`: the state of the walk
after the first `n` cuts. `Stt n`: on the event `Sn n` that the first `n` pieces are longer than their times, the state
is given by the retained history and the field is fresh. `pth_of`: then the next piece agrees with the next strand.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N47_2FinTip

open IGBlueprint IGBlueprint.Lib InteractingSLE LQGMetric
open InteractingSLE.Theorem14.GW2Schedule InteractingSLE.Exist.Staged InteractingSLE.Exist.StagedLaw
open IGBlueprint.Lib.N42_1Fin (Conf Reg)
open IGBlueprint.Lib.N40_1Fin (cut tip Inc Fresh)
open IGBlueprint.Lib.N42_3Fin (root dat HasData)

variable {Ω : Type} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {k : ℝ} {b : ℝ → ℝ} {J : Finset ℝ} {f : Ω → HField} {spec : ExplSpec} {E : ℕ → Ω → (ℝ≥0 → ℝ) × ℝ≥0∞}
  {θ : ℕ → ℝ} {δ : ℕ → ℝ≥0} {c₀ : Ω → SwitchState} {w : Word} {ℓ x₀ : ℝ} {n : ℕ}

/-- The times of the pieces. -/
def Dl (δ : ℕ → ℝ≥0) (j : ℕ) : ℝ≥0∞ := δ j

theorem Dl_ne (δ : ℕ → ℝ≥0) (j : ℕ) : Dl δ j ≠ ⊤ := ENNReal.coe_ne_top

/-- A history of the first paper for flow instructions with constant times. -/
structure Hist (P : Measure Ω) [IsProbabilityMeasure P] (k : ℝ) (b : ℝ → ℝ) (J : Finset ℝ) (f : Ω → HField)
    (spec : ExplSpec) (E : ℕ → Ω → (ℝ≥0 → ℝ) × ℝ≥0∞) (θ : ℕ → ℝ) (δ : ℕ → ℝ≥0) : Prop where
  hk : flowing k
  gw : spec.2.1 = true
  prog : IsFlowProg spec.2.2 θ (Dl δ)
  st : IsStagedHistory k b J P f spec E
  rg : StagedPiecesRegular k b J P spec E
  ang : ∀ j < spec.2.2.length, θ j ∈ ordinaryAngles
  pos : ∀ j < spec.2.2.length, 0 < δ j

/-- The event that the first `n` pieces are longer than their times. -/
def Sn (E : ℕ → Ω → (ℝ≥0 → ℝ) × ℝ≥0∞) (δ : ℕ → ℝ≥0) (n : ℕ) : Set Ω := {ω | AllSucc (Dl δ) (fun j => E j ω) n}

/-- The state after `n` cuts. -/
def cn (k : ℝ) (c : SwitchState) (θ : ℕ → ℝ) (δ : ℕ → ℝ≥0) : ℕ → SwitchState
  | 0 => c
  | n + 1 => cut (cn k c θ δ n) k (sw (θ n) (δ n))

/-- The last angle. -/
def ln (ℓ : ℝ) (θ : ℕ → ℝ) : ℕ → ℝ
  | 0 => ℓ
  | n + 1 => θ n

omit [StandardBorelSpace Ω] mΩ in
theorem Sn_succ {ω : Ω} : ω ∈ Sn E δ (n + 1) ↔ ω ∈ Sn E δ n ∧ (δ n : ℝ≥0∞) < (E n ω).2 := allSucc_succ

theorem Hist.meas (h : Hist P k b J f spec E θ δ) (hn : n ≤ spec.2.2.length) : MeasurableSet (Sn E δ n) :=
  h.st.2.1 n _ (measurableSet_allSucc h.gw h.prog (Dl_ne δ) E hn)

/-- The launched pieces are regular. -/
theorem Hist.pr (h : Hist P k b J f spec E θ δ) : ∀ᵐ ω ∂P, ∀ j < spec.2.2.length, ω ∈ Sn E δ j →
    Theorem14.GW1P.PieceRegular (E j ω).1 (min (δ j : ℝ≥0∞) (E j ω).2) := by
  filter_upwards [h.rg.ae_pieceRegular] with ω a1 j hj hω
  have h1 := a1 j _ _ ((launches_run_gw2 (κ := k) (b := b) (jumps := J) h.gw h.prog (Dl_ne δ) (fun i => E i ω) hj).1 hω)
  rwa [Theorem14.GW2Later.instrTime_eq_of_isFlowProg h.prog hj] at h1

/-- The pieces up to a successful time are continuous. -/
theorem Hist.co (h : Hist P k b J f spec E θ δ) (hn : n ≤ spec.2.2.length) : ∀ᵐ ω ∂P, ω ∈ Sn E δ n →
    ∀ j < n, ContinuousOn (E j ω).1 {t | (t : ℝ≥0∞) ≤ Dl δ j} := by
  filter_upwards [h.pr] with ω a1 hω j hj
  have h1 := (a1 j (lt_of_lt_of_le hj hn) (AllSucc.mono hω hj.le)).2.1
  have h2 : min (δ j : ℝ≥0∞) (E j ω).2 = Dl δ j := min_eq_left (hω j hj).le
  rwa [h2] at h1

/-- The state of the induction. -/
def Stt (P : Measure Ω) (k : ℝ) (b : ℝ → ℝ) (J : Finset ℝ) (f : Ω → HField) (spec : ExplSpec)
    (E : ℕ → Ω → (ℝ≥0 → ℝ) × ℝ≥0∞) (θ : ℕ → ℝ) (δ : ℕ → ℝ≥0) (c₀ : Ω → SwitchState) (ℓ : ℝ) (n : ℕ) : Prop :=
  ∃ (𝓡 : Type) (_ : MeasurableSpace 𝓡) (R : Ω → 𝓡) (v : 𝓡 → Word) (F : 𝓡 → PastData n),
    Fresh (P.restrict (Sn E δ n)) k R v (fun ω => shift (cn k (c₀ ω) θ δ n).h (ln ℓ θ n * chi k)) ∧ Measurable F ∧
    ∀ᵐ ω ∂P, ω ∈ Sn E δ n → pastMap k b J spec E n ω = F (R ω) ∧ Obsd (cn k (c₀ ω) θ δ n) (v (R ω)) (ln ℓ θ n) ∧
      Cht k (cn k (c₀ ω) θ δ n) (succChart spec.1 (Dl δ) (fun j => E j ω) n) (f ω) ∧ Inc (cn k (c₀ ω) θ δ n)

/-- The next piece agrees with the next strand. -/
structure Pth (k : ℝ) (c : SwitchState) (e : (ℝ≥0 → ℝ) × ℝ≥0∞) (θ : ℝ) (q : ℝ≥0) : Prop where
  no : ¬ c.runs k θ → e.2 = 0
  yes : c.runs k θ → Reg (c.turn k θ) (c.strand k θ) ∧ Drv e (c.strand k θ) (min (q : ℝ≥0∞) e.2)
  av : (q : ℝ≥0∞) < e.2 ↔ c.available k (sw θ q)

/-! ### The initial state -/

theorem dat_valid (k : ℝ) (w : Word) (ℓ : ℝ) : (dat k w ℓ).valid := fun y hy => by
  filter_upwards [N7_3Fin.breaks_valid w k y hy] with z hz
  show w.heights k z + _ = w.heights k y + _
  rw [hz]

omit [StandardBorelSpace Ω] in
theorem dat_map (hk : 0 < k) (hf : HasData P f (dat k w ℓ)) : P.map (fun ω => shift (f ω) (ℓ * chi k)) = w.field k := by
  have hb := dat_valid k w ℓ
  have h1 := N25_6Fin.mean_spec hb
  have h2 : ContinuousOn (dat k w ℓ).mean (points hWin) := fun z hz => (h1.1 z hz).1.continuousAt.continuousWithinAt
  have h3 : P.map f = (dat k w ℓ).law :=
    N9_5Fin.gff_eq N7_1F.hWin_adm (h2.locallyIntegrableOn hWin.isOpen.measurableSet) ⟨inferInstance, hf.1, hf.2 _ h1⟩
  have h4 : ((dat k w ℓ).word k 0 0).field k = (dat k w ℓ).law := N42_1Fin.field_word hk hb
  have h5 := Measure.map_map (μ := P) (N42_1Fin.measurable_shift (ℓ * chi k)) hf.1
  rw [h3, ← h4] at h5
  show P.map ((fun g : HField => shift g (ℓ * chi k)) ∘ f) = _
  rw [← h5]
  refine N5_3Fin.field_shift fun x hx => ?_
  rw [mem_union, not_or] at hx
  have h0 : x ≠ 0 := fun h => hx.1 ((N7_1H.mem_marks _ x).2 (Or.inl h))
  have hc : ((dat k w ℓ).changes : Set ℝ) = w.marks := by
    show (w.breaks : Set ℝ) = _
    ext x
    rw [← N7_1H.coe_marksF]
    simp [Word.breaks, N7_1H.marksF]
  rw [N5_2Fin.heights_value hk hb 0 0 h0 (by rw [add_zero, ← Finset.mem_coe, hc]; exact hx.2), add_zero]
  show w.heights k x = w.heights k x + -ℓ * chi k + 0 * chi k + ℓ * chi k
  ring

/-- **The initial states** at the real point `x₀`: the field is fresh and the chart is the translation. -/
structure Strt (P : Measure Ω) (k : ℝ) (f : Ω → HField) (c₀ : Ω → SwitchState) (w : Word) (ℓ x₀ : ℝ) : Prop where
  fr : Fresh P k (fun _ => ()) (fun _ => w) fun ω => shift (c₀ ω).h (ℓ * chi k)
  ob : ∀ ω, Obsd (c₀ ω) w ℓ
  ch : ∀ ω, Cht k (c₀ ω) (Chart.id.recenter x₀) (f ω)
  inc : ∀ ω, Inc (c₀ ω)
  tp : ∀ ω, tip (c₀ ω) = pt x₀

omit [StandardBorelSpace Ω] in
/-- A field with the law of a word is fresh. -/
theorem fresh_const {g : Ω → HField} (hm : Measurable g) (h : P.map g = w.field k) :
    Fresh P k (fun _ => ()) (fun _ => w) g := by
  refine N40_1Fin.fresh_of_char aemeasurable_const measurable_const hm.aemeasurable fun B _ φ => ?_
  by_cases hB : () ∈ B
  · rw [preimage_const_of_mem hB, Measure.restrict_univ]
    simp only [integral_const, probReal_univ, one_smul]
    exact N42_1Fin.char_of_map hm h φ
  · rw [preimage_const_of_notMem hB]
    simp

theorem inc_const {c : SwitchState} {x : ℝ} (h1 : c.chart = translate x) (h2 : c.past = Curve.const (realPt x)) :
    Inc c ∧ tip c = pt x := by
  have h3 : translate x (pt 0) = realPt x := by show pt (0 + (x : ℂ)) = pt x; rw [zero_add]
  refine ⟨⟨by rw [h1]; exact (N30_2Trace.continuous_translate _).continuousOn, ?_⟩, ?_⟩
  · rw [h1, h2, h3]
    exact N5_2Fin.run_const (q := realPt x) (F := fun _ => realPt x) (fun _ => rfl) 1 (by simp)
  · show c.chart (pt 0) = _
    rw [h1, h3]; rfl

omit [StandardBorelSpace Ω] in
/-- The states `root w ℓ f`. -/
theorem strt_root (hk : 0 < k) (hw : w.ordered) (hf : HasData P f (dat k w ℓ)) :
    Strt P k f (fun ω => root w ℓ (f ω)) w ℓ 0 := by
  have h1 : ∀ ω, Inc (root w ℓ (f ω)) ∧ tip (root w ℓ (f ω)) = pt ((0 : ℝ) : ℂ) := fun ω => by
    refine ⟨⟨continuousOn_id, ?_⟩, by rw [Complex.ofReal_zero]; rfl⟩
    show (Curve.const (pt 0)).run 1 = pt 0
    exact N5_2Fin.run_const (q := pt 0) (F := fun _ => pt 0) (fun _ => rfl) 1 (by simp)
  exact ⟨fresh_const ((N42_1Fin.measurable_shift _).comp hf.1) (dat_map hk hf), fun ω => ⟨rfl, rfl, rfl, hw⟩,
    fun ω => cht_root k w ℓ (f ω), fun ω => (h1 ω).1, fun ω => (h1 ω).2⟩

omit [StandardBorelSpace Ω] [IsProbabilityMeasure P] in
theorem stt_zero (hs : Strt P k f c₀ w ℓ spec.1) : Stt P k b J f spec E θ δ c₀ ℓ 0 := by
  have h1 : Sn E δ 0 = univ := eq_univ_of_forall fun ω => allSucc_zero _ _
  refine ⟨Unit, inferInstance, fun _ => (), fun _ => w, fun _ i => i.elim0, ?_, measurable_const, ae_of_all _ fun ω _ =>
    ⟨funext fun i => i.elim0, hs.ob ω, hs.ch ω, hs.inc ω⟩⟩
  rw [h1, Measure.restrict_univ]
  exact hs.fr

end IGBlueprint.Lib.N47_2FinTip
