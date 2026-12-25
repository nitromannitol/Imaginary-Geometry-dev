import MoT.S06P1BO4s
import MoT.S03F1D
import MoT.S06O1A
import MoT.S06O3A
import MoT.S06P1A
import MoT.SrfGroup

/-!
# 6.P1b, part A: a progressive map of two times at two stopping times; a field read through a displacement

Prefix `S06P1B`. No dyadic approximation is needed for the displacement: `Exploration.shift` is jointly progressive, so on `σ ≤ τ ≤ T`
it is read at `(σ ∧ T, τ ∧ T)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S06P1B

open Anc6 Sk06 S06P1

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝒢 : Filtration ℝ≥0 mΩ} {σ τ : Ω → WithTop ℝ≥0}

theorem Prog₂.mono {β : Type} [MeasurableSpace β] {ℱ 𝒦 : Filtration ℝ≥0 mΩ} (h : ℱ ≤ 𝒦) {u : ℝ≥0 → ℝ≥0 → Ω → β}
    (hu : Prog₂ ℱ u) : Prog₂ 𝒦 u := fun T =>
  (hu T).mono (sup_le_sup_left (MeasurableSpace.comap_mono (h T)) _) le_rfl

omit mΩ in
theorem minT_le (σ : Ω → WithTop ℝ≥0) (T : ℝ≥0) (ω : Ω) : (min (σ ω) (T : WithTop ℝ≥0)).untopD 0 ≤ T := by
  cases h : σ ω with
  | top => rw [min_eq_right le_top]; exact le_rfl
  | coe x => rw [← WithTop.coe_min]; exact min_le_right _ _

/-- An event which is known at each time `T` after `τ`, and empty or full where `τ = ⊤`. -/
theorem measurableSet_of_key {ℱ : Filtration ℝ≥0 mΩ} (hτ : IsStoppingTime ℱ τ) {A : Set Ω}
    (key : ∀ T : ℝ≥0, MeasurableSet[ℱ T] (A ∩ {ω | τ ω ≤ T})) {p : Prop} (htop : ∀ ω, τ ω = ⊤ → (ω ∈ A ↔ p)) :
    MeasurableSet[hτ.measurableSpace] A := by
  refine ⟨?_, key⟩
  have h4 : A = (⋃ n : ℕ, A ∩ {ω | τ ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0)}) ∪ ({ω | τ ω = ⊤} ∩ {_ω | p}) := by
    ext ω
    simp only [mem_union, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    cases h : τ ω with
    | top => simp [htop ω h]
    | coe x =>
      obtain ⟨n, hn⟩ := exists_nat_ge x
      simp only [WithTop.coe_ne_top, false_and, or_false]
      exact ⟨fun h => ⟨n, h, WithTop.coe_le_coe.2 hn⟩, fun ⟨_, h, _⟩ => h⟩
  rw [h4]
  refine MeasurableSet.union (MeasurableSet.iUnion fun n => ?_) (hτ.measurableSet_eq_top'.inter (MeasurableSet.const _))
  exact (le_iSup (fun t => (ℱ t : MeasurableSpace Ω)) (n : ℝ≥0)) _ (key n)

/-- The order of two stopping times is known at the later one. -/
theorem measurableSet_le_time {ℱ : Filtration ℝ≥0 mΩ} (hσ : IsStoppingTime ℱ σ) (hτ : IsStoppingTime ℱ τ) {A : Set Ω}
    (hA : MeasurableSet[hσ.measurableSpace] A) :
    MeasurableSet[hτ.measurableSpace] (A ∩ {ω | σ ω ≤ τ ω}) :=
  (hσ.min hτ).measurableSpace_mono hτ (fun ω => min_le_right _ _) _ (hσ.measurableSet_inter_le hτ A hA)

/-- **A progressive map of two times at two stopping times** is known at the later one. -/
theorem measurable_stop₂ {β : Type} [MeasurableSpace β] {ℱ : Filtration ℝ≥0 mΩ} (hσ : IsStoppingTime ℱ σ) (hτ : IsStoppingTime ℱ τ)
    {u : ℝ≥0 → ℝ≥0 → Ω → β} (hu : Prog₂ ℱ u) (b : β) :
    Measurable[hτ.measurableSpace] fun ω => if σ ω ≤ τ ω ∧ τ ω ≠ ⊤ then u (tm σ ω) (tm τ ω) ω else b := by
  intro B hB
  refine measurableSet_of_key hτ (p := b ∈ B) (fun T => ?_) fun ω h => by simp [h]
  have hm : @Measurable Ω β (ℱ T) _ fun ω => u ((min (σ ω) T).untopD 0) ((min (τ ω) T).untopD 0) ω := by
    have h1 : @Measurable Ω ((Iic T × Iic T) × Ω) (ℱ T) (@Prod.instMeasurableSpace _ _ inferInstance (ℱ T))
        fun ω => ((⟨(min (σ ω) T).untopD 0, minT_le σ T ω⟩, ⟨(min (τ ω) T).untopD 0, minT_le τ T ω⟩), ω) :=
      @Measurable.prodMk _ (ℱ T) _ _ _ (ℱ T) _ _
        (@Measurable.prodMk Ω (ℱ T) (Iic T) (Iic T) _ _ (fun ω => ⟨(min (σ ω) T).untopD 0, minT_le σ T ω⟩)
          (fun ω => ⟨(min (τ ω) T).untopD 0, minT_le τ T ω⟩) ((measurable_minT hσ T).subtype_mk) ((measurable_minT hτ T).subtype_mk))
        (@measurable_id _ (ℱ T))
    exact (hu T).comp h1
  have hle : MeasurableSet[ℱ T] ({ω | σ ω ≤ τ ω} ∩ {ω | τ ω ≤ T}) := by
    have h := (measurableSet_le_time hσ hτ (@MeasurableSet.univ _ hσ.measurableSpace)).2 T
    rwa [univ_inter] at h
  have h2 : (fun ω => if σ ω ≤ τ ω ∧ τ ω ≠ ⊤ then u (tm σ ω) (tm τ ω) ω else b) ⁻¹' B ∩ {ω | τ ω ≤ T} =
      ((fun ω => u ((min (σ ω) T).untopD 0) ((min (τ ω) T).untopD 0) ω) ⁻¹' B ∩ ({ω | σ ω ≤ τ ω} ∩ {ω | τ ω ≤ T})) ∪
        (({ω | τ ω ≤ T} \ ({ω | σ ω ≤ τ ω} ∩ {ω | τ ω ≤ T})) ∩ {_ω | b ∈ B}) := by
    have hT : ∀ ω, τ ω ≤ T → τ ω ≠ ⊤ := fun ω h h' => by rw [h'] at h; exact absurd (top_le_iff.1 h) WithTop.coe_ne_top
    ext ω
    constructor
    · rintro ⟨h1, h⟩
      replace h1 : (if σ ω ≤ τ ω ∧ τ ω ≠ ⊤ then u (tm σ ω) (tm τ ω) ω else b) ∈ B := h1
      replace h : τ ω ≤ T := h
      by_cases h5 : σ ω ≤ τ ω
      · refine Or.inl ⟨?_, h5, h⟩
        rw [ite_eq_left ⟨h5, hT ω h⟩] at h1
        show u ((min (σ ω) T).untopD 0) ((min (τ ω) T).untopD 0) ω ∈ B
        rw [min_eq_left h, min_eq_left (h5.trans h)]; exact h1
      · rw [ite_eq_right fun h' => h5 h'.1] at h1
        exact Or.inr ⟨⟨h, fun h' => h5 h'.1⟩, h1⟩
    · rintro (⟨h1, h5, h⟩ | ⟨⟨h, hn⟩, hb⟩)
      · refine ⟨?_, h⟩
        replace h1 : u ((min (σ ω) T).untopD 0) ((min (τ ω) T).untopD 0) ω ∈ B := h1
        replace h : τ ω ≤ T := h
        replace h5 : σ ω ≤ τ ω := h5
        rw [min_eq_left h, min_eq_left (h5.trans h)] at h1
        show (if σ ω ≤ τ ω ∧ τ ω ≠ ⊤ then u (tm σ ω) (tm τ ω) ω else b) ∈ B
        rw [ite_eq_left ⟨h5, hT ω h⟩]; exact h1
      · refine ⟨?_, h⟩
        show (if σ ω ≤ τ ω ∧ τ ω ≠ ⊤ then u (tm σ ω) (tm τ ω) ω else b) ∈ B
        rw [ite_eq_right fun h' => hn ⟨h'.1, h⟩]; exact hb
  rw [h2]
  exact MeasurableSet.union (MeasurableSet.inter (hm hB) hle)
    (MeasurableSet.inter (MeasurableSet.diff (hτ T) hle) (MeasurableSet.const _))

/-- What is known at the time `q` is known at `τ` on the event `q ≤ τ`. -/
theorem measurableSet_before {ℱ : Filtration ℝ≥0 mΩ} (hτ : IsStoppingTime ℱ τ) (q : ℝ≥0) {A : Set Ω} (hA : MeasurableSet[ℱ q] A) :
    MeasurableSet[hτ.measurableSpace] (A ∩ {ω | (q : WithTop ℝ≥0) ≤ τ ω}) := by
  have hq := isStoppingTime_const ℱ q
  have h : MeasurableSet[hq.measurableSpace] A := by rwa [IsStoppingTime.measurableSpace_const]
  exact measurableSet_le_time hq hτ h

/-! ## A field on `x < n` read from the field left of a later cut -/

/-- The part `x < n` of the strip. -/
def upTo (n : ℕ) : Window := win {z | z ∈ stripArea ∧ z.re < n}

theorem mem_upTo {n : ℕ} {z : ℂ} : z ∈ points (upTo n) ↔ z ∈ stripArea ∧ z.re < n := by
  have h : IsOpen {z : ℂ | z ∈ stripArea ∧ z.re < n} := S06O1.isOpen_strip.inter (isOpen_lt Complex.continuous_re continuous_const)
  show z ∈ interior _ ↔ _
  rw [h.interior_eq]; rfl

theorem upTo_le (n : ℕ) : upTo n ≤ quantumStrip := fun z hz => by
  have h := (mem_upTo.1 hz).1
  exact (S06O2.points_strip ▸ h : z ∈ points quantumStrip)

theorem corr_add (γ : ℝ) (c : ℂ) : corr γ (fun z => z + c) = fun _ => 0 := by
  funext z; unfold corr; simp

theorem mem_leftStrip {z : ℂ} : z ∈ points leftStrip ↔ z ∈ stripArea ∧ z.re < 0 := by
  have h : IsOpen {z : ℂ | z ∈ stripArea ∧ z.re < 0} := S06O1.isOpen_strip.inter (isOpen_lt Complex.continuous_re continuous_const)
  show z ∈ interior _ ↔ _
  rw [h.interior_eq]; rfl

theorem conf_back (n : ℕ) (d : ℝ) (h : (n : ℝ) ≤ d) : Conf (fun z => z + ((-d : ℝ) : ℂ)) (upTo n) leftStrip :=
  ⟨by fun_prop, fun a _ b _ hab => add_right_cancel hab, fun z hz => by
    obtain ⟨⟨h1, h2⟩, h3⟩ := mem_upTo.1 hz
    refine mem_leftStrip.2 ⟨⟨by simpa using h1, by simpa using h2⟩, ?_⟩
    simp only [Complex.add_re, Complex.ofReal_re]; linarith⟩

/-- The field on `x < n`, from the field `p` left of a cut at `d`, in the chart of that cut. (For `d < n` the cut `n` is used.) -/
def readBack (n : ℕ) (q : Fld leftStrip × ℝ) : Fld (upTo n) := chg 1 (upTo n) (fun z => z + ((-(max q.2 n) : ℝ) : ℂ)) q.1

theorem measurable_readBack (n : ℕ) : Measurable (readBack n) :=
  S05M6.meas_family 1 (F := fun (d : ℝ) z => z + ((-(max d n) : ℝ) : ℂ)) (fun d => conf_back n _ (le_max_right _ _)) fun z _ => by
    have h : Measurable fun d : ℝ => -(max d n) := (measurable_id.max measurable_const).neg
    exact measurable_const.add (Complex.measurable_ofReal.comp h)

theorem readBack_eq (n : ℕ) {d : ℝ} (hd : (n : ℝ) ≤ d) (K : Fld quantumStrip) :
    readBack n (restrictField leftStrip (slide d K), d) = restrictField (upTo n) K := by
  have h1 : slide d K = chg 1 quantumStrip (fun z => z + (d : ℂ)) K := by
    unfold slide S03F1.comp chg; rw [corr_add]
  have hs : Conf (fun z => z + (d : ℂ)) quantumStrip quantumStrip :=
    ⟨by fun_prop, fun a _ b _ hab => add_right_cancel hab, S06O2.points_shift d⟩
  have hl : Conf id leftStrip quantumStrip := ⟨differentiableOn_id, injOn_id _, S06O3.left_le⟩
  have hsl : Conf (fun z => z + (d : ℂ)) leftStrip quantumStrip :=
    ⟨by fun_prop, fun a _ b _ hab => add_right_cancel hab, fun z hz => hs.maps (S06O3.left_le hz)⟩
  unfold readBack
  simp only [max_eq_left hd]
  rw [h1, ← chg_id_restrict 1 S06O3.left_le, chg_comp 1 hs hl, ← chg_id_restrict 1 (upTo_le n)]
  show chg 1 (upTo n) (fun z => z + ((-d : ℝ) : ℂ)) (chg 1 leftStrip (fun z => z + (d : ℂ)) K) = _
  rw [chg_comp 1 hsl (conf_back n d hd)]
  congr 1
  funext z
  simp

/-- A map into the fields on the strip is known if its restrictions to `x < n` are. -/
theorem measurable_of_upTo {X : Type} [MeasurableSpace X] {G : X → Fld quantumStrip}
    (h : ∀ n, Measurable fun x => restrictField (upTo n) (G x)) : Measurable G := by
  refine Lib.N2_3R.measurable_fld_iff.2 fun φ => ?_
  obtain ⟨R, hR⟩ := φ.hasCompactSupport.isCompact.isBounded.subset_closedBall 0
  obtain ⟨n, hn⟩ := exists_nat_gt R
  have hs : tsupport φ ⊆ points (upTo n) := fun z hz => by
    refine mem_upTo.2 ⟨S06O2.points_strip ▸ φ.tsupport_subset hz, ?_⟩
    have h1 := hR hz
    rw [mem_closedBall_zero_iff] at h1
    exact ((Complex.re_le_norm z).trans h1).trans_lt hn
  have h1 := Lib.N2_3R.measurable_fld_iff.1 (h n) (asTest (upTo n) φ)
  refine (congrArg Measurable (funext fun x => ?_)).mp h1
  rw [Lib.N2_3R.restrictField_apply (upTo_le n)]
  congr 1
  ext z
  have h2 : ∀ z, asTest (upTo n) φ z = φ z := fun z => congrFun (Lib.N2_3.coe_asTest φ hs) z
  rw [S03F1.asTest_apply (upTo_le n), h2]

end MoT.S06P1B
