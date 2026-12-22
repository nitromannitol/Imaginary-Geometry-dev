import IGBlueprint.Lib.N40_2RepTilt
import IGBlueprint.Lib.N30_1PastRadial
import IGBlueprint.Lib.N20_1T

/-!
# Node 40.2, repaired form: the path does not change before it meets the support of the shift

`tilt_agree`: for almost every field `b` the paths which are read from `b` and from `b + θ` agree as long as the first one
does not meet the support of `θ`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_2Rep
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N40_2Cor
open LQGMetric LQGMetric.MarkovZB
open IGBlueprint.Lib.N20_1T (tipM measurable_tipM tipM_eq)

variable {p : Seed} {a : CircleWord} {S : List (ℝ × ℤ)} {j : ℕ} {θ K : ℝ}

/-- The path keeps the distance `1/(n+1)` from the set `A` up to the time `t`. -/
def away (A : Set ℂ) (n : ℕ) (t : ℝ≥0) : Set PastR :=
  {z | ∀ s : ℚ, tipM (min (s : ℝ).toNNReal t) z.1 ∉ thickening (((n : ℝ) + 1)⁻¹) A}

theorem measurableSet_away (A : Set ℂ) (n : ℕ) (t : ℝ≥0) : MeasurableSet (away A n t) := by
  rw [show away A n t = ⋂ s : ℚ, {z | tipM (min (s : ℝ).toNNReal t) z.1 ∈ (thickening (((n : ℝ) + 1)⁻¹) A)ᶜ} from by
    ext z; simp [away]]
  exact MeasurableSet.iInter fun s => ((measurable_tipM _).comp measurable_fst) isOpen_thickening.measurableSet.compl

theorem tipM_past {d : Radial} (h : Fine d) (hc : d ∈ N21_3.Cset) {s t : ℝ≥0} (hs : s ≤ t) :
    tipM s (d.past t).1 = d.tip s := by
  have h1 : EqOn (d.past t).1 d.W (Icc 0 s) := fun u hu => by
    show d.W (min t u) = d.W u
    rw [min_eq_right (hu.2.trans hs)]
  have h2 := h.2.2 s (by rw [h.1]; exact ENNReal.coe_lt_top)
  have h3 : Continuous (d.past t).1 := hc.1.comp (continuous_const.min continuous_id)
  rw [tipM_eq h3 ((N30_1PastRadial.diskGenerated_congr_past h1).2 h2)]
  exact (N30_1PastRadial.radial_congr_past h1).2.2.2

theorem continuous_tip {d : Radial} (h : Fine d) : Continuous d.tip := by
  have h1 := h.2.1
  rw [h.1] at h1
  exact continuousOn_univ.1 (h1.mono fun t _ => ENNReal.coe_lt_top)

theorem away_iff {d : Radial} (h : Fine d) (hc : d ∈ N21_3.Cset) (A : Set ℂ) (n : ℕ) (t : ℝ≥0) :
    d.past t ∈ away A n t ↔ ∀ s ≤ t, d.tip s ∉ thickening (((n : ℝ) + 1)⁻¹) A := by
  constructor
  · intro h1 s hs
    have h2 : Continuous fun u => d.tip (min u t) := (continuous_tip h).comp (continuous_id.min continuous_const)
    have h3 : IsClosed {u | d.tip (min u t) ∈ (thickening (((n : ℝ) + 1)⁻¹) A)ᶜ} :=
      isOpen_thickening.isClosed_compl.preimage h2
    have h4 : ∀ u, u ∈ {u | d.tip (min u t) ∈ (thickening (((n : ℝ) + 1)⁻¹) A)ᶜ} := fun u =>
      dense_rat.induction_on (p := fun u => u ∈ {u | d.tip (min u t) ∈ (thickening (((n : ℝ) + 1)⁻¹) A)ᶜ}) u h3
        fun q => by
          have := h1 q
          rwa [tipM_past h hc (min_le_right _ _)] at this
    have h5 := h4 s
    simp only [mem_ofPred_eq, min_eq_left hs] at h5
    exact h5
  · intro h1 s
    rw [tipM_past h hc (min_le_right _ _)]
    exact h1 _ (min_le_right _ _)

theorem residual_of_away {d : Radial} (h : Fine d) (hc : d ∈ N21_3.Cset) (φ : zsSub (dWin : Set ℂ)) {n : ℕ} {t : ℝ≥0}
    (h1 : d.past t ∈ away (tsupport φ.1) n t) : (d.residual t).Nonempty ∧ tsupport φ.1 ⊆ d.residual t := by
  refine ⟨residual_nonempty h t, fun z hz => ⟨?_, ?_⟩⟩
  · rw [← points_dWin]; exact φ.2.2.2 hz
  · rintro ⟨s, hs, rfl⟩
    exact (away_iff h hc _ n t).1 h1 s hs.2 (self_subset_thickening (by positivity) _ hz)

theorem exists_away {d : Radial} (h : Fine d) (hc : d ∈ N21_3.Cset) (φ : zsSub (dWin : Set ℂ)) {t : ℝ≥0}
    (h1 : Disjoint (tsupport φ.1) (d.trace t)) : ∃ n, d.past t ∈ away (tsupport φ.1) n t := by
  have h2 : IsCompact (d.trace t) := isCompact_Icc.image (continuous_tip h)
  obtain ⟨δ, hδ, h3⟩ := (show IsCompact (tsupport φ.1) from φ.2.2.1).exists_thickening_subset_open
    h2.isClosed.isOpen_compl fun z hz => h1.notMem_of_mem_left hz
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  refine ⟨n, (away_iff h hc _ n t).2 fun s hs h4 => ?_⟩
  exact h3 (thickening_mono (by rw [one_div] at hn; exact hn.le) _ h4) ⟨s, ⟨zero_le, hs⟩, rfl⟩

/-- A property which holds for almost every field holds for the shifted field. -/
theorem quasi' (hq : 0 < p.q) (ho : a.ordered) (hf : ∀ᵐ d ∂rlaw p a, Fine d) (φ : zsSub (dWin : Set ℂ))
    {P : DiskField → Prop} (h0 : ∀ᵐ b ∂fieldLaw p a, P b) : ∀ᵐ b ∂fieldLaw p a, P (b + regular dWin φ.1) := by
  have h1 : ∀ᵐ b ∂fieldLaw p a, b ∉ toMeasurable (fieldLaw p a) {b | ¬ P b} := by
    rw [ae_iff]; simp only [not_not]
    show (fieldLaw p a) (toMeasurable _ _) = 0
    rw [measure_toMeasurable]; exact ae_iff.1 h0
  filter_upwards [quasi hq ho hf φ (measurableSet_toMeasurable _ _) h1] with b hb
  by_contra hn
  exact hb (subset_toMeasurable _ _ hn)

theorem From.fine {d : Radial} (h : From S j a d) : Fine d := ⟨h.reg.life, h.reg.valid⟩

/-- Two numbers with the same strict rational bounds. -/
theorem eq_of_rat_bounds {x y : ℝ} (h1 : ∀ c : ℚ, x < c → y < c) (h2 : ∀ c : ℚ, (c : ℝ) < x → (c : ℝ) < y) : y = x := by
  rcases lt_trichotomy x y with h | h | h
  · obtain ⟨c, hc, hc'⟩ := exists_rat_btwn h
    exact absurd (h1 c hc) (not_lt.2 hc'.le)
  · exact h.symm
  · obtain ⟨c, hc, hc'⟩ := exists_rat_btwn h
    exact absurd (h2 c hc') (not_lt.2 hc.le)

theorem tilt_coord {F : CircleWord → DiskField → Radial} (hF : Choice p F) (hq : 0 < p.q) (ho : a.ordered) (hl : a.legal)
    (hf : ∀ᵐ d ∂rlaw p a, From S j a d) (φ : zsSub (dWin : Set ℂ)) (t : ℝ≥0) (n : ℕ) {κ : PastR → ℝ} (hκ : Measurable κ) :
    ∀ᵐ b ∂fieldLaw p a, (F a b).past t ∈ away (tsupport φ.1) n t →
      κ ((F a (b + regular dWin φ.1)).past t) = κ ((F a b).past t) := by
  have hA := measurableSet_away (tsupport φ.1) n t
  have hr : ∀ᵐ d ∂rlaw p a, d.past t ∈ away (tsupport φ.1) n t → (d.residual t).Nonempty ∧ tsupport φ.1 ⊆ d.residual t :=
    hf.mono fun d hd => residual_of_away hd.fine hd.reg.cont φ
  have h1 (c : ℚ) := tilt_past hF hq ho hl (hf.mono fun d hd => hd.fine) t
    (hA.inter (measurableSet_lt hκ (measurable_const (a := (c : ℝ))))) φ (hr.mono fun d hd h => hd h.1)
  have h2 (c : ℚ) := tilt_past hF hq ho hl (hf.mono fun d hd => hd.fine) t
    (hA.inter (measurableSet_lt (measurable_const (a := (c : ℝ))) hκ)) φ (hr.mono fun d hd h => hd h.1)
  filter_upwards [ae_all_iff.2 h1, ae_all_iff.2 h2] with b h3 h4 h5
  exact eq_of_rat_bounds (fun c hc => (h3 c ⟨h5, hc⟩).2) fun c hc => (h4 c ⟨h5, hc⟩).2

/-- Two continuous functions which agree at the rational times up to `t` agree up to `t`. -/
theorem eq_upto {f g : ℝ≥0 → ℝ} (hf : Continuous f) (hg : Continuous g) {t : ℝ≥0}
    (h : ∀ q : ℚ, (q : ℝ).toNNReal ≤ t → g (q : ℝ).toNNReal = f (q : ℝ).toNNReal) : ∀ s ≤ t, g s = f s := by
  have hc : IsClosed {s | g s = f s} := isClosed_eq hg hf
  have h1 : Iio t ⊆ {s | g s = f s} := by
    refine (dense_rat.open_subset_closure_inter isOpen_Iio).trans (closure_minimal ?_ hc)
    rintro _ ⟨h2, q, rfl⟩
    exact h q (le_of_lt h2)
  intro s hs
  rcases hs.lt_or_eq with h2 | rfl
  · exact h1 h2
  · rcases eq_or_ne s 0 with rfl | h0
    · have := h 0 (by simp)
      simpa using this
    · have h3 : s ∈ closure (Iio s) := by rw [closure_Iio' ⟨0, pos_iff_ne_zero.2 h0⟩]; exact mem_Iic.2 le_rfl
      exact closure_minimal h1 hc h3

/-- **The path does not change before it meets the support of the shift.** -/
theorem tilt_agree {F : CircleWord → DiskField → Radial} (hF : Choice p F) (hp : p.sector K) (hs : Stage p S j θ)
    (hS : shape a = S) (ho : a.ordered) (φ : zsSub (dWin : Set ℂ)) :
    ∀ᵐ b ∂fieldLaw p a, From S j a (F a (b + regular dWin φ.1)) ∧
      ∀ t, Disjoint (tsupport φ.1) ((F a b).trace t) →
        ∀ s ≤ t, (F a (b + regular dWin φ.1)).W s = (F a b).W s ∧
          ∀ i, (F a (b + regular dWin φ.1)).V i s = (F a b).V i s := by
  have hq : 0 < p.q := hp.2.2.1.1
  have hl := (hs.strict hp hS ho).legal
  have hf := hs.ae_from hp hS ho
  have h0 : ∀ᵐ b ∂fieldLaw p a, From S j a (F a b) := ae_read (q := fun x => From S j a x.1) hF hq ho hl
    (ae_dlaw_fst hq ho hf)
  have hf' : ∀ᵐ d ∂rlaw p a, Fine d := hf.mono fun d hd => hd.fine
  have h1 := quasi' hq ho hf' φ h0
  have hW (q : ℚ) (n : ℕ) := tilt_coord hF hq ho hl hf φ (q : ℝ).toNNReal n
    (κ := fun z => z.1 (q : ℝ).toNNReal) ((measurable_pi_apply _).comp measurable_fst)
  have hV (q : ℚ) (n i : ℕ) := tilt_coord hF hq ho hl hf φ (q : ℝ).toNNReal n
    (κ := fun z => z.2.1 i (q : ℝ).toNNReal) ((measurable_pi_apply _).comp ((measurable_pi_apply i).comp measurable_snd.fst))
  filter_upwards [h0, h1, ae_all_iff.2 fun q => ae_all_iff.2 (hW q),
    ae_all_iff.2 fun q => ae_all_iff.2 fun n => ae_all_iff.2 (hV q n)] with b h2 h3 h4 h5
  refine ⟨h3, fun t ht => ?_⟩
  have key (q : ℚ) (hqt : (q : ℝ).toNNReal ≤ t) : ∃ n, (F a b).past (q : ℝ).toNNReal ∈
      away (tsupport φ.1) n (q : ℝ).toNNReal :=
    exists_away h2.fine h2.reg.cont φ (ht.mono_right (image_mono (Icc_subset_Icc le_rfl hqt)))
  have e (x : ℝ≥0) : min x x = x := min_self x
  have k1 := eq_upto h2.reg.cont.1 h3.reg.cont.1 (t := t) fun q hqt => by
    obtain ⟨n, hn⟩ := key q hqt
    have := h4 q n hn
    simpa [Radial.past] using this
  have k2 (i : ℕ) := eq_upto (h2.reg.cont.2 i) (h3.reg.cont.2 i) (t := t) fun q hqt => by
    obtain ⟨n, hn⟩ := key q hqt
    have := h5 q n i hn
    simpa [Radial.past] using this
  exact fun s hs => ⟨k1 s hs, fun i => k2 i s hs⟩

end IGBlueprint.Lib.N40_2Rep
