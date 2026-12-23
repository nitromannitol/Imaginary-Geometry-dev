import IGBlueprint.Lib.N79_1PosFrmSec
import IGBlueprint.Lib.N79_1PosFrmMean

/-!
# `RemainderStep` of 79.1: decay of the second moments

`decay`: in the slanted strip of half width `w s` the remainder `G` satisfies `E (G z) ^ 2 ≤ D (edge z / s) ^ 2`. For a square integrable `X` the
function `z ↦ E (X G z)` is harmonic and bounded in the wider strip and tends to 0 at the edges; `DecayStep` bounds it by the distance to the
edges, and then `X = G z` is taken.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N79_1Pos.Frm

open IGBlueprint IGBlueprint.Lib LQGMetric QuantumZipper InteractingSLE.GFF
open IGBlueprint.Lib.N79_1Pos.Fld (edge slant DecayStep)

variable {s k : ℝ} {E σ : ℂ → ℂ} {U O : Window} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {h v : Ω → Fld U}

omit [IsProbabilityMeasure P] in
theorem cs {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) {a b : ℝ} (ha : ∫ ω, X ω ^ 2 ∂P ≤ a) (hb : ∫ ω, Y ω ^ 2 ∂P ≤ b) :
    ∫⁻ ω, ‖X ω * Y ω‖ₑ ∂P ≤ ENNReal.ofReal √(a * b) := by
  have ha0 : 0 ≤ a := (integral_nonneg fun ω => sq_nonneg (X ω)).trans ha
  have hb0 : 0 ≤ b := (integral_nonneg fun ω => sq_nonneg (Y ω)).trans hb
  have e : ∀ {Z : Ω → ℝ} {c : ℝ}, MemLp Z 2 P → ∫ ω, Z ω ^ 2 ∂P ≤ c → ∫⁻ ω, ‖Z ω‖ₑ ^ (2 : ℝ) ∂P ≤ ENNReal.ofReal c := fun {Z c} hZ hc => by
    refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal hc)
    rw [ofReal_integral_eq_lintegral_ofReal hZ.integrable_sq (Eventually.of_forall fun _ => sq_nonneg _)]
    refine lintegral_congr fun ω => ?_
    rw [ENNReal.rpow_two, Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq P Real.HolderConjugate.two_two hX.1.enorm hY.1.enorm
  simp only [Pi.mul_apply] at h1
  simp only [enorm_mul]
  refine h1.trans ?_
  rw [Real.sqrt_mul ha0, ENNReal.ofReal_mul (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
    ← ENNReal.ofReal_rpow_of_nonneg ha0 (by norm_num), ← ENNReal.ofReal_rpow_of_nonneg hb0 (by norm_num)]
  gcongr
  · exact e hX ha
  · exact e hY hb

theorem isOpen_slant (s m c w : ℝ) : IsOpen (slant s m c w) :=
  (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_lt (f := fun z : ℂ => |z.im - (c + m * z.re)|) (by fun_prop) continuous_const)

theorem edge_cont (s : ℝ) : Continuous (edge s) :=
  Complex.continuous_re.min (continuous_const.sub Complex.continuous_re)

theorem edge_slant {m c w : ℝ} {z : ℂ} (hz : z ∈ slant s m c w) : 0 < edge s z :=
  lt_min hz.1.1 (sub_pos.2 hz.1.2)

/-- Bumps with centres in the narrower strip stay in the wider one. -/
theorem ball_slant {m c w' w'' : ℝ} (hk : 0 < k) (hk2 : k ≤ 1 / 2) (hkm : k * (1 + |m|) ≤ w'' - w') {z : ℂ}
    (hz : z ∈ slant s m c w') : closedBall z (k * edge s z) ⊆ slant s m c w'' := by
  intro w hw
  have he := edge_slant hz
  have h1 : |(w - z).re| ≤ k * edge s z := (Complex.abs_re_le_norm (w - z)).trans (by rwa [mem_closedBall, dist_eq_norm] at hw)
  have h2 : |(w - z).im| ≤ k * edge s z := (Complex.abs_im_le_norm (w - z)).trans (by rwa [mem_closedBall, dist_eq_norm] at hw)
  have h3 : edge s z ≤ z.re := min_le_left _ _
  have h4 : edge s z ≤ s - z.re := min_le_right _ _
  have h5 := edge_half s z
  have h6 : |z.im - (c + m * z.re)| < w' * s := hz.2
  have h7 : |m * (w - z).re| ≤ |m| * (k * edge s z) := by rw [abs_mul]; gcongr
  have h8 : k * edge s z ≤ edge s z / 2 := by nlinarith
  have h9 : k * edge s z * (1 + |m|) ≤ (w'' - w') * s := by
    calc k * edge s z * (1 + |m|) = k * (1 + |m|) * edge s z := by ring
      _ ≤ (w'' - w') * edge s z := by gcongr
      _ ≤ (w'' - w') * s := by
        have : 0 ≤ w'' - w' := le_trans (by positivity) hkm
        gcongr; linarith
  rw [Complex.sub_re] at h1 h7
  rw [Complex.sub_im] at h2
  rw [abs_le] at h1 h2 h7
  rw [abs_lt] at h6
  refine ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, ?_⟩
  show |w.im - (c + m * w.re)| < w'' * s
  rw [abs_lt]
  constructor <;> nlinarith [h2.1, h2.2, h6.1, h6.2, h7.1, h7.2]

/-- A harmonic version which is measurable in both variables. -/
def Version (H : Rd s E σ U O) (h v : Ω → Fld U) (P : Measure Ω) (G : Ω × ℂ → ℝ) : Prop :=
  Measurable G ∧ ∀ᵐ ω ∂P, ∃ g, Harmonic (points O) g ∧ (∀ φ : Test O, rem H h v ω φ = ∫ z, g z * φ z) ∧ ∀ y ∈ points O, G (ω, y) = g y

omit [IsProbabilityMeasure P] in
theorem rem_tst {H : Rd s E σ U O} {G : Ω × ℂ → ℝ} (hG : Version H h v P G) {z : ℂ} (hz : 0 < k * edge s z)
    (hb : closedBall z (k * edge s z) ⊆ (O : Set ℂ)) : ∀ᵐ ω ∂P, rem H h v ω (tst s k O z) = G (ω, z) := by
  filter_upwards [hG.2] with ω ⟨g, hg, hp, hgG⟩
  unfold tst
  rw [dite_eq_left ⟨hz, hb⟩, map_smul, hp, coe_bumpTest, integral_mul_bumpFun_of_harmonic O.isOpen hg hz hb,
    hgG z (hb (mem_closedBall_self hz.le)), smul_eq_mul]
  have := bumpMass_pos
  have h0 : (k * edge s z) ^ 2 * bumpMass ≠ 0 := by positivity
  rw [mul_comm (g z), ← mul_assoc, inv_mul_cancel₀ h0, one_mul]

/-- **Decay of the second moments.** -/
theorem decay (hdec : DecayStep) (m : ℝ) {w w' w'' : ℝ} (hw : 0 < w) (hw' : w < w') (hw'' : w' < w'') :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {s c : ℝ} {E σ : ℂ → ℂ} {U O : Window} (H : Rd s E σ U O), 0 < s → (w'' - w') * s ≤ 6 → slant s m c w'' ⊆ points O →
      ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h v : Ω → Fld U}, IsZeroBoundaryGFF U h P →
        IsMarkovDecomposition H.W U h v P → ∀ {G : Ω × ℂ → ℝ}, Version H h v P G →
          ∀ z ∈ slant s m c w, ∫⁻ ω, ENNReal.ofReal (G (ω, z) ^ 2) ∂P ≤ ENNReal.ofReal (D * (edge s z / s) ^ 2) := by
  obtain ⟨C, hC0, hC⟩ := hdec m w w' hw hw'
  set k := min (1 / 2) ((w'' - w') / (1 + |m|)) with hkd
  have hm1 : 0 < 1 + |m| := by positivity
  have hk : 0 < k := lt_min (by norm_num) (div_pos (by linarith) hm1)
  have hk2 : k ≤ 1 / 2 := min_le_left _ _
  have hkm : k * (1 + |m|) ≤ w'' - w' := by rw [← le_div_iff₀ hm1]; exact min_le_right _ _
  set V := 4 * var1 k with hV
  have hV0 : 0 ≤ V := mul_nonneg (by norm_num) (var1_nonneg hk)
  refine ⟨C ^ 2 * V, by positivity, ?_⟩
  intro s c E σ U O H hs hs6 hO Ω _ P _ h v hh d G hG z0 hz0
  have hks : k * s ≤ 6 := by
    refine le_trans ?_ hs6
    have : k ≤ w'' - w' := by nlinarith [abs_nonneg m]
    gcongr
  have hb : ∀ z ∈ slant s m c w', closedBall z (k * edge s z) ⊆ (O : Set ℂ) := fun z hz => (ball_slant hk hk2 hkm hz).trans hO
  have hp : ∀ z ∈ slant s m c w', 0 < k * edge s z := fun z hz => mul_pos hk (edge_slant hz)
  have hsO : slant s m c w' ⊆ points O := fun z hz => hb z hz (mem_closedBall_self (hp z hz).le)
  have hGz : ∀ z ∈ slant s m c w', MemLp (fun ω => G (ω, z)) 2 P ∧ ∫ ω, G (ω, z) ^ 2 ∂P ≤ V := fun z hz => by
    have h1 := rem_tst hG (hp z hz) (hb z hz)
    refine ⟨(memLp_congr_ae h1).1 (memLp_rem H hh d _), ?_⟩
    refine le_trans (le_of_eq (integral_congr_ae ?_)) (var_rem H hh d hk hk2 hks z)
    filter_upwards [h1] with ω hω
    show G (ω, z) ^ 2 = _
    rw [hω]
  have hww : slant s m c w ⊆ slant s m c w' := fun z hz => ⟨hz.1, hz.2.trans (by gcongr)⟩
  -- one variable
  have key : ∀ X : Ω → ℝ, Measurable X → MemLp X 2 P → ∀ z ∈ slant s m c w,
      |∫ ω, X ω * G (ω, z) ∂P| ≤ C * √((∫ ω, X ω ^ 2 ∂P) * V) * (edge s z / s) := by
    intro X hXm hX
    set B := √((∫ ω, X ω ^ 2 ∂P) * V) with hB
    have hcs : ∀ z ∈ slant s m c w', ∫⁻ ω, ‖X ω * G (ω, z)‖ₑ ∂P ≤ ENNReal.ofReal B := fun z hz => cs hX (hGz z hz).1 le_rfl (hGz z hz).2
    have hharm := harm_mean (S := ⟨slant s m c w', isOpen_slant s m c w'⟩) hG.1 hXm (Real.sqrt_nonneg _)
      (hG.2.mono fun ω ⟨g, hg, _, hgG⟩ => ⟨g, hg.mono hsO, fun z hz => hgG z (hsO hz)⟩) hcs
    have hlim : ∀ q : ℂ, edge s q = 0 → Tendsto (fun z => ∫ ω, X ω * G (ω, z) ∂P) (𝓝[slant s m c w'] q) (𝓝 0) := fun q hq => by
      have h1 : Tendsto (edge s) (𝓝[slant s m c w'] q) (𝓝 0) := by
        rw [← hq]; exact (edge_cont s).continuousAt.continuousWithinAt
      refine (weak_rem H ⟨z0, hsO (hww hz0)⟩ hh d hk hk2 hks h1 hX).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      refine integral_congr_ae ?_
      filter_upwards [rem_tst hG (hp z hz) (hb z hz)] with ω hω
      show X ω * _ = _
      rw [hω]
    refine hC s c B _ hs hharm (fun z hz => ?_) ⟨∅, finite_empty, fun y _ _ => hlim _ ?_, fun y _ _ => hlim _ ?_⟩
    · have h1 := (enorm_integral_le_lintegral_enorm (fun ω => X ω * G (ω, z)) (μ := P)).trans (hcs z hz)
      rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _)] at h1
    · simp [edge, hs.le]
    · simp [edge, hs.le]
  obtain ⟨hL, -⟩ := hGz z0 (hww hz0)
  have h1 := key (fun ω => G (ω, z0)) (hG.1.comp (measurable_id.prodMk measurable_const)) hL z0 hz0
  rw [← ofReal_integral_eq_lintegral_ofReal hL.integrable_sq (Eventually.of_forall fun _ => sq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  set a := ∫ ω, G (ω, z0) ^ 2 ∂P with ha
  have ha0 : 0 ≤ a := integral_nonneg fun ω => sq_nonneg _
  have e1 : ∫ ω, G (ω, z0) * G (ω, z0) ∂P = a := by rw [ha]; simp only [sq]
  set t := edge s z0 / s with ht
  have ht0 : 0 ≤ t := div_nonneg (edge_slant hz0).le hs.le
  rw [e1, abs_of_nonneg ha0, Real.sqrt_mul ha0] at h1
  have h2 := Real.sq_sqrt ha0
  have h3 := Real.sq_sqrt hV0
  rcases eq_or_lt_of_le (Real.sqrt_nonneg a) with h0 | h0
  · have h5 : a = 0 := by rw [← h0] at h2; simpa using h2.symm
    rw [h5]; positivity
  · have h4 : √a ≤ C * √V * t := by
      refine le_of_mul_le_mul_left ?_ h0
      calc √a * √a = a := by rw [← sq, h2]
        _ ≤ _ := h1
        _ = _ := by ring
    calc a = √a ^ 2 := h2.symm
      _ ≤ (C * √V * t) ^ 2 := by gcongr
      _ = C ^ 2 * V * t ^ 2 := by rw [mul_pow, mul_pow, h3]

end IGBlueprint.Lib.N79_1Pos.Frm
