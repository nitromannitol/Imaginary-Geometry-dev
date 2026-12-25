import MoT.S06P7B
import MoT.S06P7D
import MoT.S06P6

/-!
# P7, part E: the identity for tests on `x > -l` (text 09-marks 210 to 272)

For the observations of level `1/(n+1)` one attempt (`S06P6.attempt`) at every try for the `k`-th entry; at most one of them succeeds. Then
`n → ∞`: the successful one exists, and its distance to the entry tends to infinity, so the error tends to zero.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S06P7

open Anc6 Sk06 S06P2 S06P6

variable {γ w : ℝ} {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {𝒢 : Filtration ℝ≥0 mΩ} {D : ℝ≥0 → Ω → ℝ}
  {S : ℕ → Ω → ℝ≥0} {H : ℝ≥0 → Ω → Fld quantumStrip} {pos : ℝ≥0 → Ω → ℝ} {r : ℝ}

variable (γ D S H r) in
/-- The `i`-th observation of level `ε` comes before the `k`-th entry, in its gap; the initial information is in `A`, the earlier marks in `B`. -/
def Good (k : ℕ) (A : Set Ω) (B : Set (Fin k → Fld quantumStrip)) (ε : ℝ) (i : ℕ) : Set Ω :=
  {ω | (ω ∈ A ∧ (fun i : Fin k => mark D S H r i ω) ∈ B) ∧ obs D S H γ ε i ω ≠ ⊤ ∧ Before D S H ω r k (tm (obs D S H γ ε i) ω)}

variable (γ D S H r) in
/-- The error of the `i`-th observation of level `ε`. -/
def errAt (C l ε : ℝ) (i : ℕ) (ω : Ω) : ℝ≥0∞ :=
  outErr C (coefSize (coefs (H (tm (obs D S H γ ε i) ω) ω))) (distR r (H (tm (obs D S H γ ε i) ω) ω) - l)

/-- **One attempt**, with the marks of the exact list. -/
theorem one_try : ∃ C : ℝ, 0 < C ∧ ∀ {γ w : ℝ}, γ ∈ Ioo 0 2 → 0 < w → w < γ ^ 2 / 2 →
    ∀ {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {𝒢 : Filtration ℝ≥0 mΩ}
      {D : ℝ≥0 → Ω → ℝ} {S : ℕ → Ω → ℝ≥0} {H : ℝ≥0 → Ω → Fld quantumStrip} {pos : ℝ≥0 → Ω → ℝ} {r : ℝ}
      (E : Exploration γ w P 𝒢 D S H pos) (_ : ∀ᵐ ω ∂P, Entries D S H ω r) (k : ℕ) {A : Set Ω}
      (_ : MeasurableSet[(E.stop 0).measurableSpace] A) {B : Set (Fin k → Fld quantumStrip)} (_ : MeasurableSet B)
      {ε : ℝ} (_ : 0 < ε) (i : ℕ) {l : ℝ} (_ : 0 ≤ l) {C' : Set (Fld (farStrip l))} (_ : MeasurableSet C'),
      let V := Good γ D S H r k A B ε i
      let law := hitLaw γ (-wedgeDrift γ w) r (restrictField (farStrip l) ⁻¹' C')
      let W := {ω | restrictField (farStrip l) (mark D S H r k ω) ∈ C'}
      let err := ∫⁻ ω, V.indicator 1 ω * errAt γ D S H r C l ε i ω ∂P
      NullMeasurableSet V P ∧
        ∫⁻ ω, V.indicator 1 ω * W.indicator 1 ω ∂P ≤ (∫⁻ ω, V.indicator 1 ω ∂P) * law + err ∧
        (∫⁻ ω, V.indicator 1 ω ∂P) * law ≤ ∫⁻ ω, V.indicator 1 ω * W.indicator 1 ω ∂P + err := by
  obtain ⟨C, hC, hat⟩ := attempt
  refine ⟨C, hC, ?_⟩
  intro γ w hγ hw hw' Ω mΩ P _ 𝒢 D S H pos r E hq k A hA B hB ε hε i l hl C' hC' V law W err
  obtain ⟨τ, hτ, he⟩ := obs_stop E hε i
  obtain ⟨σ, hσ, hes⟩ := ent_stop (r := r) E hq k
  obtain ⟨F, hF1, hF2, hF3⟩ := try_known E hq k hA hB hτ
  have key : ∀ᵐ ω ∂P, (ω ∈ V ↔ ω ∈ F ∧ HitsR r (cutField H τ ω)) ∧
      (ω ∈ V ↔ ω ∈ F ∧ ω ∈ {ω | ω ∈ Legal D S τ ∧ σ ω ≠ ⊤ ∧ τ ω ≤ σ ω ∧ Together D S ω (tm τ ω) (tm σ ω)}) ∧
      (ω ∈ V → slide (distR r (cutField H τ ω)) (cutField H τ ω) = mark D S H r k ω) ∧ tm τ ω = tm (obs D S H γ ε i) ω := by
    filter_upwards [ae_path E, hq, he, hes, hF3] with ω p q e es hF
    have e1 : tm τ ω = tm (obs D S H γ ε i) ω := by unfold tm; rw [e]
    have e2 : tm σ ω = tm (ent D S H r k) ω := by unfold tm; rw [es]
    have hV : ω ∈ V ↔ (ω ∈ A ∧ (fun i : Fin k => mark D S H r i ω) ∈ B) ∧ τ ω ≠ ⊤ ∧ Before D S H ω r k (tm τ ω) := by
      rw [e1, ← e]; rfl
    refine ⟨?_, ?_, fun h => q.seen_eq p (hV.1 h).2.2, e1⟩
    · rw [hV, hF]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨⟨⟨h2, (q.try_of p h3).1⟩, h1⟩, (q.try_of p h3).2⟩
      · rintro ⟨⟨⟨h2, h3⟩, h1⟩, h4⟩; exact ⟨h1, h2, q.before p h3 h4⟩
    · rw [hV, hF]
      simp only [← es, e2]
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨⟨⟨h2, (q.try_of p h3).1⟩, h1⟩, ⟨h2, tg_left h3.2.2⟩, h3.1, ?_, h3.2.2⟩
        rw [← coe_tm h2]; exact h3.2.1.le
      · rintro ⟨⟨⟨h2, h3⟩, h1⟩, -, h5, -, h6⟩; exact ⟨h1, h2, h5, h3.2.2.1, h6⟩
  have hVn : NullMeasurableSet V P :=
    ((hτ.measurableSpace_le _ hF1).nullMeasurableSet.inter ((tg_known E hτ hσ).null hσ.measurableSpace_le)).congr
      (by filter_upwards [key] with ω h using propext h.2.1.symm)
  have hψ : Measurable (C'.indicator (1 : Fld (farStrip l) → ℝ≥0∞)) := measurable_one.indicator hC'
  have hFm : Measurable[hτ.measurableSpace] (F.indicator (1 : Ω → ℝ≥0∞)) :=
    Measurable.indicator (@measurable_const _ _ _ hτ.measurableSpace (1 : ℝ≥0∞)) hF1
  have h := (hat hγ hw hw' E hτ r (F.indicator 1) hFm (fun ω hω => by
    have : ω ∈ F := by by_contra hn; exact hω (indicator_of_notMem hn _)
    exact hF2 ω this)).2 l hl _ hψ (fun K => indicator_le_self' (fun _ _ => zero_le_one) K |>.trans le_rfl)
  have e0 : ∀ᵐ ω ∂P, F.indicator (1 : Ω → ℝ≥0∞) ω * {ω | HitsR r (cutField H τ ω)}.indicator 1 ω = V.indicator 1 ω := by
    filter_upwards [key] with ω h
    by_cases hV : ω ∈ V
    · simp [hV, (h.1.1 hV).1, (h.1.1 hV).2]
    · by_cases h1 : ω ∈ F
      · have h2 : ¬ HitsR r (cutField H τ ω) := fun h2 => hV (h.1.2 ⟨h1, h2⟩)
        simp [hV, h2]
      · simp [hV, h1]
  have e1 : ∫⁻ ω, F.indicator (1 : Ω → ℝ≥0∞) ω * {ω | HitsR r (cutField H τ ω)}.indicator 1 ω ∂P = ∫⁻ ω, V.indicator 1 ω ∂P :=
    lintegral_congr_ae e0
  have e2 : ∫⁻ ω, F.indicator (1 : Ω → ℝ≥0∞) ω * {ω | HitsR r (cutField H τ ω)}.indicator 1 ω *
      C'.indicator 1 (restrictField (farStrip l) (slide (distR r (cutField H τ ω)) (cutField H τ ω))) ∂P =
      ∫⁻ ω, V.indicator 1 ω * W.indicator 1 ω ∂P := by
    refine lintegral_congr_ae ?_
    filter_upwards [e0, key] with ω h1 h2
    rw [h1]
    by_cases hV : ω ∈ V
    · rw [h2.2.2.1 hV]; rfl
    · simp [hV]
  have e3 : ∫⁻ ω, F.indicator (1 : Ω → ℝ≥0∞) ω * {ω | HitsR r (cutField H τ ω)}.indicator 1 ω *
      outErr C (coefSize (coefs (cutField H τ ω))) (distR r (cutField H τ ω) - l) ∂P = err := by
    refine lintegral_congr_ae ?_
    filter_upwards [e0, key] with ω h1 h2
    rw [h1]
    unfold errAt cutField
    rw [h2.2.2.2]
  have e4 : ∫⁻ K, C'.indicator 1 (restrictField (farStrip l) K) ∂hitLaw γ (-wedgeDrift γ w) r = law := by
    have : (fun K : Fld quantumStrip => C'.indicator (1 : Fld (farStrip l) → ℝ≥0∞) (restrictField (farStrip l) K)) =
      (restrictField (farStrip l) ⁻¹' C').indicator 1 := rfl
    rw [this, lintegral_indicator_one ((Lib.N2_3R.measurable_restrictField (far_sub l)) hC')]
  dsimp only at h
  rw [e1, e2, e3, e4] at h
  exact ⟨hVn, h⟩

omit mΩ in
/-- At most one term of the sum is not zero. -/
theorem sum_one {V : ℕ → Set Ω} {ω : Ω} (h : ∀ i i', ω ∈ V i → ω ∈ V i' → i = i') (f : ℕ → ℝ≥0∞) :
    (∀ i, ω ∈ V i → ∑' i, (V i).indicator 1 ω * f i = f i) ∧ ((∀ i, ω ∉ V i) → ∑' i, (V i).indicator 1 ω * f i = 0) := by
  constructor
  · intro i hi
    rw [tsum_eq_single i fun j hj => by simp [show ω ∉ V j from fun h' => hj (h j i h' hi)]]
    simp [hi]
  · intro h'; simp [h']

/-- **The identity for tests on `x > -l`.** The mark is measurable only where the entrance occurs: `hm`. -/
theorem level (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) (E : Exploration γ w P 𝒢 D S H pos)
    (hq : ∀ᵐ ω ∂P, Entries D S H ω r) (k : ℕ) (hm : AEMeasurable (fun ω => if ent D S H r k ω ≠ ⊤ then mark D S H r k ω else 0) P) {A : Set Ω}
    (hA : MeasurableSet[(E.stop 0).measurableSpace] A) {B : Set (Fin k → Fld quantumStrip)} (hB : MeasurableSet B)
    {l : ℝ} (hl : 0 ≤ l) {C' : Set (Fld (farStrip l))} (hC' : MeasurableSet C') {R : Set Ω} (hRn : NullMeasurableSet R P)
    (hR : R = {ω | (ω ∈ A ∧ (fun i : Fin k => mark D S H r i ω) ∈ B) ∧ ent D S H r k ω ≠ ⊤}) :
    P (R ∩ {ω | restrictField (farStrip l) (mark D S H r k ω) ∈ C'}) =
      P R * hitLaw γ (-wedgeDrift γ w) r (restrictField (farStrip l) ⁻¹' C') := by
  obtain ⟨C, hC, hone⟩ := one_try
  have hε : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) := fun n => by positivity
  let V : ℕ → ℕ → Set Ω := fun n i => Good γ D S H r k A B (1 / ((n : ℝ) + 1)) i
  let G : ℕ → ℕ → Ω → ℝ≥0∞ := fun n i => errAt γ D S H r C l (1 / ((n : ℝ) + 1)) i
  set law := hitLaw γ (-wedgeDrift γ w) r (restrictField (farStrip l) ⁻¹' C') with hlaw
  let W : Set Ω := {ω | restrictField (farStrip l) (if ent D S H r k ω ≠ ⊤ then mark D S H r k ω else 0) ∈ C'}
  have hWk : ∀ ω, ent D S H r k ω ≠ ⊤ → (ω ∈ {ω | restrictField (farStrip l) (mark D S H r k ω) ∈ C'} ↔ ω ∈ W) := fun ω h => by
    simp only [W, mem_ofPred_eq, ite_eq_left h]
  have hVW : ∀ n i ω, (V n i).indicator (1 : Ω → ℝ≥0∞) ω * {ω | restrictField (farStrip l) (mark D S H r k ω) ∈ C'}.indicator 1 ω =
      (V n i).indicator 1 ω * W.indicator 1 ω := fun n i ω => by
    by_cases h : ω ∈ V n i
    · simp only [indicator, hWk ω h.2.2.1]
    · simp [h]
  have h1 : ∀ n i, NullMeasurableSet (V n i) P ∧
      ∫⁻ ω, (V n i).indicator 1 ω * W.indicator 1 ω ∂P ≤ (∫⁻ ω, (V n i).indicator 1 ω ∂P) * law + ∫⁻ ω, (V n i).indicator 1 ω * G n i ω ∂P ∧
      (∫⁻ ω, (V n i).indicator 1 ω ∂P) * law ≤ ∫⁻ ω, (V n i).indicator 1 ω * W.indicator 1 ω ∂P + ∫⁻ ω, (V n i).indicator 1 ω * G n i ω ∂P :=
    fun n i => by
      rw [← lintegral_congr (hVW n i)]
      exact hone hγ hw hw' E hq k hA hB (hε n) i hl hC'
  have hRW : R ∩ {ω | restrictField (farStrip l) (mark D S H r k ω) ∈ C'} = R ∩ W := by
    ext ω
    refine and_congr_right fun h => ?_
    rw [hR] at h; exact hWk ω h.2
  rw [hRW]
  have hVn : ∀ n i, NullMeasurableSet (V n i) P := fun n i => (h1 n i).1
  have hWn : NullMeasurableSet W P := ((Lib.N2_3R.measurable_restrictField (far_sub l)).comp_aemeasurable hm).nullMeasurable hC'
  have hX : ∀ n i, AEMeasurable ((V n i).indicator (1 : Ω → ℝ≥0∞)) P := fun n i => aemeasurable_const.indicator₀ (hVn n i)
  have hWm : AEMeasurable (W.indicator (1 : Ω → ℝ≥0∞)) P := aemeasurable_const.indicator₀ hWn
  let Y : ℕ → Ω → ℝ≥0∞ := fun n ω => ∑' i, (V n i).indicator 1 ω
  let Er : ℕ → Ω → ℝ≥0∞ := fun n ω => ∑' i, (V n i).indicator 1 ω * G n i ω
  have hYm : ∀ n, AEMeasurable (Y n) P := fun n => AEMeasurable.tsum (hX n)
  -- the sums over the attempts
  have s1 : ∀ n, ∑' i, ∫⁻ ω, (V n i).indicator 1 ω ∂P = ∫⁻ ω, Y n ω ∂P := fun n => (lintegral_tsum (hX n)).symm
  have s2 : ∀ n, ∑' i, ∫⁻ ω, (V n i).indicator 1 ω * W.indicator 1 ω ∂P = ∫⁻ ω, Y n ω * W.indicator 1 ω ∂P := fun n =>
    (lintegral_tsum fun i => (hX n i).mul hWm).symm.trans (lintegral_congr fun ω => ENNReal.tsum_mul_right)
  have s3 : ∀ n, ∑' i, ∫⁻ ω, (V n i).indicator 1 ω * G n i ω ∂P ≤ ∫⁻ ω, Er n ω ∂P := fun n => tsum_lintegral_le _
  have a1 : ∀ n, ∫⁻ ω, Y n ω * W.indicator 1 ω ∂P ≤ (∫⁻ ω, Y n ω ∂P) * law + ∫⁻ ω, Er n ω ∂P := fun n => by
    rw [← s2, ← s1, ← ENNReal.tsum_mul_right]
    refine le_trans ?_ (add_le_add_right (s3 n) _)
    rw [← ENNReal.tsum_add]
    exact ENNReal.tsum_le_tsum fun i => (h1 n i).2.1
  have a2 : ∀ n, (∫⁻ ω, Y n ω ∂P) * law ≤ ∫⁻ ω, Y n ω * W.indicator 1 ω ∂P + ∫⁻ ω, Er n ω ∂P := fun n => by
    rw [← s2, ← s1, ← ENNReal.tsum_mul_right]
    refine le_trans ?_ (add_le_add_right (s3 n) _)
    rw [← ENNReal.tsum_add]
    exact ENNReal.tsum_le_tsum fun i => (h1 n i).2.2
  -- one path
  have path : ∀ᵐ ω ∂P, (∀ n, Y n ω ≤ 1) ∧ (∀ n, Er n ω ≤ 1) ∧ Tendsto (fun n => Y n ω) atTop (𝓝 (R.indicator 1 ω)) ∧
      Tendsto (fun n => Er n ω) atTop (𝓝 0) := by
    filter_upwards [ae_path E, hq] with ω p q
    have hu : ∀ n i i', ω ∈ V n i → ω ∈ V n i' → i = i' := fun n i i' h h' =>
      obs_one p (hε n) (coe_tm h.2.1).symm (coe_tm h'.2.1).symm h.2.2 h'.2.2
    have hY : ∀ n, (∀ i, ω ∈ V n i → Y n ω = 1) ∧ ((∀ i, ω ∉ V n i) → Y n ω = 0) := fun n => by
      have := sum_one (hu n) fun _ => 1
      simpa only [mul_one] using this
    have hEr : ∀ n, (∀ i, ω ∈ V n i → Er n ω = G n i ω) ∧ ((∀ i, ω ∉ V n i) → Er n ω = 0) := fun n => sum_one (hu n) fun i => G n i ω
    refine ⟨fun n => ?_, fun n => ?_, ?_⟩
    · by_cases h : ∃ i, ω ∈ V n i
      · obtain ⟨i, hi⟩ := h; exact ((hY n).1 i hi).le
      · rw [(hY n).2 (not_exists.1 h)]; exact zero_le_one
    · by_cases h : ∃ i, ω ∈ V n i
      · obtain ⟨i, hi⟩ := h; rw [(hEr n).1 i hi]; exact outErr_le_one _ _ _
      · rw [(hEr n).2 (not_exists.1 h)]; exact zero_le_one
    · by_cases hRω : ω ∈ R
      · have hR' := hRω
        rw [hR] at hR'
        have far : ∀ M : ℝ, ∀ᶠ n : ℕ in atTop, ∃ i, ω ∈ V n i ∧ M ≤ pos (tm (ent D S H r k) ω) ω - pos (tm (obs D S H γ (1 / ((n : ℝ) + 1)) i) ω) ω := fun M => by
          obtain ⟨δ, hδ, hd⟩ := obs_far p q hR'.2 M
          filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hδ] with n hn
          obtain ⟨i, t, hi, hBf, hM⟩ := hd _ (hε n) hn
          rw [← tm_eq hi] at hBf hM
          exact ⟨i, ⟨hR'.1, by rw [hi]; exact WithTop.coe_ne_top, hBf⟩, hM⟩
        constructor
        · rw [indicator_of_mem hRω]
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [far 0] with n hn
          obtain ⟨i, hi, -⟩ := hn
          exact ((hY n).1 i hi).symm
        · have hK := p.modes _ (q.mem p hR'.2).1 (q.mem p hR'.2).2.1
          have h2 := err_small hK hC l
          rw [ENNReal.tendsto_nhds_zero] at h2 ⊢
          intro δ hδ
          obtain ⟨M, hM⟩ := eventually_atTop.1 (h2 δ hδ)
          filter_upwards [far M] with n hn
          obtain ⟨i, hi, hMi⟩ := hn
          rw [(hEr n).1 i hi]
          have h3 := hM _ hMi
          rw [neg_sub, ← p.chart _ _ (tg_symm hi.2.2.2.2)] at h3
          show outErr C _ (distR r _ - l) ≤ δ
          rw [q.dist_eq p hi.2.2]; exact h3
      · have h0 : ∀ n i, ω ∉ V n i := fun n i h => hRω (by rw [hR]; exact ⟨h.1, h.2.2.1⟩)
        simp only [indicator_of_notMem hRω, fun n => (hY n).2 (h0 n), fun n => (hEr n).2 (h0 n)]
        exact ⟨tendsto_const_nhds, tendsto_const_nhds⟩
  -- the limits
  have l1 : Tendsto (fun n => ∫⁻ ω, Y n ω ∂P) atTop (𝓝 (P R)) := by
    rw [← lintegral_indicator_one₀ hRn]
    exact tendsto_lintegral_of_dominated_convergence' (fun _ => 1) hYm (fun n => path.mono fun ω h => h.1 n) (by simp)
      (path.mono fun ω h => h.2.2.1)
  have l2 : Tendsto (fun n => ∫⁻ ω, Y n ω * W.indicator 1 ω ∂P) atTop (𝓝 (P (R ∩ W))) := by
    rw [← lintegral_indicator_one₀ (hRn.inter hWn)]
    have hW1 : ∀ ω, W.indicator (1 : Ω → ℝ≥0∞) ω ≤ 1 := fun ω => indicator_le_self' (fun _ _ => zero_le_one) ω
    refine tendsto_lintegral_of_dominated_convergence' (fun _ => 1) (fun n => (hYm n).mul hWm)
      (fun n => path.mono fun ω h => mul_le_one' (h.1 n) (hW1 ω)) (by simp) (path.mono fun ω h => ?_)
    have h2 := ENNReal.Tendsto.mul_const (b := W.indicator 1 ω) h.2.2.1 (Or.inr ((hW1 ω).trans_lt ENNReal.one_lt_top).ne)
    rwa [show R.indicator (1 : Ω → ℝ≥0∞) ω * W.indicator 1 ω = (R ∩ W).indicator 1 ω by
      by_cases a : ω ∈ R <;> by_cases b : ω ∈ W <;> simp [a, b]] at h2
  have l3 : Tendsto (fun n => ∫⁻ ω, Er n ω ∂P) atTop (𝓝 0) :=
    tendsto_lower (fun n => path.mono fun ω h => h.2.1 n) (path.mono fun ω h => h.2.2.2)
  by_cases h0 : P R = 0
  · rw [h0, zero_mul]; exact measure_mono_null inter_subset_left h0
  · have l4 := ENNReal.Tendsto.mul_const (b := law) l1 (Or.inl h0)
    refine le_antisymm ?_ ?_
    · simpa using le_of_tendsto_of_tendsto' l2 (l4.add l3) a1
    · simpa using le_of_tendsto_of_tendsto' l4 (l2.add l3) a2

end MoT.S06P7
