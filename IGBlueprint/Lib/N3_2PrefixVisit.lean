import InteractingSLE.Spec.Sec7.Lemma71LFilt

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N3_2
open InteractingSLE Sec6 Sec7 Sec7.Lemma71C Sec7.Lemma71I Sec7.Lemma71L

/-- The native prefix-set reader depends only on a visit clock and the
closing-point test. The two earlier history slots may encode one actual
complete holder and a deterministic dummy history. -/
theorem prefixSet_of_visit {γ : ℝ≥0→ℂ} {Γ : ℝ→ℂ} {C : Set ℂ} {F : ℂ→ℂ}
    {G : (Hist × Hist) × ℂ→ℂ} {M : Set ((Hist × Hist) × ℂ)} {Y : Hist × Hist→ℂ} {x : Hist × Hist}
    {κ : ℝ→ℝ} (hMiff : ∀ z,(x,z)∈M ↔ z∈C) (hGeq : ∀ z∈C,G (x,z)=F z)
    (hCo : IsOpen C) (hFc : ContinuousOn F C) (hγc : Continuous γ) (hΓ : IsSegCurve Γ)
    (hvc : IsVisitClock C F γ Γ κ)
    (hD1 : ∀ u,0≤u→EndOK (Y x) (ENNReal.ofReal (κ u)) (pathCoord γ))
    (hD2 : ∀ T : ℝ≥0,EndOK (Y x) T (pathCoord γ) → ∃ U,∀ u,0≤u→κ u≤T→u≤U)
    {r t : ℝ≥0} (hr : 0<r) (hrt : r≤t) {Q : Set ℂ} (hQc : IsCompact Q) (hQne : Q.Nonempty) :
    ((r:ℝ≥0∞)<capLife Γ ∧ (Q∩Γ '' Icc 0 (capInv Γ r)).Nonempty) ↔
      (x,histOf (pathCoord γ) (capRule G M Y (ENNReal.ofReal (2*(t:ℝ))) x (pathCoord γ)))∈prefixSet G M Y r Q := by
  let cγ := pathCoord γ
  let T := capRule G M Y (ENNReal.ofReal (2*(t:ℝ))) x cγ
  have hTx : T=capRule G M Y (ENNReal.ofReal (2*(t:ℝ))) x cγ := rfl
  have hr' : (0:ℝ)<r := hr
  have hF1 : T < ⊤ → ENNReal.ofReal (t : ℝ) < capLife Γ := fun hT =>
    lt_capLife_of_capRule_lt_top hMiff hGeq hFc hΓ hvc hD2 (hTx ▸ hT)
  have hF3 : ENNReal.ofReal (r : ℝ) < capLife Γ →
      levelRule (capFamily G M) (ENNReal.ofReal (2 * (r : ℝ))) x cγ ≤ T := by
    intro hrl
    have hvc' := hvc
    obtain ⟨hκc, hκm, hκ0, hlim, hcov, hdense⟩ := hvc'
    rw [Lemma71Pin.levelRule_capFamily_eq hMiff hGeq hCo hFc hγc hΓ hκc hκm hκ0 hlim hcov hdense hr' hrl]
    by_cases hT : T < ⊤
    · have htl := hF1 hT
      have ht' : (0 : ℝ) < t := lt_of_lt_of_le hr' (NNReal.coe_le_coe.2 hrt)
      rw [hTx, capRule_eq_visitClock hMiff hGeq hCo hFc hγc hΓ hvc hD1 ht' htl]
      refine ENNReal.ofReal_le_ofReal (hκm.monotoneOn (capInv_nonneg _ _) (capInv_nonneg _ _) ?_)
      obtain ⟨ht0, htt⟩ := hΓ.capInv_spec ht'.le htl
      exact hΓ.capInv_le ht0 hr'.le (by rw [htt]; exact_mod_cast hrt)
    · rw [not_lt, top_le_iff] at hT
      rw [hT]
      exact le_top
  have hstop : ∀ L, L ≤ T → ∀ q : ℚ≥0, ((q : ℝ≥0) : ℝ≥0∞) ≤ L → stopCoord cγ T q = cγ q :=
    fun L hL q hq => stopCoord_of_le (hq.trans hL)
  have hF4 : ENNReal.ofReal (r : ℝ) < capLife Γ →
      levelRule (capFamily G M) (ENNReal.ofReal (2 * (r : ℝ))) x (stopCoord cγ T) =
        levelRule (capFamily G M) (ENNReal.ofReal (2 * (r : ℝ))) x cγ := fun hrl =>
    levelRule_galmarino (capFamily_local G M) x cγ (stopCoord cγ T) fun q hq => (hstop _ (hF3 hrl) q hq).symm
  have htop : stopCoord cγ ⊤ = cγ := funext fun q => stopCoord_of_le le_top
  have hcap := ofReal_lt_capLife_iff hMiff hGeq hCo hFc hγc hΓ hvc hD1 hD2 hr'.le
  show ((r : ℝ≥0∞) < capLife Γ ∧ (Q ∩ Γ '' Icc 0 (capInv Γ r)).Nonempty) ↔
    ((T < ⊤ ∨ ∃ q : ℚ≥0, EndOK (Y x) ((q : ℝ≥0) : ℝ≥0∞) (stopCoord cγ T) ∧
        ENNReal.ofReal (2 * (r : ℝ)) < capFamily G M q x (stopCoord cγ T)) ∧
      ∀ m : ℕ, ∃ q : ℚ≥0, ((q : ℝ≥0) : ℝ≥0∞) ≤
          levelRule (capFamily G M) (ENNReal.ofReal (2 * (r : ℝ))) x (stopCoord cγ T) ∧
        (x, stopCoord cγ T q) ∈ M ∧ infDist (G (x, stopCoord cγ T q)) Q <
          1 / ((m : ℝ) + 1))
  rw [← ENNReal.ofReal_coe_nnreal]
  constructor
  · rintro ⟨hrl, hne⟩
    refine ⟨?_, fun m => ?_⟩
    · by_cases hT : T < ⊤
      · exact Or.inl hT
      · right
        rw [not_lt, top_le_iff] at hT
        rw [hT, htop]
        exact hcap.1 hrl
    · obtain ⟨q, hq, hqM, hqd⟩ := (inter_image_nonempty_iff hMiff hGeq hCo hFc hγc hΓ hvc hr' hrl hQc hQne).1 hne m
      refine ⟨q, by rw [hF4 hrl]; exact hq, ?_⟩
      rw [hstop _ (hF3 hrl) q hq]
      exact ⟨hqM, hqd⟩
  · rintro ⟨hcp, himg⟩
    have hrl : ENNReal.ofReal (r : ℝ) < capLife Γ := by
      by_cases hT : T < ⊤
      · exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (NNReal.coe_le_coe.2 hrt)) (hF1 hT)
      · rw [not_lt, top_le_iff] at hT
        rcases hcp with h1 | h2
        · rw [hT] at h1
          exact absurd h1 (lt_irrefl _)
        · rw [hT, htop] at h2
          exact hcap.2 h2
    refine ⟨hrl, (inter_image_nonempty_iff hMiff hGeq hCo hFc hγc hΓ hvc hr' hrl hQc hQne).2 fun m => ?_⟩
    obtain ⟨q, hq, hqM, hqd⟩ := himg m
    rw [hF4 hrl] at hq
    rw [hstop _ (hF3 hrl) q hq] at hqM hqd
    exact ⟨q, hq, hqM, hqd⟩

end IGBlueprint.Lib.N3_2
