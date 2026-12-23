import IGBlueprint.Lib.N19_1CorLine
import IGBlueprint.Lib.N17_1FinCond

/-!
# Node 19.1, corrected: reading the word of a component off its data

`read_near`, `read_at`: the readings of the word of the counterflow of data `b`. `fill_of_bounds`: it is filling if
the data are at least `λ` on the left and at most `-λ` on the right. `gen_counter`: the path of that counterflow.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N19_1Cor

open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.Lib.FlowLineLaw (drvPath)
open IGBlueprint.Lib.N16_1Fin (Nice counterflow_path)
open IGBlueprint.Lib.N17_1Fin (lam_pos dual_pos' chi_crit ret_neg ret_pos dual_dual)
open InteractingSLE.Sec7.StripSysField
open QuantumZipper (chiC)

variable {K : ℝ} {b : Steps}

/-- The word of the counterflow of the data `b`. -/
def cfW (K : ℝ) (b : Steps) : Word := (retS K b).word K 0 0

theorem ret_value (hK : 0 < K) (s : Side) {z : ℝ} (hz : 0 < z) :
    (retS K b).value (s.sign * z) = s.sign * (sleLambda K *
      (1 + (crit K + 1 - s.sign * b.value (-(s.sign * z)⁻¹) / sleLambda K))) := by
  have hl := (lam_pos hK).ne'
  have hc := chi_crit hK
  cases s
  · show returnData _ _ _ (-1 * z) = -1 * (sleLambda K * (1 + (crit K + 1 - -1 * b.value (-(-1 * z)⁻¹) / sleLambda K)))
    rw [ret_neg (by linarith), hc]; field_simp; ring
  · show returnData _ _ _ (1 * z) = 1 * (sleLambda K * (1 + (crit K + 1 - 1 * b.value (-(1 * z)⁻¹) / sleLambda K)))
    rw [ret_pos (by linarith), hc]; field_simp; ring

theorem ev_const (hb : b.valid) (s : Side) (r : ℝ) :
    ∃ A, ∀ᶠ z in 𝓝[>] r, (retS K b).value (s.sign * z) = A := by
  have hv := retS_valid (K := K) hb
  cases s
  · refine ⟨N5_2Fin.limL (retS K b).value (-r), ?_⟩
    have h4 : Tendsto (fun z : ℝ => Side.left.sign * z) (𝓝[>] r) (𝓝[<] (-r)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun z : ℝ => -1 * z) (𝓝 r) (𝓝 (-1 * r)) := (continuous_const.mul continuous_id).tendsto _
        rw [neg_one_mul] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with z hz
        have : r < z := hz
        show -1 * z < -r
        linarith
    exact (h4.eventually (N5_2Fin.eventually_limL hv (-r))).mono fun _ h => h.2
  · refine ⟨N5_2Fin.limR (retS K b).value r, ?_⟩
    filter_upwards [N5_2Fin.eventually_limR hv r] with z hz
    rw [show Side.right.sign * z = z by simp [Side.sign]]; exact hz.2

theorem ev_out {G : Set ℝ} (hG : G.Finite) (s : Side) (r : ℝ) : ∀ᶠ z in 𝓝[>] r, s.sign * z ∉ G := by
  have h := ExtMillerWu.finset_out (hG.toFinset.image fun y => s.sign * y) r
    (nhdsWithin_mono (s := Ioi r) (t := {r}ᶜ) r fun y hy => ne_of_gt hy)
  filter_upwards [h] with z hz hm
  refine hz (Finset.mem_image.2 ⟨s.sign * z, hG.mem_toFinset.2 hm, ?_⟩)
  cases s <;> simp [Side.sign]

/-- The reading at `r` is the reading of the data at points near `r`. -/
theorem read_near (hK : 0 < K) (hb : b.valid) (s : Side) {r : ℝ} (hr : 0 ≤ r) {G : Set ℝ} (hG : G.Finite) :
    ∃ z > r, s.sign * z ∉ G ∧
      (cfW K b).cum s r = crit K + 1 - s.sign * b.value (-(s.sign * z)⁻¹) / sleLambda K := by
  obtain ⟨A, hA⟩ := ev_const (K := K) hb s r
  obtain ⟨z, ⟨h1, h2⟩, h3⟩ := ((hA.and (ev_out hG s r)).and self_mem_nhdsWithin).exists
  have h3 : r < z := h3
  refine ⟨z, h3, h2, cum_of_value hK (retS_valid hb) hr ?_⟩
  filter_upwards [hA] with y hy _
  rw [hy, ← h1, ret_value hK s (lt_of_le_of_lt hr h3)]

/-- The reading at an unmarked `r`. -/
theorem read_at (hK : 0 < K) (hb : b.valid) (s : Side) {r : ℝ} (hr : 0 < r) (hm : s.sign * r ∉ (retS K b).changes) :
    (cfW K b).cum s r = crit K + 1 - s.sign * b.value (-(s.sign * r)⁻¹) / sleLambda K := by
  refine cum_of_value hK (retS_valid hb) hr.le ?_
  have h1 : Tendsto (fun z : ℝ => s.sign * z) (𝓝[>] r) (𝓝 (s.sign * r)) :=
    ((continuous_const.mul continuous_id).tendsto _).mono_left nhdsWithin_le_nhds
  filter_upwards [h1.eventually (retS_valid (K := K) hb _ hm)] with z hz _
  rw [hz, ret_value hK s hr]

/-- **The word of filling data.** -/
theorem fill_of_bounds (hK : 0 < K) (hb : b.valid) {G : Set ℝ} (hG : G.Finite)
    (h1 : ∀ ξ < 0, ξ ∉ G → sleLambda K ≤ b.value ξ ∧ b.value ξ < sleLambda K * (crit K + 3))
    (h2 : ∀ ξ > 0, ξ ∉ G → -(sleLambda K * (crit K + 3)) < b.value ξ ∧ b.value ξ ≤ -sleLambda K) :
    (cfW K b).filling K := by
  have hl := lam_pos hK
  have key : ∀ s : Side, ∀ r, 0 ≤ r → -2 < (cfW K b).cum s r ∧ (cfW K b).cum s r ≤ crit K := by
    intro s r hr
    have hG' : ((fun z : ℝ => -z⁻¹) ⁻¹' G).Finite := hG.preimage fun a _ b _ h => by
      have : -a⁻¹ = -b⁻¹ := h
      exact inv_injective (neg_injective this)
    obtain ⟨z, h3, h4, h5⟩ := read_near hK hb s hr hG'
    have h0 : 0 < z := lt_of_le_of_lt hr h3
    have hz' := inv_pos.2 h0
    rw [h5]
    cases s
    · have e : -(Side.left.sign * z)⁻¹ = z⁻¹ := by show -(-1 * z)⁻¹ = _; rw [neg_one_mul, inv_neg, neg_neg]
      have h4 : -(Side.left.sign * z)⁻¹ ∉ G := h4
      rw [e] at h4 ⊢
      obtain ⟨h6, h7⟩ := h2 _ hz' h4
      show -2 < crit K + 1 - -1 * _ / _ ∧ crit K + 1 - -1 * _ / _ ≤ _
      have h8 : -(crit K + 3) < b.value z⁻¹ / sleLambda K := by rw [lt_div_iff₀ hl]; linarith
      have h9 : b.value z⁻¹ / sleLambda K ≤ -1 := by rw [div_le_iff₀ hl]; linarith
      constructor <;> rw [neg_one_mul, neg_div] <;> linarith
    · have e : -(Side.right.sign * z)⁻¹ = -z⁻¹ := by show -(1 * z)⁻¹ = _; rw [one_mul]
      have h4 : -(Side.right.sign * z)⁻¹ ∉ G := h4
      rw [e] at h4 ⊢
      obtain ⟨h6, h7⟩ := h1 _ (by linarith) h4
      show -2 < crit K + 1 - 1 * _ / _ ∧ crit K + 1 - 1 * _ / _ ≤ _
      have h8 : b.value (-z⁻¹) / sleLambda K < crit K + 3 := by rw [div_lt_iff₀ hl]; linarith
      have h9 : 1 ≤ b.value (-z⁻¹) / sleLambda K := by rw [le_div_iff₀ hl]; linarith
      constructor <;> rw [one_mul] <;> linarith
  exact ⟨⟨N5_2.word_ordered _ _ _ _, fun s r hr => (key s r hr).1⟩, fun s r hr => (key s r hr).2⟩

/-- **The path of the counterflow of data with a legal word.** -/
theorem gen_counter (hK : 4 < K) {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {h : Ω → HField} (hb : b.valid) (hh : IsGFFWithBoundaryData ν h b.value b.changes) (hl : (cfW K b).legal)
    {W : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} (hW : IsCenteredCounterflowDriver (dual K) ν h W ζ) :
    AEMeasurable (fun ω => drvPath (fun t => W t ω) ⊤) ν ∧
      ν.map (fun ω => drvPath (fun t => W t ω) ⊤) = chordal K (cfW K b) ∧
      ∀ᵐ ω ∂ν, ζ ω = ⊤ ∧ ∃ a : Stage, Nice a ∧ (a.W = fun t => W t ω) ∧
        (∀ t : ℝ≥0, 0 < t → a.η t ≠ 0) ∧ drvPath (fun t => W t ω) ⊤ = a.path := by
  have hK0 : 0 < K := by linarith
  obtain ⟨p1, p2, p3⟩ := counterflow_path (N15_1.dual_pos hK) (dual_dual hK0) hb hh hW hl rfl
  have hl : ∀ᵐ ω ∂ν, ζ ω = ⊤ := p3.mono fun _ h => h.1
  have he : (fun ω => drvPath (fun t => W t ω) (ζ ω)) =ᵐ[ν] fun ω => drvPath (fun t => W t ω) ⊤ :=
    hl.mono fun ω h => by simp only [h]
  refine ⟨p1.congr he, (Measure.map_congr he).symm.trans p2, ?_⟩
  filter_upwards [p3, N15_1.relative_facts (N15_1.dual_pos hK) (N15_1.dual_lt_four hK) hb hh hW hl]
    with ω ⟨h3, a, h4, h5, h6⟩ h7
  rw [h3] at h6
  exact ⟨h3, a, h4, h5, h7.2.2 a.η (h5 ▸ h4.trace), h6⟩

end IGBlueprint.Lib.N19_1Cor
