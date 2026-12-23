import IGBlueprint.Lib.N48_3FinSha

/-!
# Node 48.3, `StageStep`: the integer at the edges is zero

`LawN.zero`: if the marks extend continuously in the capacity and `p` is so large that no force of size `p` is allowed at an edge, then the
integer is `0` at every observed time of positive capacity (`shift_zero` of node 29.4). `LawN.toLaw`: so the label laws are those of node 44.2.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N48_3Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N44_2Fin IGBlueprint.Lib.N29_4Fin InteractingSLE InteractingSLE.Ito

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝒢 : ℕ → MeasurableSpace Ω} {B : ℕ → Set Ω} {τ : ℕ → Ω → ℝ≥0} {X : Ω → HalfPath}
  {q b p : ℝ} {w : Word} {f : Ω → HField} {W : ℕ → Ω → ℝ} {n : ℕ → Ω → ℤ}

theorem ver_edge {F : Filtration ℝ≥0 mΩ} (hX : ∀ᵐ ω ∂P, (X ω).valid) (hA : ∀ t, Measurable[F t] fun ω => (X ω).η t) (t : ℝ≥0) (s : Side) :
    Ver P F t fun ω => (X ω).edge s t := by
  obtain ⟨G, hG, hG0, hGp⟩ := good_set hX
  refine ⟨_, @measurable_edge Ω (nullAugmented F P t) X G t (good_mem hG hG0 t) hGp (ηmeas hX hA t) s, ?_⟩
  have : ∀ᵐ ω ∂P, ω ∈ G := by rw [ae_iff]; exact hG0
  filter_upwards [this] with ω hω
  simp [hω]

section
variable (h : LawN P 𝒢 B τ X q w b p f W n)
include h

theorem LawN.ver_al (hw : w.legal) {Wb : Ω → ℝ≥0 → ℝ} (hc : ∀ᵐ ω ∂P, Continuous (Wb ω)) (he : ∀ᵐ ω ∂P, ∀ i, ω ∈ B i → Wb ω (τ i ω) = W i ω)
    {e : Ω → ℝ} (hn : ∀ᵐ ω ∂P, ∀ i, ω ∈ B i → 0 < (X ω).cap (τ i ω) → (n i ω : ℝ) * p = e ω) (t : ℝ≥0) :
    Ver P (labF h.lab) t fun ω => Al X w Wb e ω t := by
  have hX : ∀ᵐ ω ∂P, (X ω).valid := ae_of_all _ h.lab.val
  have h1 : Ver P (labF h.lab) t fun ω => ∑ i, rr w i * VV (X ω) w t i := by
    choose g h2 h3 using ver_VV hX h.adapted hw t
    refine ⟨fun ω => ∑ i, rr w i * g i ω, Finset.measurable_sum (m := nullAugmented (labF h.lab) P t) _
      fun i _ => (h2 i).const_mul _, ?_⟩
    filter_upwards [ae_all_iff.2 h3] with ω h4
    exact Finset.sum_congr rfl fun i _ => by rw [h4 i]
  obtain ⟨g, h2, h3⟩ := h1
  obtain ⟨g', h4, h5⟩ := h.ver hc he t
  obtain ⟨gl, h6, h7⟩ := ver_edge hX h.adapted t .left
  obtain ⟨gr, h8, h9⟩ := ver_edge hX h.adapted t .right
  obtain ⟨r, r1, r2⟩ := lim_meas h.lab (h.lab.const t) h.nm
  have r1' : Measurable[nullAugmented (labF h.lab) P t] r := r1.mono (le_nullAugmented (labF h.lab) P t) le_rfl
  refine ⟨fun ω => g' ω + g ω / 2 + r ω * (gr ω - gl ω) / 2, (h4.add (h2.div_const _)).add ((r1'.mul (h8.sub h6)).div_const _), ?_⟩
  filter_upwards [h3, h5, h7, h9, hn] with ω a1 a2 a3 a4 a5
  rw [← a1, ← a2, ← a3, ← a4]
  have ha := h.lab.val ω
  have key : r ω * ((X ω).edge .right t - (X ω).edge .left t) = e ω * ((X ω).edge .right t - (X ω).edge .left t) := by
    rcases eq_or_ne ((X ω).cap t) 0 with h0 | h0
    · rw [edge_flat ha h0, edge_flat ha h0, sub_self, mul_zero, mul_zero]
    · congr 1
      refine r2 ω _ (tendsto_const_nhds.congr' ?_)
      filter_upwards [nx_mem (B := B) (τ := τ) (fun _ => t) ω, (nx_right (B := B) (τ := τ) (fun _ => t) ω).eventually self_mem_nhdsWithin] with i hi hi'
      exact (a5 i hi ((pos_iff_ne_zero.2 h0).trans_le (cap_mono ha (le_of_lt hi')))).symm
  rw [key]; unfold Al Ap AA; ring

/-- **The integer is zero.** -/
theorem LawN.zero [IsProbabilityMeasure P] (hw : w.legal) (hq : 0 < q) (hp : 0 < p) (hcum : ∀ s, 2 + w.cum s 0 ∈ Ioc 0 (p / 2))
    (hYY : ∀ᵐ ω ∂P, ∃ Y : ℝ≥0 → ℝ, (X ω).capContinuous Y ∧ ∀ i, ω ∈ B i → Y (τ i ω) = W i ω) :
    ∀ᵐ ω ∂P, ∀ i, ω ∈ B i → 0 < (X ω).cap (τ i ω) → n i ω = 0 := by
  obtain ⟨D, hD⟩ := h.driver hw hq hp hYY
  set Wb : Ω → ℝ≥0 → ℝ := fun ω => (D ω).2.2.2.1 with hWb
  set e : Ω → ℝ := fun ω => (D ω).2.2.2.2 with he'
  have hc : ∀ᵐ ω ∂P, Continuous (Wb ω) := hD.mono fun ω h1 => h1.1.c
  have he : ∀ᵐ ω ∂P, ∀ i, ω ∈ B i → Wb ω (τ i ω) = W i ω := hD.mono fun ω h1 i hi => (h1.2.1 i hi).1
  have hn : ∀ᵐ ω ∂P, ∀ i, ω ∈ B i → 0 < (X ω).cap (τ i ω) → (n i ω : ℝ) * p = e ω := hD.mono fun ω h1 i hi => (h1.2.1 i hi).2
  have hX : ∀ᵐ ω ∂P, (X ω).valid := ae_of_all _ h.lab.val
  obtain ⟨G, hP, hG⟩ := pre_of hX h.adapted hw hc (hD.mono fun ω h1 => h1.2.2.1) (h.ver hc he) (h.ver_al hw hc he hn) hD
  have hm := h.mp_mean hw hc he hn
  obtain ⟨μ, hμ⟩ := h.gff
  have hC : Core P (labF h.lab) X q w b G Wb e := core_of_cov hμ hP hw hq hm (h.mp_cov hm) h.mp_high
  have hfl : FlatW X G Wb := fun ω hω => (hG ω hω).2.2.2
  obtain ⟨G₁, hs₁, hc₁, hf₁, hch₁⟩ := exists_chain hC hfl hw hq
  have h2 : ∀ᵐ ω ∂P, ∀ ν : ℤ, ν ≠ 0 → ω ∈ G₁ → (∃ t, 0 < (X ω).cap t) → e ω ≠ ν * p := by
    refine ae_all_iff.2 fun ν => ?_
    by_cases hν : ν = 0
    · exact ae_of_all _ fun ω h => absurd hν h
    · have h3 : p ≤ |(ν : ℝ) * p| := by
        rw [abs_mul, abs_of_pos hp]
        have : (1 : ℝ) ≤ |(ν : ℝ)| := by exact_mod_cast Int.one_le_abs hν
        nlinarith
      filter_upwards [shift_zero hc₁ hf₁ hch₁ hw hq (lab_rc h.lab) hp hcum h3] with ω h _ using h
  filter_upwards [h2, hn, hc₁.ae] with ω a1 a2 a3 i hi h0
  by_contra hne
  exact a1 _ hne a3 ⟨_, h0⟩ (a2 i hi h0).symm

/-- **The label laws without the integer.** -/
theorem LawN.toLaw [IsProbabilityMeasure P] (hw : w.legal) (hq : 0 < q) (hp : 0 < p) (hcum : ∀ s, 2 + w.cum s 0 ∈ Ioc 0 (p / 2))
    (hYY : ∀ᵐ ω ∂P, ∃ Y : ℝ≥0 → ℝ, (X ω).capContinuous Y ∧ ∀ i, ω ∈ B i → Y (τ i ω) = W i ω) : Law P 𝒢 B τ X q w b f W where
  lab := h.lab
  gff := h.gff
  wm := h.wm
  mem := h.mem
  law i φ := by
    filter_upwards [h.law i φ, h.zero hw hq hp hcum hYY] with ω h1 h2 h3 h4
    rw [h1 h3 h4]
    congr 1
    unfold Fe Fm
    rw [int_eq (h.lab.val ω) h4, int_eq (h.lab.val ω) h4]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    show Nz _ _ _ _ _ _ _ z * _ = Nz _ _ _ _ _ _ _ z * _
    rw [nz_shift (h.lab.val ω) (e' := 0) fun h0 => by rw [h2 i h3 h0, Int.cast_zero, zero_mul]]

end

end IGBlueprint.Lib.N48_3Fin
