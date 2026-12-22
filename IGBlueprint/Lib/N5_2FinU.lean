import IGBlueprint.Lib.N5_2FinS
import IGBlueprint.Lib.N5_2FinT
import IGBlueprint.Lib.N5_2X
import InteractingSLE.Foundations.Loewner.FiniteEndpointStatement
import InteractingSLE.Spec.Sec4.Aux25Term

/-!
# Node 5.2, final assembly, part U: the second clause

* `LineStage`, `ae_line`: a flow line with a ready word is, almost surely, the path of a stage;
* `ready_of_chord`: a flow line with a pocket has a ready word;
* `ae_hits_flow`: the hitting statement for two flow lines;
* `clause2`: the second clause of node 5.2 from the local comparison 4.1.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal unitInterval

namespace IGBlueprint.Lib.N5_2Fin

open IGBlueprint IGBlueprint.Lib

/-- One outcome of a flow line, read as a stage. -/
def LineStage (k : ℝ) (w : Word) (x : ℝ) (η : ℝ≥0 → ℂ) (ζ : ℝ≥0∞) (c : Curve) (X : Stage) : Prop :=
  X.generated ∧ SimpleStage X ∧ X.toDrive.frozen w ∧ 0 < X.life ∧ X.life = ζ ∧
  (∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ ζ → X.η t = η t - x) ∧ X.path = c ∧
  (∀ T : ℝ≥0, (T : ℝ≥0∞) = X.life → (X.η T).im = 0) ∧
  ∃ β : ℝ≥0 → ℝ, InteractingSLE.IsIntegratedSLEPath k w.xL w.xR w.ρL w.ρR X.W
    (fun i t => X.toDrive.left w i t) (fun j t => X.toDrive.right w j t) β X.life

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {k : ℝ}
  {b : Steps} {h : Ω → HField}

theorem ae_line (hk : flowing k) (hb : b.valid)
    (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes) {x θ : ℝ}
    {η : Ω → ℝ≥0 → ℂ} {ζ : Ω → ℝ≥0∞} {A : Ω → Curve}
    (hF : InteractingSLE.IsFlowLine k b.value b.changes x θ P h η ζ)
    (hA : ∀ᵐ ω ∂P, A ω = completedTrace (η ω) (ζ ω)) (hw : (b.word k x θ).ready) :
    ∀ᵐ ω ∂P, ∃ X, LineStage k (b.word k x θ) x (η ω) (ζ ω) ((A ω).map (translate (-x))) X := by
  have hko : ordinary k := ⟨hk.1, hk.2.le⟩
  obtain ⟨h', X, -, -, -, -, hlaw, hae⟩ := flow_stage hk.1 hF
  have hsim := N2_8Four.n2_8_of_transfer k (b.word k x θ) hko hw (N2_8Transfer.simpleTransfer hko hw)
  rw [← hlaw.2] at hsim
  filter_upwards [hA, hae, N5_2.ae_continuousOn hF, N5_2.ae_transient hk.1 hw.1 hF,
    ae_of_ae_map hlaw.1 hsim,
    InteractingSLE.Supp10.finiteEndpointRealStatement k hk.1 hk.2 b.value b.changes hb x θ P h hh η ζ hF]
    with ω h1 h2 h3 h4 h5 h6
  obtain ⟨hf, hg, hl, hη, β, hp⟩ := h2
  refine ⟨X ω, hg, h5, hf, N6_2Runs.life_pos hp hw.2, hl, hη, ?_, fun T hT => ?_, β, hp⟩
  · rw [h1, N5_2.map_translate_ct ⟨h3, h4⟩ x, path_eq_ct hg, hl]
    exact ct_congr hη
  · have h7 := hg.2.1 T hT.le
    have h8 := h6 T (hT.trans hl)
    refine le_antisymm ?_ h7
    rw [hη T (hT.trans hl).le]
    have h9 : ¬ 0 < (η ω T).im := h8
    simpa using h9

/-- A curve given by a constant function is constant. -/
theorem run_const {q : Sph} {F : ℝ → Sph} (hF : ∀ u, F u = q) : ∀ t ∈ I, (Curve.ofFun F).run t = q := by
  obtain ⟨φ, -, hs, hr⟩ := exists_clock (F := F) (by
    rw [show F = fun _ => q from funext hF]; exact continuousOn_const)
  intro t ht
  obtain ⟨u, hu⟩ := hs ⟨t, ht⟩
  have h1 := hr u
  rw [hu] at h1
  exact h1.trans (hF _)

/-- **A flow line with a pocket has a ready word.** -/
theorem ready_of_chord (hk : 0 < k) {x θ : ℝ}
    {η : Ω → ℝ≥0 → ℂ} {ζ : Ω → ℝ≥0∞} {A : Ω → Curve}
    (hF : InteractingSLE.IsFlowLine k b.value b.changes x θ P h η ζ)
    (hA : ∀ᵐ ω ∂P, A ω = completedTrace (η ω) (ζ ω)) :
    ∀ᵐ ω ∂P, ∀ p : Pocket, p.ofChord ((A ω).map (translate (-x))) → (b.word k x θ).ready := by
  have hwo := N5_2.word_ordered b k x θ
  obtain ⟨h', X, -, -, -, -, -, hae⟩ := flow_stage hk hF
  filter_upwards [hA, hae, N5_2.ae_continuousOn hF, N5_2.ae_transient hk hwo hF] with ω h1 h2 h3 h4
  obtain ⟨hf, hg, hl, hη, β, hp⟩ := h2
  intro p hpc
  refine ⟨hwo, fun hthr => ?_⟩
  have hfp := hp.isForcePath
  have hl0 : (X ω).life = 0 := by
    by_contra hne
    have h5 := hfp.not_threshold (t := 0) (by simpa using pos_iff_ne_zero.2 hne)
    refine h5 ?_
    have e0 : (X ω).W 0 = 0 := hp.1
    have e1 : (fun i => (X ω).toDrive.left (b.word k x θ) i 0) = (b.word k x θ).xL :=
      funext fun i => hfp.vL_zero i
    have e2 : (fun j => (X ω).toDrive.right (b.word k x θ) j 0) = (b.word k x θ).xR :=
      funext fun j => hfp.vR_zero j
    rw [e0, e1, e2]
    exact hthr
  have hpath : (A ω).map (translate (-x)) = completedTrace (fun t => η ω t - x) 0 := by
    rw [h1, N5_2.map_translate_ct ⟨h3, h4⟩ x, ← hl, hl0]
  rw [hpath, N5_2.completedTrace_eq] at hpc
  have hc : ∀ u, N5_2.ctFun (fun t => η ω t - (x : ℂ)) 0 u = pt (η ω 0 - x) := by
    intro u
    unfold N5_2.ctFun
    split_ifs with h6 h7
    · simp
    · exact absurd h7 (by simp)
    · simp
  have h8 := run_const hc
  refine (ends_closure hpc).2.2 ?_
  rw [h8 _ ⟨hpc.1, hpc.2.1.le.trans hpc.2.2.1⟩, h8 _ ⟨hpc.1.trans hpc.2.1.le, hpc.2.2.1⟩]

/-- The cumulatives of the two words at one real point beyond both roots agree. -/
theorem cum_same (hk : 0 < k) (hb : b.valid) (u v θ : ℝ) {s : Side} {z : ℝ} (h1 : z ∈ s.ray)
    (h2 : z - (v - u) ∈ s.ray) :
    (b.word k u θ).cum s |z| = (b.word k v θ).cum s |z - (v - u)| := by
  have habs : ∀ {x : ℝ}, x ∈ s.ray → s.sign * |x| = x := by
    intro x hx
    have hx' : 0 < s.sign * x := hx
    cases s
    · simp only [Side.sign] at hx' ⊢
      rw [abs_of_neg (by linarith)]; ring
    · simp only [Side.sign] at hx' ⊢
      rw [abs_of_pos (by linarith)]; ring
  have e1 := cum_out hk hb u θ s (abs_nonneg z)
  have e2 := cum_out hk hb v θ s (abs_nonneg (z - (v - u)))
  rw [habs h1] at e1
  rw [habs h2, show z - (v - u) + v = z + u by ring] at e2
  have h3 : s.sign * lam k ≠ 0 := by
    refine mul_ne_zero ?_ (N4_3.lam_pos hk).ne'
    cases s <;> simp [Side.sign]
  have h4 := mul_left_cancel₀ h3 (e1.trans e2.symm)
  linarith

/-- **The hitting statement for two flow lines.** -/
theorem ae_hits_flow (hk : flowing k) (h41 : Local41 k) (hb : b.valid)
    (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes) {u v θ : ℝ}
    {η₁ η₂ : Ω → ℝ≥0 → ℂ} {ζ₁ ζ₂ : Ω → ℝ≥0∞} {A B : Ω → Curve}
    (h₁ : InteractingSLE.IsFlowLine k b.value b.changes u θ P h η₁ ζ₁)
    (h₂ : InteractingSLE.IsFlowLine k b.value b.changes v θ P h η₂ ζ₂)
    (hA : ∀ᵐ ω ∂P, A ω = completedTrace (η₁ ω) (ζ₁ ω))
    (hB : ∀ᵐ ω ∂P, B ω = completedTrace (η₂ ω) (ζ₂ ω)) (hwu : (b.word k u θ).ready) :
    ∀ᵐ ω ∂P, ∀ p : Pocket, p.eligible (b.word k u θ) ((A ω).map (translate (-u))) →
      (p.last < 1 ∨ ((A ω).map (translate (-u))).run 1 = pole) → realPt (v - u) ∈ p.base →
      (∀ s : Side, ∀ x ∈ s.ray, realPt (x + v - u) ∈ p.base → -2 < (b.word k v θ).cum s |x|) →
      Hits (v - u) (flk p.side 0) ((A ω).map (translate (-u))) ((B ω).map (translate (-v))) := by
  obtain ⟨h', hT', -, hpA⟩ := flow_path hk.1 h₁ hA
  obtain ⟨h'', hT'', -, hpB⟩ := flow_path hk.1 h₂ hB
  refine ae_hits hk h41 hb hwu (fun ω => eq_shiftField (hT' ω) (hT'' ω)) hpA hpB ?_
  filter_upwards [ae_line hk hb hh h₁ hA hwu] with ω hω
  obtain ⟨X, hg, hs, -, hl, -, -, he, -⟩ := hω
  rw [← he]
  exact path_tame hg hs hl

/-- **The second clause of node 5.2**, from the local comparison 4.1. -/
theorem clause2 (hk : flowing k) (h41 : Local41 k) (hb : b.valid)
    (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes) {u v θ : ℝ} {A B : Ω → Curve}
    (hA : BoundaryLine k b u θ P h A) (hB : BoundaryLine k b v θ P h B) :
    ∀ᵐ ω ∂P, ∀ p : Pocket, StrictBase (A ω) p u v (b.word k v θ) →
      JoinsInside ((A ω).map (translate (-u))) ((B ω).map (translate (-u))) p := by
  obtain ⟨-, η₁, ζ₁, h₁, eA⟩ := hA
  obtain ⟨-, η₂, ζ₂, h₂, eB⟩ := hB
  refine N5_2.clause2_of_input hk hb hh (N5_2.transient_all hk.1 b θ P h) h₁ h₂ eA eB
    (InteractingSLE.Theorem15.ae_injOn_of_isFlowLine InteractingSLE.Theorem15.aux25Statement
      hk.1 hk.2 h₁) ?_
  by_cases hwu : (b.word k u θ).ready
  swap
  · filter_upwards [ready_of_chord hk.1 h₁ eA] with ω hω p hp using absurd (hω p hp.1) hwu
  by_cases hwv : (b.word k v θ).ready
  swap
  · refine Eventually.of_forall fun ω p hp => absurd ?_ hwv
    obtain ⟨ρ, hρ, hρy⟩ := base_point hp.1 hp.2.2.1
    exact ready_of_base hp.1 hk.1 hb u θ hρ hρy hp.2.2.2
  filter_upwards [ae_line hk hb hh h₁ eA hwu, ae_line hk hb hh h₂ eB hwv,
    ae_hits_flow hk h41 hb hh h₁ h₂ eA eB hwu, N5_2.ae_agree hk hb hh h₁ h₂] with ω hX hY hhit hag
  obtain ⟨X, hXg, hXs, hXf, hXl, hXζ, hXη, hXp, -, β, hXi⟩ := hX
  obtain ⟨Y, hYg, hYs, hYf, hYl, hYζ, hYη, hYp, hYr, β', hYi⟩ := hY
  intro p hp
  have hhits := hhit p ⟨hp.1, Or.inl hp.2.1⟩ (Or.inl hp.2.1) hp.2.2.1 hp.2.2.2
  have hpc := hp.1
  rw [← hXp, ← hYp] at hhits
  rw [← hXp] at hpc
  obtain ⟨s₁, s₂, t₀, hs12, hs₂, ht₀, he, harc⟩ := contact hXg hXs hwu.1 hXl hXi hYg hYs hwv.1 hYl
    hYf hYi hYr (fun s z h1 h2 => cum_same hk.1 hb u v θ h1 h2) hpc (Or.inl hp.2.1) hp.2.2.1 hhits
  have hs₁l : (s₁ : ℝ≥0∞) < ζ₁ ω := by
    rw [← hXζ]; exact lt_of_lt_of_le (by exact_mod_cast hs12) hs₂
  have ht₀l : (t₀ : ℝ≥0∞) < ζ₂ ω := by rw [← hYζ]; exact ht₀
  have hst : η₁ ω s₁ = η₂ ω t₀ := by
    rw [hXη s₁ hs₁l.le, hYη t₀ ht₀l.le] at he
    push_cast at he
    linear_combination he
  obtain ⟨a, c, ha, haζ, hc, hcζ, hor, e, hee⟩ := hag s₁ t₀ hs₁l.le ht₀l.le hst
  have hsa : (s₁ : ℝ≥0∞) < a := by
    rcases hor with h | h
    · rw [h]; exact hs₁l
    · have h1 : (t₀ : ℝ≥0∞) < c := by rw [h]; exact ht₀l
      obtain ⟨t', h2, h3⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 h1
      have h2' : t₀ < t' := by exact_mod_cast h2
      have h4 : e.symm ⟨t₀, le_rfl, hc⟩ < e.symm ⟨t', h2'.le, h3.le⟩ :=
        e.symm.lt_iff_lt.2 (Subtype.mk_lt_mk.2 h2')
      have h5 := (e.symm ⟨t', h2'.le, h3.le⟩).2.2
      have h6 := (e.symm ⟨t₀, le_rfl, hc⟩).2.1
      have h7 : s₁ < (e.symm ⟨t', h2'.le, h3.le⟩ : ℝ≥0) := lt_of_le_of_lt h6 h4
      exact lt_of_lt_of_le (by exact_mod_cast h7) h5
  obtain ⟨t₂, h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1
    (lt_min hsa (show (s₁ : ℝ≥0∞) < s₂ by exact_mod_cast hs12))
  have h1' : s₁ < t₂ := by exact_mod_cast h1
  have h3 : (t₂ : ℝ≥0∞) < a := lt_of_lt_of_le h2 (min_le_left _ _)
  have h4 : t₂ < s₂ := by exact_mod_cast lt_of_lt_of_le h2 (min_le_right _ _)
  have h5 : (t₂ : ℝ≥0∞) ≤ X.life := le_trans (by exact_mod_cast h4.le) hs₂
  obtain ⟨s', h6, h7, h8⟩ := interior_time hXg hXs hXi (fun s => mem_sites_word.2 (Or.inl rfl)) h1' h5
  have h9 : (s' : ℝ≥0∞) < t₂ := by exact_mod_cast h7
  have h10 : (s' : ℝ≥0∞) < ζ₁ ω := lt_of_lt_of_le h9 (by rw [← hXζ]; exact h5)
  have h11 : e ⟨s', h6.le, (h9.trans h3).le⟩ < e ⟨t₂, h1'.le, h3.le⟩ :=
    e.lt_iff_lt.2 (Subtype.mk_lt_mk.2 h7)
  have h12 := (e ⟨t₂, h1'.le, h3.le⟩).2.2
  refine ⟨s', e ⟨s', h6.le, (h9.trans h3).le⟩, h10, ?_, (hee ⟨s', h6.le, (h9.trans h3).le⟩).symm, ?_, ?_⟩
  · refine lt_of_lt_of_le ?_ (h12.trans hcζ)
    exact ENNReal.coe_lt_coe.2 h11
  · have h13 : 0 < (η₁ ω s' - (u : ℂ)).im := by rw [← hXη s' h10.le]; exact h8
    show 0 < (η₁ ω s').im
    simpa using h13
  · rw [← hXη s' h10.le]
    exact harc s' h6.le (h7.trans h4)

end IGBlueprint.Lib.N5_2Fin
