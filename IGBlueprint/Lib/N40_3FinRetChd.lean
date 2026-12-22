import IGBlueprint.Lib.ExtMillerWuFi
import IGBlueprint.Lib.N40_3FinRetDefs
import IGBlueprint.Lib.N43_2FinChd
import IGBlueprint.Lib.N27_4FinRecover

/-!
# Node 40.3: two chords of one field near their common root

`germ_rich`: near their common root two flow lines of one field with different angles meet in a set of dimension more than every
number below `gd` of the height difference (`Gm_one` of Miller–Wu for general data).
`chord_pair`: the same for the paths which are read from the field of a cap: for two legal words whose heights differ by a
constant `c₀`, the path of the second word being read from the field plus `c₀`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real ENNReal NNReal

namespace IGBlueprint.Lib.N40_3Fin

open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.Lib.ExtMillerWu (hd isOpen_hd measurableSet_dim_open)

/-- **A simple curve near its start is on its first part.** -/
theorem through_germ {c : Curve} (hs : c.Simple) (h0 : c.start = pt 0) {R : ℝ} (hR : 0 < R) :
    ∃ ε > 0, c.finiteTrace ∩ ball 0 ε ⊆ (c.through (outerCircle R)).finiteTrace := by
  have hrc := N17_2Window.continuous_run c
  have hcl := N24_1Fin.isClosed_outer R
  have h1 : c.run 0 ∉ outerCircle R := by
    rw [show c.run 0 = pt 0 from h0, N24_1Fin.pt_mem_outer, norm_zero]; exact not_le.2 hR
  obtain ⟨δ, hδ, h2⟩ := Metric.isOpen_iff.1 (hcl.isOpen_compl.preimage hrc) 0 h1
  have hτ : 0 < c.firstTime (outerCircle R) := by
    refine (lt_min hδ one_pos).trans_le (le_csInf (insert_nonempty _ _) ?_)
    rintro x (rfl | ⟨hx, hx'⟩)
    · exact min_le_right _ _
    · refine (min_le_left _ _).trans (not_lt.1 fun h3 => h2 ?_ hx')
      rw [mem_ball, dist_zero_right, Real.norm_of_nonneg hx.1]; exact h3
  set τ := c.firstTime (outerCircle R)
  have hτ1 := (N15_3G1Cut.firstTime_mem c (outerCircle R)).2
  have hK : IsClosed (c.run '' Icc τ 1) := (isCompact_Icc.image hrc).isClosed
  have hn : (0 : ℂ) ∉ pt ⁻¹' (c.run '' Icc τ 1) := by
    rintro ⟨t, ht, h3⟩
    have := hs ⟨hτ.le.trans ht.1, ht.2⟩ ⟨le_rfl, zero_le_one⟩ (h3.trans h0.symm)
    linarith [ht.1]
  obtain ⟨ε, hε, h3⟩ := Metric.isOpen_iff.1 ((hK.preimage OnePoint.continuous_coe).isOpen_compl) 0 hn
  refine ⟨ε, hε, ?_⟩
  rintro z ⟨⟨t, ht, hz⟩, hb⟩
  show pt z ∈ (c.through (outerCircle R)).trace
  rw [N15_3Acc.trace_through_eq, ← hz]
  refine ⟨t, ⟨ht.1, ?_⟩, rfl⟩
  by_contra h4
  exact h3 hb ⟨t, ⟨(not_le.1 h4).le, ht.2⟩, hz⟩

variable {k θ₁ θ₂ d : ℝ} {b : Steps}

theorem prob_law (hk : flowing k) (hb : b.valid) : IsProbabilityMeasure b.law := N42_1Fin.prob_law hk hb

/-- **Two flow lines near their common root.** -/
theorem germ_rich (hk : flowing k) (hb : b.valid) (h12 : θ₁ < θ₂) (l1 : (b.word k 0 θ₁).legal) (l2 : (b.word k 0 θ₂).legal)
    (hd0 : 0 ≤ d) (hd1 : d < gd k ((θ₂ - θ₁) * chi k)) : ∀ᵐ g ∂b.law, ∀ n : ℕ,
      ¬ dimH ((b.line k 0 θ₂ g).finiteTrace ∩ (b.line k 0 θ₁ g).finiteTrace ∩ hd (1 / ((n : ℝ) + 1))) ≤ ENNReal.ofReal d := by
  have hprob := prob_law hk hb
  have hl : 0 < lam k := div_pos Real.pi_pos (Real.sqrt_pos.2 hk.1)
  have hχ : 0 < chi k := N27_5Fin.chi_pos hk
  have hh := N27_4Fin.gff_law hb
  obtain ⟨R, ζR, hR⟩ := N7_1L.exists_isFlowLine_pos hk.1 hb (x := 0) (θ := θ₁) hh
  obtain ⟨L, ζL, hL⟩ := N7_1L.exists_isFlowLine_pos hk.1 hb (x := 0) (θ := θ₂) hh
  set ρ := (θ₂ - θ₁) * chi k / lam k - 2 with hρ
  have h1 : -2 < ρ := by
    have : 0 < (θ₂ - θ₁) * chi k / lam k := div_pos (mul_pos (by linarith) hχ) hl
    linarith
  have h2 : ρ < k / 2 - 2 := by linarith [gap_of_gd hk (hd0.trans_lt hd1)]
  have ha : (θ₂ - θ₁) * QuantumZipper.chiC k = lam k * (ρ + 2) := by
    rw [hρ, sub_add_cancel, mul_div_cancel₀ _ hl.ne']
  have S : ExtMillerWu.Seeds k b θ₁ θ₂ := by
    obtain ⟨ω, s1, s2, s3, s4⟩ := ((ExtMillerWu.seed_heights hk.1 hR).and ((ExtMillerWu.seed_heights hk.1 hL).and
      ((ExtMillerWu.legal_proper hk hb l1 hh hR).and (ExtMillerWu.legal_proper hk hb l2 hh hL)))).exists
    have a1 := s1 (by rw [s3.1]; exact ENNReal.zero_lt_top)
    have a2 := s2 (by rw [s4.1]; exact ENNReal.zero_lt_top)
    exact ⟨a1.2, a2.2, a1.1, a2.1⟩
  obtain ⟨δ, hδ, hn⟩ := ExtMillerWu.two_near hb
  set bR := ExtMillerWu.two (b.value 0) (N5_2Fin.limL b.value 0) (N5_2Fin.limR b.value 0) with hbR
  have Λ : ExtMillerWu.Leg k bR θ₁ θ₂ ρ := S.leg hk h1 h2 ha
  have hprob' := N42_1Fin.prob_law Λ.fl Λ.val
  have hG : ∀ᵐ g ∂bR.law, g ∈ ExtMillerWu.Gm k bR θ₁ θ₂ d :=
    (mem_ae_iff_prob_eq_one (ExtMillerWu.meas_Gm hk _ _ _ _)).2 (ExtMillerWu.Gm_one Λ hd1)
  have hcl : closure (ball (0 : ℂ) (δ / 2)) ⊆ ball 0 δ :=
    closure_ball_subset_closedBall.trans (closedBall_subset_ball (half_lt_self hδ))
  filter_upwards [ExtMillerWu.transport hb Λ isOpen_Ioo (O := Ioo (-δ) δ) ⟨neg_lt_zero.2 hδ, hδ⟩ hn isOpen_ball isBounded_ball
    (V := ball 0 (δ / 2)) (fun z hz _ => abs_lt.1 ((Complex.abs_re_le_norm z).trans_lt (by simpa using hcl hz))) hh hR hL hG,
    ExtMillerWu.flow_regular hk hR, ExtMillerWu.flow_regular hk hL, ExtMillerWu.line_ae hk.1 hR, ExtMillerWu.line_ae hk.1 hL]
    with ω ⟨g, α₁, α₂, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ r1 r2 e1 e2 n hle
  have h0V : (0 : ℂ) ∈ ball (0 : ℂ) (δ / 2) := mem_ball_self (half_pos hδ)
  obtain ⟨ε₁, he₁, i₁⟩ := ExtMillerWu.germ a2 a3 r1 isOpen_ball h0V a8
  obtain ⟨ε₂, he₂, i₂⟩ := ExtMillerWu.germ a4 a5 r2 isOpen_ball h0V a9
  rw [a6, e1] at i₁
  rw [a7, e2] at i₂
  have hn0 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (lt_min (lt_min he₁ he₂) hn0)
  refine mem_iInter.1 a1 m (le_trans (dimH_mono ?_) hle)
  rintro z ⟨⟨z1, z2⟩, z3, z4⟩
  exact ⟨⟨i₂ ⟨z1, ball_subset_ball (hm.le.trans ((min_le_left _ _).trans (min_le_right _ _))) z4⟩,
    i₁ ⟨z2, ball_subset_ball (hm.le.trans ((min_le_left _ _).trans (min_le_left _ _))) z4⟩⟩, z3,
    ball_subset_ball (hm.le.trans (min_le_right _ _)) z4⟩

/-- The exit from the disc and the field of the cap. -/
def seen (R : ℝ) (x : Curve × HField) : Curve × Fld (hCap (2*R)) :=
  (x.1.through (outerCircle R), restrictField (hCap (2*R)) x.2)

theorem measurable_seen (R : ℝ) : Measurable (seen R) :=
  ((N37_3.measurable_through (N24_1Fin.isClosed_outer R)).comp measurable_fst).prodMk
    ((N2_3R.measurable_restrictField (N24_1Fin.hCap_le_hWin _)).comp measurable_snd)

/-- **The path read from the cap is the flow line up to its exit.** -/
theorem read_line (hk : flowing k) (hb : b.valid) {w : Word} (hw : w.legal) {θ : ℝ} {S : Set ℝ} (hS : S.Finite)
    (hh : ∀ y ∉ S, w.heights k y = b.value y + θ * chi k) {R : ℝ} {G : Fld (hCap (2*R)) → Curve}
    (hG : ∀ᵐ x ∂(paired k w).map (seen R), G x.2 = x.1) :
    (b.word k 0 θ).legal ∧ ∀ᵐ φ ∂b.law, G (restrictField (hCap (2*R)) (shift φ (θ * chi k))) =
      (b.line k 0 θ φ).through (outerCircle R) ∧ N5_3Fin.Good (b.line k 0 θ φ) := by
  have hprob := prob_law hk hb
  have ho := N5_2.word_ordered b k 0 θ
  have hh' : ∀ y ∉ S ∪ ({0} ∪ (b.changes : Set ℝ)), w.heights k y = (b.word k 0 θ).heights k y := fun y hy => by
    simp only [mem_union, not_or, mem_singleton_iff] at hy
    rw [hh y hy.1, N5_2Fin.heights_value hk.1 hb 0 θ hy.2.1 (by rw [add_zero]; exact hy.2.2), add_zero]
  have hS' : (S ∪ ({0} ∪ (b.changes : Set ℝ))).Finite := hS.union ((finite_singleton _).union (Finset.finite_toSet _))
  have hl : (b.word k 0 θ).legal := ⟨ho, fun s r hr => by
    rw [← N8_4Fin.cum_of_heights hk.1 hw.1 ho hS' hh' s r hr]; exact hw.2 s r hr⟩
  refine ⟨hl, ?_⟩
  have hko : ordinary k := ⟨hk.1, hk.2.le⟩
  have hp : paired k w = paired k (b.word k 0 θ) :=
    N27_4Fin.paired_eq_of_cum hko hw hl (N8_4Fin.cum_of_heights hk.1 hw.1 ho hS' hh')
  obtain ⟨Γ, ζ, hF⟩ := N7_1L.exists_isFlowLine_pos hk.1 hb (x := 0) (θ := θ) (N27_4Fin.gff_law hb)
  obtain ⟨h', hT, -, hP⟩ := N5_2Fin.flow_path hk.1 hF (A := fun ω => completedTrace (Γ ω) (ζ ω))
    (Eventually.of_forall fun _ => rfl)
  rw [hp, ← hP.2] at hG
  have h1 := ae_of_ae_map hP.1 (ae_of_ae_map (measurable_seen R).aemeasurable hG)
  have h2 : ∀ᵐ x ∂paired k (b.word k 0 θ), N5_3Fin.Good x.1 := by
    have h3 := N5_3Fin.legal_good hko hl
    rw [← N15_6.paired_fst hk.1 ho] at h3
    exact ae_of_ae_map measurable_fst.aemeasurable h3
  rw [← hP.2] at h2
  filter_upwards [h1, ae_of_ae_map hP.1 h2, ExtMillerWu.line_ae hk.1 hF] with φ a1 a2 a3
  have e1 : h' φ = shift φ (θ * chi k) := N27_4Fin.translateAddConst_zero (hT φ)
  have e2 : (completedTrace (Γ φ) (ζ φ)).map (translate (-((0 : ℝ) : ℂ))) = b.line k 0 θ φ := by
    rw [N7_1L.map_translate_zero]; exact a3
  simp only [seen, e1, e2] at a1 a2
  exact ⟨a1, a2⟩

/-- **Two paths read from one cap**, for words whose heights differ by a constant. -/
theorem chord_pair (hk : flowing k) {w₁ w₂ : Word} (l1 : w₁.legal) (l2 : w₂.legal) {S : Set ℝ} (hS : S.Finite) {c₀ : ℝ}
    (hh : ∀ y ∉ S, w₂.heights k y = w₁.heights k y + c₀) (hc : c₀ ≠ 0) (hd0 : 0 ≤ d) (hd1 : d < gd k |c₀|) {R : ℝ}
    (hR : 0 < R) {G₁ G₂ : Fld (hCap (2*R)) → Curve} (m1 : Measurable G₁) (m2 : Measurable G₂)
    (g1 : ∀ᵐ x ∂(paired k w₁).map (seen R), G₁ x.2 = x.1) (g2 : ∀ᵐ x ∂(paired k w₂).map (seen R), G₂ x.2 = x.1) :
    ∀ᵐ y ∂((paired k w₁).map (seen R)).map Prod.snd, ∀ n : ℕ,
      ¬ dimH ((G₁ y).finiteTrace ∩ (G₂ (shift y c₀)).finiteTrace ∩ hd (1 / ((n : ℝ) + 1))) ≤ ENNReal.ofReal d := by
  set b := N7_1H.stepsOf k w₁ with hb'
  have hb : b.valid := N7_1H.stepsOf_valid k w₁
  have hχ : 0 < chi k := N27_5Fin.chi_pos hk
  have e0 : c₀ / chi k * chi k = c₀ := div_mul_cancel₀ _ hχ.ne'
  obtain ⟨L1, a1⟩ := read_line hk hb l1 (θ := 0) hS (fun y _ => by rw [zero_mul, add_zero]; rfl) g1
  obtain ⟨L2, a2⟩ := read_line hk hb l2 (θ := c₀ / chi k) hS (fun y hy => by rw [e0]; exact hh y hy) g2
  -- the two lines near the root
  have a3 : ∀ᵐ φ ∂b.law, ∀ n : ℕ, ¬ dimH ((b.line k 0 0 φ).finiteTrace ∩ (b.line k 0 (c₀ / chi k) φ).finiteTrace ∩
      hd (1 / ((n : ℝ) + 1))) ≤ ENNReal.ofReal d := by
    rcases lt_or_gt_of_ne hc with h | h
    · have h1 : c₀ / chi k < 0 := div_neg_of_neg_of_pos h hχ
      exact germ_rich hk hb h1 L2 L1 hd0 (by rw [zero_sub, neg_mul, e0, ← abs_of_neg h]; exact hd1)
    · have h1 : 0 < c₀ / chi k := div_pos h hχ
      filter_upwards [germ_rich hk hb h1 L1 L2 hd0 (by rw [sub_zero, e0, ← abs_of_pos h]; exact hd1)] with φ hφ n
      rw [inter_comm (b.line k 0 0 φ).finiteTrace]; exact hφ n
  have hr := N2_3R.measurable_restrictField (N24_1Fin.hCap_le_hWin (2*R))
  have hlaw : ((paired k w₁).map (seen R)).map Prod.snd = b.law.map (restrictField (hCap (2*R))) := by
    rw [N43_2Fin.law_stepsOf, ← N37_3.paired_snd hk.1 l1.1, Measure.map_map measurable_snd (measurable_seen R),
      Measure.map_map hr measurable_snd]
    rfl
  rw [hlaw]
  have hm : MeasurableSet {y : Fld (hCap (2*R)) | ∀ n : ℕ,
      ¬ dimH ((G₁ y).finiteTrace ∩ (G₂ (shift y c₀)).finiteTrace ∩ hd (1 / ((n : ℝ) + 1))) ≤ ENNReal.ofReal d} := by
    have h1 : Measurable fun y : Fld (hCap (2*R)) => (G₁ y, G₂ (shift y c₀)) :=
      m1.prodMk (m2.comp (N25_2.measurable_add_fld _))
    have h2 : {y : Fld (hCap (2*R)) | ∀ n : ℕ,
        ¬ dimH ((G₁ y).finiteTrace ∩ (G₂ (shift y c₀)).finiteTrace ∩ hd (1 / ((n : ℝ) + 1))) ≤ ENNReal.ofReal d} =
        ⋂ n : ℕ, (fun y => (G₁ y, G₂ (shift y c₀))) ⁻¹'
          {c | dimH (c.1.finiteTrace ∩ c.2.finiteTrace ∩ hd (1 / ((n : ℝ) + 1))) ≤ ENNReal.ofReal d}ᶜ := by
      ext y; simp
    rw [h2]
    exact MeasurableSet.iInter fun n => h1 (measurableSet_dim_open (isOpen_hd _) d).compl
  refine (ae_map_iff hr.aemeasurable hm).2 ?_
  filter_upwards [a1, a2, a3] with φ ⟨b1, c1⟩ ⟨b2, c2⟩ b3 n hle
  rw [zero_mul, N25_2Pin.shift_zero] at b1
  rw [e0, N29_12Fin.restrict_shift (N24_1Fin.hCap_le_hWin (2*R))] at b2
  rw [b1, b2] at hle
  obtain ⟨ε₁, he₁, i₁⟩ := through_germ c1.1 c1.2.1 hR
  obtain ⟨ε₂, he₂, i₂⟩ := through_germ c2.1 c2.2.1 hR
  have hn0 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (lt_min (lt_min he₁ he₂) hn0)
  refine b3 m (le_trans (dimH_mono ?_) hle)
  rintro z ⟨⟨z1, z2⟩, z3, z4⟩
  exact ⟨⟨i₁ ⟨z1, ball_subset_ball (hm.le.trans ((min_le_left _ _).trans (min_le_left _ _))) z4⟩,
    i₂ ⟨z2, ball_subset_ball (hm.le.trans ((min_le_left _ _).trans (min_le_right _ _))) z4⟩⟩, z3,
    ball_subset_ball (hm.le.trans (min_le_right _ _)) z4⟩

end IGBlueprint.Lib.N40_3Fin
