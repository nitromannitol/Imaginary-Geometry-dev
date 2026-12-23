import IGBlueprint.Lib.N47_2FinSpn
import IGBlueprint.Lib.N47_2FinSpx
import IGBlueprint.Lib.N47_2FinFuse
import IGBlueprint.Lib.N40_2CorGen
import IGBlueprint.Lib.N21_1PairValidity

/-!
# Node 47.2: the arc of the circle between the extreme forces is untouched before fusion

`spanStep`. Before fusion the extreme forces of the circular word stay apart (`apart`: the cotangent is Lipschitz off the
driver, so two gaps cannot meet at an interior point) and, for a positive time, their distance is below one turn. A point
between them has a characteristic back to time zero; it reads the inverse map, which is injective there, extends by
reflection and has its values off the trace.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N47_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N23_1Fin IGBlueprint.Lib.N35_2Fin

/-- The gaps of a word are forces of its driver. -/
theorem run_force {a : CircleWord} {q μ : ℝ} {r : Radial} {B : Angle} (h : Run a q μ r B)
    (hW : ∀ t, r.W t = r.W 0 + Real.sqrt q * B t + q * μ * t - (∑ i : a.Idx, a.ρ i * cotInt (r.gap a i) t) / 2)
    (i : a.Idx) : ForceEq r.W (r.gap a i) := by
  refine ⟨h.cont i, h.mem i, h.nc i, fun t => ?_⟩
  have h1 := h.eq i t
  have h2 := hW t
  have h3 : (∑ j, a.ρ j * cotInt (r.gap a j) t) / 2 = ∑ j, a.ρ j / 2 * cotInt (r.gap a j) t := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [h3] at h2
  linarith

/-- **Two ordered gaps cannot meet strictly inside the turn.** -/
theorem apart {W P Q : Angle} (hP : ForceEq W P) (hQ : ForceEq W Q) (hle : ∀ t, P t ≤ Q t)
    (hanti : ∀ s t, s ≤ t → Q t - P t ≤ Q s - P s) {s : ℝ≥0} (hlt : ∀ u < s, P u < Q u) (hs : s ≠ 0)
    (he : P s = Q s) (h0 : 0 < P s) (h1 : P s < 2 * π) : False := by
  have hpi := Real.pi_pos
  let ε := min (P s) (2 * π - P s) / 2
  have m1 := min_le_left (P s) (2 * π - P s)
  have m2 := min_le_right (P s) (2 * π - P s)
  have hε : 0 < ε := half_pos (lt_min h0 (by linarith))
  have e1 : ε < P s := by simp only [ε] at hε ⊢; linarith
  have e2 : P s < 2 * π - ε := by simp only [ε] at hε ⊢; linarith
  obtain ⟨K, hK⟩ := (WinDet.admissible_one hε (by linarith)).1
  have hspos : (0 : ℝ) < s := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hs)
  have cP : Continuous fun u : ℝ => P u.toNNReal := hP.cont.comp continuous_real_toNNReal
  have cQ : Continuous fun u : ℝ => Q u.toNNReal := hQ.cont.comp continuous_real_toNNReal
  have n1 : ∀ᶠ u in 𝓝 (s : ℝ), P u.toNNReal ∈ Ioo ε (2 * π - ε) :=
    cP.continuousAt.eventually_mem (by rw [Real.toNNReal_coe]; exact Ioo_mem_nhds e1 e2)
  have n2 : ∀ᶠ u in 𝓝 (s : ℝ), Q u.toNNReal ∈ Ioo ε (2 * π - ε) :=
    cQ.continuousAt.eventually_mem (by rw [Real.toNNReal_coe, ← he]; exact Ioo_mem_nhds e1 e2)
  obtain ⟨δ, hδ, hn⟩ := Metric.eventually_nhds_iff.1 (n1.and n2)
  let d := min (min (δ / 2) (s / 2)) (1 / (2 * (K + 1)))
  have hK1 : (0 : ℝ) < K + 1 := by positivity
  have hd : 0 < d := lt_min (lt_min (half_pos hδ) (half_pos hspos)) (by positivity)
  have d1 : d ≤ δ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have d2 : d ≤ s / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have d3 : d * (K + 1) ≤ 1 / 2 := by
    have : d ≤ 1 / (2 * (K + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this; linarith
  let v : ℝ := s - d
  have hv0 : 0 ≤ v := by simp only [v]; linarith
  have hvs : v ≤ s := by simp only [v]; linarith
  set D := Q v.toNNReal - P v.toNNReal with hD
  have hDpos : 0 < D := sub_pos.2 (hlt _ (by
    rw [Real.toNNReal_lt_iff_lt_coe hv0]; simp only [v]; linarith))
  have hint := intervalIntegral.integral_sub (hQ.integrable hv0 hspos.le) (hP.integrable hv0 hspos.le)
  rw [hQ.integral hv0 hspos.le, hP.integral hv0 hspos.le, Real.toNNReal_coe] at hint
  have hlow : ∫ _u in v..s, -((K : ℝ) * D) ≤
      ∫ u in v..s, (Real.cot (Q u.toNNReal / 2) - Real.cot (P u.toNNReal / 2)) := by
    refine intervalIntegral.integral_mono_on hvs intervalIntegrable_const
      ((hQ.integrable hv0 hspos.le).sub (hP.integrable hv0 hspos.le)) fun u hu => ?_
    have hu1 := hn (y := u) (by
      rw [Real.dist_eq, abs_lt]; simp only [v] at hu
      constructor <;> linarith [hu.1, hu.2])
    have h2 := hK.dist_le_mul (Q u.toNNReal) (P u.toNNReal)
    rw [GapPath.gDrift_of_mem (Ioo_subset_Icc_self hu1.1), GapPath.gDrift_of_mem (Ioo_subset_Icc_self hu1.2),
      Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (hle u.toNNReal))] at h2
    have h3 := (abs_le.1 h2).1
    have h4 : (K : ℝ) * (Q u.toNNReal - P u.toNNReal) ≤ K * D :=
      mul_le_mul_of_nonneg_left (hanti _ _ (Real.toNNReal_le_toNNReal hu.1)) K.2
    linarith
  rw [intervalIntegral.integral_const, smul_eq_mul, hint, show (s : ℝ) - v = d by simp only [v]; ring, he] at hlow
  nlinarith

/-- **The span of two forces is untouched.** -/
theorem span_ext {W P Q : Angle} (hA : AllGen W) (hP : ForceEq W P) (hQ : ForceEq W Q) (t : ℝ≥0) :
    InjOn (radialInv W t ∘ cis) (Ioo (W t + P t) (W t + Q t)) ∧ ∀ x ∈ Ioo (W t + P t) (W t + Q t),
      radialInv W t (cis x) ∈ circle \ radialTip W '' Icc 0 t ∧ ∃ A ∈ 𝓝 (cis x), ∃ f : ℂ → ℂ, DifferentiableOn ℂ f A ∧
        InjOn f A ∧ EqOn f (radialInv W t) (A ∩ closure D) := by
  have hpi := Real.pi_pos
  have hW := hA.cont
  have hg := hA.gen0 t
  have key : ∀ x ∈ Ioo (W t + P t) (W t + Q t), ∃ θ : ℝ → ℝ, θ t = x ∧ IsChar W 0 t θ ∧ radialInv W t (cis x) = cis (θ 0) ∧
      θ 0 ∈ Ioo (W 0) (W 0 + 2 * π) := fun x hx => by
    obtain ⟨θ, h1, h2⟩ := exists_char hW hP hQ hx.1 hx.2
    have h3 := h2.inv_eq hW hg
    have h4 := (h2 0 ⟨le_rfl, t.2⟩).2
    rw [Real.toNNReal_zero] at h4
    rw [h1] at h3
    exact ⟨θ, h1, h2, h3, by linarith [h4.1], by linarith [h4.2]⟩
  have hcis : ∀ a ∈ Ioo (W 0) (W 0 + 2 * π), ∀ b ∈ Ioo (W 0) (W 0 + 2 * π), a < b → cis a ≠ cis b :=
    fun a ha b hb hab he => hab.ne (N28_1Fin.cis_injOn (α := a) (β := b) (by linarith [ha.1, hb.2]) ⟨le_rfl, hab.le⟩
      ⟨hab.le, le_rfl⟩ he)
  have hne : ∀ x ∈ Ioo (W t + P t) (W t + Q t), ∀ y ∈ Ioo (W t + P t) (W t + Q t), x < y →
      radialInv W t (cis x) ≠ radialInv W t (cis y) := fun x hx y hy hxy => by
    obtain ⟨θ, a1, a2, a3, a4⟩ := key x hx
    obtain ⟨η, b1, b2, b3, b4⟩ := key y hy
    have := a2.sep b2 hW t.2 (by rw [a1, b1]; exact hxy)
    rw [a3, b3]
    refine hcis _ a4 _ b4 ?_
    rw [a1, b1] at this; linarith
  have hinj : InjOn (radialInv W t ∘ cis) (Ioo (W t + P t) (W t + Q t)) := fun x hx y hy he => by
    rcases lt_trichotomy x y with h | h | h
    · exact (hne x hx y hy h he).elim
    · exact h
    · exact (hne y hy x hx h he.symm).elim
  refine ⟨hinj, fun x hx => ?_⟩
  let ρ := min (x - (W t + P t)) (W t + Q t - x)
  have hρ : 0 < ρ := lt_min (sub_pos.2 hx.1) (sub_pos.2 hx.2)
  have hsub : Ioo (x - ρ) (x + ρ) ⊆ Ioo (W t + P t) (W t + Q t) := fun y hy =>
    ⟨by linarith [hy.1, min_le_left (x - (W t + P t)) (W t + Q t - x)],
      by linarith [hy.2, min_le_right (x - (W t + P t)) (W t + Q t - x)]⟩
  have hcirc : ∀ y ∈ Ioo (W t + P t) (W t + Q t), radialInv W t (cis y) ∈ circle := fun y hy => by
    obtain ⟨θ, -, -, h, -⟩ := key y hy
    rw [h]; exact N28_1Fin.cis_mem_circle _
  obtain ⟨h1, N, hN, hND⟩ := disk_ext hW hg hρ (fun y hy => hcirc y (hsub hy)) (hinj.mono hsub)
  refine ⟨⟨hcirc x hx, off_trace hA ?_ hN hND⟩, h1⟩
  obtain ⟨θ, -, -, h, h4⟩ := key x hx
  rw [h]
  intro he
  exact h4.1.ne (N28_1Fin.cis_injOn (α := W 0) (β := θ 0) (by linarith [h4.2]) ⟨le_rfl, h4.1.le⟩ ⟨h4.1.le, le_rfl⟩ he.symm)

/-- **Before fusion the arc between the extreme forces is untouched.** -/
theorem spanStep : SpanStep := by
  intro K w u hK hw hu
  have hpi := Real.pi_pos
  have hK0 : 0 < K := by linarith
  set a := w.circular K u with ha
  have hleg := circ_legal' hK hw hu
  obtain ⟨ε, hε, hcl⟩ := exists_cls hleg
  filter_upwards [ae_good (μ := 0) hK0 hε hcl, N21_1Pair.ae_radialValidityEvent (μ := 0) hK0 hleg.1] with r hr hv t ht
  have hA : AllGen r.W := N40_2Cor.allGen_of_event hr.1.life ⟨hr.1.contW, hr.1.contV⟩ hv
  obtain ⟨B, hB0, hBc, hrun, hWB⟩ := hr.1.run
  have hF := run_force hrun hWB
  set P := r.gap a (lab0 w K u) with hPdef
  set Q := r.gap a (labm w K u) with hQdef
  have hP0 : P 0 = 0 := (gap_start hr.2 hcl.sib _).trans gap_lab0
  have hQ0 : Q 0 = 2 * π := (gap_start hr.2 hcl.sib _).trans gap_labm
  have hV0 : ∀ t, r.V 0 t = r.W t + P t := fun t => by
    have h : (w.circular K u).data.get (lab0 w K u) = (2 * (u - (0 : ℝ)).arg, 0, 0) := by simp [Word.circular, lab0]
    show _ = r.W t + (r.V 0 t + a.offset (lab0 w K u) - r.W t)
    have : a.offset (lab0 w K u) = 0 := by unfold CircleWord.offset CircleWord.turns; rw [h]; simp
    rw [this]; ring
  have hVm : ∀ t, r.V (a.data.length - 1) t = r.W t + Q t := fun t => by
    have h : (w.circular K u).data.get (labm w K u) = (2 * (u - (0 : ℝ)).arg + fullTurn, 0, 0) := by
      simp only [List.get_eq_getElem, labm, Word.circular]
      rw [List.getElem_append_right (by simp)]
      simp only [List.map_cons, List.reverse_cons, List.map_append, List.map_nil, List.length_append, List.length_map,
        List.length_cons, List.length_nil]
      rw [List.getElem_append_right (by simp)]
      simp
    show _ = r.W t + (r.V (labm w K u).val t + a.offset (labm w K u) - r.W t)
    have h1 : a.offset (labm w K u) = 0 := by unfold CircleWord.offset CircleWord.turns; rw [h]; simp
    have h2 : a.data.length - 1 = (labm w K u).val := by
      have h3 := circ_len (w := w) (K := K) (u := u)
      show (w.circular K u).data.length - 1 = w.right.length + w.left.length + 2
      omega
    rw [h1, h2]; ring
  have hle : ∀ t, P t ≤ Q t := fun t => hrun.mono _ _ t (lab0_le _)
  have hanti : ∀ s t, s ≤ t → Q t - P t ≤ Q s - P s := fun s t hst => hrun.diff_anti (lab0_le _) hst
  -- the extreme forces stay apart
  have hlt : ∀ s ≤ t, P s < Q s := by
    by_contra! hno
    let S := {s : ℝ≥0 | s ≤ t ∧ Q s ≤ P s}
    have hSc : IsClosed S := isClosed_Iic.inter (isClosed_le (hF _).cont (hF _).cont)
    have hSn : S.Nonempty := by obtain ⟨s, h1, h2⟩ := hno; exact ⟨s, h1, h2⟩
    have hs := hSc.csInf_mem hSn (OrderBot.bddBelow S)
    set s := sInf S
    have he : P s = Q s := le_antisymm (hle s) hs.2
    have hs0 : s ≠ 0 := fun h => by
      rw [h, hP0, hQ0] at he; linarith
    have hall : ∀ i, r.gap a i s = P s := fun i =>
      le_antisymm ((hrun.mono i _ s (le_labm i)).trans he.ge) (hrun.mono _ i s (lab0_le i))
    refine apart (hF _) (hF _) hle hanti (fun v hv => ?_) hs0 he ?_ ?_
    · by_contra! h
      exact absurd (csInf_le (OrderBot.bddBelow S) ⟨hv.le.trans hs.1, h⟩) (not_le_of_gt hv)
    · refine lt_of_le_of_ne ((hF _).mem s).1 fun h => ht s hs.1 (Or.inl fun i => ?_)
      exact (hall i).trans h.symm
    · refine lt_of_le_of_ne ((hF _).mem s).2 fun h => ht s hs.1 (Or.inr fun i => ?_)
      exact (hall i).trans h
  have hspan : r.spanAt a t = Ioo (r.W t + P t) (r.W t + Q t) := by unfold Radial.spanAt; rw [hV0, hVm]
  obtain ⟨h1, h2⟩ := span_ext hA (hF (lab0 w K u)) (hF (labm w K u)) t
  refine ⟨?_, fun ht0 => ?_, ?_, ?_⟩
  · rw [hspan]; exact nonempty_Ioo.2 (by linarith [hlt t le_rfl])
  · have h3 := hrun.decay (labm w K u) (lab0 w K u) (zero_le : 0 ≤ t)
    rw [hVm, hV0]
    change |Q t - P t| ≤ _ * |Q 0 - P 0| at h3
    rw [hP0, hQ0, sub_zero, abs_of_pos (by positivity : (0 : ℝ) < 2 * π), NNReal.coe_zero, sub_zero] at h3
    have h4 : Real.exp (-(t : ℝ) / 2) < 1 := Real.exp_lt_one_iff.2 (by have : (0 : ℝ) < t := ht0; linarith)
    have h5 := le_abs_self (Q t - P t)
    show _ < 2 * π
    nlinarith
  · rw [hspan]; exact h1
  · rw [hspan]; exact h2

end IGBlueprint.Lib.N47_2Fin
