import IGBlueprint.Lib.N62_8FinStBnk
import IGBlueprint.Lib.N43_2FinFoot
import IGBlueprint.Lib.N4_1StopFacts

/-!
# Node 62.8: the path of the held stage

What a regular stage which passes the tests at the rational times has: the clock of its path (`stage_clock`), the return to
the half-plane between any two times (`stage_leaves`), and the flow line heights at its interior points (`stage_heights`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N62_8Fin

open IGBlueprint IGBlueprint.Lib.N62_4 IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N4_6Gen IGBlueprint.Lib.N27_4Fin

variable {X : Stage} {w : Word} {q : ℝ≥0} {k : ℝ} {g : HField}

/-- The clock of the path of a stage. -/
theorem stage_clock (hX : Reg w X) (hl : 0 < X.life) (k : ℝ) :
    ∃ τ : ℝ → ℝ≥0, Rides (boundaryPassage k 0 X.path) X.η X.life τ ∧
      ∀ r ∈ Ico (0 : ℝ) 1, X.path.run r = pt (X.η (τ r)) := by
  have hr : N5_2.Regular X.η X.life := ⟨hX.cont.continuousOn, fun h => hX.gen.2.2.2 h⟩
  have hi : InjOn X.η {t | (t : ℝ≥0∞) < X.life} := hX.inj.mono fun t (ht : (t : ℝ≥0∞) < X.life) => le_of_lt ht
  have hp := N5_2Fin.path_eq_ct hX.gen
  obtain ⟨τ, A⟩ := rides_ct hr hi hl (by rw [hX.gen.1.1]; rfl) (fun t ht => reg_im hX (le_of_lt ht)) k 0
  rw [← hp] at A
  refine ⟨τ, A, fun r hrI => ?_⟩
  obtain ⟨φ, -, hs, -, hrun, hlt⟩ := ct_clock hr hi hl
  obtain ⟨u, hu⟩ := hs ⟨r, hrI.1, hrI.2.le⟩
  have hu' : (φ u : ℝ) = r := congrArg Subtype.val hu
  obtain ⟨h1, h2⟩ := (hlt u).1 (by rw [hu']; exact hrI.2)
  have h3 := hrun u
  rw [hu', ← hp] at h3
  have h4 : X.path.run r = pt (X.η ((u : ℝ) / (1 - u)).toNNReal) := by
    rw [h3]; unfold N5_2.ctFun
    rw [ite_eq_left h1, min_eq_right h2.le, ENNReal.toNNReal_coe]
  have h5 := A.pos r hrI
  change value (X.path.run r) = _ at h5
  rw [h4] at h5 ⊢
  exact congrArg pt h5

/-- The restarted stage at a rational time. -/
theorem later_facts (hX : Reg w X) {S : Set Sample} (hS : ∀ p ∈ S, p.1.ready) (hT : (w, (X, g)) ∈ timeCarrier k S)
    {j : ℚ} (hj : (j : ℝ).toNNReal = q) (hq0 : 0 < q) (hq : (q : ℝ≥0∞) < X.life) :
    N43_1Fin.Rst X (later X w q) q ∧ (X.reword w q).ordered ∧ Reg (X.reword w q) (later X w q) := by
  have ho : (X.reword w q).ordered := (hS _ (timeCarrier_at hT hj hq0 hq)).1
  have hG : futureStage X q ∈ Gen := by
    have h := hT.2 j
    rw [hj] at h
    exact (h hq0 hq).1
  have R := later_rst hX hG hq0 hq
  refine ⟨R, ho, later_reg hX hG hq0 hq ho fun s hs t ht hst => ?_⟩
  have h1 := N4_6PathTip.tip_eq_all R.ga R.gb R.Wa R.Wb R.a0 R.b0 R.pos R.lt R.life R.shift
  have h2 : X.η (q + s) = X.η (q + t) := OnePoint.coe_injective ((h1 s).symm.trans ((congrArg (fun z => X.zipChart q (pt z)) hst).trans (h1 t)))
  have h3 : ∀ {u : ℝ≥0}, (u : ℝ≥0∞) ≤ X.life - q → ((q + u : ℝ≥0) : ℝ≥0∞) ≤ X.life := fun hu => by
    rw [ENNReal.coe_add]
    exact (add_le_add_right hu _).trans (add_tsub_cancel_of_le hq.le).le
  exact add_left_cancel (hX.inj (h3 hs) (h3 ht) h2)

theorem rat_between {s t : ℝ≥0} (h : s < t) : ∃ j : ℚ, s < (j : ℝ).toNNReal ∧ (j : ℝ).toNNReal < t := by
  obtain ⟨j, h1, h2⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 h)
  exact ⟨j, Real.lt_toNNReal_iff_coe_lt.2 h1, (Real.toNNReal_lt_iff_lt_coe (s.coe_nonneg.trans h1.le)).2 h2⟩

/-- **The path returns to the half-plane at once.** -/
theorem stage_leaves (hX : Reg w X) {S : Set Sample} (hS : ∀ p ∈ S, p.1.ready) (hT : (w, (X, g)) ∈ timeCarrier k S)
    {s t : ℝ≥0} (hst : s < t) (ht : (t : ℝ≥0∞) < X.life) : ∃ u : ℝ≥0, s < u ∧ u < t ∧ X.η u ∈ H := by
  obtain ⟨j, h1, h2⟩ := rat_between hst
  set q := (j : ℝ).toNNReal with hq
  have hql : (q : ℝ≥0∞) < X.life := (ENNReal.coe_lt_coe.2 h2).trans ht
  obtain ⟨R, -, hb⟩ := later_facts hX hS hT hq.symm (bot_lt_iff_ne_bot.2 (ne_bot_of_gt h1)) hql
  obtain ⟨t', h3, h4⟩ := exists_between h2
  have h5 : 0 < t' - q := tsub_pos_of_lt h3
  have h6 : q + (t' - q) = t' := add_tsub_cancel_of_le h3.le
  obtain ⟨u, hu, hup⟩ := N43_2Fin.exists_up hb h5 (by
    show _ < X.life - q
    refine lt_tsub_iff_right.2 ?_
    rw [← ENNReal.coe_add, add_comm, h6]; exact (ENNReal.coe_lt_coe.2 h4).trans ht)
  refine ⟨q + u, h1.trans_le le_self_add, ((add_le_add_right hu q).trans h6.le).trans_lt h4, ?_⟩
  have h7 := N4_6PathTip.tip_eq_all R.ga R.gb R.Wa R.Wb R.a0 R.b0 R.pos R.lt R.life R.shift u
  have h8 : zipMap X q ((later X w q).η u) = X.η (q + u) := by unfold zipMap; rw [h7]; rfl
  rw [← h8]
  exact (zip_plate hX R.pos R.lt.le).up hup

/-- **The heights at the interior points of the path.** -/
theorem stage_heights (hX : Reg w X) {S : Set Sample} (hS : ∀ p ∈ S, p.1.ready) (hR : ∀ p ∈ S, Reads k p.1 p.2.2)
    (hT : (w, (X, g)) ∈ timeCarrier k S) {τ : ℝ → ℝ≥0} (A : Rides (boundaryPassage k 0 X.path) X.η X.life τ)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (hrH : X.η (τ r) ∈ H) : Banked k g (boundaryPassage k 0 X.path) r := by
  have hr' : r ∈ Ico (0 : ℝ) 1 := Ioo_subset_Ico_self hr
  have h0 : 0 < τ r := by have := A.mono (by simp : (0 : ℝ) ∈ Ico (0 : ℝ) 1) hr' hr.1; rwa [A.zero] at this
  -- a neighbourhood in the half-plane
  have h1 : X.η ⁻¹' H ∈ 𝓝 (τ r) := hX.cont.continuousAt (QuantumZipper.isOpen_H.mem_nhds hrH)
  obtain ⟨a, b, hab, h2⟩ := (mem_nhds_iff_exists_Ioo_subset' ⟨0, h0⟩ ⟨τ r + 1, lt_add_one _⟩).1 h1
  obtain ⟨j, j1, j2⟩ := rat_between (max_lt hab.1 h0)
  obtain ⟨b', b1, b2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (A.lt r hr')
  obtain ⟨i, i1, i2⟩ := rat_between (lt_min hab.2 (ENNReal.coe_lt_coe.1 b1))
  have hq0 : 0 < (j : ℝ).toNNReal := (le_max_right _ _).trans_lt j1
  have hql : (((j : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) < X.life := (ENNReal.coe_lt_coe.2 j2).trans (A.lt r hr')
  have hTl : (((i : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) < X.life := (ENNReal.coe_lt_coe.2 (i2.trans_le (min_le_right _ _))).trans b2
  obtain ⟨R, ho, hb⟩ := later_facts hX hS hT rfl hq0 hql
  refine stage_banked hX R hb ho A (by simp [boundaryPassage]) hTl (hR _ (timeCarrier_at hT rfl (h0.trans i1) hTl))
    (fun s hs hsT => h2 ⟨(le_max_left _ _).trans_lt (j1.trans hs), hsT.trans_lt (i2.trans_le (min_le_left _ _))⟩) hr j2 i1

end IGBlueprint.Lib.N62_8Fin
