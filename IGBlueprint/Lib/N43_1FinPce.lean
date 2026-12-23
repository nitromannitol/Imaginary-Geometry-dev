import IGBlueprint.Lib.N43_1FinCnd
import IGBlueprint.Lib.N1_1Join
import IGBlueprint.Lib.N17_1FinCut
import IGBlueprint.Lib.N7_3FinNst
import IGBlueprint.Lib.N42_1FinField

/-!
# Node 43.1: the pieces of the code, and the law of a boundary sample

`piece`: a represented injective curve gives the prefix of the code, for every end after the first piece.
`boundary_law`, `ae_sample`: an almost sure property of the coupled law of a chord holds for the boundary
sample of the field and the shifted field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N43_1Fin

open IGBlueprint IGBlueprint.Lib.CurveMeas IGBlueprint.Lib.StrongMarkov

local notation "I" => unitInterval

/-- A first piece and the next one. -/
theorem join_piece (c : Curve) {t t' : ℝ} (ht : 0 < t) (htt : t < t') (ht' : t' ≤ 1) (h : c.run t ≠ c.run t') :
    (c.part 0 t).join (c.part t t') = c.part 0 t' := by
  have h0 : 0 < t' := ht.trans htt
  have hI : t' ∈ I := ⟨h0.le, ht'⟩
  have hτ : t / t' ∈ Ioo (0 : ℝ) 1 := ⟨div_pos ht h0, (div_lt_one h0).2 htt⟩
  have e0 : t' * (t / t') = t := mul_div_cancel₀ _ h0.ne'
  have hrun : ∀ u ∈ I, (c.part 0 t').run u = c.run (t' * u) := fun u hu => N17_1Fin.part_run c hI hu
  have hne : (c.part 0 t').run (t / t') ≠ (c.part 0 t').run 1 := by
    rw [hrun _ ⟨hτ.1.le, hτ.2.le⟩, hrun _ ⟨zero_le_one, le_rfl⟩, e0, mul_one]; exact h
  have hL : 0 < N1_1.Lc (c.part 0 t') := by
    refine clock_pos_of_ne (x := t / t') (y := 1) ?_
    rw [← run_ex, ← run_ex]; exact hne
  have h1 := N1_1J.join_part (c.part 0 t') hτ hL hne
  have e1 : (c.part 0 t').part 0 (t / t') = c.part 0 t := by
    rw [N1_1.part_part c hI ⟨hτ.1.le, hτ.2.le⟩, e0]
  have e2 : (c.part 0 t').part (t / t') 1 = c.part t t' := by
    refine N1_2.ofFun_congr fun u hu => ?_
    have h2 : t / t' + (1 - t / t') * u ∈ I := ⟨by nlinarith [hu.1, hτ.1, hτ.2], by nlinarith [hu.2, hτ.2]⟩
    show (c.part 0 t').run (t / t' + (1 - t / t') * u) = c.run (t + (t' - t) * u)
    rw [hrun _ h2]
    congr 1
    field_simp
  rwa [e1, e2] at h1

/-- **The prefix of the code.** -/
theorem piece {O : Set Sph} {p : RawCurve} {c₀ : Curve} (hi : InjOn (ex p) I) (h : RepW O (Curve.ofRaw p) c₀) :
    ∃ s ∈ Ioo (0 : ℝ) 1, ex p s ∈ O ∧ ∃ d : Curve, d.Nontrivial ∧ d.trace ⊆ O ∧ d.finish = ex p s ∧
      ∀ x ∈ Ioc s 1, (d.join (Curve.ofRaw (partOf p s x))).Prefix c₀ := by
  rw [← ofRaw_rep c₀] at h
  obtain ⟨s, t, t', h⟩ := h.to_raw
  set q := c₀.rep with hq
  have h0 : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  have hs0 : 0 < s := lt_of_le_of_ne h.hs.1 fun e => h.ne0 (by rw [← e])
  have hs1 : s < 1 := lt_of_le_of_ne h.hs.2 fun e => h.ne1 (by rw [e])
  have ht0 : 0 < t := lt_of_le_of_ne h.ht.1 fun e => h.ne0' (by rw [← e])
  have hrun : ∀ x, c₀.run x = ex q x := run_ex c₀
  refine ⟨s, ⟨hs0, hs1⟩, h.inO ⟨s, ⟨hs0.le, le_rfl⟩, rfl⟩, c₀.part 0 t, ?_, ?_, ?_, fun x hx => ?_⟩
  · refine ⟨_, ⟨0, h0, rfl⟩, _, ⟨1, h1, rfl⟩, ?_⟩
    rw [N17_1Fin.part_run c₀ h.ht h0, N17_1Fin.part_run c₀ h.ht h1, mul_zero, mul_one, hrun, hrun]
    exact h.ne0'.symm
  · rintro _ ⟨u, hu, rfl⟩
    rw [N17_1Fin.part_run c₀ h.ht hu, hrun]
    exact h.inO' ⟨_, ⟨mul_nonneg h.ht.1 hu.1, mul_le_of_le_one_right h.ht.1 hu.2⟩, rfl⟩
  · rw [N1_1J.part_finish, hrun]; exact h.ends.1.symm
  · have hd : 0 < 1 - s := sub_pos.2 hs1
    set y := (x - s) / (1 - s) with hy
    have hyI : y ∈ I := ⟨div_nonneg (sub_nonneg.2 hx.1.le) hd.le, (div_le_one hd).2 (by linarith [hx.2])⟩
    have hyx : s + (1 - s) * y = x := by rw [hy, mul_div_cancel₀ _ hd.ne', add_sub_cancel]
    have hPne : ex (partOf p s 1) 0 ≠ ex (partOf p s 1) 1 := by
      rw [ex_partOf _ h0, ex_partOf _ h1, mul_zero, add_zero, mul_one, add_sub_cancel]; exact h.ne1
    have hP : 0 < Curve.clock (partOf p s 1) 1 := clock_pos_of_ne hPne
    have hQ : 0 < Curve.clock (partOf q t t') 1 := by
      refine clock_pos_of_rep (x := phr (partOf p s 1) 0) (y := phr (partOf p s 1) 1) ?_
      rw [← h.eq, ex_rep hP, ex_rep hP]; exact hPne
    obtain ⟨y', hy', hyy⟩ := exists_phr hQ (a := 0) (b := 1) zero_le_one
      (show phr (partOf p s 1) y ∈ Icc _ _ by
        rw [phr_zero hQ, phr_one hQ]; exact phr_mem _ _)
    have e1 := ofRaw_part hP h0 hyI hyI.1
    have e2 := ofRaw_part hQ h0 hy' hy'.1
    rw [phr_zero hP, h.eq, ← hyy, partOf_partOf _ h0 hyI, mul_zero, add_zero, hyx] at e1
    rw [phr_zero hQ, partOf_partOf _ h0 hy', mul_zero, add_zero] at e2
    set t'' := t + (t' - t) * y' with ht''
    have e3 : Curve.ofRaw (partOf p s x) = c₀.part t t'' := by rw [part_eq_partOf]; exact e1.symm.trans e2
    have htt : t < t' := h.lt
    have hle : t'' ≤ 1 := by
      have := h.ht'.2
      nlinarith [hy'.1, hy'.2]
    have hne : c₀.run t ≠ c₀.run t'' := fun e => by
      have h2 := congrArg Curve.finish e3
      rw [N4_3Rep.finish_ofRaw, N1_1J.part_finish, ← e, hrun, ← h.ends.1] at h2
      have h3 : partOf p s x 1 = ex p x := by
        refine ((ex_coe (partOf p s x) 1).symm.trans (ex_partOf p h1)).trans ?_
        rw [show ((1 : I) : ℝ) = 1 from rfl, mul_one, add_sub_cancel]
      rw [h3] at h2
      exact hx.1.ne' (hi ⟨hs0.le.trans hx.1.le, hx.2⟩ h.hs h2)
    have hlt : t < t'' := lt_of_le_of_ne (by nlinarith [hy'.1]) fun e => hne (by rw [← e])
    rw [e3, join_piece c₀ ht0 hlt hle hne]
    exact ⟨t'', ⟨(ht0.trans hlt).le, hle⟩, rfl⟩

/-! ### The boundary sample -/

/-- **The law of the shifted boundary field.** -/
theorem boundary_law {k : ℝ} (hk : 0 < k) {b : Steps} (hb : b.valid) (θ : ℝ) :
    b.law.map (fun h => shift h (θ * chi k)) = (b.word k 0 θ).field k := by
  have h0 := N42_1Fin.field_word hk hb
  have : IsProbabilityMeasure b.law := by rw [← h0]; exact N7_1F.isProb_word k _
  have h1 := N42_1Fin.map_turn hk (κ := b.law) (Y := id) measurable_id (by rw [Measure.map_id, h0]) θ
  have h2 : EqOn ((b.word k 0 θ).mean k) (fun z => b.mean z + θ * chi k) IGBlueprint.H := by
    have h3 := N25_6Fin.mean_spec hb
    obtain ⟨C, hC⟩ := h3.2.1
    refine N42_1Fin.mean_eq b.changes.finite_toSet (g := fun x => b.value x + θ * chi k)
      ⟨fun z hz => (h3.1 z hz).add (InnerProductSpace.harmonicAt_const _), ⟨C + |θ * chi k|, fun z hz =>
        (abs_add_le _ _).trans (by linarith [hC z hz])⟩, fun x hx => (h3.2.2 x hx).add_const _⟩ fun x hx hx' => ?_
    have h4 : x ≠ 0 := fun h => hx' ((N7_1H.mem_marks _ x).2 (Or.inl h))
    rw [N5_2Fin.heights_value hk hb 0 θ h4 (by rw [add_zero]; exact hx), add_zero]
  refine Eq.trans h1 ?_
  have h5 : EqOn ((N42_1Fin.turnW k (b.word k 0 0) θ).mean k) ((b.word k 0 θ).mean k) IGBlueprint.H := fun z hz => by
    rw [h2 hz, N42_1Fin.mean_turn hk _ θ hz]
    show (b.word k 0 0).mean k z + _ = _
    rw [N42_1Fin.mean_word hk hb hz]
  have h6 : IsProbabilityMeasure ((b.word k 0 θ).field k) := N7_1F.isProb_word k _
  have h7 : IsProbabilityMeasure ((N42_1Fin.turnW k (b.word k 0 0) θ).field k) := N7_1F.isProb_word k _
  refine N37_3.fld_ext fun φ => ?_
  rw [Word.field, Word.field, N37_3.integral_exp_gffLaw (N37_3.locInt_mean k _),
    N37_3.integral_exp_gffLaw (N37_3.locInt_mean k _), N37_3K0.integral_eq_of_eqOn h5]

/-- **Almost sure properties of a chord hold for the boundary sample.** -/
theorem ae_sample {k : ℝ} (hk : flowing k) {b : Steps} (hb : b.valid) {θ : ℝ} (hr : (b.word k 0 θ).ready)
    {Q : Stage × HField → Prop} (h : ∀ᵐ p ∂coupled k (b.word k 0 θ), Q p) :
    ∀ᵐ g ∂b.law, Q (boundarySample k θ b g, shift g (θ * chi k)) := by
  rw [← N7_3Fin.smp_law ⟨hk.1, hk.2.le⟩ hr] at h
  have h1 := ae_of_ae_map ((((N7_3Fin.measurable_smp k).comp
    (measurable_const.prodMk measurable_id)).prodMk measurable_id).aemeasurable) h
  rw [← boundary_law hk.1 hb θ] at h1
  have h2 := ae_of_ae_map (N42_1Fin.measurable_shift _).aemeasurable h1
  filter_upwards [h2] with g h3
  have e : N7_3Fin.smp k (b.word k 0 θ, shift g (θ * chi k)) = boundarySample k θ b g := ite_eq_left hr
  rw [← e]; exact h3

end IGBlueprint.Lib.N43_1Fin
