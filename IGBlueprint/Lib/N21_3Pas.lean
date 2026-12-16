import IGBlueprint.Lib.N21_3Meas

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Interval Classical

/-! # Node 21.3: the passive equation of the separator from the radial restart

Read in the reciprocal chart at a cut, the separator is the gap `W - V₀` of a radial solution for
the reciprocal one-force word. Any such solution has that gap solving the passive equation
`G = G₀ + (W - W₀) + ∫ cot(G/2)` (`rpas_of_solves`), whatever the driving noise. The property is
measurable on continuous radial paths (`measurableSet_pasSet`), which lets the restart kernel of
20.0 transfer it to the plane law. -/

namespace IGBlueprint.Lib.N21_3

open IGBlueprint

/-! ### Single-mark words -/

section Single

variable (w v ρ : ℝ) (k : ℤ)

/-- The word with one mark `(v, ρ, k)`. -/
def sw : CircleWord := ⟨w, [(v, ρ, k)]⟩

theorem reciprocal_eq : CircleWord.reciprocal w v ρ = sw w v ρ 1 := rfl

theorem sw_length : (sw w v ρ k).data.length = 1 := rfl

theorem sw_idx_val (i : (sw w v ρ k).Idx) : i.val = 0 := by
  have h1 : i.val < 1 := lt_of_lt_of_eq i.2 (sw_length w v ρ k)
  omega

theorem sw_v (i : (sw w v ρ k).Idx) : (sw w v ρ k).v i = v := by
  obtain ⟨i, hi⟩ := i
  have : i = 0 := by simp [sw] at hi; omega
  subst this; rfl

theorem sw_turns (i : (sw w v ρ k).Idx) : (sw w v ρ k).turns i = k := by
  obtain ⟨i, hi⟩ := i
  have : i = 0 := by simp [sw] at hi; omega
  subst this; rfl

theorem sw_ρ (i : (sw w v ρ k).Idx) : (sw w v ρ k).ρ i = ρ := by
  obtain ⟨i, hi⟩ := i
  have : i = 0 := by simp [sw] at hi; omega
  subst this; rfl

theorem sw_gap (i : (sw w v ρ k).Idx) : (sw w v ρ k).gap i = v + 2 * π * k - w := by
  simp only [CircleWord.gap, CircleWord.offset, sw_v, sw_turns]; rfl

theorem sw_ordered (h : v + 2 * π * k - w ∈ Icc 0 (2 * π)) : (sw w v ρ k).ordered :=
  ⟨fun i j _ => by rw [sw_gap, sw_gap], fun i => by rw [sw_gap]; exact h⟩

theorem atCut_sw (r : Radial) (t : ℝ≥0) :
    r.atCut (sw w v ρ k) t = sw (r.W t) (r.V 0 t) ρ k := by
  simp only [Radial.atCut, sw]
  congr 1

theorem sw_not_killed (hρ : -2 < ρ) : ¬ (sw w v ρ k).killed := by
  have hsum : ∀ y, (sw w v ρ k).atGap y = if v + 2 * π * k - w = y then ρ else 0 := by
    intro y
    unfold CircleWord.atGap
    have : ∀ i : (sw w v ρ k).Idx, (if (sw w v ρ k).gap i = y then (sw w v ρ k).ρ i else 0) =
        if v + 2 * π * k - w = y then ρ else 0 := fun i => by rw [sw_gap, sw_ρ]
    rw [Finset.sum_congr rfl fun i _ => this i]
    have hc : Fintype.card (sw w v ρ k).Idx = 1 := by
      simp only [CircleWord.Idx, sw_length]; rfl
    rw [Finset.sum_const, Finset.card_univ, hc, one_smul]
  unfold CircleWord.killed
  rw [hsum, hsum]
  push_neg
  constructor <;> split_ifs <;> linarith

theorem radial_gap_sw (r : Radial) (i : (sw w v ρ k).Idx) :
    r.gap (sw w v ρ k) i = fun t => r.V 0 t + 2 * π * k - r.W t := by
  funext t
  simp only [Radial.gap, CircleWord.offset, sw_turns, sw_idx_val]

end Single

/-! ### The radial passive property -/

/-- The gap `W - V₀` solves the passive equation driven by `W - W₀`. -/
def RPas (r : Radial) : Prop :=
  GapEq 1 0 0 (fun t => r.W t - r.W 0) (fun t => r.W t - r.V 0 t)

/-- Radial paths with continuous coordinates. -/
def Cset : Set Radial := {r | Continuous r.W ∧ ∀ i, Continuous (r.V i)}

theorem life_eq_top_of_solves_sw {q μ w v ρ : ℝ} {k : ℤ} {b : Angle} (hρ : -2 < ρ)
    {r : Radial} (h : r.solves q μ (sw w v ρ k) b) : r.life = ⊤ := by
  by_contra hne
  have hle : ((r.life.toNNReal : ℝ≥0) : ℝ≥0∞) ≤ r.life := ENNReal.coe_toNNReal_le_self
  have heq : ((r.life.toNNReal : ℝ≥0) : ℝ≥0∞) = r.life := ENNReal.coe_toNNReal hne
  have := ((h.2 _ hle).2.1).2 heq
  rw [atCut_sw] at this
  exact sw_not_killed _ _ _ _ hρ this

/-- **The separator gap of a solution for the reciprocal word is passive.** -/
theorem rpas_of_solves {q μ w v ρ : ℝ} {b : Angle} (hρ : -2 < ρ) {r : Radial}
    (h : r.solves q μ (CircleWord.reciprocal w v ρ) b) : RPas r ∧ r ∈ Cset := by
  rw [reciprocal_eq] at h
  have hlife := life_eq_top_of_solves_sw hρ h
  set a := sw w v ρ 1 with ha
  have i0 : a.Idx := ⟨0, by simp [ha, sw]⟩
  set G : Angle := fun t => r.W t - r.V 0 t with hG
  have hgap : r.gap a i0 = fun t => 2 * π - G t := by
    rw [radial_gap_sw]; funext t; simp only [hG]; push_cast; ring
  have hcot : ∀ t, cotInt (r.gap a i0) t = -cotInt G t := by
    intro t
    rw [hgap]
    unfold cotInt
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun u _ => cot_two_pi_sub _
  have hWc := h.1.1
  have hVc := h.1.2.1
  have hall : ∀ t : ℝ≥0, G t ∈ Icc 0 (2 * π) ∧ noCollisionTime G t ∧
      r.V 0 t = v - cotInt G t := by
    intro t
    have ht := h.2 t (by rw [hlife]; exact le_top)
    have hord := ht.1
    rw [atCut_sw] at hord
    have hm := hord.2 ⟨0, by simp [sw]⟩
    rw [sw_gap] at hm
    push_cast at hm
    have hnc := (ht.2.2.1 i0).1
    rw [hgap] at hnc
    have hnc' := noCollisionTime_reflect hnc
    have hV := (ht.2.2.1 i0).2
    rw [hcot, sw_idx_val, sw_v] at hV
    refine ⟨⟨by simp only [hG]; linarith [hm.2], by simp only [hG]; linarith [hm.1]⟩, ?_, ?_⟩
    · simpa using hnc'
    · rw [hV]; ring
  have hG0 : G 0 = r.W 0 - v := by
    have := (hall 0).2.2
    simp only [hG, this, OneRad.cotInt_zero, sub_zero]
  refine ⟨⟨hWc.sub (hVc 0), (hall 0).1, fun t => ⟨(hall t).1, (hall t).2.1, ?_⟩⟩, hWc, hVc⟩
  have hVt := (hall t).2.2
  show r.W t - r.V 0 t = r.W 0 - r.V 0 0 + Real.sqrt 1 * (r.W t - r.W 0) - 1 * 0 * t +
    (0 + 2) / 2 * cotInt G t
  have h00 := (hall 0).2.2
  rw [OneRad.cotInt_zero] at h00
  rw [hVt, h00, Real.sqrt_one]
  ring

/-! ### Measurability of the passive property -/

theorem measurable_radial_obs : Measurable fun r : Radial => (r.W, r.V, r.life,
    decide (Continuous r.W ∧ ∀ i, Continuous (r.V i))) := Measurable.of_comap_le le_rfl

theorem measurable_radW : Measurable fun r : Radial => r.W :=
  measurable_fst.comp measurable_radial_obs

theorem measurable_radV : Measurable fun r : Radial => r.V :=
  measurable_fst.comp (measurable_snd.comp measurable_radial_obs)

theorem measurableSet_Cset : MeasurableSet Cset := by
  have h : Measurable fun r : Radial => decide (Continuous r.W ∧ ∀ i, Continuous (r.V i)) :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_radial_obs))
  have : Cset = (fun r : Radial => decide (Continuous r.W ∧ ∀ i, Continuous (r.V i))) ⁻¹'
      {true} := by
    ext r; simp [Cset]
  rw [this]; exact h (measurableSet_singleton _)

/-- The gap on real times, zero off `Cset`. -/
def gH (u : ℝ) (r : Radial) : ℝ := if r ∈ Cset then r.W u.toNNReal - r.V 0 u.toNNReal else 0

theorem measurable_gH : Measurable fun p : Radial × ℝ => gH p.2 p.1 := by
  have h : Measurable (Function.uncurry gH) := by
    refine measurable_uncurry_of_continuous_of_measurable (fun r => ?_) (fun u => ?_)
    · unfold gH
      split_ifs with hr
      · exact (hr.1.sub (hr.2 0)).comp continuous_real_toNNReal
      · exact continuous_const
    · unfold gH
      refine Measurable.ite measurableSet_Cset ?_ measurable_const
      exact ((measurable_pi_apply _).comp measurable_radW).sub
        ((measurable_pi_apply _).comp ((measurable_pi_apply 0).comp measurable_radV))
  exact h.comp measurable_swap

theorem gH_of_mem {r : Radial} (hr : r ∈ Cset) (u : ℝ) :
    gH u r = r.W u.toNNReal - r.V 0 u.toNNReal := by simp [gH, hr]

/-- The measurable description of the passive property on continuous radial paths. -/
def PasQ (D : Set ℝ≥0) (r : Radial) : Prop :=
  (∀ t ∈ D, r.W t - r.V 0 t ∈ Icc 0 (2 * π)) ∧
  (∀ n : ℕ, volume.restrict (Icc (0 : ℝ) n) {u | gH u r ∉ Ioo 0 (2 * π)} = 0) ∧
  (∀ n : ℕ, ∫⁻ u in Ioc (0 : ℝ) n, ‖(gH u r)⁻¹‖ₑ < ⊤) ∧
  (∀ n : ℕ, ∫⁻ u in Ioc (0 : ℝ) n, ‖(2 * π - gH u r)⁻¹‖ₑ < ⊤) ∧
  (∀ t ∈ D, r.W t - r.V 0 t = r.W 0 - r.V 0 0 + (r.W t - r.W 0) +
    ∫ u in (0 : ℝ)..t, Real.cot (gH u r / 2))

theorem measurableSet_pasQ {D : Set ℝ≥0} (hD : D.Countable) : MeasurableSet {r | PasQ D r} := by
  have hev : ∀ t : ℝ≥0, Measurable fun r : Radial => r.W t - r.V 0 t := fun t =>
    ((measurable_pi_apply t).comp measurable_radW).sub
      ((measurable_pi_apply t).comp ((measurable_pi_apply 0).comp measurable_radV))
  have hW : ∀ t : ℝ≥0, Measurable fun r : Radial => r.W t := fun t =>
    (measurable_pi_apply t).comp measurable_radW
  have hint : ∀ t : ℝ≥0, Measurable fun r : Radial =>
      ∫ u in (0 : ℝ)..t, Real.cot (gH u r / 2) := fun t =>
    OneLaw.measurable_intervalIntegral' (g := fun r u => Real.cot (gH u r / 2))
      (GapContraction.measurable_cot'.comp (measurable_gH.div_const 2)) t
  have s1 : MeasurableSet {r : Radial | ∀ t ∈ D, r.W t - r.V 0 t ∈ Icc 0 (2 * π)} := by
    have : {r : Radial | ∀ t ∈ D, r.W t - r.V 0 t ∈ Icc 0 (2 * π)} =
        ⋂ t ∈ D, (fun r : Radial => r.W t - r.V 0 t) ⁻¹' Icc 0 (2 * π) := by ext r; simp
    rw [this]; exact MeasurableSet.biInter hD fun t _ => hev t measurableSet_Icc
  have s2 : MeasurableSet {r : Radial | ∀ n : ℕ,
      volume.restrict (Icc (0 : ℝ) n) {u | gH u r ∉ Ioo 0 (2 * π)} = 0} := by
    have : {r : Radial | ∀ n : ℕ,
        volume.restrict (Icc (0 : ℝ) n) {u | gH u r ∉ Ioo 0 (2 * π)} = 0} =
        ⋂ n : ℕ, (fun r : Radial => volume.restrict (Icc (0 : ℝ) n)
          (Prod.mk r ⁻¹' {p : Radial × ℝ | gH p.2 p.1 ∉ Ioo 0 (2 * π)})) ⁻¹' {0} := by
      ext r; simp
    rw [this]
    exact MeasurableSet.iInter fun n => (measurable_measure_prodMk_left
      (measurable_gH measurableSet_Ioo).compl) (measurableSet_singleton 0)
  have s3 : ∀ f : ℝ → ℝ, Measurable f → MeasurableSet {r : Radial | ∀ n : ℕ,
      ∫⁻ u in Ioc (0 : ℝ) n, ‖f (gH u r)‖ₑ < ⊤} := by
    intro f hf
    have : {r : Radial | ∀ n : ℕ, ∫⁻ u in Ioc (0 : ℝ) n, ‖f (gH u r)‖ₑ < ⊤} =
        ⋂ n : ℕ, {r | ∫⁻ u in Ioc (0 : ℝ) n, ‖f (gH u r)‖ₑ < ⊤} := by ext r; simp
    rw [this]
    refine MeasurableSet.iInter fun n => measurableSet_lt ?_ measurable_const
    exact ((hf.comp measurable_gH).enorm).lintegral_prod_right'
  have s5 : MeasurableSet {r : Radial | ∀ t ∈ D, r.W t - r.V 0 t = r.W 0 - r.V 0 0 +
      (r.W t - r.W 0) + ∫ u in (0 : ℝ)..t, Real.cot (gH u r / 2)} := by
    have : {r : Radial | ∀ t ∈ D, r.W t - r.V 0 t = r.W 0 - r.V 0 0 +
        (r.W t - r.W 0) + ∫ u in (0 : ℝ)..t, Real.cot (gH u r / 2)} =
        ⋂ t ∈ D, {r : Radial | r.W t - r.V 0 t = r.W 0 - r.V 0 0 +
          (r.W t - r.W 0) + ∫ u in (0 : ℝ)..t, Real.cot (gH u r / 2)} := by ext r; simp
    rw [this]
    exact MeasurableSet.biInter hD fun t _ => measurableSet_eq_fun (hev t)
      ((((hev 0).add ((hW t).sub (hW 0)))).add (hint t))
  have e : {r | PasQ D r} = {r : Radial | ∀ t ∈ D, r.W t - r.V 0 t ∈ Icc 0 (2 * π)} ∩
      {r : Radial | ∀ n : ℕ,
        volume.restrict (Icc (0 : ℝ) n) {u | gH u r ∉ Ioo 0 (2 * π)} = 0} ∩
      {r : Radial | ∀ n : ℕ, ∫⁻ u in Ioc (0 : ℝ) n, ‖(fun x : ℝ => x⁻¹) (gH u r)‖ₑ < ⊤} ∩
      {r : Radial | ∀ n : ℕ, ∫⁻ u in Ioc (0 : ℝ) n,
        ‖(fun x : ℝ => (2 * π - x)⁻¹) (gH u r)‖ₑ < ⊤} ∩
      {r : Radial | ∀ t ∈ D, r.W t - r.V 0 t = r.W 0 - r.V 0 0 +
        (r.W t - r.W 0) + ∫ u in (0 : ℝ)..t, Real.cot (gH u r / 2)} := by
    ext r; simp only [PasQ, mem_setOf_eq, mem_inter_iff, and_assoc]
  rw [e]
  exact (((s1.inter s2).inter (s3 _ measurable_inv)).inter
    (s3 _ (measurable_const.sub measurable_id).inv)).inter s5

/-- On continuous radial paths the passive property is the countable description. -/
theorem rpas_iff {D : Set ℝ≥0} (hDd : Dense D) {r : Radial} (hr : r ∈ Cset) :
    RPas r ↔ PasQ D r := by
  set Gf : Angle := fun t => r.W t - r.V 0 t with hGf
  have hGc : Continuous Gf := hr.1.sub (hr.2 0)
  have hg : ∀ u : ℝ, gH u r = Gf u.toNNReal := fun u => gH_of_mem hr u
  have hcot : ∀ t : ℝ≥0, ∫ u in (0 : ℝ)..t, Real.cot (gH u r / 2) = cotInt Gf t := fun t => by
    unfold cotInt; simp only [hg]
  have eset : {u : ℝ | gH u r ∉ Ioo 0 (2 * π)} = {u : ℝ | ¬ Gf u.toNNReal ∈ Ioo 0 (2 * π)} := by
    ext u; rw [mem_setOf_eq, mem_setOf_eq, hg]
  have eint1 : ∀ n : ℕ, ∫⁻ u in Ioc (0 : ℝ) n, ‖(gH u r)⁻¹‖ₑ =
      ∫⁻ u in Ioc (0 : ℝ) n, ‖(Gf u.toNNReal)⁻¹‖ₑ := fun n =>
    lintegral_congr fun u => by rw [hg]
  have eint2 : ∀ n : ℕ, ∫⁻ u in Ioc (0 : ℝ) n, ‖(2 * π - gH u r)⁻¹‖ₑ =
      ∫⁻ u in Ioc (0 : ℝ) n, ‖(2 * π - Gf u.toNNReal)⁻¹‖ₑ := fun n =>
    lintegral_congr fun u => by rw [hg]
  constructor
  · rintro ⟨-, -, hall⟩
    refine ⟨fun t _ => (hall t).1, fun n => ?_, fun n => ?_, fun n => ?_, fun t _ => ?_⟩
    · have h := (hall (n : ℝ≥0)).2.1.1
      rw [ae_iff, NNReal.coe_natCast] at h
      rw [eset]; exact h
    · have h := (hall (n : ℝ≥0)).2.1.2.1
      rw [NNReal.coe_natCast, intervalIntegrable_iff_integrableOn_Ioc_of_le n.cast_nonneg] at h
      rw [eint1]; exact h.2
    · have h := (hall (n : ℝ≥0)).2.1.2.2
      rw [NNReal.coe_natCast, intervalIntegrable_iff_integrableOn_Ioc_of_le n.cast_nonneg] at h
      rw [eint2]; exact h.2
    · have h := (hall t).2.2
      rw [hcot]
      simp only [Real.sqrt_one, one_mul, mul_zero, zero_mul, sub_zero, zero_add] at h
      rw [show (2 : ℝ) / 2 = 1 by norm_num, one_mul] at h
      exact h
  · rintro ⟨h1, h2, h3, h4, h5⟩
    have hmem : ∀ t, Gf t ∈ Icc 0 (2 * π) := by
      have hcl : IsClosed {t | Gf t ∈ Icc 0 (2 * π)} := isClosed_Icc.preimage hGc
      have hsub : closure D ⊆ {t | Gf t ∈ Icc 0 (2 * π)} := hcl.closure_subset_iff.2 h1
      intro t; exact hsub (hDd.closure_eq ▸ mem_univ t)
    have hnc : ∀ t : ℝ≥0, noCollisionTime Gf t := by
      intro t
      obtain ⟨n, hn⟩ := exists_nat_ge (t : ℝ)
      have hsub : Icc (0 : ℝ) t ⊆ Icc 0 n := Icc_subset_Icc_right hn
      have hmeas : ∀ f : ℝ → ℝ, Measurable f →
          Measurable fun u : ℝ => f (Gf u.toNNReal) := fun f hf =>
        hf.comp (hGc.comp continuous_real_toNNReal).measurable
      refine ⟨?_, ?_, ?_⟩
      · have h := h2 n
        rw [eset, ← ae_iff] at h
        exact ae_restrict_of_ae_restrict_of_subset hsub h
      · have h : IntegrableOn (fun u : ℝ => (Gf u.toNNReal)⁻¹) (Ioc 0 n) :=
          ⟨(hmeas _ measurable_inv).aestronglyMeasurable, by
            have := h3 n; rw [eint1] at this; exact this⟩
        exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le n.cast_nonneg).2 h).mono_set
          (by rw [uIcc_of_le t.coe_nonneg, uIcc_of_le n.cast_nonneg]; exact hsub)
      · have h : IntegrableOn (fun u : ℝ => (2 * π - Gf u.toNNReal)⁻¹) (Ioc 0 n) :=
          ⟨(hmeas _ (measurable_const.sub measurable_id).inv).aestronglyMeasurable, by
            have := h4 n; rw [eint2] at this; exact this⟩
        exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le n.cast_nonneg).2 h).mono_set
          (by rw [uIcc_of_le t.coe_nonneg, uIcc_of_le n.cast_nonneg]; exact hsub)
    have hcc := OneRad.continuous_cotInt hGc hnc
    have heq : (fun t => Gf t) = fun t => Gf 0 + (r.W t - r.W 0) + cotInt Gf t := by
      refine Continuous.ext_on hDd hGc
        ((continuous_const.add (hr.1.sub continuous_const)).add hcc) fun t ht => ?_
      have := h5 t ht
      rw [hcot] at this
      exact this
    refine ⟨hGc, hmem 0, fun t => ⟨hmem t, hnc t, ?_⟩⟩
    have := congrFun heq t
    simp only [Real.sqrt_one, one_mul, mul_zero, zero_mul, sub_zero]
    rw [show ((0 : ℝ) + 2) / 2 = 1 by norm_num, one_mul]
    exact this

/-- The set of continuous radial paths with the passive property. -/
def pasSet : Set Radial := Cset ∩ {r | RPas r}

theorem measurableSet_pasSet : MeasurableSet pasSet := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  have : pasSet = Cset ∩ {r | PasQ D r} := by
    ext r
    simp only [pasSet, mem_inter_iff, mem_setOf_eq]
    exact ⟨fun h => ⟨h.1, (rpas_iff hDd h.1).1 h.2⟩, fun h => ⟨h.1, (rpas_iff hDd h.1).2 h.2⟩⟩
  rw [this]
  exact measurableSet_Cset.inter (measurableSet_pasQ hDc)

theorem mem_pasSet_of_solves {q μ w v ρ : ℝ} {b : Angle} (hρ : -2 < ρ) {r : Radial}
    (h : r.solves q μ (CircleWord.reciprocal w v ρ) b) : r ∈ pasSet :=
  ⟨(rpas_of_solves hρ h).2, (rpas_of_solves hρ h).1⟩

/-! ### Reading through the reciprocal chart, and later cuts -/

theorem rpas_inward_iff (e : PlaneRay) (s : ℝ) : RPas (e.inward s) ↔ PassiveFrom e.U e.X s := by
  have h1 : (fun t : ℝ≥0 => (e.inward s).W t - (e.inward s).W 0) =
      fun t : ℝ≥0 => -(e.U (s + t) - e.U s) := by
    funext t; simp [PlaneRay.inward]
  have h2 : (fun t : ℝ≥0 => (e.inward s).W t - (e.inward s).V 0 t) =
      fun t : ℝ≥0 => e.X (s + t) := by
    funext t; simp [PlaneRay.inward]
  unfold RPas PassiveFrom
  rw [h1, h2]

/-- The passive equation from a cut holds from every later cut. -/
theorem passiveFrom_shift {U X : ℝ → ℝ} {s : ℝ} (h : PassiveFrom U X s) (d : ℝ≥0) :
    PassiveFrom U X (s + d) := by
  obtain ⟨hGc, -, hall⟩ := h
  set G : Angle := fun t => X (s + t) with hG
  have hG' : (fun t : ℝ≥0 => X (s + d + t)) = fun t => G (d + t) := by
    funext t; simp only [hG]; push_cast; ring_nf
  have hcII : ∀ T : ℝ≥0, IntervalIntegrable (fun u : ℝ => Real.cot (G u.toNNReal / 2)) volume 0 T :=
    fun T => GapContraction.intervalIntegrable_cot hGc (hall T).2.1
  have hcomp : ∀ u : ℝ, 0 ≤ u → G (d + u.toNNReal) = G (((d : ℝ) + u).toNNReal) := by
    intro u hu
    congr 1; ext; simp [Real.coe_toNNReal _ hu, Real.coe_toNNReal _ (by positivity : (0 : ℝ) ≤ d + u)]
  unfold PassiveFrom GapEq
  rw [hG']
  refine ⟨hGc.comp (continuous_const.add continuous_id), (hall _).1, fun t => ⟨(hall _).1, ?_, ?_⟩⟩
  · -- no collision on `[0, t]` from no collision on `[0, d + t]`
    obtain ⟨n1, n2, n3⟩ := (hall (d + t)).2.1
    have hdt : ((d + t : ℝ≥0) : ℝ) = d + t := NNReal.coe_add d t
    rw [hdt] at n1 n2 n3
    have hsubI : uIcc (d : ℝ) (d + t) ⊆ uIcc 0 ((d : ℝ) + t) := by
      rw [uIcc_of_le (by linarith [t.coe_nonneg]), uIcc_of_le (by positivity)]
      exact Icc_subset_Icc_left d.coe_nonneg
    have hint : ∀ f : ℝ → ℝ, IntervalIntegrable (fun v : ℝ => f (G v.toNNReal)) volume 0 (d + t) →
        IntervalIntegrable (fun u : ℝ => f (G (d + u.toNNReal))) volume 0 t := by
      intro f hf
      have h := (hf.mono_set hsubI).comp_add_right (d : ℝ)
      rw [sub_self, add_sub_cancel_left] at h
      refine h.congr fun u hu => ?_
      rw [uIoc_of_le t.coe_nonneg] at hu
      show f (G (u + (d : ℝ)).toNNReal) = f (G (d + u.toNNReal))
      rw [hcomp u hu.1.le, add_comm u]
    refine ⟨?_, hint (fun x => x⁻¹) n2, hint (fun x => (2 * π - x)⁻¹) n3⟩
    rw [ae_restrict_iff' measurableSet_Icc, ae_iff] at n1
    rw [ae_restrict_iff' measurableSet_Icc, ae_iff]
    have hz := (measure_preimage_add_right volume (d : ℝ) _).trans n1
    refine measure_mono_null (fun u hu => ?_) hz
    simp only [mem_setOf_eq, not_imp, mem_preimage] at hu ⊢
    obtain ⟨hu1, hu2⟩ := hu
    refine ⟨⟨by linarith [hu1.1, d.coe_nonneg], by linarith [hu1.2]⟩, ?_⟩
    rw [add_comm u, ← hcomp u hu1.1]
    exact hu2
  · -- the equation, by subtracting the equations at `d + t` and at `d`
    have e1 := (hall (d + t)).2.2
    have e2 := (hall d).2.2
    have hsplit : cotInt G (d + t) - cotInt G d =
        cotInt (fun u : ℝ≥0 => G (d + u)) t := by
      unfold cotInt
      rw [intervalIntegral.integral_interval_sub_left (hcII (d + t)) (hcII d), NNReal.coe_add]
      have := intervalIntegral.integral_comp_add_right
        (fun v : ℝ => Real.cot (G v.toNNReal / 2)) (d : ℝ) (a := 0) (b := t)
      rw [zero_add, add_comm (t : ℝ) (d : ℝ)] at this
      rw [← this]
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [uIcc_of_le t.coe_nonneg] at hu
      show Real.cot (G (u + (d : ℝ)).toNNReal / 2) = Real.cot (G (d + u.toNNReal) / 2)
      rw [hcomp u hu.1, add_comm u]
    have hU1 : U (s + ((d + t : ℝ≥0) : ℝ)) = U (s + d + t) := by
      rw [NNReal.coe_add, add_assoc]
    show G (d + t) = G (d + 0) + Real.sqrt 1 * (-(U (s + d + t) - U (s + d))) - 1 * 0 * t +
      (0 + 2) / 2 * cotInt (fun u : ℝ≥0 => G (d + u)) t
    simp only [Real.sqrt_one, one_mul, mul_zero, zero_mul, sub_zero, add_zero] at e1 e2 ⊢
    rw [hU1] at e1
    linear_combination e1 - e2 + hsplit

end IGBlueprint.Lib.N21_3
