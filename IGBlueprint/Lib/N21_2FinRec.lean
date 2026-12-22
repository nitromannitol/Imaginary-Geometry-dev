import IGBlueprint.Lib.N21_2FinGlue
import IGBlueprint.Lib.N21_2FinTurn
import IGBlueprint.Lib.N21_3Pas

/-! # Node 21.2: the record at a later cut

`recGlue ρ s` reads the record of a plane ray at `s + u` from its record at `s` and from the record
of the inward path at `u` (`recGlue_eq`). The inward path at `s + u` is the rest of the inward path
at `s`, turned by a whole number of turns (`inward_add`). The past and the rest of a continuous
radial path are jointly Borel in the path and the time. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_2Fin

open N20_0 N21_3

/-- The number of turns that brings the driver `x` to its normalized value. -/
def wind (x : ℝ) : ℤ := round ((-fracTurn (-x) - x) / (2 * π))

theorem measurable_fracTurn : Measurable fracTurn :=
  Complex.measurable_arg.comp N21_2.continuous_cis.measurable

theorem measurable_wind : Measurable wind := by
  have h : Measurable fun x : ℝ => (-fracTurn (-x) - x) / (2 * π) :=
    (((measurable_fracTurn.comp measurable_neg).neg).sub measurable_id).div_const _
  have h2 : wind = fun x : ℝ => ⌊(-fracTurn (-x) - x) / (2 * π) + 1 / 2⌋ :=
    funext fun x => round_eq _
  rw [h2]
  exact Int.measurable_floor.comp (h.add_const _)

theorem wind_spec (x : ℝ) : x + 2 * π * wind x = -fracTurn (-x) := by
  have h : cis (fracTurn (-x)) = cis (-x) := cis_fracTurn' _
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have h1 : fracTurn (-x) = -x + n * (2 * π) := by
    have h2 : ((fracTurn (-x) : ℝ) : ℂ) = ((-x + n * (2 * π) : ℝ) : ℂ) := by
      have h3 : ((fracTurn (-x) : ℝ) : ℂ) * Complex.I =
          (((-x : ℝ) : ℂ) + n * (2 * π)) * Complex.I := by rw [hn]; ring
      rw [mul_right_cancel₀ Complex.I_ne_zero h3]; push_cast; ring
    exact_mod_cast h2
  have hπ : (2 * π) ≠ 0 := by positivity
  have h4 : (-fracTurn (-x) - x) / (2 * π) = ((-n : ℤ) : ℝ) := by
    rw [h1]; push_cast; field_simp; ring
  unfold wind
  rw [h4, round_intCast, h1]; push_cast; ring

/-! ## Joint readings of the radial path -/

theorem measurable_radW (u : ℝ≥0) : Measurable fun r : Radial => r.W u :=
  (measurable_pi_apply u).comp (measurable_fst.comp (comap_measurable _))

theorem measurable_radV (i : ℕ) (u : ℝ≥0) : Measurable fun r : Radial => r.V i u :=
  (measurable_pi_apply u).comp ((measurable_pi_apply i).comp
    (measurable_fst.comp (measurable_snd.comp (comap_measurable _))))

theorem measurable_radlife : Measurable fun r : Radial => r.life :=
  measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (comap_measurable _)))

theorem measurable_mkRadial {Ω : Type} [MeasurableSpace Ω] {R : Ω → Radial}
    (hW : ∀ u, Measurable fun ω => (R ω).W u) (hV : ∀ i u, Measurable fun ω => (R ω).V i u)
    (hl : Measurable fun ω => (R ω).life) (hc : ∀ ω, R ω ∈ Cset) : Measurable R := by
  refine Measurable.of_comap_le (show MeasurableSpace.comap R
    (MeasurableSpace.comap _ inferInstance) ≤ _ from ?_)
  rw [MeasurableSpace.comap_comp]
  refine Measurable.comap_le ?_
  refine (Measurable.of_eval hW).prodMk ((Measurable.of_eval fun i => Measurable.of_eval (hV i)).prodMk
    (hl.prodMk ?_))
  have : (fun ω => decide (Continuous (R ω).W ∧ ∀ i, Continuous ((R ω).V i))) = fun _ => true := by
    funext ω; exact decide_eq_true (hc ω)
  rw [this]; exact measurable_const

/-- The path, replaced by a constant one when it is not continuous. -/
def radC (r : Radial) : Radial := if r ∈ Cset then r else ⟨fun _ => 0, fun _ _ => 0, ⊤⟩

theorem radC_mem (r : Radial) : radC r ∈ Cset := by
  unfold radC
  split_ifs with h
  · exact h
  · exact ⟨continuous_const, fun _ => continuous_const⟩

theorem radC_of_mem {r : Radial} (h : r ∈ Cset) : radC r = r := ite_eq_left h

theorem measurable_radC : Measurable radC :=
  Measurable.ite measurableSet_Cset measurable_id measurable_const

theorem measurable_radC_W : Measurable fun x : ℝ≥0 × Radial => (radC x.2).W x.1 :=
  measurable_uncurry_of_continuous_of_measurable (u := fun u r => (radC r).W u)
    (fun r => (radC_mem r).1) fun u => (measurable_radW u).comp measurable_radC

theorem measurable_radC_V (i : ℕ) : Measurable fun x : ℝ≥0 × Radial => (radC x.2).V i x.1 :=
  measurable_uncurry_of_continuous_of_measurable (u := fun u r => (radC r).V i u)
    (fun r => (radC_mem r).2 i) fun u => (measurable_radV i u).comp measurable_radC

theorem measurable_radC_past : Measurable fun x : ℝ≥0 × Radial => (radC x.2).past x.1 := by
  refine (Measurable.of_eval fun s => ?_).prodMk ((Measurable.of_eval fun i =>
    Measurable.of_eval fun s => ?_).prodMk ?_)
  · exact measurable_radC_W.comp ((measurable_fst.min measurable_const).prodMk measurable_snd)
  · exact (measurable_radC_V i).comp ((measurable_fst.min measurable_const).prodMk measurable_snd)
  · have hl : Measurable fun x : ℝ≥0 × Radial => (radC x.2).life :=
      measurable_radlife.comp (measurable_radC.comp measurable_snd)
    exact Measurable.ite (measurableSet_le hl measurable_fst.coe_nnreal_ennreal) hl measurable_const

theorem rest_mem_Cset {r : Radial} (h : r ∈ Cset) (u : ℝ≥0) : r.rest u ∈ Cset :=
  ⟨h.1.comp (continuous_const.add continuous_id), fun i => (h.2 i).comp (continuous_const.add continuous_id)⟩

theorem measurable_radC_rest : Measurable fun x : ℝ≥0 × Radial => (radC x.2).rest x.1 := by
  refine measurable_mkRadial (fun u => ?_) (fun i u => ?_) ?_ fun x => rest_mem_Cset (radC_mem _) _
  · exact measurable_radC_W.comp ((measurable_fst.add measurable_const).prodMk measurable_snd)
  · exact (measurable_radC_V i).comp ((measurable_fst.add measurable_const).prodMk measurable_snd)
  · exact (measurable_radlife.comp (measurable_radC.comp measurable_snd)).sub
      measurable_fst.coe_nnreal_ennreal

/-- Turning by an amount that depends on a parameter. -/
theorem measurable_turnR_family {Ω : Type} [MeasurableSpace Ω] {R : Ω → Radial} (hR : Measurable R)
    (hc : ∀ ω, R ω ∈ Cset) {c : Ω → ℝ} (hm : Measurable c) : Measurable fun ω => turnR (c ω) (R ω) := by
  refine measurable_mkRadial (fun u => ?_) (fun i u => ?_)
    (show Measurable fun ω => (R ω).life from measurable_radlife.comp hR)
    fun ω => (continuous_turnR_iff _ _).2 (hc ω)
  · exact ((measurable_radW u).comp hR).add hm
  · by_cases hi : i = 0
    · subst hi
      exact ((measurable_radV 0 u).comp hR).add hm
    · simp only [turnR_Vi _ _ hi]
      exact (measurable_radV i u).comp hR

/-! ## The record -/

abbrev RadRecord := ℝ≥0 × RadPast × CircleWord

/-- Stop a past at an earlier time. -/
def stopAt (v : ℝ≥0) (y : RadPast) : RadPast := (fun s => y.1 (min v s), fun i s => y.2.1 i (min v s), ⊤)

theorem measurable_stopAt (v : ℝ≥0) : Measurable (stopAt v) :=
  (Measurable.of_eval fun s => (measurable_pi_apply (min v s)).comp measurable_fst).prodMk
    ((Measurable.of_eval fun i => Measurable.of_eval fun s => (measurable_pi_apply (min v s)).comp
      ((measurable_pi_apply i).comp measurable_snd.fst)).prodMk measurable_const)

theorem stopAt_past {r : Radial} (hl : r.life = ⊤) {v u : ℝ≥0} (h : v ≤ u) :
    stopAt v (r.past u) = r.past v := by
  unfold stopAt Radial.past
  rw [hl]
  refine Prod.ext (funext fun s => ?_) (Prod.ext (funext fun i => funext fun s => ?_) ?_)
  · show r.W (min u (min v s)) = r.W (min v s)
    rw [min_eq_right ((min_le_left _ _).trans h)]
  · show r.V i (min u (min v s)) = r.V i (min v s)
    rw [min_eq_right ((min_le_left _ _).trans h)]
  · show ⊤ = if (⊤ : ℝ≥0∞) ≤ v then (⊤ : ℝ≥0∞) else ⊤
    split_ifs <;> rfl

/-- The dyadic time before `u`. -/
def dyad (n : ℕ) (u : ℝ≥0) : ℝ≥0 := (⌊u * 2 ^ n⌋₊ : ℝ≥0) / 2 ^ n

theorem dyad_le (n : ℕ) (u : ℝ≥0) : dyad n u ≤ u := by
  unfold dyad
  rw [div_le_iff₀ (by positivity)]
  exact Nat.floor_le zero_le

theorem tendsto_dyad (u : ℝ≥0) : Tendsto (fun n => dyad n u) atTop (𝓝 u) := by
  rw [← NNReal.tendsto_coe]
  have h1 : Tendsto (fun n : ℕ => (u : ℝ) - (1 / 2 : ℝ) ^ n) atTop (𝓝 u) := by
    simpa using tendsto_const_nhds.sub
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds (fun n => ?_)
    fun n => NNReal.coe_le_coe.2 (dyad_le n u)
  have h2 : (u : ℝ) * 2 ^ n < ⌊u * 2 ^ n⌋₊ + 1 := by
    have := Nat.lt_floor_add_one (u * 2 ^ n)
    exact_mod_cast this
  have h3 : (dyad n u : ℝ) = (⌊u * 2 ^ n⌋₊ : ℝ) / 2 ^ n := by unfold dyad; push_cast; rfl
  have h4 : (0 : ℝ) < 2 ^ n := by positivity
  show (u : ℝ) - (1 / 2) ^ n ≤ dyad n u
  rw [h3, le_div_iff₀ h4, sub_mul, ← mul_pow]
  norm_num
  linarith

theorem measurable_pastTip (s j : ℝ) (v : ℝ≥0) :
    Measurable fun z : PlaneRecord × RadPast => (pastGlue s v z j).2.2 := by
  have h : Measurable fun z : PlaneRecord × RadPast => pastGlue s v z j :=
    measurable_pi_iff.1 (measurable_pastGlue s v) j
  exact h.snd.snd

/-- The tip coordinate read up to the time `v`. -/
def tipPiece (s j : ℝ) (v : ℝ≥0) (x : PlaneRecord × RadRecord) : ℂ :=
  (pastGlue s v (x.1, stopAt v x.2.2.1) j).2.2

theorem measurable_tipPiece (s j : ℝ) (v : ℝ≥0) : Measurable (tipPiece s j v) := by
  have h : Measurable fun x : PlaneRecord × RadRecord => (x.1, stopAt v x.2.2.1) :=
    measurable_fst.prodMk ((measurable_stopAt v).comp measurable_snd.snd.fst)
  exact (measurable_pastTip s j v).comp h

theorem measurable_tipPiece_dyad (s j : ℝ) (n : ℕ) :
    Measurable fun x : PlaneRecord × RadRecord => tipPiece s j (dyad n x.2.1) x := by
  have h : Measurable fun p : (PlaneRecord × RadRecord) × ℕ =>
      tipPiece s j ((p.2 : ℝ≥0) / 2 ^ n) p.1 :=
    measurable_from_prod_countable_left fun k => measurable_tipPiece s j ((k : ℝ≥0) / 2 ^ n)
  have hk : Measurable fun x : PlaneRecord × RadRecord => ⌊x.2.1 * 2 ^ n⌋₊ :=
    Nat.measurable_floor.comp (measurable_snd.fst.mul_const _)
  exact h.comp (g := fun p : (PlaneRecord × RadRecord) × ℕ => tipPiece s j ((p.2 : ℝ≥0) / 2 ^ n) p.1)
    (f := fun x : PlaneRecord × RadRecord => (x, ⌊x.2.1 * 2 ^ n⌋₊)) (measurable_id.prodMk hk)

/-- The tip coordinate at the time `j`, by left dyadic limits. -/
def tipGlue (s j : ℝ) (x : PlaneRecord × RadRecord) : ℂ :=
  limUnder atTop fun n : ℕ => tipPiece s j (dyad n x.2.1) x

theorem measurable_tipGlue (s j : ℝ) : Measurable (tipGlue s j) :=
  (StronglyMeasurable.limUnder fun n => (measurable_tipPiece_dyad s j n).stronglyMeasurable).measurable

/-- The value of the stopped path at its last time. -/
def lastW (y : RadRecord) : ℝ := y.2.1.1 ⌈y.1⌉₊
def lastV (y : RadRecord) : ℝ := y.2.1.2.1 0 ⌈y.1⌉₊

theorem measurable_lastW : Measurable lastW := by
  have h : Measurable fun p : RadRecord × ℕ => p.1.2.1.1 p.2 :=
    measurable_from_prod_countable_left fun k => (measurable_pi_apply (k : ℝ≥0)).comp measurable_snd.fst.fst
  exact h.comp (measurable_id.prodMk (Nat.measurable_ceil.comp measurable_fst))

theorem measurable_lastV : Measurable lastV := by
  have h : Measurable fun p : RadRecord × ℕ => p.1.2.1.2.1 0 p.2 :=
    measurable_from_prod_countable_left fun k =>
      (measurable_pi_apply (k : ℝ≥0)).comp ((measurable_pi_apply 0).comp measurable_snd.fst.snd.fst)
  exact h.comp (measurable_id.prodMk (Nat.measurable_ceil.comp measurable_fst))

theorem lastW_record (r : Radial) (a : CircleWord) (u : ℝ≥0) : lastW (r.record a u) = r.W u := by
  show r.W (min u ⌈u⌉₊) = _
  rw [min_eq_left (Nat.le_ceil u)]

theorem lastV_record (r : Radial) (a : CircleWord) (u : ℝ≥0) : lastV (r.record a u) = r.V 0 u := by
  show r.V 0 (min u ⌈u⌉₊) = _
  rw [min_eq_left (Nat.le_ceil u)]

/-- The record at `s + u` from the record at `s` and the inward record at `u`. -/
def recGlue (ρ s : ℝ) (x : PlaneRecord × RadRecord) : PlaneRecord :=
  (s + x.2.1, fun j => (phaseGlue s j (x.1, x.2.2.1), gapGlue s j (x.1, x.2.2.1), tipGlue s j x),
    CircleWord.reciprocal (lastW x.2 + 2 * π * wind (lastW x.2)) (lastV x.2 + 2 * π * wind (lastW x.2)) ρ)

theorem measurable_recGlue (ρ s : ℝ) : Measurable (recGlue ρ s) := by
  have h1 : Measurable fun x : PlaneRecord × RadRecord => (x.1, x.2.2.1) :=
    measurable_fst.prodMk measurable_snd.snd.fst
  have h2 : Measurable fun x : PlaneRecord × RadRecord => lastW x.2 := measurable_lastW.comp measurable_snd
  have h3 : Measurable fun x : PlaneRecord × RadRecord => lastV x.2 := measurable_lastV.comp measurable_snd
  have h4 : Measurable fun x : PlaneRecord × RadRecord => 2 * π * (wind (lastW x.2) : ℝ) :=
    ((measurable_from_top (f := fun n : ℤ => (n : ℝ))).comp (measurable_wind.comp h2)).const_mul _
  exact (measurable_snd.fst.coe_nnreal_real.const_add s).prodMk
    ((Measurable.of_eval fun j => ((measurable_phaseGlue s j).comp h1).prodMk
      (((measurable_gapGlue s j).comp h1).prodMk (measurable_tipGlue s j))).prodMk
      ((measurable_reciprocalWord ρ).comp ((h2.add h4).prodMk (h3.add h4))))

theorem past_min (s : ℝ) (u : ℝ≥0) {j : ℝ} (hj : ¬ j ≤ s) :
    s + (min u (j - s).toNNReal : ℝ≥0) = min j (s + u) := by
  have hts : ((j - s).toNNReal : ℝ) = j - s := Real.coe_toNNReal _ (by linarith)
  rw [NNReal.coe_min, hts]
  rcases le_total (u : ℝ) (j - s) with h | h
  · rw [min_eq_left h, min_eq_right (by linarith)]
  · rw [min_eq_right h, min_eq_left (by linarith)]; ring

theorem phaseGlue_stop (e : PlaneRay) (ρ s : ℝ) (u : ℝ≥0) (j : ℝ) :
    phaseGlue s j (e.record ρ s, (e.inward s).past u) = cis (e.U (min j (s + u))) := by
  unfold phaseGlue
  split_ifs with h
  · show cis (e.U (min j s)) = _
    rw [min_eq_left h, min_eq_left (h.trans (by linarith [u.coe_nonneg]))]
  · show cis (e.U (min s s)) * cis (-(cis (e.U (min s s))).arg -
      (-(cis (e.U s)).arg - (e.U (s + (min u (j - s).toNNReal : ℝ≥0)) - e.U s))) = _
    rw [min_self, past_min s u h, ← N21_2.cis_add]
    congr 1
    ring

theorem gapGlue_stop (e : PlaneRay) (ρ s : ℝ) (u : ℝ≥0) (j : ℝ) :
    gapGlue s j (e.record ρ s, (e.inward s).past u) = e.X (min j (s + u)) := by
  unfold gapGlue
  split_ifs with h
  · show e.X (min j s) = _
    rw [min_eq_left h, min_eq_left (h.trans (by linarith [u.coe_nonneg]))]
  · show (e.inward s).W (min u (j - s).toNNReal) - (e.inward s).V 0 (min u (j - s).toNNReal) = _
    simp only [PlaneRay.inward, ite_true]
    rw [past_min s u h]
    ring

theorem inward_W_neg (e : PlaneRay) (s : ℝ) (u : ℝ≥0) :
    (e.inward s).W u + 2 * π * wind ((e.inward s).W u) = e.w (s + u) := by
  rw [wind_spec]
  show -(cis (-(-(cis (e.U s)).arg - (e.U (s + u) - e.U s)))).arg = -(cis (e.U (s + u))).arg
  rw [show -(-(cis (e.U s)).arg - (e.U (s + u) - e.U s)) = (cis (e.U s)).arg + (e.U (s + u) - e.U s) by
    ring, N21_2.cis_add, cis_arg_cis, ← N21_2.cis_add]
  congr 3
  ring

theorem recGlue_eq {e : PlaneRay} (he : FineRay e) (ρ s : ℝ) (a : CircleWord) (u : ℝ≥0) :
    recGlue ρ s (e.record ρ s, (e.inward s).record a u) = e.record ρ (s + u) := by
  refine Prod.ext rfl (Prod.ext (funext fun j => ?_) ?_)
  · refine Prod.ext (phaseGlue_stop e ρ s u j) (Prod.ext (gapGlue_stop e ρ s u j) ?_)
    show limUnder atTop (fun n : ℕ => (pastGlue s (dyad n u) (e.record ρ s,
      stopAt (dyad n u) ((e.inward s).past u)) j).2.2) = e.η (min j (s + u))
    have h : ∀ n : ℕ, (pastGlue s (dyad n u) (e.record ρ s,
        stopAt (dyad n u) ((e.inward s).past u)) j).2.2 = e.η (min j (s + dyad n u)) := fun n => by
      rw [stopAt_past rfl (dyad_le n u), pastGlue_eq he]; rfl
    simp only [h]
    refine Tendsto.limUnder_eq ((he.contη.tendsto _).comp (tendsto_const_nhds.min
      (tendsto_const_nhds.add ((NNReal.continuous_coe.tendsto u).comp (tendsto_dyad u)))))
  · show CircleWord.reciprocal (lastW ((e.inward s).record a u) + _)
      (lastV ((e.inward s).record a u) + _) ρ = CircleWord.reciprocal (e.w (s + u)) (e.v (s + u)) ρ
    rw [lastW_record, lastV_record, inward_W_neg]
    congr 1
    have h : (e.inward s).V 0 u = (e.inward s).W u - e.X (s + u) := rfl
    rw [h, sub_add_eq_add_sub, inward_W_neg]
    rfl

/-- The inward path at a later cut. -/
theorem inward_add (e : PlaneRay) (s : ℝ) (u : ℝ≥0) :
    e.inward (s + u) = turnR (2 * π * wind ((e.inward s).W u)) ((e.inward s).rest u) := by
  have hW : ∀ t : ℝ≥0, (e.inward (s + u)).W t =
      (e.inward s).W (u + t) + 2 * π * wind ((e.inward s).W u) := fun t => by
    have h := inward_W_neg e s u
    show e.w (s + u) - (e.U (s + u + t) - e.U (s + u)) = _
    have h2 : (e.inward s).W (u + t) = (e.inward s).W u - (e.U (s + u + t) - e.U (s + u)) := by
      show e.w s - (e.U (s + (u + t : ℝ≥0)) - e.U s) = e.w s - (e.U (s + u) - e.U s) - _
      rw [NNReal.coe_add, add_assoc]; ring
    rw [h2, ← h]; ring
  have hl : (e.inward s).life - u = ⊤ := ENNReal.top_sub_coe
  have hV : ∀ (i : ℕ) (t : ℝ≥0), (e.inward (s + u)).V i t =
      (turnR (2 * π * wind ((e.inward s).W u)) ((e.inward s).rest u)).V i t := fun i t => by
    by_cases hi : i = 0
    · subst hi
      have h1 : (e.inward (s + u)).V 0 t = (e.inward (s + u)).W t - e.X (s + u + t) := rfl
      have h2 : (e.inward s).V 0 (u + t) = (e.inward s).W (u + t) - e.X (s + (u + t : ℝ≥0)) := rfl
      show _ = (e.inward s).V 0 (u + t) + 2 * π * wind ((e.inward s).W u)
      rw [h1, h2, hW, NNReal.coe_add, add_assoc]; ring
    · rw [turnR_Vi _ _ hi]
      show (if i = 0 then _ else 0) = (if i = 0 then _ else (0 : ℝ))
      rw [ite_eq_right hi, ite_eq_right hi]
  have h1 : (e.inward (s + u)).W = (turnR (2 * π * wind ((e.inward s).W u)) ((e.inward s).rest u)).W :=
    funext hW
  have h2 : (e.inward (s + u)).V = (turnR (2 * π * wind ((e.inward s).W u)) ((e.inward s).rest u)).V :=
    funext fun i => funext (hV i)
  have h3 : (e.inward (s + u)).life =
      (turnR (2 * π * wind ((e.inward s).W u)) ((e.inward s).rest u)).life := hl.symm
  generalize e.inward (s + u) = x at *
  generalize turnR (2 * π * wind ((e.inward s).W u)) ((e.inward s).rest u) = y at *
  cases x; cases y
  simp only at h1 h2 h3
  rw [h1, h2, h3]

end IGBlueprint.Lib.N21_2Fin
