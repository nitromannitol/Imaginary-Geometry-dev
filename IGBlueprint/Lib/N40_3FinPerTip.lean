import IGBlueprint.Lib.N40_3FinPerStp
import IGBlueprint.Lib.N40_3FinRecOff
import IGBlueprint.Lib.N34_5FinColA

/-!
# Node 40.3: the marks at the tip and the marks away from it

`no_both`: after a positive time marks are not at both sides of the tip. `nul_both`: so the set of the triples with marks at
both sides at a stop is null. `nul_eqn`: the equation of the marks holds at all rational times, off a null set.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_3Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N40_2Cor IGBlueprint.Lib.N40_2Rep
open IGBlueprint.Lib.N21_2Fin (radC radC_of_mem radC_mem measurable_radC)
open IGBlueprint.Lib.N21_1Pair (cutLabel cutLabel_gap)

variable {p : Seed} {S : List (ℝ × ℤ)} {j : ℕ} {θ K : ℝ}

theorem cot_lt {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < π) : Real.cot b < Real.cot a := by
  have h1 := Real.sin_pos_of_pos_of_lt_pi ha (hab.trans hb)
  have h2 := Real.sin_pos_of_pos_of_lt_pi (ha.trans hab) hb
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, div_lt_div_iff₀ h2 h1]
  have h3 : 0 < Real.sin (b - a) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rw [Real.sin_sub] at h3
  linarith

/-- **Marks are not at both sides of the tip.** -/
theorem no_both {q μ : ℝ} {a : CircleWord} {d : Radial} {B : Angle} (h : d.solves q μ a B) (hl : d.life = ⊤) {t : ℝ≥0}
    (ht : 0 < t) (i i' : a.Idx) : ¬ (d.gap a i t = 0 ∧ d.gap a i' t = 2 * π) := by
  rintro ⟨h0, h1⟩
  have hπ := Real.pi_pos
  have hs : ∀ u : ℝ≥0, (u : ℝ≥0∞) ≤ d.life := fun u => by rw [hl]; exact le_top
  have hgc : ∀ i, Continuous (d.gap a i) := fun i => ((h.1.2.1 i).add continuous_const).sub h.1.1
  have hord : ∀ (u : ℝ≥0) (k : a.Idx), d.gap a k u ∈ Icc 0 (2 * π) := fun u k => by
    have := (h.2 u (hs u)).1.2 (cutLabel d a u k)
    rwa [cutLabel_gap] at this
  have hmon : ∀ (u : ℝ≥0) (k k' : a.Idx), k ≤ k' → d.gap a k u ≤ d.gap a k' u := fun u k k' hk => by
    have := (h.2 u (hs u)).1.1 (show cutLabel d a u k ≤ cutLabel d a u k' from hk)
    rwa [cutLabel_gap, cutLabel_gap] at this
  have hii : i ≤ i' := by
    by_contra h2
    have := hmon t i' i (not_le.1 h2).le
    rw [h0, h1] at this; linarith
  obtain ⟨⟨c1, c2⟩, c3, c4⟩ := And.intro ((h.2 t (hs t)).2.2.1 i) ((h.2 t (hs t)).2.2.1 i')
  have d1 := N21_1Pair.intervalIntegrable_cot_gap (hgc i) c1
  have d2 := N21_1Pair.intervalIntegrable_cot_gap (hgc i') c3
  have hv : ∀ k, d.V k.val 0 = a.v k := fun k => by
    have := ((h.2 0 (hs 0)).2.2.1 k).2
    rw [this]; simp [cotInt]
  have e1 : d.gap a i' t - d.gap a i t = (d.gap a i' 0 - d.gap a i 0) +
      ∫ u in (0 : ℝ)..t, (Real.cot (d.gap a i' u.toNNReal / 2) - Real.cot (d.gap a i u.toNNReal / 2)) := by
    rw [intervalIntegral.integral_sub d2 d1]
    change _ = _ + (cotInt (d.gap a i') t - cotInt (d.gap a i) t)
    unfold Radial.gap at c2 c4 ⊢
    rw [c2, c4, hv, hv]; ring
  have hle : ∀ᵐ u ∂volume.restrict (Ioc (0 : ℝ) t), 0 ≤
      Real.cot (d.gap a i u.toNNReal / 2) - Real.cot (d.gap a i' u.toNNReal / 2) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self c1.1,
      ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self c3.1] with u u1 u2
    exact sub_nonneg.2 (N34_5Fin.cot_anti (by linarith [u1.1]) (by linarith [hmon u.toNNReal i i' hii]) (by linarith [u2.2]))
  have ht' : (0 : ℝ) < t := ht
  have e2 : ∫ u in (0 : ℝ)..t, (Real.cot (d.gap a i u.toNNReal / 2) - Real.cot (d.gap a i' u.toNNReal / 2)) = 0 := by
    have e3 : ∫ u in (0 : ℝ)..t, (Real.cot (d.gap a i u.toNNReal / 2) - Real.cot (d.gap a i' u.toNNReal / 2)) =
        -∫ u in (0 : ℝ)..t, (Real.cot (d.gap a i' u.toNNReal / 2) - Real.cot (d.gap a i u.toNNReal / 2)) := by
      rw [← intervalIntegral.integral_neg]; congr 1; funext u; ring
    refine le_antisymm ?_ ?_
    · rw [e3]
      have h2 := (hord 0 i').2
      have h3 := (hord 0 i).1
      rw [h0, h1] at e1; linarith
    · rw [intervalIntegral.integral_of_le ht'.le]
      exact integral_nonneg_of_ae hle
  rw [intervalIntegral.integral_of_le ht'.le, integral_eq_zero_iff_of_nonneg_ae hle (d1.sub d2).1] at e2
  have e4 : ∀ᵐ u ∂volume.restrict (Ioc (0 : ℝ) t), d.gap a i u.toNNReal = d.gap a i' u.toNNReal := by
    filter_upwards [e2, ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self c1.1,
      ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self c3.1] with u u0 u1 u2
    have h2 := hmon u.toNNReal i i' hii
    by_contra h3
    have h4 := lt_of_le_of_ne h2 h3
    have h5 : Real.cot (d.gap a i' u.toNNReal / 2) < Real.cot (d.gap a i u.toNNReal / 2) :=
      cot_lt (by linarith [u1.1]) (by linarith) (by linarith [u2.2])
    have h6 : Real.cot (d.gap a i u.toNNReal / 2) - Real.cot (d.gap a i' u.toNNReal / 2) = 0 := u0
    linarith
  -- the gaps are equal near `t`
  have h5 : ∀ᶠ u in 𝓝 (t : ℝ), d.gap a i u.toNNReal < d.gap a i' u.toNNReal := by
    refine (((hgc i).comp continuous_real_toNNReal).tendsto _).eventually_lt (((hgc i').comp continuous_real_toNNReal).tendsto _) ?_
    simp only [Function.comp_def, Real.toNNReal_coe]
    rw [h0, h1]; linarith
  obtain ⟨δ, hδ, h6⟩ := Metric.eventually_nhds_iff.1 h5
  have h70 : Ioo (max 0 ((t : ℝ) - δ)) t ⊆ Ioc (0 : ℝ) t := fun u hu => ⟨(le_max_left _ _).trans_lt hu.1, hu.2.le⟩
  have h7 : ∀ᵐ u ∂volume.restrict (Ioo (max 0 ((t : ℝ) - δ)) t), d.gap a i u.toNNReal = d.gap a i' u.toNNReal :=
    ae_restrict_of_ae_restrict_of_subset h70 e4
  have h8 : max 0 ((t : ℝ) - δ) < t := max_lt ht' (by linarith)
  have : NeZero (volume.restrict (Ioo (max 0 ((t : ℝ) - δ)) t)) := ⟨by
    rw [Ne, Measure.restrict_eq_zero, Real.volume_Ioo, ENNReal.ofReal_eq_zero, not_le]; linarith⟩
  obtain ⟨u, hu, hu'⟩ := (h7.and (ae_restrict_mem measurableSet_Ioo)).exists
  have h9 := h6 (y := u) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hu'.1, hu'.2, le_max_right 0 ((t : ℝ) - δ)])
  exact h9.ne hu

/-! ### Null sets of triples -/

/-- The gap of the mark `i`. -/
def gpS (S : List (ℝ × ℤ)) (a : CircleWord) (i : Fin S.length) : ℝ := pl a i + 2 * π * ((S.get i).2 : ℝ) - a.w

theorem measurable_gpS (i : Fin S.length) : Measurable fun a : CircleWord => gpS S a i :=
  ((measurable_pl i).add_const _).sub RMk.measurable_cw

theorem gap_gpS {a : CircleWord} (h : shape a = S) (i : a.Idx) :
    ∃ i' : Fin S.length, i'.val = i.val ∧ a.gap i = gpS S a i' ∧ a.v i = pl a i' := by
  subst h
  have hl : a.data.length = (shape a).length := by simp [shape]
  have hi : (i : ℕ) < a.data.length := i.2
  refine ⟨⟨i.1, hl ▸ i.2⟩, rfl, ?_, ?_⟩
  · simp [gpS, pl, shape, CircleWord.gap, CircleWord.offset, CircleWord.v, CircleWord.turns, List.getElem?_eq_getElem hi]
  · simp [pl, CircleWord.v, List.getElem?_eq_getElem hi]

theorem gpS_wd (w : ℝ) (v : ℕ → ℝ) (i : Fin S.length) : gpS S (wd S w v) i = v i + 2 * π * ((S.get i).2 : ℝ) - w := by
  unfold gpS; rw [pl_wd _ _ i.2]; rfl

/-- The triples with marks at both sides of the tip at the stop. -/
def bothZ (p : Seed) (S : List (ℝ × ℤ)) (j : ℕ) (V : St → Radial → ℝ≥0) : Set (St × DiskPair) :=
  {x | 0 < V x.1 (radC x.2.1)} ∩ ⋃ i : Fin S.length, ⋃ i' : Fin S.length,
    {x | gpS S (cutV p S j V x).1.2.2.2.2 i = 0 ∧ gpS S (cutV p S j V x).1.2.2.2.2 i' = 2 * π}

theorem ae_sol (hp : p.sector K) (hs : N40_2Rep.Stage p S j θ) {y : St} {e : PlaneRay} (hy : Held S j y e) :
    ∀ᵐ x ∂dlaw p y.2.2.2.2, From S j y.2.2.2.2 x.1 ∧ ∃ B, x.1.solves p.q (p.b / Real.sqrt p.q) y.2.2.2.2 B :=
  ae_dlaw_fst hp.2.2.1.1 hy.ord ((hs.ae_from hp hy.shp hy.ord).and (N24_2Fin.ae_solves hp.2.2.1.1 hy.ord
    (N24_2Fin.not_killed_of_legal (hs.strict hp hy.shp hy.ord).legal)))

theorem gap_wd {y : St} {e : PlaneRay} (hy : Held S j y e) (d : Radial) (t : ℝ≥0) (i : Fin S.length) :
    ∃ k : y.2.2.2.2.Idx, k.val = i.val ∧ d.gap y.2.2.2.2 k t = d.V i t + 2 * π * ((S.get i).2 : ℝ) - d.W t := by
  have hS := hy.shp
  set a := y.2.2.2.2
  subst hS
  have hl : a.data.length = (shape a).length := by simp [shape]
  refine ⟨⟨i.1, by rw [hl]; exact i.2⟩, rfl, ?_⟩
  have h1 : ((shape a).get i).2 = (a.data[(i : ℕ)]'(by rw [hl]; exact i.2)).2.2 :=
    congrArg Prod.snd (List.getElem_map ..)
  rw [h1]
  simp [Radial.gap, CircleWord.offset, CircleWord.turns]

theorem nul_both (hp : p.sector K) (hs : N40_2Rep.Stage p S j θ) {V : St → Radial → ℝ≥0} (hV : Stp p S j V) :
    Nul3 p S j (bothZ p S j V) := by
  have m1 : Measurable fun x : St × DiskPair => V x.1 (radC x.2.1) :=
    hV.meas.comp (measurable_fst.prodMk measurable_snd.fst)
  have m2 : Measurable fun x : St × DiskPair => (cutV p S j V x).1.2.2.2.2 := (measurable_cutV hV).fst.snd.snd.snd.snd
  refine ⟨(measurableSet_lt measurable_const m1).inter (MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun i' =>
    ((measurable_gpS i).comp m2 (measurableSet_singleton 0)).inter
      ((measurable_gpS i').comp m2 (measurableSet_singleton (2 * π)))), fun y ⟨e, hy⟩ => ?_⟩
  filter_upwards [ae_sol hp hs hy] with x ⟨h1, B, h2⟩ ⟨h3, h4⟩
  simp only [mem_iUnion] at h4
  obtain ⟨i, i', h5, h6⟩ := h4
  have h3' : 0 < V y (radC x.1) := h3
  change gpS S (wd S ((radC x.1).W (V y (radC x.1))) fun k => (radC x.1).V k (V y (radC x.1))) i = 0 at h5
  change gpS S (wd S ((radC x.1).W (V y (radC x.1))) fun k => (radC x.1).V k (V y (radC x.1))) i' = 2 * π at h6
  rw [gpS_wd] at h5 h6
  rw [radC_of_mem h1.reg.cont] at h5 h6 h3'
  obtain ⟨k, -, hk⟩ := gap_wd hy x.1 (V y x.1) i
  obtain ⟨k', -, hk'⟩ := gap_wd hy x.1 (V y x.1) i'
  exact no_both h2 h1.reg.life h3' k k' ⟨hk.trans h5, hk'.trans h6⟩

/-- The gap of a mark on the path. -/
def gpd (S : List (ℝ × ℤ)) (d : Radial) (i : Fin S.length) (u : ℝ≥0) : ℝ := d.V i u + 2 * π * ((S.get i).2 : ℝ) - d.W u

/-- The triples for which the equation of the marks fails at rational times. -/
def eqnZ (S : List (ℝ × ℤ)) : Set (St × DiskPair) :=
  ⋃ i : Fin S.length, ⋃ s : {s : ℚ × ℚ // 0 ≤ s.1 ∧ s.1 ≤ s.2},
    {x | (radC x.2.1).V i (s.1.2 : ℝ).toNNReal - (radC x.2.1).V i (s.1.1 : ℝ).toNNReal =
      ∫ u in (s.1.1 : ℝ)..s.1.2, Real.cot (gpd S (radC x.2.1) i u.toNNReal / 2)}ᶜ

theorem nul_eqn (hp : p.sector K) (hs : N40_2Rep.Stage p S j θ) : Nul3 p S j (eqnZ S) := by
  refine ⟨MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun s => (measurableSet_eq_fun ?_ ?_).compl, fun y ⟨e, hy⟩ => ?_⟩
  · exact (measurable_atRV measurable_snd.fst measurable_const i).sub (measurable_atRV measurable_snd.fst measurable_const i)
  · have m0 : Measurable fun z : (St × DiskPair) × ℝ => gpd S (radC z.1.2.1) i z.2.toNNReal :=
      ((measurable_atRV (d := fun z : (St × DiskPair) × ℝ => z.1.2.1) measurable_fst.snd.fst
        measurable_snd.real_toNNReal i).add_const _).sub
        (measurable_atRW (d := fun z : (St × DiskPair) × ℝ => z.1.2.1) measurable_fst.snd.fst measurable_snd.real_toNNReal)
    have m1 : Measurable fun z : (St × DiskPair) × ℝ => Real.cot (gpd S (radC z.1.2.1) i z.2.toNNReal / 2) :=
      N21_1Pair.measurable_cot_fun.comp (m0.div_const 2)
    have hle : ((s.1.1 : ℚ) : ℝ) ≤ s.1.2 := by exact_mod_cast s.2.2
    simp only [intervalIntegral.integral_of_le hle]
    exact (m1.stronglyMeasurable.integral_prod_right').measurable
  · filter_upwards [ae_sol hp hs hy] with x ⟨h1, B, h2⟩ hx
    simp only [eqnZ, mem_iUnion] at hx
    obtain ⟨i, s, hx⟩ := hx
    refine hx ?_
    show (radC x.1).V i _ - (radC x.1).V i _ = ∫ u in (s.1.1 : ℝ)..s.1.2, Real.cot (gpd S (radC x.1) i u.toNNReal / 2)
    rw [radC_of_mem h1.reg.cont]
    have hl : ∀ u : ℝ≥0, (u : ℝ≥0∞) ≤ x.1.life := fun u => by rw [h1.reg.life]; exact le_top
    have hs0 : (0 : ℝ) ≤ s.1.1 := by exact_mod_cast s.2.1
    have hs1 : ((s.1.1 : ℚ) : ℝ) ≤ s.1.2 := by exact_mod_cast s.2.2
    obtain ⟨k, hk, -⟩ := gap_wd hy x.1 0 i
    have hkg : ∀ u, x.1.gap y.2.2.2.2 k u = gpd S x.1 i u := fun u => by
      obtain ⟨k', hk', hg⟩ := gap_wd hy x.1 u i
      rw [show k = k' from Fin.ext (hk.trans hk'.symm)]; exact hg
    have hgc : Continuous (x.1.gap y.2.2.2.2 k) := ((h2.1.2.1 k).add continuous_const).sub h2.1.1
    obtain ⟨a1, a2⟩ := (h2.2 (s.1.1 : ℝ).toNNReal (hl _)).2.2.1 k
    obtain ⟨b1, b2⟩ := (h2.2 (s.1.2 : ℝ).toNNReal (hl _)).2.2.1 k
    have c1 := N21_1Pair.intervalIntegrable_cot_gap hgc a1
    have c2 := N21_1Pair.intervalIntegrable_cot_gap hgc b1
    rw [hk] at a2 b2
    rw [a2, b2, add_sub_add_left_eq_sub]
    unfold cotInt
    rw [intervalIntegral.integral_interval_sub_left c2 c1, Real.coe_toNNReal _ hs0, Real.coe_toNNReal _ (hs0.trans hs1)]
    simp only [hkg]

end IGBlueprint.Lib.N40_3Fin
