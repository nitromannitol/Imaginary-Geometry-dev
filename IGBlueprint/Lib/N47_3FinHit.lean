import IGBlueprint.Lib.N42_1FinMMap
import IGBlueprint.HitPrograms

/-!
# Node 47.3: a first hit which is a stopping rule for all data

The tests of `HitProgram` are first hits of a closed set by the image of a strand under the chart. A turn of a boundary program (node 42.1) needs a
test which is measurable in the log and the stage and is decided at each time by the stage up to this time, for all stages. `robT A G X` has these
properties: `robT_le` (attained), `robT_congr` (decided by the past), `measurable_robT`. For continuous data it is the first hit (`robT_eq`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N47_3Fin

open IGBlueprint

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

/-- The open half-plane as a space. -/
abbrev HP : Type := {z : ℂ // z ∈ H}

instance : Nonempty HP := ⟨⟨Complex.I, by show 0 < Complex.I.im; simp⟩⟩

/-- Read a time at a rational number. -/
def rt (q : ℚ) : ℝ≥0 := (q : ℝ).toNNReal

theorem rt_mono {p q : ℚ} (h : p ≤ q) : rt p ≤ rt q := Real.toNNReal_le_toNNReal (by exact_mod_cast h)

/-- A dense sequence. -/
def dz : ℕ → HP := TopologicalSpace.denseSeq HP

/-- Uniform continuity on the bounded parts, read at the dense sequence. -/
def UC (G : HP → Sph) : Prop := ∀ m n : ℕ, ∃ l : ℕ, ∀ i j : ℕ, ‖(dz i : ℂ)‖ ≤ m → ‖(dz j : ℂ)‖ ≤ m → dist (dz i) (dz j) < 1 / (l + 1) →
  dist (G (dz i)) (G (dz j)) ≤ 1 / (n + 1)

/-- The path is uniformly continuous on the rational times up to `q` and stays in the closed half-plane. -/
def Tidy (X : ℝ≥0 → ℂ) (q : ℚ) : Prop := (∀ p : ℚ, p ≤ q → 0 ≤ (X (rt p)).im) ∧ ∀ n : ℕ, ∃ l : ℕ, ∀ p p' : ℚ, p ≤ q → p' ≤ q →
  dist (rt p) (rt p') < 1 / (l + 1) → dist (X (rt p)) (X (rt p')) ≤ 1 / (n + 1)

/-- A point of the open half-plane above `z`. -/
def up (z : ℂ) (k : ℕ) : HP := ⟨⟨z.re, max z.im 0 + 1 / ((k : ℝ) + 1)⟩, by
  show 0 < max z.im 0 + 1 / ((k : ℝ) + 1)
  have := le_max_right z.im 0
  positivity⟩

theorem up_eq {z : ℂ} (hz : 0 ≤ z.im) (k : ℕ) : (up z k : ℂ) = z + ((1 / (k + 1) : ℝ) : ℂ) * Complex.I := by
  refine Complex.ext ?_ ?_
  · show z.re = _
    simp
  · show max z.im 0 + 1 / ((k : ℝ) + 1) = _
    rw [max_eq_left hz, Complex.add_im, Complex.im_ofReal_mul, Complex.I_im, mul_one]

theorem dist_up {z z' : ℂ} (hz : 0 ≤ z.im) (hz' : 0 ≤ z'.im) (k : ℕ) : dist (up z k) (up z' k) = dist z z' := by
  rw [Subtype.dist_eq, up_eq hz, up_eq hz', dist_add_right]

theorem measurable_up (k : ℕ) : Measurable fun z => up z k := by
  have h : Measurable fun z : ℂ => (z.re, max z.im 0 + 1 / ((k : ℝ) + 1)) :=
    Complex.measurable_re.prodMk ((Complex.measurable_im.max measurable_const).add_const _)
  exact (Complex.measurableEquivRealProd.symm.measurable.comp h).subtype_mk

/-- The set has been met by the time `t`. -/
def HitBy (A : Set Sph) (G : HP → Sph) (X : ℝ≥0 → ℂ) (t : ℝ≥0) : Prop :=
  UC G ∧ ∀ n : ℕ, ∃ q : ℚ, rt q ≤ t ∧ Tidy X q ∧ ∃ k ≥ n, G (up (X (rt q)) k) ∈ thickening (1 / (n + 1)) A

/-- **The first hit, for all data.** -/
def robT (A : Set Sph) (G : HP → Sph) (X : ℝ≥0 → ℂ) : ℝ≥0∞ := sInf ((fun t : ℝ≥0 => (t : ℝ≥0∞)) '' {t | HitBy A G X t})

variable {A : Set Sph} {G : HP → Sph} {X Y : ℝ≥0 → ℂ} {t : ℝ≥0}

theorem HitBy.mono {t' : ℝ≥0} (h : HitBy A G X t) (ht : t ≤ t') : HitBy A G X t' :=
  ⟨h.1, fun n => by obtain ⟨q, h1, h2⟩ := h.2 n; exact ⟨q, h1.trans ht, h2⟩⟩

theorem one_div_anti {m n : ℕ} (h : m ≤ n) : (1 : ℝ) / (n + 1) ≤ 1 / (m + 1) :=
  one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ h)

theorem exists_one_div {ε : ℝ} (hε : 0 < ε) : ∃ n : ℕ, (1 : ℝ) / (n + 1) < ε := exists_nat_one_div_lt hε

/-- Uniform continuity at all points. -/
theorem UC.all (h : UC G) (hG : Continuous G) (m n : ℕ) : ∃ δ > 0, ∀ z z' : HP, ‖(z : ℂ)‖ < m → ‖(z' : ℂ)‖ < m → dist z z' < δ →
    dist (G z) (G z') ≤ 1 / (n + 1) := by
  obtain ⟨l, hl⟩ := h m n
  refine ⟨1 / (l + 1), Nat.one_div_pos_of_nat, fun z z' hz hz' hd => ?_⟩
  have hdz : DenseRange dz := TopologicalSpace.denseRange_denseSeq HP
  have ho : IsOpen {p : HP × HP | ‖(p.1 : ℂ)‖ < m ∧ ‖(p.2 : ℂ)‖ < m ∧ dist p.1 p.2 < 1 / (l + 1)} := by
    have a1 : Continuous fun p : HP × HP => ‖(p.1 : ℂ)‖ := by fun_prop
    have a2 : Continuous fun p : HP × HP => ‖(p.2 : ℂ)‖ := by fun_prop
    have a3 : Continuous fun p : HP × HP => dist p.1 p.2 := by fun_prop
    exact (isOpen_lt a1 continuous_const).inter ((isOpen_lt a2 continuous_const).inter (isOpen_lt a3 continuous_const))
  have hc : IsClosed {p : HP × HP | dist (G p.1) (G p.2) ≤ 1 / (n + 1)} := isClosed_le (by fun_prop) continuous_const
  have hd2 : DenseRange (Prod.map dz dz) := hdz.prodMap hdz
  by_contra hn
  obtain ⟨⟨i, j⟩, h1, h2⟩ := hd2.exists_mem_open (ho.inter hc.isOpen_compl) ⟨(z, z'), ⟨hz, hz', hd⟩, hn⟩
  exact h2 (hl i j h1.1.le h1.2.1.le h1.2.2)

theorem exists_rat_below (s : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) : ∃ p : ℚ, rt p ≤ s ∧ dist (rt p) s < δ := by
  rcases eq_or_lt_of_le (bot_le : (0 : ℝ≥0) ≤ s) with h | h
  · exact ⟨0, by rw [show rt 0 = 0 by simp [rt]]; exact bot_le, by rw [show rt 0 = 0 by simp [rt], ← h]; simpa using hδ⟩
  · obtain ⟨p, h1, h2⟩ := exists_rat_btwn (show max 0 ((s : ℝ) - δ) < s from max_lt (by exact_mod_cast h) (by linarith))
    have h3 : 0 ≤ (p : ℝ) := (le_max_left _ _).trans h1.le
    have h4 : (rt p : ℝ) = p := Real.coe_toNNReal _ h3
    refine ⟨p, NNReal.coe_le_coe.1 (h4 ▸ h2.le), ?_⟩
    rw [NNReal.dist_eq, h4, abs_sub_comm, abs_of_pos (by linarith)]
    have := (le_max_right 0 ((s : ℝ) - δ)).trans_lt h1
    linarith

/-- **The first hit is attained.** -/
theorem hitBy_sInf (hG : Continuous G) (hne : {t | HitBy A G X t}.Nonempty) : HitBy A G X (sInf {t | HitBy A G X t}) := by
  set S := {t | HitBy A G X t} with hS
  set s := sInf S with hs
  obtain ⟨t₀, ht₀⟩ := hne
  refine ⟨ht₀.1, fun n => ?_⟩
  by_contra hno
  push Not at hno
  -- witnesses of a higher level are later than `s`
  have h1 : ∀ m ≥ n, ∀ δ > (0 : ℝ), ∃ q : ℚ, s < rt q ∧ (rt q : ℝ) < s + δ ∧ Tidy X q ∧ ∃ k ≥ m, G (up (X (rt q)) k) ∈ thickening (1 / (m + 1)) A := by
    intro m hm δ hδ
    obtain ⟨t', ht', hlt⟩ := exists_lt_of_csInf_lt (s := S) ⟨t₀, ht₀⟩ (show s < s + ⟨δ, hδ.le⟩ from lt_add_of_pos_right _ (by exact_mod_cast hδ))
    obtain ⟨q, h2, h3, k, hk, h4⟩ := ht'.2 m
    refine ⟨q, not_le.1 fun h5 => ?_, ?_, h3, k, hk, h4⟩
    · exact hno q h5 h3 k (hm.trans hk) (thickening_mono (one_div_anti hm) _ h4)
    · exact (NNReal.coe_le_coe.2 h2).trans_lt (by exact_mod_cast hlt)
  obtain ⟨q₁, hq₁, -, hT, -⟩ := h1 n le_rfl 1 one_pos
  have hq0 : ∀ p : ℚ, rt p < rt q₁ → p ≤ q₁ := fun p hp => by
    by_contra h
    exact absurd (rt_mono (not_le.1 h).le) (not_le.2 hp)
  -- a bound
  obtain ⟨l₀, hl₀⟩ := hT.2 0
  obtain ⟨p₀, hp₀, hp₀'⟩ := exists_rat_below s (δ := 1 / (l₀ + 1) / 2) (by positivity)
  obtain ⟨R, hR⟩ := exists_nat_gt (‖X (rt p₀)‖ + 3)
  -- the modulus of the chart
  obtain ⟨n', hn'⟩ := exists_one_div (ε := 1 / ((n : ℝ) + 1) / 2) (by positivity)
  obtain ⟨δ, hδ, hδG⟩ := ht₀.1.all hG R n'
  obtain ⟨n₂, hn₂⟩ := exists_one_div hδ
  obtain ⟨l, hl⟩ := hT.2 n₂
  -- a rational time before and one after `s`
  set δ' : ℝ := min (1 / (l₀ + 1) / 2) (1 / (l + 1) / 2) with hδ'
  have hδ0 : 0 < δ' := lt_min (by positivity) (by positivity)
  obtain ⟨p, hp, hp'⟩ := exists_rat_below s hδ0
  obtain ⟨q, hq, hq', hTq, k, hk, hin⟩ := h1 (max n n') (le_max_left _ _) (min δ' (rt q₁ - s)) (lt_min hδ0 (by
    rw [sub_pos]; exact_mod_cast hq₁))
  have hqq : rt q < rt q₁ := by
    have : (rt q : ℝ) < s + (rt q₁ - s) := hq'.trans_le (by gcongr; exact min_le_right _ _)
    exact_mod_cast (by linarith : (rt q : ℝ) < rt q₁)
  have a1 := hq0 q hqq
  have a2 := hq0 p (hp.trans_lt hq₁)
  have a3 := hq0 p₀ (hp₀.trans_lt hq₁)
  have hqs : dist (rt q) s < δ' := by
    rw [NNReal.dist_eq, abs_of_pos (sub_pos.2 (by exact_mod_cast hq))]
    have := hq'.trans_le (show (s : ℝ) + min δ' (rt q₁ - s) ≤ s + δ' by gcongr; exact min_le_left _ _)
    linarith
  have b1 : dist (rt p) (rt q) < 1 / (l + 1) := by
    refine (dist_triangle_right _ _ s).trans_lt ?_
    have e1 := hp'.trans_le (min_le_right _ _)
    have e2 := hqs.trans_le (min_le_right _ _)
    linarith
  have b2 : dist (rt p₀) (rt q) < 1 / (l₀ + 1) := by
    refine (dist_triangle_right _ _ s).trans_lt ?_
    have e2 := hqs.trans_le (min_le_left _ _)
    linarith
  have c1 : dist (X (rt p)) (X (rt q)) < δ := (hl p q a2 a1 b1).trans_lt hn₂
  have c2 : dist (X (rt p₀)) (X (rt q)) ≤ 1 := by simpa using hl₀ p₀ q a3 a1 b2
  have hpim := hT.1 p a2
  have hqim := hT.1 q a1
  have hk1 : (1 : ℝ) / (k + 1) ≤ 1 := by simpa using one_div_anti (Nat.zero_le k)
  have nrm : ∀ z : ℂ, 0 ≤ z.im → ‖(up z k : ℂ)‖ ≤ ‖z‖ + 1 := fun z hz => by
    rw [up_eq hz]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Nat.one_div_pos_of_nat]
    gcongr
  have hδ1 : dist (X (rt p₀)) (X (rt p)) ≤ 1 := by
    have h5 : dist (rt p₀) (rt p) < 1 / (l₀ + 1) := by
      refine (dist_triangle_right _ _ s).trans_lt ?_
      have e2 := hp'.trans_le (min_le_left _ _)
      linarith
    simpa using hl₀ p₀ p a3 a2 h5
  have nb : ∀ z : ℂ, 0 ≤ z.im → dist (X (rt p₀)) z ≤ 1 → ‖(up z k : ℂ)‖ < R := fun z hz hd => by
    have h6 : ‖z‖ ≤ ‖X (rt p₀)‖ + 1 := by
      have := norm_le_norm_add_norm_sub' z (X (rt p₀))
      rw [dist_eq_norm, norm_sub_rev] at hd
      linarith
    linarith [nrm z hz]
  have d1 := hδG (up (X (rt p)) k) (up (X (rt q)) k) (nb _ hpim hδ1) (nb _ hqim c2) (by rw [dist_up hpim hqim]; exact c1)
  refine hno p hp ⟨fun r hr => hT.1 r (hr.trans a2), fun n => (hT.2 n).imp fun l h r r' hr hr' => h r r' (hr.trans a2) (hr'.trans a2)⟩ k
    ((le_max_left _ _).trans hk) ?_
  obtain ⟨y, hy, hd⟩ := mem_thickening_iff.1 hin
  refine mem_thickening_iff.2 ⟨y, hy, (dist_triangle _ (G (up (X (rt q)) k)) _).trans_lt ?_⟩
  have h7 : (1 : ℝ) / ((max n n' : ℕ) + 1) ≤ 1 / (n' + 1) := one_div_anti (le_max_right _ _)
  linarith

theorem robT_le (hG : Continuous G) (t : ℝ≥0) : robT A G X ≤ t ↔ HitBy A G X t := by
  refine ⟨fun h => ?_, fun h => sInf_le ⟨t, h, rfl⟩⟩
  have hne : {t | HitBy A G X t}.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty] at hn
    unfold robT at h
    rw [hn, image_empty, sInf_empty] at h
    exact ENNReal.coe_ne_top (top_le_iff.1 h)
  refine (hitBy_sInf hG hne).mono ?_
  rw [← ENNReal.coe_le_coe]
  refine le_trans (le_sInf ?_) h
  rintro _ ⟨r, hr, rfl⟩
  exact ENNReal.coe_le_coe.2 (csInf_le (OrderBot.bddBelow _) hr)

/-- **Decided by the past.** -/
theorem hitBy_congr (h : ∀ s ≤ t, X s = Y s) : HitBy A G X t ↔ HitBy A G Y t := by
  have key : ∀ {X Y : ℝ≥0 → ℂ}, (∀ s ≤ t, X s = Y s) → HitBy A G X t → HitBy A G Y t := by
    rintro X Y h ⟨h1, h2⟩
    refine ⟨h1, fun n => ?_⟩
    obtain ⟨q, hq, ⟨h3, h4⟩, k, hk, h5⟩ := h2 n
    have e : ∀ p : ℚ, p ≤ q → X (rt p) = Y (rt p) := fun p hp => h _ ((rt_mono hp).trans hq)
    refine ⟨q, hq, ⟨fun p hp => e p hp ▸ h3 p hp, fun n => ?_⟩, k, hk, e q le_rfl ▸ h5⟩
    obtain ⟨l, hl⟩ := h4 n
    exact ⟨l, fun p p' hp hp' hd => by rw [← e p hp, ← e p' hp']; exact hl p p' hp hp' hd⟩
  exact ⟨key h, key fun s hs => (h s hs).symm⟩

theorem robT_congr (hG : Continuous G) (h : ∀ s ≤ t, X s = Y s) : robT A G X ≤ t ↔ robT A G Y ≤ t := by
  rw [robT_le hG, robT_le hG, hitBy_congr h]

/-! ### Measurability -/

section Meas

variable {Ω : Type*} [MeasurableSpace Ω] {F : Ω → HP → Sph} {Z : Ω → ℝ≥0 → ℂ}

theorem measurableSet_uc (hF : ∀ z, Measurable fun ω => F ω z) : MeasurableSet {ω | UC (F ω)} := by
  unfold UC
  simp only [ofPred_forall, ofPred_exists]
  refine MeasurableSet.iInter fun m => MeasurableSet.iInter fun n => MeasurableSet.iUnion fun l => MeasurableSet.iInter fun i =>
    MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => ?_
  exact measurableSet_le ((hF _).dist (hF _)) measurable_const

theorem measurableSet_tidy (hZ : ∀ t, Measurable fun ω => Z ω t) (q : ℚ) : MeasurableSet {ω | Tidy (Z ω) q} := by
  unfold Tidy
  simp only [ofPred_and, ofPred_forall, ofPred_exists]
  refine (MeasurableSet.iInter fun p => MeasurableSet.iInter fun _ => ?_).inter
    (MeasurableSet.iInter fun n => MeasurableSet.iUnion fun l => MeasurableSet.iInter fun p => MeasurableSet.iInter fun p' =>
      MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => ?_)
  · exact measurableSet_le measurable_const (Complex.measurable_im.comp (hZ _))
  · exact measurableSet_le ((hZ _).dist (hZ _)) measurable_const

theorem measurable_at (hF : ∀ z, Measurable fun ω => F ω z) (hc : ∀ ω, Continuous (F ω)) {x : Ω → HP} (hx : Measurable x) :
    Measurable fun ω => F ω (x ω) := by
  have hu : Measurable (Function.uncurry fun (z : HP) (ω : Ω) => F ω z) := measurable_uncurry_of_continuous_of_measurable hc hF
  exact hu.comp (hx.prodMk measurable_id)

theorem measurableSet_hitBy (hF : ∀ z, Measurable fun ω => F ω z) (hc : ∀ ω, Continuous (F ω)) (hZ : ∀ t, Measurable fun ω => Z ω t)
    (t : ℝ≥0) : MeasurableSet {ω | HitBy A (F ω) (Z ω) t} := by
  unfold HitBy
  simp only [ofPred_and, ofPred_forall, ofPred_exists]
  refine (measurableSet_uc hF).inter (MeasurableSet.iInter fun n => MeasurableSet.iUnion fun q => (MeasurableSet.const _).inter
    ((measurableSet_tidy hZ q).inter (MeasurableSet.iUnion fun k => (MeasurableSet.const _).inter ?_)))
  exact measurable_at hF hc ((measurable_up k).comp (hZ _)) isOpen_thickening.measurableSet

/-- **The first hit is measurable.** -/
theorem measurable_robT (hF : ∀ z, Measurable fun ω => F ω z) (hc : ∀ ω, Continuous (F ω)) (hZ : ∀ t, Measurable fun ω => Z ω t) :
    Measurable fun ω => robT A (F ω) (Z ω) := by
  refine measurable_of_Iic fun r => ?_
  induction r using ENNReal.recTopCoe with
  | top => simp
  | coe t =>
    convert measurableSet_hitBy (A := A) hF hc hZ t using 1
    ext ω
    exact robT_le (hc ω) t

end Meas

/-! ### Continuous data -/

variable {Γ : ℂ → Sph}

/-- **For continuous data it is the first hit.** -/
theorem hitBy_iff (hA : IsClosed A) (hΓ : ContinuousOn Γ {z | 0 ≤ z.im}) (hG : ∀ z : HP, G z = Γ z) (hX : Continuous X)
    (h0 : ∀ t, 0 ≤ (X t).im) (t : ℝ≥0) : HitBy A G X t ↔ ∃ s ≤ t, Γ (X s) ∈ A := by
  have hcl : IsClosed {z : ℂ | 0 ≤ z.im} := isClosed_le continuous_const Complex.continuous_im
  -- the chart is uniformly continuous on the bounded parts
  have hmod : ∀ m : ℕ, ∀ ε > 0, ∃ δ > 0, ∀ z z' : ℂ, 0 ≤ z.im → 0 ≤ z'.im → ‖z‖ ≤ m → ‖z'‖ ≤ m → dist z z' < δ → dist (Γ z) (Γ z') < ε := by
    intro m ε hε
    have hK : IsCompact ({z : ℂ | 0 ≤ z.im} ∩ closedBall 0 m) := (isCompact_closedBall _ _).inter_left hcl
    obtain ⟨δ, hδ, h⟩ := uniformContinuousOn_iff.1 (hK.uniformContinuousOn_of_continuous (hΓ.mono inter_subset_left)) ε hε
    exact ⟨δ, hδ, fun z z' a1 a2 a3 a4 a5 => h z ⟨a1, mem_closedBall_zero_iff.2 a3⟩ z' ⟨a2, mem_closedBall_zero_iff.2 a4⟩ a5⟩
  have huc : UC G := by
    intro m n
    obtain ⟨δ, hδ, h⟩ := hmod m (1 / (n + 1)) (by positivity)
    obtain ⟨l, hl⟩ := exists_one_div hδ
    refine ⟨l, fun i j hi hj hd => ?_⟩
    rw [hG, hG]
    exact (h _ _ (le_of_lt (dz i).2) (le_of_lt (dz j).2) hi hj (hd.trans hl)).le
  have htidy : ∀ q, Tidy X q := fun q => by
    refine ⟨fun p _ => h0 _, fun n => ?_⟩
    have hK : IsCompact (Icc (0 : ℝ≥0) (rt q)) := isCompact_Icc
    obtain ⟨δ, hδ, h⟩ := uniformContinuousOn_iff.1 (hK.uniformContinuousOn_of_continuous hX.continuousOn) (1 / (n + 1)) (by positivity)
    obtain ⟨l, hl⟩ := exists_one_div hδ
    exact ⟨l, fun p p' hp hp' hd => (h _ ⟨bot_le, rt_mono hp⟩ _ ⟨bot_le, rt_mono hp'⟩ (hd.trans hl)).le⟩
  have hoff : ∀ z : ℂ, ∀ k : ℕ, dist (z + ((1 / (k + 1) : ℝ) : ℂ) * Complex.I) z = 1 / (k + 1) := fun z k => by
    rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  constructor
  · rintro ⟨-, h⟩
    by_contra hno
    push Not at hno
    have hK : IsCompact (X '' Icc 0 t) := isCompact_Icc.image hX
    obtain ⟨m, hm⟩ := exists_nat_gt ((hK.isBounded.exists_norm_le).choose + 1)
    have hb := (hK.isBounded.exists_norm_le).choose_spec
    have hK' : IsCompact ((Γ ∘ X) '' Icc 0 t) := isCompact_Icc.image_of_continuousOn
      (hΓ.comp hX.continuousOn fun s _ => h0 s)
    have hdis : Disjoint ((Γ ∘ X) '' Icc 0 t) A := disjoint_left.2 (by rintro _ ⟨s, hs, rfl⟩ h3; exact hno s hs.2 h3)
    obtain ⟨ε, hε, hdis⟩ := hdis.exists_thickenings hK' hA
    obtain ⟨δ, hδ, hmd⟩ := hmod m ε hε
    obtain ⟨n₁, h1⟩ := exists_one_div hε
    obtain ⟨n₂, h2⟩ := exists_one_div hδ
    obtain ⟨q, hq, -, k, hk, hin⟩ := h (max n₁ n₂)
    have e1 : rt q ∈ Icc 0 t := ⟨bot_le, hq⟩
    have e2 := hb _ ⟨_, e1, rfl⟩
    have e3 : (1 : ℝ) / (k + 1) ≤ 1 := by simpa using one_div_anti (Nat.zero_le k)
    have e4 : ‖X (rt q) + ((1 / (k + 1) : ℝ) : ℂ) * Complex.I‖ ≤ m := by
      have := norm_le_norm_add_norm_sub' (X (rt q) + ((1 / (k + 1) : ℝ) : ℂ) * Complex.I) (X (rt q))
      rw [← dist_eq_norm, hoff] at this
      linarith
    have e5 : 0 ≤ (X (rt q) + ((1 / (k + 1) : ℝ) : ℂ) * Complex.I).im := by
      rw [Complex.add_im, Complex.im_ofReal_mul, Complex.I_im, mul_one]
      have := h0 (rt q); positivity
    have e6 := hmd _ (X (rt q)) e5 (h0 _) e4 (by linarith) (by
      rw [hoff]; exact ((one_div_anti ((le_max_right n₁ n₂).trans hk))).trans_lt h2)
    rw [hG, up_eq (h0 _)] at hin
    refine disjoint_left.1 hdis (mem_thickening_iff.2 ⟨_, ⟨rt q, e1, rfl⟩, e6⟩) (thickening_mono ?_ _ hin)
    exact (one_div_anti (le_max_left n₁ n₂)).trans h1.le
  · rintro ⟨s, hs, hsA⟩
    refine ⟨huc, fun n => ?_⟩
    have h1 : ContinuousWithinAt Γ {z | 0 ≤ z.im} (X s) := hΓ _ (h0 s)
    obtain ⟨δ, hδ, h2⟩ := continuousWithinAt_iff.1 h1 (1 / (n + 1)) (by positivity)
    obtain ⟨δ', hδ', h3⟩ := continuous_iff.1 hX s (δ / 2) (by positivity)
    obtain ⟨q, hq, hq'⟩ := exists_rat_below s hδ'
    obtain ⟨k₀, hk₀⟩ := exists_one_div (show 0 < δ / 2 by positivity)
    refine ⟨q, hq.trans hs, htidy q, max n k₀, le_max_left _ _, ?_⟩
    rw [hG, up_eq (h0 _)]
    refine mem_thickening_iff.2 ⟨_, hsA, h2 ?_ ?_⟩
    · rw [mem_ofPred_eq, Complex.add_im, Complex.im_ofReal_mul, Complex.I_im, mul_one]
      have := h0 (rt q); positivity
    · refine (dist_triangle _ (X (rt q)) _).trans_lt ?_
      rw [hoff]
      have := h3 _ hq'
      have := (one_div_anti (le_max_right n k₀)).trans_lt hk₀
      linarith

theorem robT_eq (hA : IsClosed A) (hΓ : ContinuousOn Γ {z | 0 ≤ z.im}) (hG : ∀ z : HP, G z = Γ z) (hX : Continuous X)
    (h0 : ∀ t, 0 ≤ (X t).im) : robT A G X = HitProgram.firstHit A fun t => Γ (X t) := by
  unfold robT HitProgram.firstHit
  refine le_antisymm (sInf_le_sInf (image_mono fun t ht => (hitBy_iff hA hΓ hG hX h0 t).2 ⟨t, le_rfl, ht⟩)) (le_sInf ?_)
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨s, hs, hsA⟩ := (hitBy_iff hA hΓ hG hX h0 t).1 ht
  have h1 : (s : ℝ≥0∞) ∈ (fun t : ℝ≥0 => (t : ℝ≥0∞)) '' {t | Γ (X t) ∈ A} := ⟨s, hsA, rfl⟩
  exact (sInf_le h1).trans (ENNReal.coe_le_coe.2 hs)

end IGBlueprint.Lib.N47_3Fin
