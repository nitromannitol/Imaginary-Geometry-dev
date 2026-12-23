import IGBlueprint.Lib.N64_4FinCrv
import IGBlueprint.Lib.N43_3FinChoHit
import IGBlueprint.Lib.N14_1RecordRead

/-!
# Node 64.4: the foot of a bank (`foot_eq`), and measurability
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N64_4Fin

open IGBlueprint IGBlueprint.Lib

variable {Z : Curve} {s : Side}

/-- **The foot** is the contact of the side `s` next to `0`, if it is in the first lap. -/
theorem foot_eq (h : Arm Z) {v₀ : ℝ} (h0 : 0 < s.sign*v₀) (hZ : realPt v₀ ∈ Z.trace) (hl : s.sign*coverLap v₀ ∈ Ioo (-1) 0)
    (hm : ∀ v : ℝ, 0 < s.sign*v → realPt v ∈ Z.trace → |v₀| ≤ |v|) : footOf s Z = realPt v₀ := by
  have hsg : s.sign = 1 ∨ s.sign = -1 := by cases s; exacts [.inr rfl, .inl rfl]
  have ha : ∀ v : ℝ, 0 < s.sign*v → |v| = s.sign*v := fun v hv => by
    rcases hsg with e | e <;> rw [e] at hv ⊢
    · rw [one_mul] at hv ⊢; exact abs_of_pos hv
    · rw [abs_of_neg (by linarith)]; ring
  obtain ⟨t₀, ht₀, e₀⟩ := hZ
  have hv0 : v₀ ≠ 0 := by rintro rfl; simp at h0
  set A := Z.map s.toRight
  have hA : ∀ t, A.run t = s.toRight (Z.run t) := run_toRight s Z
  set q := A.firstTime (lapAt '' Icc (-1) 0)
  have hD : A.run t₀ ∈ lapAt '' Icc (-1) 0 := by
    refine ⟨s.sign*coverLap v₀, Ioo_subset_Icc_self hl, ?_⟩
    rw [hA, e₀, toRight_real, ← lap_sign, lapAt_lap]
    exact h0.ne'
  have hqt : q ≤ t₀ := firstTime_le ht₀ hD
  have hqI : q ∈ Icc (0:ℝ) 1 := firstTime_mem _ _
  have hqD : A.run q ∈ lapAt '' Icc (-1) 0 := firstTime_run lap_closed ht₀ hD
  have ht1 : t₀ < 1 := h.lt_one ht₀ e₀
  obtain ⟨x, hx, hx0⟩ : ∃ x : ℝ, A.run q = realPt x ∧ 0 < x := by
    obtain ⟨w, hw, e⟩ := hqD
    have hw0 : w ≠ 0 := by
      rintro rfl
      rw [lapAt_zero] at e
      refine h.ne_pole ⟨hqI.1, hqt.trans_lt ht1⟩ ?_
      rw [← N1_1.toRight_invol s (Z.run q), ← hA, ← e]
      cases s <;> rfl
    have e' : A.run q = realPt (-(fullTurn*w)⁻¹) := by rw [← e, lapAt_ne hw0]
    exact ⟨_, e', lap_mem (e' ▸ ⟨w, hw, e⟩)⟩
  have hZq : Z.run q = realPt (s.sign*x) := by rw [← N1_1.toRight_invol s (Z.run q), ← hA, hx, toRight_real]
  have hxs : 0 < s.sign*(s.sign*x) := by rw [sign_mul]; exact hx0
  have h1 := hm _ hxs ⟨q, hqI, hZq⟩
  rw [ha _ h0, ha _ hxs] at h1
  have hq : q = t₀ := by
    by_contra hn
    have := h.order hsg hqI ht₀ (lt_of_le_of_ne hqt hn) hZq e₀ hxs h0
    linarith
  show s.toRight (A.run q) = _
  rw [hq, hA, N1_1.toRight_invol, e₀]

/-! ### Measurability -/

section Meas

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

theorem meas_first {S : Set Sph} (hS : IsClosed S) : Measurable fun c : Curve => c.run (c.firstTime S) := by
  have h1 : Measurable fun c : Curve => N2_9.tau c S := (N2_9.measurable_firstTime hS).subtype_mk
  have h2 : Measurable fun c : Curve => (c.rep, N2_9.tau c S) := CurveRepMeasurable.measurable_rep.prodMk h1
  have h3 : Continuous fun p : RawCurve × unitInterval => p.1 p.2 := continuous_eval
  have h4 := h3.measurable.comp h2
  have e : (fun c : Curve => c.run (c.firstTime S)) = (fun p : RawCurve × unitInterval => p.1 p.2) ∘ fun c : Curve => (c.rep, N2_9.tau c S) :=
    funext fun c => N1_2.run_eq_rep c (N2_9.tau c S)
  rw [e]; exact h4

theorem meas_foot (s : Side) : Measurable (footOf s) := by
  have h1 : Measurable fun c : Curve => c.map s.toRight :=
    (N17_2Chart.continuous_mapCurve (N1_1.iso_toRight s).continuous).measurable
  exact (N1_1.iso_toRight s).continuous.measurable.comp ((meas_first lap_closed).comp h1)

theorem meas_cover {u : ℂ} (hu : u ∈ H) : Measurable (coverOut u) :=
  measurable_of_continuousOn_compl_singleton (pt 0) fun _ hx => (N59_2Fin.continuousAt_coverOut hu hx).continuousWithinAt

theorem meas_clear (t : Side) : MeasurableSet {c : Curve | ClearOn t c} := by
  have e : {c : Curve | ClearOn t c} = (⋃ n : ℕ, {c : Curve | (c.trace ∩ realPt '' (Icc (-(n:ℝ)) n ∩ {v : ℝ | 1/((n:ℝ)+1) ≤ t.sign*v})).Nonempty})ᶜ := by
    ext c
    simp only [mem_compl_iff, mem_iUnion, not_exists]
    constructor
    · rintro h n ⟨_, hx, v, ⟨-, hv⟩, rfl⟩
      exact h v (lt_of_lt_of_le (by positivity) (show 1/((n:ℝ)+1) ≤ t.sign*v from hv)) hx
    · intro h v hv hc
      obtain ⟨n, hn⟩ := exists_nat_ge |v|
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hv
      refine h (max n m) ⟨_, hc, v, ⟨abs_le.1 (hn.trans (by exact_mod_cast le_max_left n m)), ?_⟩, rfl⟩
      refine le_trans ?_ hm.le
      have : (m:ℝ) ≤ ((max n m : ℕ) : ℝ) := by exact_mod_cast le_max_right n m
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
  rw [e]
  refine (MeasurableSet.iUnion fun n => N43_3Fin.Cho.measurableSet_meets ?_).compl
  have h1 : IsCompact (Icc (-(n:ℝ)) n ∩ {v : ℝ | 1/((n:ℝ)+1) ≤ t.sign*v}) :=
    isCompact_Icc.inter_right (isClosed_le continuous_const (continuous_const.mul continuous_id))
  exact (h1.image (OnePoint.continuous_coe.comp Complex.continuous_ofReal)).isClosed

theorem meas_hit (s : Side) {N : Set ℝ} (hN : MeasurableSet N) : MeasurableSet {c : Curve | HitOff s N c} := by
  have h1 : MeasurableSet (realPt '' Nᶜ) :=
    ((OnePoint.continuous_coe.comp Complex.continuous_ofReal : Continuous realPt).measurableEmbedding N43_3Fin.realPt_injective).measurableSet_image.2 hN.compl
  have e : {c : Curve | HitOff s N c} = {c : Curve | ClearOn s c}ᶜ ∩ (coverOut Complex.I ∘ footOf s) ⁻¹' (realPt '' Nᶜ) := by
    ext c
    refine and_congr ?_ Iff.rfl
    show (∃ v : ℝ, 0 < s.sign*v ∧ realPt v ∈ c.trace) ↔ ¬ ClearOn s c
    unfold ClearOn
    exact ⟨fun ⟨v, a, b⟩ h => h v a b, fun h => by
      by_contra hn
      exact h fun v a b => hn ⟨v, a, b⟩⟩
  rw [e]
  exact (meas_clear s).compl.inter (((meas_cover (by show (0:ℝ) < Complex.I.im; simp)).comp (meas_foot s)) h1)

end Meas

end IGBlueprint.Lib.N64_4Fin
