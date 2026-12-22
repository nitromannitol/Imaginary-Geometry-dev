import IGBlueprint.Lib.N43_2FinCls

/-!
# Node 43.3, the first arc: the whole ray as one raw curve

`Clk I φ E`: a clock from `(0, 1)` onto the live times. `exists_clk`: it exists. `whole`: a path which comes from `z` and converges to
`q` at the end of its live times is a continuous function on `[0, 1]`; its curves up to live times are parts of it and converge to it.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N43_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N43_1Fin IGBlueprint.Lib.N43_2Fin IGBlueprint.Lib.CurveMeas
open IGBlueprint.Lib.StrongMarkov

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable

local notation "𝕀" => unitInterval

/-- A clock from `(0, 1)` onto the set `I`, with its inverse `E`. -/
structure Clk (I : Set ℝ) (φ E : ℝ → ℝ) : Prop where
  maps : MapsTo φ (Ioo 0 1) I
  cont : ContinuousOn φ (Ioo 0 1)
  mono : StrictMonoOn φ (Ioo 0 1)
  back : ∀ t ∈ I, E t ∈ Ioo 0 1 ∧ φ (E t) = t

namespace Clk

variable {I : Set ℝ} {φ E : ℝ → ℝ}

theorem inv (h : Clk I φ E) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : E (φ u) = u :=
  h.mono.injOn (h.back _ (h.maps hu)).1 hu (h.back _ (h.maps hu)).2

theorem lt_iff (h : Clk I φ E) {u t : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (ht : t ∈ I) : φ u < t ↔ u < E t := by
  have := h.mono.lt_iff_lt hu (h.back t ht).1
  rwa [(h.back t ht).2] at this

theorem gt_iff (h : Clk I φ E) {u t : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (ht : t ∈ I) : t < φ u ↔ E t < u := by
  have := h.mono.lt_iff_lt (h.back t ht).1 hu
  rwa [(h.back t ht).2] at this

theorem mono_E (h : Clk I φ E) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) (hst : s ≤ t) : E s ≤ E t := by
  rcases hst.eq_or_lt with rfl | h1
  · exact le_rfl
  · have := (h.lt_iff (h.back s hs).1 ht).1 (by rwa [(h.back s hs).2])
    exact this.le

end Clk

/-- The live times have a clock. -/
theorem exists_clk {I : Set ℝ} (hne : I.Nonempty) (hO : IsOpen I) (hd : ∀ t ∈ I, ∀ s ≤ t, s ∈ I) : ∃ φ E, Clk I φ E := by
  by_cases hb : BddAbove I
  · have hI : ∀ t, t ∈ I ↔ t < sSup I := fun t => by
      constructor
      · intro ht
        obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.1 hO t ht
        have := le_csSup hb (h (show t + ε / 2 ∈ Metric.ball t ε by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith))
        linarith
      · intro ht
        obtain ⟨s, hs, h⟩ := exists_lt_of_lt_csSup hne ht
        exact hd s hs t h.le
    refine ⟨fun u => sSup I + Real.log u, fun t => Real.exp (t - sSup I), ⟨fun u hu => ?_, ?_, ?_, fun t ht => ⟨⟨Real.exp_pos _, ?_⟩, ?_⟩⟩⟩
    · rw [hI]; linarith [Real.log_neg hu.1 hu.2]
    · exact continuousOn_const.add (Real.continuousOn_log.mono fun u hu => hu.1.ne')
    · exact fun u hu v _ huv => add_lt_add_right (Real.log_lt_log hu.1 huv) _
    · rw [Real.exp_lt_one_iff]; linarith [(hI t).1 ht]
    · rw [Real.log_exp]; ring
  · have hI : ∀ t, t ∈ I := fun t => by
      obtain ⟨s, hs, h⟩ := not_bddAbove_iff.1 hb t
      exact hd s hs t h.le
    have hp : ∀ u ∈ Ioo (0 : ℝ) 1, 0 < u / (1 - u) := fun u hu => div_pos hu.1 (sub_pos.2 hu.2)
    refine ⟨fun u => Real.log (u / (1 - u)), fun t => Real.exp t / (1 + Real.exp t), ⟨fun u _ => hI _, ?_, ?_, fun t _ => ?_⟩⟩
    · exact (continuousOn_id.div (continuousOn_const.sub continuousOn_id) fun u hu => (sub_pos.2 hu.2).ne').log
        fun u hu => (hp u hu).ne'
    · refine fun u hu v hv huv => Real.log_lt_log (hp u hu) ?_
      rw [div_lt_div_iff₀ (sub_pos.2 hu.2) (sub_pos.2 hv.2)]
      nlinarith
    · have h1 := Real.exp_pos t
      have h2 : (0 : ℝ) < 1 + Real.exp t := by linarith
      refine ⟨⟨div_pos h1 h2, (div_lt_one h2).2 (by linarith)⟩, ?_⟩
      have : Real.exp t / (1 + Real.exp t) / (1 - Real.exp t / (1 + Real.exp t)) = Real.exp t := by
        field_simp; ring
      show Real.log _ = t
      rw [this, Real.log_exp]

variable {z : ℂ} {x : ℝ → ℂ} {I : Set ℝ} {q : Sph} {φ E : ℝ → ℝ}

/-- The path on `[0, 1]`. -/
def whl (z : ℂ) (x : ℝ → ℂ) (q : Sph) (φ : ℝ → ℝ) (u : ℝ) : Sph := if u ≤ 0 then pt z else if 1 ≤ u then q else pt (x (φ u))

theorem whl_mid {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : whl z x q φ u = pt (x (φ u)) := by
  unfold whl; rw [ite_eq_right (not_le.2 hu.1), ite_eq_right (not_le.2 hu.2)]

theorem whl_zero : whl z x q φ 0 = pt z := by unfold whl; rw [ite_eq_left le_rfl]
theorem whl_one : whl z x q φ 1 = q := by unfold whl; rw [ite_eq_right (by norm_num), ite_eq_left le_rfl]

theorem whl_cont (hP : Path z x I) (h0 : Tendsto x atBot (𝓝 z)) (h1 : Tendsto (fun t => pt (x t)) (late I) (𝓝 q)) (hd : ∀ t ∈ I, ∀ s ≤ t, s ∈ I)
    (hc : Clk I φ E) : Continuous (whl z x q φ) := by
  have key : ∀ u, ∀ O ∈ 𝓝 (whl z x q φ u), ∀ᶠ v in 𝓝 u, whl z x q φ v ∈ O := by
    intro u O hO
    rcases lt_trichotomy u 0 with hu | rfl | hu
    · filter_upwards [Iio_mem_nhds hu] with v hv
      have e : whl z x q φ v = whl z x q φ u := by unfold whl; rw [ite_eq_left (le_of_lt hv), ite_eq_left hu.le]
      rw [e]; exact mem_of_mem_nhds hO
    · rw [whl_zero] at hO
      obtain ⟨A, hA⟩ := eventually_atBot.1 (((OnePoint.continuous_coe.tendsto z).comp h0).eventually hO)
      obtain ⟨a, ha⟩ := hP.ne
      have hm : min a A ∈ I := hd a ha _ (min_le_left _ _)
      filter_upwards [Iio_mem_nhds (hc.back _ hm).1.1] with v hv
      by_cases h2 : v ≤ 0
      · unfold whl; rw [ite_eq_left h2]; exact mem_of_mem_nhds hO
      · have hv1 : v ∈ Ioo (0 : ℝ) 1 := ⟨not_le.1 h2, lt_trans hv (hc.back _ hm).1.2⟩
        rw [whl_mid hv1]
        exact hA _ (((hc.lt_iff hv1 hm).2 hv).le.trans (min_le_right _ _))
    · rcases lt_trichotomy u 1 with hu1 | rfl | hu1
      · have hu2 : u ∈ Ioo (0 : ℝ) 1 := ⟨hu, hu1⟩
        rw [whl_mid hu2] at hO
        have h2 : ContinuousAt (fun v => pt (x (φ v))) u :=
          OnePoint.continuous_coe.continuousAt.comp ((hP.cont.continuousAt (hP.op.mem_nhds (hc.maps hu2))).comp
            (hc.cont.continuousAt (isOpen_Ioo.mem_nhds hu2)))
        filter_upwards [h2.eventually hO, isOpen_Ioo.mem_nhds hu2] with v h3 h4
        rw [whl_mid h4]; exact h3
      · rw [whl_one] at hO
        obtain ⟨a, ha, h2⟩ := (mem_late hP.ne).1 (h1 hO)
        filter_upwards [Ioi_mem_nhds (hc.back a ha).1.2] with v hv
        by_cases h3 : 1 ≤ v
        · unfold whl
          rw [ite_eq_right (not_le.2 (lt_of_lt_of_le one_pos h3)), ite_eq_left h3]
          exact mem_of_mem_nhds hO
        · have hv1 : v ∈ Ioo (0 : ℝ) 1 := ⟨lt_trans (hc.back a ha).1.1 hv, not_le.1 h3⟩
          rw [whl_mid hv1]
          exact h2 ⟨hc.maps hv1, (hc.gt_iff hv1 ha).2 hv⟩
      · filter_upwards [Ioi_mem_nhds hu1] with v hv
        have e : whl z x q φ v = whl z x q φ u := by
          unfold whl
          rw [ite_eq_right (not_le.2 (one_pos.trans hv)), ite_eq_left (le_of_lt hv), ite_eq_right (not_le.2 hu), ite_eq_left hu1.le]
        rw [e]; exact mem_of_mem_nhds hO
  exact continuous_iff_continuousAt.2 key

/-- The raw curve of the whole path. -/
def whole (z : ℂ) (x : ℝ → ℂ) (q : Sph) (φ : ℝ → ℝ) (h : Continuous (whl z x q φ)) : RawCurve :=
  ⟨fun u => whl z x q φ u, h.comp continuous_subtype_val⟩

theorem ex_whole (h : Continuous (whl z x q φ)) {u : ℝ} (hu : u ∈ 𝕀) : ex (whole z x q φ h) u = whl z x q φ u := by
  unfold ex; rw [projIcc_of_mem zero_le_one hu]; rfl

/-- **The curve up to a live time is a part of the whole curve.** -/
theorem crv_part (hc : Clk I φ E) (hd : ∀ t ∈ I, ∀ s ≤ t, s ∈ I) (hw : Continuous (whl z x q φ)) {T : ℝ} (hT : T ∈ I)
    (h : Trk x z T) : h.crv = Curve.ofRaw (partOf (whole z x q φ hw) 0 (E T)) := by
  have ha := (hc.back T hT).1
  -- the change of clock
  let r : ℝ → ℝ := fun u => if u ≤ 0 then 0 else E (T + Real.log u) / E T
  have hlog : ∀ u ∈ 𝕀, T + Real.log u ≤ T := fun u hu => by linarith [Real.log_nonpos hu.1 hu.2]
  have hr : ∀ u ∈ 𝕀, r u ∈ 𝕀 := fun u hu => by
    simp only [r]
    split_ifs with h1
    · exact ⟨le_rfl, zero_le_one⟩
    · have h2 := hd T hT _ (hlog u hu)
      exact ⟨div_nonneg (hc.back _ h2).1.1.le ha.1.le, (div_le_one ha.1).2 (hc.mono_E h2 hT (hlog u hu))⟩
  let ψ : 𝕀 → 𝕀 := fun u => ⟨r u, hr u u.2⟩
  have hm : Monotone ψ := fun u v huv => by
    show r u ≤ r v
    by_cases h1 : (u : ℝ) ≤ 0
    · have : r u = 0 := by simp only [r]; rw [ite_eq_left h1]
      rw [this]; exact (hr v v.2).1
    · have h1' : ¬ (v : ℝ) ≤ 0 := fun h2 => h1 (le_trans huv h2)
      simp only [r]
      rw [ite_eq_right h1, ite_eq_right h1']
      refine div_le_div_of_nonneg_right (hc.mono_E (hd T hT _ (hlog u u.2)) (hd T hT _ (hlog v v.2)) ?_) ha.1.le
      linarith [Real.log_le_log (not_le.1 h1) (show (u : ℝ) ≤ v from huv)]
  have hs : Function.Surjective ψ := fun v => by
    rcases v.2.1.eq_or_lt with h1 | h1
    · refine ⟨0, Subtype.ext ?_⟩
      show r 0 = v
      simp only [r]; rw [ite_eq_left le_rfl, ← h1]
    · have hv : E T * v ∈ Ioo (0 : ℝ) 1 := ⟨mul_pos ha.1 h1, by nlinarith [ha.2, v.2.2, ha.1]⟩
      have h2 : φ (E T * v) ≤ T := not_lt.1 fun h3 => by
        have := (hc.gt_iff hv hT).1 h3
        nlinarith [v.2.2, ha.1]
      refine ⟨⟨Real.exp (φ (E T * v) - T), (Real.exp_pos _).le, Real.exp_le_one_iff.2 (by linarith)⟩, Subtype.ext ?_⟩
      show r (Real.exp (φ (E T * v) - T)) = v
      simp only [r]
      rw [ite_eq_right (not_le.2 (Real.exp_pos _)), Real.log_exp, add_sub_cancel, hc.inv hv, mul_div_cancel_left₀ _ ha.1.ne']
  refine N6_3.ofRaw_comp_mono (ψ := ψ) (hm.continuous_of_surjective hs) hm ?_ ?_ fun u => ?_
  · obtain ⟨u, hu⟩ := hs 0
    have h1 := hm (show (0 : 𝕀) ≤ u from u.2.1)
    rw [hu] at h1
    exact le_antisymm h1 (ψ 0).2.1
  · obtain ⟨u, hu⟩ := hs 1
    have h1 := hm (show u ≤ (1 : 𝕀) from u.2.2)
    rw [hu] at h1
    exact le_antisymm (ψ 1).2.2 h1
  · show h.raw u = whole z x q φ hw (projIcc 0 1 _ (0 + (E T - 0) * r u))
    rw [zero_add, sub_zero, ← ex_coe]
    change _ = ex (whole z x q φ hw) (E T * r u)
    have h2 := hr u u.2
    rw [ex_whole hw ⟨mul_nonneg ha.1.le h2.1, by nlinarith [ha.2, ha.1, h2.1, h2.2]⟩]
    rcases u.2.1.eq_or_lt with h1 | h1
    · have : r u = 0 := by simp only [r]; rw [ite_eq_left h1.symm.le]
      rw [this, ← h1, h.at_zero, mul_zero, whl_zero]
    · obtain ⟨t, ht, h3⟩ := Trk.exists_ti (T := T) u.2 h1
      have h4 := hc.back _ (hd T hT t ht)
      have : E T * r u = E t := by
        simp only [r]
        rw [ite_eq_right (not_le.2 h1), ← h3]
        unfold Trk.ti
        rw [Real.log_exp, add_sub_cancel, mul_div_cancel₀ _ ha.1.ne']
      rw [this, whl_mid h4.1, h4.2, ← h3, h.at_ti ht]

attribute [-instance] curveTopology in
/-- **The curves up to late times converge to the whole curve.** -/
theorem limit_whole (hc : Clk I φ E) (hd : ∀ t ∈ I, ∀ s ≤ t, s ∈ I) (hw : Continuous (whl z x q φ)) {T : ℕ → ℝ}
    (hT : ∀ n, T n ∈ I) (hTl : ∀ a ∈ I, ∀ᶠ n in atTop, a < T n) {G : ℕ → Curve} (h : ∀ n, ∃ h : Trk x z (T n), G n = h.crv) :
    directedLimit atTop G (Curve.ofRaw (whole z x q φ hw)) := by
  rw [directedLimit_iff]
  have h1 : Tendsto (fun n => E (T n)) atTop (𝓝 1) := by
    refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => Eventually.of_forall fun n => (hc.back _ (hT n)).1.2.trans ha⟩
    have hm : max a (1 / 2) ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le (by norm_num) (le_max_right _ _), max_lt ha (by norm_num)⟩
    filter_upwards [hTl _ (hc.maps hm)] with n hn
    exact lt_of_le_of_lt (le_max_left _ _) ((hc.lt_iff hm (hT n)).1 hn)
  have h2 : Tendsto (fun n => partOf (whole z x q φ hw) 0 (E (T n))) atTop (𝓝 (partOf (whole z x q φ hw) 0 1)) :=
    (continuous_partOf.tendsto (whole z x q φ hw, (0 : ℝ), (1 : ℝ))).comp
      (tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds h1))
  have h3 : partOf (whole z x q φ hw) 0 1 = whole z x q φ hw := by
    ext u
    show whole z x q φ hw (projIcc 0 1 _ (0 + (1 - 0) * (u : ℝ))) = _
    rw [zero_add, sub_zero, one_mul, projIcc_val]
  rw [h3] at h2
  refine ((CurveBorel.continuous_ofRaw.tendsto _).comp h2).congr fun n => ?_
  obtain ⟨h4, h5⟩ := h n
  rw [h5]
  exact (crv_part hc hd hw (hT n) h4).symm

end IGBlueprint.Lib.N43_3Fin
