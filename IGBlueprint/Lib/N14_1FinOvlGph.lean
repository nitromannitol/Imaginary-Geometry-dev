import IGBlueprint.Lib.N14_1FinOvlDefs

/-!
# Node 14.1, the overlap: the graphs of angle functions

`gph p` is a simple chord, and its open trace is the set of the points `logPoint (t + i p t)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N14_1FinOvl
open IGBlueprint IGBlueprint.Lib.N14_1FinTst

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

variable {p : ℝ → ℝ}

theorem gfun_lt {t : ℝ} (h : t < 1) : gfun p t =
    pt (((t / (1 - t) : ℝ) : ℂ) * Complex.exp ((p (Real.log (t / (1 - t))) : ℂ) * Complex.I)) := by
  unfold gfun; exact ite_eq_left h

theorem gfun_zero : gfun p 0 = pt 0 := by rw [gfun_lt zero_lt_one]; simp
theorem gfun_one : gfun p 1 = pole := by unfold gfun; exact ite_eq_right (lt_irrefl _)

/-- The level at the time `t`. -/
def lv (t : ℝ) : ℝ := Real.log (t / (1 - t))

theorem gfun_log {t : ℝ} (h0 : 0 < t) (h1 : t < 1) : gfun p t = logPoint ⟨lv t, p (lv t)⟩ := by
  rw [gfun_lt h1]
  have h2 : 0 < t / (1 - t) := div_pos h0 (by linarith)
  show pt _ = pt (Complex.exp _)
  congr 1
  have h3 : (⟨lv t, p (lv t)⟩ : ℂ) = (lv t : ℂ) + (p (lv t) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  rw [h3, Complex.exp_add, ← Complex.ofReal_exp, show Real.exp (lv t) = t / (1 - t) from Real.exp_log h2]; rfl

/-- The time of a level. -/
theorem lv_surj (s : ℝ) : ∃ t : ℝ, 0 < t ∧ t < 1 ∧ lv t = s := by
  have h := Real.exp_pos s
  have h1 : (1 : ℝ) - Real.exp s / (1 + Real.exp s) = 1 / (1 + Real.exp s) := by field_simp; ring
  refine ⟨Real.exp s / (1 + Real.exp s), by positivity, (div_lt_one (by linarith)).2 (by linarith), ?_⟩
  unfold lv
  rw [h1, div_div_div_cancel_right₀ (by linarith : (1 + Real.exp s) ≠ 0), div_one, Real.log_exp]

theorem lv_inj {t u : ℝ} (h0 : 0 < t) (h1 : t < 1) (h2 : 0 < u) (h3 : u < 1) (e : lv t = lv u) : t = u := by
  have a1 : 0 < 1 - t := by linarith
  have a2 : 0 < 1 - u := by linarith
  have h := Real.log_injOn_pos (mem_Ioi.2 (div_pos h0 a1)) (mem_Ioi.2 (div_pos h2 a2)) e
  rw [div_eq_div_iff a1.ne' a2.ne'] at h
  linarith

theorem ratio_cont {t : ℝ} (h : t < 1) : ContinuousAt (fun u : ℝ => u / (1 - u)) t :=
  continuousAt_id.div (continuous_const.sub continuous_id).continuousAt (by linarith)

theorem gfun_cont (hp : Continuous p) : ContinuousOn (gfun p) unitInterval := by
  have near : ∀ {t : ℝ}, t < 1 → gfun p =ᶠ[𝓝 t] fun u =>
      pt (((u / (1 - u) : ℝ) : ℂ) * Complex.exp ((p (Real.log (u / (1 - u))) : ℂ) * Complex.I)) := fun h => by
    filter_upwards [Iio_mem_nhds h] with u hu using gfun_lt hu
  have nrm : ∀ r a : ℝ, ‖(r : ℂ) * Complex.exp ((a : ℂ) * Complex.I)‖ = |r| := fun r a => by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  intro t ht
  rcases ht.2.lt_or_eq with h | rfl
  · refine (ContinuousAt.congr ?_ (near h).symm).continuousWithinAt
    refine OnePoint.continuous_coe.continuousAt.comp ?_
    rcases ht.1.eq_or_lt with h0 | h0
    · subst h0
      have z : ((((0 : ℝ) / (1 - 0) : ℝ) : ℂ) * Complex.exp ((p (Real.log (0 / (1 - 0))) : ℂ) * Complex.I)) = 0 := by simp
      show Tendsto _ _ (𝓝 ((((0 : ℝ) / (1 - 0) : ℝ) : ℂ) * Complex.exp ((p (Real.log (0 / (1 - 0))) : ℂ) * Complex.I)))
      rw [z]
      refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
      refine (Tendsto.congr (fun u => (nrm _ _).symm) ?_)
      have := (ratio_cont zero_lt_one).tendsto.abs
      simpa using this
    · have h1 : ContinuousAt (fun u : ℝ => Real.log (u / (1 - u))) t :=
        (ratio_cont h).log (div_pos h0 (by linarith)).ne'
      refine (Complex.continuous_ofReal.continuousAt.comp (ratio_cont h)).mul (Complex.continuous_exp.continuousAt.comp ?_)
      exact (Complex.continuous_ofReal.continuousAt.comp (hp.continuousAt.comp h1)).mul continuousAt_const
  · rw [ContinuousWithinAt, gfun_one]
    have hle : 𝓝[unitInterval] (1 : ℝ) ≤ 𝓝[<] 1 ⊔ pure 1 := by
      rw [← nhdsWithin_singleton, ← nhdsWithin_union]
      exact nhdsWithin_mono _ fun u hu => by
        rcases hu.2.lt_or_eq with h | h
        · exact Or.inl h
        · exact Or.inr h
    refine (tendsto_sup.2 ⟨?_, ?_⟩).mono_left hle
    · refine Tendsto.congr' (f₁ := fun u => pt (((u / (1 - u) : ℝ) : ℂ) *
        Complex.exp ((p (Real.log (u / (1 - u))) : ℂ) * Complex.I))) ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with u hu using (gfun_lt hu).symm
      · refine N9_3Fin.tendsto_pt_pole_norm.comp (tendsto_comap_iff.2 ?_)
        have ha : Tendsto (fun t : ℝ => 1 - t) (𝓝[<] 1) (𝓝[>] 0) := by
          refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
          · have : Tendsto (fun t : ℝ => 1 - t) (𝓝 1) (𝓝 (1 - 1)) :=
              (continuous_const.sub continuous_id).tendsto (1 : ℝ)
            rw [sub_self] at this
            exact this.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with t ht
            show (0 : ℝ) < 1 - t
            have : t < 1 := ht
            linarith
        have hc : Tendsto (fun t : ℝ => t) (𝓝[<] 1) (𝓝 1) :=
          tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.tendsto 1)
        have h2 := tendsto_abs_atTop_atTop.comp (hc.pos_mul_atTop one_pos (tendsto_inv_nhdsGT_zero.comp ha))
        refine h2.congr fun u => ?_
        show |u * (1 - u)⁻¹| = ‖((u / (1 - u) : ℝ) : ℂ) * Complex.exp ((p (Real.log (u / (1 - u))) : ℂ) * Complex.I)‖
        rw [nrm, div_eq_mul_inv]
    · rw [tendsto_pure_left]
      intro V hV
      rw [gfun_one]
      exact mem_of_mem_nhds hV

theorem log_ne {z : ℂ} : logPoint z ≠ pt 0 ∧ logPoint z ≠ pole :=
  ⟨fun h => Complex.exp_ne_zero z (OnePoint.coe_injective h), OnePoint.coe_ne_infty _⟩

/-- The three kinds of points of a graph. -/
theorem gfun_cases {t : ℝ} (ht : t ∈ unitInterval) : t = 0 ∨ t = 1 ∨ (0 < t ∧ t < 1) := by
  rcases ht.1.eq_or_lt with h | h
  · exact Or.inl h.symm
  · rcases ht.2.eq_or_lt with h' | h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr ⟨h, h'⟩)

theorem gfun_inj : InjOn (gfun p) unitInterval := by
  have lvl : ∀ {t : ℝ}, 0 < t → t < 1 → level (gfun p t) = lv t := fun h0 h1 => by
    rw [gfun_log h0 h1, N10_7Fin.level_logPoint]
  have n1 : pole ≠ pt 0 := (OnePoint.coe_ne_infty _).symm
  intro t ht u hu e
  rcases gfun_cases ht with rfl | rfl | ⟨a, b⟩ <;> rcases gfun_cases hu with rfl | rfl | ⟨c, d⟩
  · rfl
  · rw [gfun_zero, gfun_one] at e; exact absurd e.symm n1
  · rw [gfun_zero, gfun_log c d] at e; exact absurd e.symm log_ne.1
  · rw [gfun_zero, gfun_one] at e; exact absurd e n1
  · rfl
  · rw [gfun_one, gfun_log c d] at e; exact absurd e.symm log_ne.2
  · rw [gfun_zero, gfun_log a b] at e; exact absurd e log_ne.1
  · rw [gfun_one, gfun_log a b] at e; exact absurd e log_ne.2
  · exact lv_inj a b c d (by rw [← lvl a b, ← lvl c d, e])

/-- A graph as a raw curve. -/
def graw (hp : Continuous p) : RawCurve := N1_1.rawOf (gfun_cont hp)

theorem gph_eq (hp : Continuous p) : gph p = Curve.ofRaw (graw hp) := N1_1.ofFun_eq_rawOf (gfun_cont hp)

theorem graw_inj (hp : Continuous p) : Function.Injective (graw hp) := fun u v e =>
  Subtype.ext (gfun_inj u.2 v.2 (show gfun p u = gfun p v from e))

theorem gph_simple (hp : Continuous p) : (gph p).Simple := by
  rw [gph_eq hp]; exact N4_5B.simple_ofRaw (graw_inj hp)

theorem gph_start (hp : Continuous p) : (gph p).start = pt 0 := by
  rw [gph_eq hp, N4_3Rep.start_ofRaw]; exact gfun_zero

theorem gph_finish (hp : Continuous p) : (gph p).finish = pole := by
  rw [gph_eq hp, N4_3Rep.finish_ofRaw]; exact gfun_one

theorem gph_open (hp : Continuous p) : (gph p).openTrace = range fun t : ℝ => logPoint ⟨t, p t⟩ := by
  rw [gph_eq hp, N4_5B.openTrace_ofRaw (graw_inj hp)]
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨lv t, (gfun_log ht.1 ht.2).symm⟩
  · rintro ⟨s, rfl⟩
    obtain ⟨t, h0, h1, rfl⟩ := lv_surj s
    exact ⟨⟨t, h0.le, h1.le⟩, ⟨h0, h1⟩, gfun_log h0 h1⟩

theorem gph_trace (hp : Continuous p) : (gph p).trace = {pt 0, pole} ∪ range fun t : ℝ => logPoint ⟨t, p t⟩ := by
  rw [← gph_open hp]
  have e : unitInterval = insert (0 : ℝ) (insert 1 (Ioo 0 1)) := by
    rw [Ioo_insert_right zero_lt_one, Ioc_insert_left zero_le_one]
  show (gph p).run '' unitInterval = _
  rw [e, image_insert_eq, image_insert_eq, insert_union, singleton_union]
  exact congrArg₂ insert (gph_start hp) (congrArg₂ insert (gph_finish hp) rfl)

theorem Ang.half (hp : Ang p) (t : ℝ) : logPoint ⟨t, p t⟩ ∈ half :=
  N17_2Chart.mem_half.2 (N9_3Fin.logPoint_half ⟨hp.pos t, hp.lt t⟩)

theorem gph_half (hp : Ang p) : (gph p).openTrace ⊆ half := by
  rw [gph_open hp.cont]; rintro _ ⟨t, rfl⟩; exact hp.half t

theorem gph_mid (hp : Ang p) : Middle (gph p) := by
  refine ⟨⟨gph_start hp.cont, gph_finish hp.cont, ?_⟩, gph_simple hp.cont, gph_half hp⟩
  rw [gph_trace hp.cont]
  rintro x ((rfl | rfl) | ⟨t, rfl⟩)
  · exact N17_2Chart.pt_zero_mem
  · exact N17_2Chart.pole_mem
  · exact subset_closure (hp.half t)

/-- A real point is not above the real line. -/
theorem ray_not_half {s : Side} {q : Sph} (h : q ∈ s.physicalRay) : q ∉ half := by
  obtain ⟨x, -, rfl⟩ := h
  exact N7_3Fin.realPt_not_half x

/-- **A graph is a left curve.** -/
theorem gph_lft (hp : Ang p) : Lft (gph p) :=
  ⟨(gph_mid hp).1, (gph_mid hp).2.1, disjoint_left.2 fun _ hq h => ray_not_half h (gph_half hp hq)⟩

end IGBlueprint.Lib.N14_1FinOvl
