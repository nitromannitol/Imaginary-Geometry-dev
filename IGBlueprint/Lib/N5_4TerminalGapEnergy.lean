import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! A deterministic terminal force-gap energy estimate in the logarithmic
gap clock. For an outer positive gap X and an inner gap Y, the
separation D = X-Y contracts at least at rate two per unit gap clock.
If the outer gap decays at logarithmic rate strictly less than two,
the difference of the inverse force gaps has finite energy in the
original capacity clock. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N5_4

/-- Exponential separation decay from the real Loewner gap equation
in the outer-gap clock, where the two gaps remain strictly positive. -/
theorem separation_decay {X Y D : ℝ → ℝ}
    (hX : ∀ s ≥ 0, 0 < X s) (hY : ∀ s ≥ 0, 0 < Y s)
    (hYX : ∀ s ≥ 0, Y s ≤ X s) (hD : ∀ s ≥ 0, 0 ≤ D s)
    (hDc : ContinuousOn D (Ici 0))
    (hDd : ∀ s > 0, HasDerivAt D (-2 * D s * (X s / Y s)) s) :
    ∀ s ≥ 0, D s ≤ D 0 * Real.exp (-2*s) := by
  let g (s : ℝ) := Real.exp (2*s) * D s
  have hgc : ContinuousOn g (Ici 0) := (by fun_prop : ContinuousOn (fun s : ℝ => Real.exp (2*s)) (Ici 0)).mul hDc
  have hgd (s : ℝ) (hs : 0 < s) : HasDerivAt g
      (Real.exp (2*s) * (2*D s - 2*D s*(X s/Y s))) s := by
    have he := ((hasDerivAt_id s).const_mul (2:ℝ)).exp
    refine (he.mul (hDd s hs)).congr_deriv ?_
    simp only [id, mul_one]
    ring
  have hanti : AntitoneOn g (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici _) hgc ?_ ?_
    · intro s hs
      rw [interior_Ici] at hs
      exact (hgd s hs).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      rw [(hgd s hs).deriv]
      apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      have hratio : 1 ≤ X s/Y s := (le_div_iff₀ (hY s hs.le)).2 (by simpa using hYX s hs.le)
      nlinarith [mul_nonneg (hD s hs.le) (sub_nonneg.2 hratio)]
  intro s hs
  have hh := hanti (show (0:ℝ) ∈ Ici 0 from mem_Ici.2 le_rfl) hs hs
  have hpos : 0 < Real.exp (2*s) := Real.exp_pos _
  have hh' : D s ≤ D 0 / Real.exp (2*s) := (le_div_iff₀ hpos).2 (by simpa [g,mul_comm] using hh)
  simpa only [div_eq_mul_inv,← Real.exp_neg,neg_mul] using hh'

/-- Finite energy of the difference of inverse gaps after changing to
the outer-gap clock. The condition on the logarithmic decay is the
strict lower terminal reading bound r > κ/2 − 4. -/
theorem terminal_gap_energy {X Y D : ℝ → ℝ} {ell : ℝ} (hell : ell < 2)
    (hX : ∀ s ≥ 0, 0 < X s) (hY : ∀ s ≥ 0, 0 < Y s)
    (hsep : ∀ s ≥ 0, D s = X s - Y s)
    (hYX : ∀ s ≥ 0, Y s ≤ X s)
    (hXc : ContinuousOn X (Ici 0)) (hYc : ContinuousOn Y (Ici 0))
    (hDd : ∀ s > 0, HasDerivAt D (-2 * D s * (X s / Y s)) s)
    (hlog : Tendsto (fun s => Real.log (X s) / s) atTop (𝓝 (-ell))) :
    IntegrableOn (fun s => (X s / Y s - 1)^2) (Ici 0) := by
  have hD (s : ℝ) (hs : 0 ≤ s) : 0 ≤ D s := by rw [hsep s hs]; exact sub_nonneg.2 (hYX s hs)
  have hDc : ContinuousOn D (Ici 0) :=
    (hXc.sub hYc).congr fun s hs => hsep s hs
  have hdec := separation_decay hX hY hYX hD hDc hDd
  let ell' := (ell+2)/2
  have hell' : ell < ell' := by dsimp [ell']; linarith
  have hell'' : ell' < 2 := by dsimp [ell']; linarith
  let c := 2-ell'
  have hc : 0 < c := sub_pos.2 hell''
  have hlow : ∀ᶠ s in atTop, Real.exp (-ell'*s) ≤ X s := by
    filter_upwards [hlog.eventually (Ioi_mem_nhds (show -ell' < -ell by linarith)),
      eventually_gt_atTop (0:ℝ)] with s hs hs0
    have hs' : -ell'*s < Real.log (X s) := (lt_div_iff₀ hs0).1 hs
    exact (Real.exp_lt_exp.2 hs').le.trans (le_of_eq (Real.exp_log (hX s hs0.le)))
  have hrat : ∀ᶠ s in atTop, D s / X s ≤ D 0 * Real.exp (-c*s) := by
    filter_upwards [hlow,eventually_ge_atTop (0:ℝ)] with s hs hs0
    have hpos := Real.exp_pos (-ell'*s)
    calc
      D s / X s ≤ D s / Real.exp (-ell'*s) :=
        div_le_div_of_nonneg_left (hD s hs0) hpos hs
      _ ≤ (D 0 * Real.exp (-2*s)) / Real.exp (-ell'*s) :=
        div_le_div_of_nonneg_right (hdec s hs0) hpos.le
      _ = D 0 * Real.exp (-c*s) := by
        rw [mul_div_assoc,← Real.exp_sub]
        congr 2
        dsimp [c]
        ring
  have hlim : Tendsto (fun s : ℝ => D 0 * Real.exp (-c*s)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hc))).const_mul (D 0)
  have hsmall : ∀ᶠ s in atTop, D 0 * Real.exp (-c*s) < 1/2 :=
    hlim.eventually (Iio_mem_nhds (by norm_num))
  obtain ⟨S,hS⟩ := eventually_atTop.1 (hrat.and hsmall)
  let T := max S 0
  have hT : 0 ≤ T := le_max_right _ _
  have hTail (s : ℝ) (hs : T < s) : ‖(X s / Y s - 1)^2‖ ≤
      4*(D 0)^2 * Real.exp (-(2*c)*s) := by
    have hs0 : 0 ≤ s := hT.trans hs.le
    obtain ⟨hr,hsm⟩ := hS s ((le_max_left _ _).trans hs.le)
    have hdX : D s / X s < 1/2 := hr.trans_lt hsm
    have hXY : X s ≤ 2*Y s := by
      have := (div_lt_iff₀ (hX s hs0)).1 hdX
      linarith [hsep s hs0]
    have hpos : 0 ≤ X s/Y s - 1 := sub_nonneg.2
      ((le_div_iff₀ (hY s hs0)).2 (by simpa using hYX s hs0))
    have hbound : X s/Y s - 1 ≤ 2 * (D 0 * Real.exp (-c*s)) := by
      have h₁ : X s/Y s - 1 = D s/Y s := by rw [hsep s hs0,sub_div,div_self (hY s hs0).ne']
      rw [h₁]
      have h₂ : D s/Y s ≤ 2*(D s/X s) := by
        rw [div_le_iff₀ (hY s hs0)]
        calc D s = (D s/X s)*X s := (div_mul_cancel₀ _ (hX s hs0).ne').symm
             _ ≤ (D s/X s)*(2*Y s) :=
               mul_le_mul_of_nonneg_left hXY (div_nonneg (hD s hs0) (hX s hs0).le)
             _ = 2*(D s/X s)*Y s := by ring
      exact h₂.trans (mul_le_mul_of_nonneg_left hr (by norm_num))
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    calc (X s/Y s - 1)^2 ≤ (2*(D 0*Real.exp (-c*s)))^2 := by gcongr
         _ = 4*(D 0)^2 * Real.exp (-(2*c)*s) := by
           rw [mul_pow,mul_pow,← Real.exp_nat_mul]
           ring
  have hcont : ContinuousOn (fun s => (X s/Y s-1)^2) (Ici 0) :=
    ((hXc.div hYc (fun s hs => (hY s hs).ne')).sub continuousOn_const).pow 2
  have hfirst : IntegrableOn (fun s => (X s/Y s-1)^2) (Icc 0 T) :=
    (hcont.mono Icc_subset_Ici_self).integrableOn_Icc
  have hlast : IntegrableOn (fun s => (X s/Y s-1)^2) (Ioi T) := by
    have hmajor := (integrableOn_exp_mul_Ioi (a := -(2*c)) (by linarith) T).const_mul (4*(D 0)^2)
    exact hmajor.mono' ((hcont.mono (Ioi_subset_Ici_iff.2 hT)).aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono hTail)
  rw [← Icc_union_Ioi_eq_Ici hT,integrableOn_union]
  exact ⟨hfirst,hlast⟩

end IGBlueprint.Lib.N5_4
