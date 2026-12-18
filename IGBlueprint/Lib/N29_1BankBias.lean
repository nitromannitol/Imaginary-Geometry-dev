import IGBlueprint.Lib.N29_1BankPairing
import IGBlueprint.Lib.N29_1ShortBankTransport

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped Real

namespace IGBlueprint.Lib.N29_1
open IGBlueprint N29_2

/-- The raw lifted reciprocal harmonic mean and the normalized mean differ by
the real constant removed from the driver at the cut. -/
theorem harmonic_raw_normalized {p : Seed} (hp : p.good) (e : PlaneRay) (s : ℝ) (z : ℂ) :
    (e.lifted p.ρ s).harmonic p.q p.C z = (e.initial p.ρ s).harmonic p.q p.C z -
      (fracTurn (e.U s)-e.U s)*(p.r/fullTurn) := by
  have hform (U X : ℝ) :
      (CircleWord.reciprocal (-U) (-(U+X)) p.ρ).harmonic p.q p.C z =
      p.C-(-U+p.ρ*(-(U+X))/2)/Real.sqrt p.q - 2/Real.sqrt p.q*(1-z*cis U).arg -
        p.ρ/Real.sqrt p.q*(1-z*cis (U+X)).arg := by
    unfold CircleWord.harmonic
    have h1 : (∑ i : Fin 1, p.ρ*(-(U+X))) = p.ρ*(-(U+X)) := Fin.sum_univ_one _
    change p.C-(-U+(∑ i : Fin 1, p.ρ*(-(U+X)))/2)/Real.sqrt p.q - 2/Real.sqrt p.q*(1-z*cis (-(-U))).arg -
      ∑ i : Fin 1, p.ρ/Real.sqrt p.q*(1-z*cis (-(-(U+X)))).arg = _
    rw [h1,Fin.sum_univ_one,neg_neg,neg_neg]
  have hr : (e.lifted p.ρ s) = CircleWord.reciprocal (-e.U s) (-(e.U s+e.X s)) p.ρ := rfl
  have hn : (e.initial p.ρ s) = CircleWord.reciprocal (-fracTurn (e.U s)) (-(fracTurn (e.U s)+e.X s)) p.ρ := by
    unfold PlaneRay.initial PlaneRay.w PlaneRay.v
    rw [neg_add,sub_eq_add_neg]
    rfl
  have hcis : cis (fracTurn (e.U s)+e.X s) = cis (e.U s+e.X s) := by
    rw [N21_2.cis_add,N24_5Scale.cis_fracTurn,← N21_2.cis_add]
  rw [hr,hn,hform,hform,hcis,N24_5Scale.cis_fracTurn,PlaneTurn.r_eq]
  unfold fullTurn
  field_simp [Real.pi_ne_zero,(Real.sqrt_pos.2 hp.1).ne']
  ring

/-- The normalized mean plus the real chart correction tends to the bare
chordal height on every point of the chosen unforced bank. -/
theorem cutBank_bias_integral {p : Seed} (hp : p.good) {e : PlaneRay} (he : e.generated) (s : ℝ) :
    let a := cutOpeningCode p e s
    let o := cutOpening p e s
    let φ := fun n => bankTest (hCap (2*radius a)) (bumpIn (unmarkedAnchorInterval (radius a) (anchor a))) n
    Tendsto (fun n => ∫ z,
      ((e.initial p.ρ s).harmonic p.q p.C (o.f z)+o.correction p.q p.b z-o.word.heights p.q o.x)*φ n z)
      atTop (𝓝 0) := by
  intro a o φ
  obtain ⟨hv,hu,hI,hm⟩ := cutOpening_ready hp he s
  have hR : 0 < o.R := hv.2.1
  have hz : 8*o.R < o.z.im := hv.2.2.1
  have hX := ((he s).2.2.2 s le_rfl).1
  have ho : o.a = e.initial p.ρ s := rfl
  have hmem (u : ℝ) (hu' : u ∈ o.interval) :
      o.a.harmonic p.q p.C (o.f (u : ℂ))+o.correction p.q p.b (u : ℂ) = o.word.heights p.q o.x := by
    have h := opening_real_mean_eq hp (fracTurn (e.U s)) (e.X s) hX (target a) (radius a) (anchor a) (u := u)
    have hEq : o = PlaneTurn.before (-fracTurn (e.U s)) (-(fracTurn (e.U s)+e.X s)) p.ρ (target a) (radius a) (anchor a) := by
      dsimp [o,cutOpening,a,PlaneRay.w,PlaneRay.v]
      rw [neg_add,sub_eq_add_neg]
    change o.valid at hv
    change o.unforced at hu
    rw [hEq] at hv hu hu' ⊢
    exact h hv hu hu'
  have hlim (u : ℝ) (hu' : u ∈ tsupport (bumpIn o.interval)) :
      Tendsto (fun z => (e.initial p.ρ s).harmonic p.q p.C (o.f z)+o.correction p.q p.b z-o.word.heights p.q o.x)
        (𝓝[H] (u : ℂ)) (𝓝 0) := by
    have hmem' := (BankTest.bump_spec hv).2.2.2.2.1 hu'
    have ha := (anchor_interval_sign hv hmem').1
    have hden : (u : ℂ)-star o.z ≠ 0 := by
      intro h
      have hh := congrArg Complex.im h
      simp at hh
      linarith
    have hfc : ContinuousAt o.f (u : ℂ) :=
      (PlaneTurn.hasDerivAt_f (e.w s) (e.v s) p.ρ (target a) (radius a) (anchor a) hden).continuousAt
    have hu0 : u ≠ 0 := by intro h; rw [h,abs_zero] at ha; linarith [ha.1]
    have hdriver := opening_f_ne_driver (w := e.w s) (v := e.v s) (ρ := p.ρ) (z := target a)
      (R := radius a) (x := anchor a) (by change 0 < o.z.im; linarith) hu0
    have hforce := opening_f_ne_force (w := e.w s) (v := e.v s) (ρ := p.ρ) (z := target a)
      (R := radius a) (x := anchor a) (by change 0 < o.z.im; linarith) ha hm
    have hI' : u ∈ Ioo (-(3*o.R)) (3*o.R) := abs_lt.1 (ha.2.trans (by linarith))
    have hf := (opening_real_arguments (e.w s) (e.v s) p.ρ (target a) (radius a) (anchor a) hR hz u hI').2.1
    change o.f (u : ℂ) = cis (o.lift (u : ℂ)).im at hf
    have hd : cis (o.lift (u : ℂ)).im ≠ cis o.a.w := by rw [← hf]; exact hdriver
    have hm' (i : o.a.Idx) : cis (o.lift (u : ℂ)).im ≠ cis (o.a.v i) := by
      have hi : i = (0 : Fin 1) := @Subsingleton.elim (Fin 1) inferInstance i 0
      subst i
      rw [← hf]
      exact hforce
    have hh := harmonic_continuousAt_cis o.a p.q p.C (o.lift (u : ℂ)).im hd hm'
    rw [← hf,ho] at hh
    have huB : (u : ℂ) ∈ ball (0 : ℂ) (3*o.R) := by
      rw [mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_lt]
      exact hI'
    have hcc : ContinuousAt (o.correction p.q p.b) (u : ℂ) :=
      (PlaneTurn.continuousOn_correction (e.w s) (e.v s) p.ρ (target a) (radius a) (anchor a) hR hz p.q p.b).continuousAt (isOpen_ball.mem_nhds huB)
    have hcont := ((hh.comp hfc).add hcc).sub (continuousAt_const (y := o.word.heights p.q o.x))
    have h := hcont.tendsto.mono_left (show 𝓝[H] (u : ℂ) ≤ 𝓝 (u : ℂ) from nhdsWithin_le_nhds)
    have heq := hmem u hmem'
    rw [ho] at heq
    change Tendsto (fun z => (e.initial p.ρ s).harmonic p.q p.C (o.f z)+o.correction p.q p.b z-o.word.heights p.q o.x)
      (𝓝[H] (u : ℂ)) (𝓝 ((e.initial p.ρ s).harmonic p.q p.C (o.f (u : ℂ))+o.correction p.q p.b (u : ℂ)-o.word.heights p.q o.x)) at h
    rw [heq,sub_self] at h
    exact h
  have h := bank_integral_tendsto_zero hv hlim
  rw [hI] at h
  exact h

end IGBlueprint.Lib.N29_1
