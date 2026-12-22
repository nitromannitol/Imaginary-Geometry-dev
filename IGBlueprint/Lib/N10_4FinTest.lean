import IGBlueprint.Lib.N10_4FinChart
import IGBlueprint.Lib.N10_7FinLow

/-!
# Node 10.4: covers from cutoffs in the physical strip

`rd u`: a function `u` of the logarithmic coordinate read on the sphere, `0` at the two ends.
`test_cover`: a smooth cutoff in the physical strip that vanishes near the image of one bank, read through
a chart, gives a cover by disks in the strip of the chart, with `∑ r ^ a` bounded by the energy.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_4Fin

open IGBlueprint
open IGBlueprint.Lib.N7_3Fin (closed_cases realPt_not_half realPt_mem)
open IGBlueprint.Lib.N9_3Fin
open IGBlueprint.Lib.N10_7Fin (Zp lowC isClosed_lowC mem_lowC pole_lowC)

/-- A function of the logarithmic coordinate, read on the sphere. -/
def rd (u : ℂ → ℝ) (p : Sph) : ℝ := if p = pt 0 ∨ p = pole then 0 else u (lg p)

variable {u : ℂ → ℝ}

theorem lg_re {p : Sph} : (lg p).re = Real.log ‖value p‖ := Complex.log_re _

theorem rd_ends (hc : HasCompactSupport u) {p : Sph} (hp : p = pt 0 ∨ p = pole) :
    ∀ᶠ q in 𝓝 p, rd u q = 0 := by
  obtain ⟨B, hB0, hB⟩ : ∃ B : ℝ, 0 < B ∧ ∀ z, u z ≠ 0 → ‖z‖ < B := by
    obtain ⟨B, hB0, hB⟩ := hc.isCompact.isBounded.subset_ball_lt 0 0
    exact ⟨B, hB0, fun z hz => mem_ball_zero_iff.1 (hB (subset_tsupport _ hz))⟩
  have key : ∀ q : Sph, (q ≠ pt 0 → q ≠ pole → B ≤ |Real.log ‖value q‖|) → rd u q = 0 := by
    intro q hq
    unfold rd
    split_ifs with h
    · rfl
    · rw [not_or] at h
      by_contra h1
      have h2 := hB _ h1
      have h3 := Complex.abs_re_le_norm (lg q)
      rw [lg_re] at h3
      linarith [hq h.1 h.2]
  rcases hp with rfl | rfl
  · have h1 : pt '' ball (0 : ℂ) (Real.exp (-B)) ∈ 𝓝 (pt 0) :=
      (OnePoint.isOpenMap_coe _ isOpen_ball).mem_nhds ⟨0, mem_ball_self (Real.exp_pos _), rfl⟩
    filter_upwards [h1] with q hq
    obtain ⟨z, hz, rfl⟩ := hq
    refine key _ fun h0 _ => ?_
    have hz0 : 0 < ‖z‖ := norm_pos_iff.2 fun e => h0 (by rw [e])
    rw [mem_ball_zero_iff] at hz
    have h2 := (Real.log_lt_iff_lt_exp hz0).2 hz
    show B ≤ |Real.log ‖z‖|
    rw [abs_of_neg (by linarith)]
    linarith
  · have h1 : (lowC (Real.exp B))ᶜ ∈ 𝓝 pole := (isClosed_lowC _).isOpen_compl.mem_nhds (pole_lowC _)
    filter_upwards [h1] with q hq
    refine key _ fun _ hn => ?_
    rw [← N17_2Chart.pt_value hn, mem_compl_iff, mem_lowC, not_le] at hq
    have h2 := (Real.lt_log_iff_exp_lt ((Real.exp_pos _).trans hq)).2 hq
    exact h2.le.trans (le_abs_self _)

theorem rd_eq {p : Sph} (h0 : p ≠ pt 0) (h1 : p ≠ pole) : rd u p = u (lg p) := by
  unfold rd; rw [ite_eq_right (not_or.2 ⟨h0, h1⟩)]

theorem ends_open : IsOpen {q : Sph | q ≠ pt 0 ∧ q ≠ pole} :=
  isOpen_ne.inter isOpen_ne

theorem rd_near {p : Sph} (hp : p ∈ closure half) (h0 : p ≠ pt 0) (h1 : p ≠ pole) :
    Tendsto lg (𝓝[closure half] p) (𝓝 (lg p)) ∧ ∀ᶠ q in 𝓝[closure half] p, rd u q = u (lg q) := by
  have ho : ∀ᶠ q in 𝓝[closure half] p, q ≠ pt 0 ∧ q ≠ pole :=
    mem_nhdsWithin_of_mem_nhds (ends_open.mem_nhds ⟨h0, h1⟩)
  refine ⟨?_, ho.mono fun q hq => rd_eq hq.1 hq.2⟩
  refine (continuousOn_lg p ⟨hp, by rintro (e | e); exacts [h0 e, h1 e]⟩).tendsto.mono_left ?_
  refine le_inf nhdsWithin_le_nhds (le_principal_iff.2 ?_)
  filter_upwards [ho, self_mem_nhdsWithin] with q hq hq'
  exact ⟨hq', by rintro (e | e); exacts [hq.1 e, hq.2 e]⟩

theorem rd_cont (hu : Continuous u) (hc : HasCompactSupport u) : ContinuousOn (rd u) (closure half) := by
  intro p hp
  by_cases h : p = pt 0 ∨ p = pole
  · have e : rd u p = 0 := (rd_ends hc h).self_of_nhds
    exact (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq
      (nhdsWithin_le_nhds (rd_ends hc h)) e
  · rw [not_or] at h
    obtain ⟨h1, h2⟩ := rd_near (u := u) hp h.1 h.2
    have h3 : Tendsto (fun q => u (lg q)) (𝓝[closure half] p) (𝓝 (u (lg p))) := (hu.tendsto _).comp h1
    show Tendsto _ _ _
    rw [rd_eq h.1 h.2]
    exact h3.congr' (h2.mono fun q hq => hq.symm)

/-- Near an end, or near a point whose logarithm has a neighbourhood where `u = 0`. -/
theorem rd_zero (hc : HasCompactSupport u) {p : Sph} (hp : p ∈ closure half)
    (h : p ≠ pt 0 → p ≠ pole → ∀ᶠ z in 𝓝 (lg p), u z = 0) : ∀ᶠ q in 𝓝[closure half] p, rd u q = 0 := by
  by_cases h' : p = pt 0 ∨ p = pole
  · exact nhdsWithin_le_nhds (rd_ends hc h')
  · rw [not_or] at h'
    obtain ⟨h1, h2⟩ := rd_near (u := u) hp h'.1 h'.2
    filter_upwards [h1.eventually (h h'.1 h'.2), h2] with q h3 h4
    rw [h4, h3]

/-- The logarithm of a point of the image of a bank. -/
theorem lg_bankLog {Φ : SphereMap} (hΦ : Zp Φ) {s : Side} {q : Sph} (hq : q ∈ closure s.physicalRay)
    (h0 : Φ q ≠ pt 0) (h1 : Φ q ≠ pole) : lg (Φ q) ∈ bankLog Φ s := by
  obtain ⟨h2, h3⟩ := lg_spec (hΦ.maps (N5_2Fin.ray_closure_half s hq)) h0 h1
  exact ⟨h2, by show logPoint _ ∈ _; rw [h3]; exact ⟨q, hq, rfl⟩⟩

/-- The chart in the logarithmic coordinate. -/
def Gl (Φ : SphereMap) : ℂ → ℂ := fun z => Complex.log (localCoord Φ (Complex.exp z))

theorem locH {Φ : SphereMap} (hΦ : Zp Φ) {z : ℂ} (hz : z ∈ Sopen) :
    localCoord Φ (Complex.exp z) ∈ H := by
  have h2 := hΦ.up (show pt (Complex.exp z) ∈ half from ⟨_, logPoint_half hz, rfl⟩)
  rw [hΦ.pt_eq (logPoint_half hz)] at h2
  exact N17_2Chart.mem_half.1 h2

theorem ne_zero_of_H {z : ℂ} (hz : z ∈ H) : z ≠ 0 := fun e => by
  have h : 0 < z.im := hz
  rw [e] at h
  exact lt_irrefl _ h

theorem Gl_diff {Φ : SphereMap} (hΦ : Zp Φ) : DifferentiableOn ℂ (Gl Φ) Sopen := by
  have h1 : DifferentiableOn ℂ (fun z => localCoord Φ (Complex.exp z)) Sopen :=
    hΦ.diff.comp Complex.differentiable_exp.differentiableOn fun z hz => logPoint_half hz
  refine h1.clog fun z hz => ?_
  have h2 : 0 < (localCoord Φ (Complex.exp z)).im := locH hΦ hz
  exact Complex.mem_slitPlane_iff.2 (Or.inr h2.ne')

theorem Gl_inj {Φ : SphereMap} (hΦ : Zp Φ) : InjOn (Gl Φ) Sopen := by
  intro z hz w hw e
  have h1 : localCoord Φ (Complex.exp z) = localCoord Φ (Complex.exp w) := by
    rw [← Complex.exp_log (ne_zero_of_H (locH hΦ hz)), ← Complex.exp_log (ne_zero_of_H (locH hΦ hw))]
    exact congrArg Complex.exp e
  exact exp_inj hz hw (hΦ.injH (logPoint_half hz) (logPoint_half hw) h1)

theorem rd_Gl {Φ : SphereMap} (hΦ : Zp Φ) {z : ℂ} (hz : z ∈ Sopen) :
    rd u (Φ (logPoint z)) = u (Gl Φ z) := by
  have e : Φ (logPoint z) = pt (localCoord Φ (Complex.exp z)) := hΦ.pt_eq (logPoint_half hz)
  rw [e]
  exact rd_eq (p := pt (localCoord Φ (Complex.exp z)))
    (fun h => ne_zero_of_H (locH hΦ hz) (OnePoint.coe_injective h)) (OnePoint.coe_ne_infty _)

/-- The read function vanishes for large `|re|`. -/
theorem rd_supp {Φ : SphereMap} (hΦ : Zp Φ) (hc : HasCompactSupport u) {s : Side}
    (h : ∀ y ∈ bankLog Φ s, ∀ᶠ z in 𝓝 y, u z = 0) :
    ∃ B : ℝ, ∀ z ∈ Sclosed, B < |z.re| → rd u (Φ (logPoint z)) = 0 := by
  have near : ∀ q ∈ closure s.physicalRay, ∀ᶠ p in 𝓝[closure half] q, rd u (Φ p) = 0 := by
    intro q hq
    have hqh := N5_2Fin.ray_closure_half s hq
    have h1 := rd_zero hc (hΦ.maps hqh) fun h0 h1 => h _ (lg_bankLog hΦ hq h0 h1)
    exact (tendsto_nhdsWithin_iff.2 ⟨(hΦ.cont q hqh).tendsto, by
      filter_upwards [self_mem_nhdsWithin] with p hp using hΦ.maps hp⟩).eventually h1
  have n0 := near _ (N5_2Fin.pt_zero_closure s)
  have n1 := near _ (N5_2Fin.pole_closure s)
  obtain ⟨O0, hO0, hO0'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 n0
  obtain ⟨O1, hO1, hO1'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 n1
  have t0 : Tendsto (fun a : ℝ => Real.exp a) atBot (𝓝 0) := Real.tendsto_exp_atBot
  have g0 : ∀ᶠ ρ in 𝓝 (0 : ℝ), ∀ z : ℂ, ‖z‖ = ρ → pt z ∈ O0 := by
    obtain ⟨δ, hδ, h2⟩ := Metric.mem_nhds_iff.1
      (OnePoint.continuous_coe.continuousAt.preimage_mem_nhds (x := (0 : ℂ)) hO0)
    filter_upwards [gt_mem_nhds hδ] with ρ hρ z hz
    exact h2 (by rwa [mem_ball_zero_iff, hz])
  have g1 : ∀ᶠ ρ in atTop, ∀ z : ℂ, ‖z‖ = ρ → pt z ∈ O1 := by
    have h2 := (N9_3Fin.tendsto_pt_pole_norm).eventually hO1
    rw [eventually_comap] at h2
    filter_upwards [h2] with ρ hρ z hz using hρ z hz
  obtain ⟨b0, hb0⟩ := eventually_atBot.1 (t0.eventually g0)
  obtain ⟨b1, hb1⟩ := eventually_atTop.1 (Real.tendsto_exp_atTop.eventually g1)
  refine ⟨max |b0| |b1|, fun z hz hzB => ?_⟩
  have hzc := logPoint_mem hz
  rcases le_total 0 z.re with h2 | h2
  · rw [abs_of_nonneg h2] at hzB
    have h3 : b1 ≤ z.re := ((le_abs_self _).trans (le_max_right _ _)).trans hzB.le
    exact hO1' ⟨hb1 _ h3 _ (Complex.norm_exp z), hzc⟩
  · rw [abs_of_nonpos h2] at hzB
    have h3 : z.re ≤ b0 := by
      have := (neg_abs_le b0)
      have := (le_max_left |b0| |b1|)
      linarith
    exact hO0' ⟨hb0 _ h3 _ (Complex.norm_exp z), hzc⟩

/-- **The cover of a cutoff.** -/
theorem test_cover {a : ℝ} (ha : 0 < a) : ∃ C : ℝ, 0 < C ∧
    ∀ {Φ : SphereMap} {s : Side} {u : ℂ → ℝ} {E : ℝ}, Zp Φ →
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u → HasCompactSupport u →
      (∀ y ∈ bankLog Φ s.opp, ∀ᶠ z in 𝓝 y, u z = 0) → ∫ z, ‖fderiv ℝ u z‖ ^ 2 ≤ E →
      ∃ (S : Set ℂ) (r : ℂ → ℝ), S.Countable ∧ (∀ y ∈ S, 0 < r y) ∧
        {z ∈ Sclosed | rd u (Φ (logPoint z)) = 1} ⊆ ⋃ y ∈ S, ball y (r y) ∧
        Summable (fun y : S => r y ^ a) ∧ ∑' y : S, r y ^ a ≤ C * E := by
  obtain ⟨C, c, hC, hc, hcov⟩ := PlaneCover.plane_cover_energy a ha
  refine ⟨C * 808, by positivity, fun {Φ s u E} hΦ us uc hopp hE => ?_⟩
  obtain ⟨B, hB⟩ := rd_supp hΦ uc hopp
  have hf : ContinuousOn (fun z => rd u (Φ (logPoint z))) Sclosed :=
    ((rd_cont us.continuous uc).comp hΦ.cont hΦ.maps).comp continuous_logPoint.continuousOn
      fun _ hz => logPoint_mem hz
  have ho : ∀ z ∈ Sclosed, z.im = π - bankCoord s → rd u (Φ (logPoint z)) = 0 := by
    intro z hz hzi
    rw [← N10_2Ext.bank_opp] at hzi
    by_cases h : Φ (logPoint z) = pt 0 ∨ Φ (logPoint z) = pole
    · exact (rd_ends uc h).self_of_nhds
    · rw [not_or] at h
      rw [rd_eq h.1 h.2]
      exact (hopp _ (lg_bankLog hΦ (subset_closure (logPoint_bank hzi)) h.1 h.2)).self_of_nhds
  have hen : CutoffEnergy SWin (fun z => rd u (Φ (logPoint z))) E :=
    cut_energy (Gl_diff hΦ) (Gl_inj hΦ) us uc (fun z hz => rd_Gl hΦ hz) hE
  obtain ⟨v, E', hv, hv2, hE', hA, hM⟩ := WeakReflect.main (N10_2Ext.bank_of s) hf ho hB hen
  obtain ⟨S, r, hS, hr, hsub, hsum, hbd⟩ := hcov v E' hv hv2 hE'
  refine ⟨S, r, hS, hr, fun z hz => hsub (hA z hz.1 hz.2), hsum, hbd.trans ?_⟩
  have hM0 : 0 ≤ (∫ z, v z ^ 2) + E' := by
    obtain ⟨g, h, -, -, hgh⟩ := hE'
    have h1 : 0 ≤ ∫ z in points (⊤ : Window), ((g z) ^ 2 + (h z) ^ 2) :=
      integral_nonneg fun z => by positivity
    have h2 : 0 ≤ ∫ z, v z ^ 2 := integral_nonneg fun z => sq_nonneg (v z)
    linarith
  have h1 : Real.exp (-c / ((∫ z, v z ^ 2) + E')) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_div, neg_nonpos]
    positivity
  calc _ ≤ C * ((∫ z, v z ^ 2) + E') * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ C * (808 * E) * 1 := by gcongr
    _ = _ := by ring

end IGBlueprint.Lib.N10_4Fin
