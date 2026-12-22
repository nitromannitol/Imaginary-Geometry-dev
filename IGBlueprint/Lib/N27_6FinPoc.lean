import IGBlueprint.Lib.N27_6FinPob
import IGBlueprint.Lib.N27_6FinBlo
import IGBlueprint.Lib.N27_6FinJnt

/-!
# Node 27.6: the ray does not land at infinity in the collar

`fibre_pole`: given the past at a cut, almost surely the rest of the ray does not run in the collar to infinity. The points of
the corridor at which the chart is infinite are a null set (`blow_null`), and for almost every mark the chord avoids it.
`noPole`, `overshoot`: steps 0 and 2.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N27_6Fin

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N28_2Fin
open IGBlueprint.Lib.N24_3Fin hiding back
open IGBlueprint.Lib.N25_6Fin (Alive posAt)
open IGBlueprint.Lib.N22_1Fin (StdAe)
open IGBlueprint.Lib.N27_1Fin hiding argOf_diff argOf_arg argOf_im Wall nst mem_H Rig

variable {W : WallCollar} {U : Window} {p : Seed} {m : ℂ → ℝ}

/-- A cut of a ray which is unbounded at its end. -/
def PolCut (W : WallCollar) (U : Window) (γ : Ray) (s x : ℝ) : Prop :=
  Cut W U γ s x ∧ ∀ n : ℕ, ∃ c : ℚ, (c : ℝ) ∈ Alive U γ ∧ ∀ t ∈ Alive U γ, (c : ℝ) < t → (n : ℝ) ≤ ‖posAt U γ t‖

/-- The points at which `exp ∘ ℓ` is infinite along a path. -/
def Blow (ℓ : ℂ → ℂ) : Set ℝ :=
  {x : ℝ | ∀ M : ℝ, ∃ r > 0, ∀ ρ ∈ Ioo 0 r, ∃ z ∈ H, ‖z - x‖ = ρ ∧ M < (ℓ z).re}

theorem mem_blow {ℓ : ℂ → ℂ} {J : Set ℝ} (ho : IsOpen J) (hl : ∀ t ∈ J, Iic t ⊆ J) {s : ℝ} (hs : s ∈ J)
    {v : ℝ → ℂ} (hv : ContinuousOn v (J ∩ Ici s)) (hH : ∀ t ∈ J, s < t → v t ∈ H) {y : ℝ}
    (hy : Tendsto v (late J) (𝓝 (y : ℂ))) (h : ∀ M : ℝ, ∀ᶠ t in late J, M < (ℓ (v t)).re) : y ∈ Blow ℓ := by
  intro M
  have hNB : (late J).NeBot := N43_2Fin.neBot_late ⟨s, hs⟩ ho
  obtain ⟨c, hc, h1⟩ := (late_iff ho hl ⟨s, hs⟩).1 (Filter.inter_mem (h M) (N25_6Fin.late_mem hs))
  have h1' : ∀ t ∈ J, (c : ℝ) < t → M < (ℓ (v t)).re ∧ s < t := fun t ht hct => ⟨(h1 t ht hct).1, (h1 t ht hct).2.2⟩
  obtain ⟨t₀, ht₀, hct⟩ : ∃ t₀ ∈ J, (c : ℝ) < t₀ :=
    (Filter.Eventually.exists (p := fun t => t ∈ J ∧ (c : ℝ) < t) (N25_6Fin.late_mem hc)).imp fun t ht => ⟨ht.1, ht.2⟩
  have h2 := hH t₀ ht₀ (h1' t₀ ht₀ hct).2
  have h3 : 0 < ‖v t₀ - y‖ := norm_pos_iff.2 fun h4 => by
    rw [sub_eq_zero.1 h4] at h2
    exact absurd (show 0 < ((y : ℂ)).im from h2) (by simp)
  refine ⟨_, h3, fun ρ hρ => ?_⟩
  obtain ⟨t₁, ht₁, h4⟩ := (Filter.Eventually.and (p := fun t => t ∈ J ∧ t₀ < t) (N25_6Fin.late_mem ht₀)
    (hy.eventually (ball_mem_nhds _ hρ.1))).exists
  have h5 : t₀ ≤ t₁ := le_of_lt ht₁.2
  have hsub : ∀ t ∈ Icc t₀ t₁, t ∈ J ∧ (c : ℝ) < t := fun t ht => ⟨hl _ ht₁.1 ht.2, hct.trans_le ht.1⟩
  have h6 : ContinuousOn (fun t => ‖v t - y‖) (Icc t₀ t₁) :=
    ((hv.mono fun t ht => ⟨(hsub t ht).1, (h1' t (hsub t ht).1 (hsub t ht).2).2.le⟩).sub continuousOn_const).norm
  obtain ⟨t, ht, h7⟩ := intermediate_value_Icc' h5 h6 ⟨by rw [← dist_eq_norm]; exact (mem_ball.1 h4).le, hρ.2.le⟩
  obtain ⟨h8, h9⟩ := h1' t (hsub t ht).1 (hsub t ht).2
  exact ⟨v t, hH t (hsub t ht).1 h9, h7, h8⟩

/-- **Given the past the ray does not land at infinity.** -/
theorem fibre_pole (hp : p.good) (hq : p.q < 4) (hU : properData U m) (hW : W.good p U m)
    {κ : Measure (MaxPair U)} {n₀ : ℕ} {s : ℝ} {e : PlaneRay} (R : RLawG p U m κ n₀ s e) :
    ∀ᵐ y ∂κ, ∀ x, ¬ PolCut W U y.1 s x := by
  have key : ∀ᵐ y ∂κ, ∀ x ∈ Ioo (-W.r) W.r, ¬ PolCut W U y.1 s x := by
    refine ae_of_local fun x₀ hx₀ => ?_
    obtain ⟨T, hsT, hg⟩ := R.geo
    obtain ⟨ε₀, hε₀, A, h1⟩ := exists_corridor hsT hg R.sub hW hx₀
    by_cases hex : ∃ (γ : Ray) (x : ℝ), Fine U γ ∧ (γ n₀).absolute s = e.absolute s ∧ s < Ray.endTime U γ n₀ ∧
        Cut W U γ s x ∧ |x - x₀| < ε₀
    swap
    · refine ⟨ε₀, hε₀, ?_⟩
      filter_upwards [R.fine] with y hy x hx C
      exact hex ⟨y.1, x, hy.1, hy.2.1, hy.2.2, C.1, hx⟩
    obtain ⟨γ₀, x₁, a1, a2, a3, a4, a5⟩ := hex
    obtain ⟨o, hoa, hv, hunf, c, hc, hclear⟩ := exists_opening (w := -e.U s) (x := e.X s) (ρ := p.ρ) R.X hp.2
    have hoa' : o.a = e.lifted p.ρ s := by
      rw [hoa]; unfold PlaneRay.lifted PlaneRay.V; congr 1; ring
    have how : o.a.w = -e.U s := by rw [hoa]; rfl
    have hz : 0 < o.z.im := by linarith [hv.2.1, hv.2.2.1]
    obtain ⟨G, k₀, Q, δ, D⟩ := (h1 a1 a2 a3 a4 a5).2 o hz how
    obtain ⟨ℓ₁, ℓ₂, ℓ₃, L⟩ := D.tip.logs
    have hl0 : 0 < lam p.q := lam_pos' hp.1
    obtain ⟨a, n₁, n₂, ha, b1, b2, -⟩ := corridor_turns how D L hW (ζ := 1 / 2) (by norm_num) (by norm_num)
    set ρ : ℝ := (W.value - fullTurn * (chi p.q * n₁ + p.A * n₂)) / lam p.q - 1 with hρ
    have hρ' : lam p.q * (1 + ρ) = W.value - fullTurn * (chi p.q * n₁ + p.A * n₂) := by
      rw [hρ]; field_simp; ring
    -- the null set and the mark
    have hE : volume (Blow (phiL (e.trace s) ℓ₁)) = 0 := blow_null (D.tip.phiL_diff L) fun u hu w hw h => by
      have h : Complex.exp (phiL (e.trace s) ℓ₁ u) = Complex.exp (phiL (e.trace s) ℓ₁ w) := h
      rw [D.tip.exp_phiL L hu, D.tip.exp_phiL L hw] at h
      exact D.tip.phys_inj hu hw h
    obtain ⟨b, hb, hb'⟩ : ∃ b ∈ Ioo (0 : ℝ) 1, 0 < b → ∀ᵐ c ∂chordal p.q (.one .right b ρ),
        ∀ s' t x, N61_1.skips c s' t x → x ∉ Blow (phiL (e.trace s) ℓ₁) := by
      have h2 : volume (Ioo (0 : ℝ) 1) ≠ 0 := by simp
      exact (frequently_ae_mem_iff.2 h2).and_eventually (ae_mark ⟨hp.1, hq⟩ hE) |>.exists
    obtain ⟨r₀, hr₀, hfib⟩ := fibre_null hp hq hU hW R hoa' hv hunf hc hclear D L ha b1 b2 hb.1 hb.2 hρ' (hb' hb.1)
    set r := min (r₀ / 2) (1 / 2) with hr
    have hr0 : 0 < r := lt_min (by positivity) (by norm_num)
    have hr1 : r < 1 := (min_le_right _ _).trans_lt (by norm_num)
    have hr2 : r < r₀ := (min_le_left _ _).trans_lt (by linarith)
    obtain ⟨η₂, hη₂, hrun⟩ := corridor_run how D hW hr0 hr1
    refine ⟨min ε₀ η₂, lt_min hε₀ hη₂, ?_⟩
    have h2 : ∀ᵐ y ∂κ, ∀ n : ℕ, ∀ v : ℝ → ℂ, ContinuousOn v (Alive U y.1 ∩ Ici s) → v s = 0 →
        (∀ t ∈ Alive U y.1, s < t → v t ∈ Rn n r ∧ phys (e.trace s) o (G (v t)) = posAt U y.1 t) →
        ∀ x' : ℝ, 0 < x' → Tendsto v (late (Alive U y.1)) (𝓝 (x' : ℂ)) → x' ∉ Blow (phiL (e.trace s) ℓ₁) :=
      ae_all_iff.2 fun n => hfib (Rn n r) r (obs_Rn n hr0) hr0 hr2
    filter_upwards [R.fine, h2] with y hy hy2 x hx ⟨C, hinf⟩
    obtain ⟨hK, hUs⟩ := fibre_past hy.2.1
    obtain ⟨v, y₁, d1, -, -, hvc, hv0, hv, hlim, -⟩ := hrun hy.1 hK hUs hy.2.2 C
      (h1 hy.1 hy.2.1 hy.2.2 C (hx.trans_le (min_le_left _ _))).1 (hx.trans_le (min_le_right _ _))
    have ho := isOpen_alive hy.1.walks
    have hl : ∀ t ∈ Alive U y.1, Iic t ⊆ Alive U y.1 := fun t ht => low_alive ht
    obtain ⟨n, hn⟩ := cover_Rn ho hl C.mem hvc hv0
      (fun t ht hst => (hv t ht hst).1) hr0 (hlim.eventually (isOpen_ball.mem_nhds (by
        rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, min_eq_left hr1.le, abs_lt]
        exact ⟨by linarith [d1.1], by linarith [d1.2]⟩)))
    refine hy2 n v hvc hv0 (fun t ht hst => ⟨hn t ht hst, (hv t ht hst).2⟩) y₁ (by linarith [d1.1]) hlim ?_
    refine mem_blow ho hl C.mem hvc (fun t ht hst => (hv t ht hst).1) hlim fun M => ?_
    obtain ⟨n', hn'⟩ := exists_nat_gt (Real.exp M)
    obtain ⟨c', hc', h3⟩ := hinf n'
    filter_upwards [N25_6Fin.late_mem hc', N25_6Fin.late_mem C.mem] with t ht hts
    obtain ⟨h4, h5⟩ := hv t ht.1 hts.2
    have h6 := h3 t ht.1 ht.2
    rw [← h5, ← D.tip.exp_phiL L h4, Complex.norm_exp] at h6
    exact Real.exp_lt_exp.1 (hn'.trans_le h6)
  filter_upwards [key] with y hy x C using hy x C.1.hx C

/-- The measurable form of the event. -/
def PolB (V : Set ℂ) (r₀ s : ℝ) (L : Set (Ray × ℝ)) (P : Ray × ℝ → ℂ) (w : ℂ → ℂ) (xx : Ray → ℝ) (γ : Ray) : Prop :=
  (γ, s) ∈ L ∧ |xx γ| < r₀ ∧
  (∀ t : ℝ, (γ, t) ∈ L → s ≤ t → Complex.exp (P (γ, t)) ∈ V) ∧
  (∀ y : ℝ × ℝ, (γ, y.1) ∈ L → s < y.1 → y.2 ≤ s → ¬ Complex.exp (P (γ, y.2)) = Complex.exp (P (γ, y.1))) ∧
  (∀ n : ℕ, ∃ c : ℚ, (γ, (c : ℝ)) ∈ L ∧
    ∀ t : ℝ, (γ, t) ∈ L → (c : ℝ) < t → ‖w (Complex.exp (P (γ, t))) - xx γ‖ ≤ 1 / ((n : ℝ) + 1)) ∧
  ∀ n : ℕ, ∃ c : ℚ, (γ, (c : ℝ)) ∈ L ∧ ∀ t : ℝ, (γ, t) ∈ L → (c : ℝ) < t → (n : ℝ) ≤ ‖Complex.exp (P (γ, t))‖

theorem polB_null {Q : Measure Ray} [IsFiniteMeasure Q] (hQ : StdAe Q) {V : Set ℂ} (hV : MeasurableSet V) (r₀ s : ℝ)
    {L : Set (Ray × ℝ)} (hL : MeasurableSet L) {P : Ray × ℝ → ℂ} (hP : Measurable P)
    {w : ℂ → ℂ} (hw : Measurable w) {xx : Ray → ℝ} (hx : Measurable xx) : NM Q (PolB V r₀ s L P w xx) := by
  have hLm : ∀ {Y : Type} [MeasurableSpace Y] {f : Ray × Y → ℝ}, Measurable f →
      Measurable fun y : Ray × Y => (y.1, f y) ∈ L := fun hf =>
    measurableSet_setOf.1 ((measurable_fst.prodMk hf) hL)
  have hL0 : ∀ q : ℝ, NM Q fun γ : Ray => (γ, q) ∈ L := fun q =>
    NM.of (measurableSet_setOf.1 ((measurable_id.prodMk measurable_const) hL))
  have hPm : ∀ {Y : Type} [MeasurableSpace Y] {f : Ray × Y → ℝ}, Measurable f →
      Measurable fun y : Ray × Y => P (y.1, f y) := fun hf => hP.comp (measurable_fst.prodMk hf)
  have hpm : ∀ {Y : Type} [MeasurableSpace Y] {f : Ray × Y → ℝ}, Measurable f →
      Measurable fun y : Ray × Y => Complex.exp (P (y.1, f y)) := fun hf => Complex.measurable_exp.comp (hPm hf)
  have hx' : ∀ {Y : Type} [MeasurableSpace Y], Measurable fun y : Ray × Y => ((xx y.1 : ℝ) : ℂ) := fun {_} _ =>
    Complex.measurable_ofReal.comp (hx.comp measurable_fst)
  refine NM.and (hL0 s) (NM.and (NM.of (meas_lt hx.norm measurable_const)) (NM.and ?_ (NM.and ?_ (NM.and ?_ ?_))))
  · exact NM.allB hQ ((hLm measurable_snd).imp (Measurable.imp (meas_le measurable_const measurable_snd)
      (measurableSet_setOf.1 ((hpm measurable_snd) hV))))
  · exact NM.allB hQ ((hLm measurable_snd.fst).imp (Measurable.imp (meas_lt measurable_const measurable_snd.fst)
      (Measurable.imp (meas_le measurable_snd.snd measurable_const)
        (Measurable.not (meas_eqC (hpm measurable_snd.snd) (hpm measurable_snd.fst))))))
  · refine NM.all fun n => NM.ex fun c => (hL0 c).and (NM.allB hQ ?_)
    exact (hLm measurable_snd).imp (Measurable.imp (meas_lt measurable_const measurable_snd)
      (meas_le ((hw.comp (hpm measurable_snd)).sub hx').norm measurable_const))
  · refine NM.all fun n => NM.ex fun c => (hL0 c).and (NM.allB hQ ?_)
    exact (hLm measurable_snd).imp (Measurable.imp (meas_lt measurable_const measurable_snd)
      (meas_le measurable_const (hpm measurable_snd).norm))

theorem polCut_null (hW : W.good p U m) {Q : Measure Ray} [IsFiniteMeasure Q] (hQ : StdAe Q)
    (hn : ∀ᵐ γ ∂Q, Nice U γ) (s : ℝ) : NullMeasurableSet {γ | ∃ x, PolCut W U γ s x} Q := by
  classical
  obtain ⟨hWb, -, -, -, -, -, -⟩ := hW
  obtain ⟨L, P, A, hR⟩ := exists_read U
  set V := W.f '' halfDisk W.r with hV
  have hVo : IsOpen V := isOpen_coll hWb
  let w : ℂ → ℂ := V.indicator W.inv
  have hw : Measurable w := ind_meas hVo.measurableSet (continuousOn_winv hWb)
  let xx : Ray → ℝ := fun γ => (limUnder atTop fun n => w (Complex.exp (P (γ, tm U n γ)))).re
  have hxm : Measurable xx := Complex.measurable_re.comp (lim_meas fun n =>
    hw.comp (Complex.measurable_exp.comp (hR.mP.comp (measurable_id.prodMk (measurable_tm U n)))))
  refine (polB_null hQ hVo.measurableSet W.r s hR.mL hR.mP hw hxm).congr ?_
  filter_upwards [hn] with γ h
  have hF := h.fine
  have hI := hR.eL γ h
  have hP := hR.eP γ h
  have hE : ∀ t ∈ Alive U γ, Complex.exp (P (γ, t)) = posAt U γ t := fun t ht => by
    rw [hP t ht]; exact hF.walks.exp_logPath ht (hF.ne_zero ht)
  have ho := isOpen_alive hF.walks
  have hl : ∀ t ∈ Alive U γ, Iic t ⊆ Alive U γ := fun t ht => low_alive ht
  have hne : (Alive U γ).Nonempty := ⟨_, N25_6Fin.endTime_alive 0⟩
  have hNB : (late (Alive U γ)).NeBot := N43_2Fin.neBot_late hne ho
  have hw' : ∀ {z}, z ∈ V → w z = W.inv z := fun hz => indicator_of_mem hz _
  refine propext ⟨?_, ?_⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    have hin : ∀ t ∈ Alive U γ, s ≤ t → posAt U γ t ∈ V := fun t ht hst => by
      rw [← hE t ht]; exact h3 t ((hI t).2 ht) hst
    have hs := (hI s).1 h1
    refine ⟨xx γ, ⟨hs, abs_lt.1 h2, hin, fun t ht hst u hu => ?_, ?_⟩, fun n => ?_⟩
    · have := h4 (t, u) ((hI t).2 ht) hst hu
      rwa [hE t ht, hE u (low_alive ht (hu.trans hst.le))] at this
    · have h9 : Tendsto (fun t => w (Complex.exp (P (γ, t)))) (late (Alive U γ)) (𝓝 (xx γ : ℂ)) := by
        refine (tendsto_late_iff ho hl hne).2 fun n => ?_
        obtain ⟨c, hc, h10⟩ := h5 n
        exact ⟨c, (hI _).1 hc, fun t ht hct => by rw [dist_eq_norm]; exact h10 t ((hI t).2 ht) hct⟩
      refine h9.congr' ?_
      filter_upwards [N25_6Fin.late_mem hs] with t ht
      rw [hE t ht.1, hw' (hin t ht.1 (le_of_lt ht.2))]
    · obtain ⟨c, hc, h7⟩ := h6 n
      exact ⟨c, (hI _).1 hc, fun t ht hct => by rw [← hE t ht]; exact h7 t ((hI t).2 ht) hct⟩
  · rintro ⟨x, C, hinf⟩
    have hs := C.mem
    have hin := C.inn
    have hlim : Tendsto (fun t => w (Complex.exp (P (γ, t)))) (late (Alive U γ)) (𝓝 (x : ℂ)) := by
      refine C.lim.congr' ?_
      filter_upwards [N25_6Fin.late_mem hs] with t ht
      rw [hE t ht.1, hw' (hin t ht.1 (le_of_lt ht.2))]
    have hxx : xx γ = x := by
      have h6 := hlim.comp (late_tm h)
      have h7 : (fun n => w (Complex.exp (P (γ, tm U n γ)))) =
          (fun t => w (Complex.exp (P (γ, t)))) ∘ fun n => Ray.endTime U γ n := by
        funext n; simp only [Function.comp]; rw [tm_eq h]
      show (limUnder atTop fun n => w (Complex.exp (P (γ, tm U n γ)))).re = x
      rw [h7, h6.limUnder_eq, Complex.ofReal_re]
    refine ⟨(hI s).2 hs, by rw [hxx]; exact abs_lt.2 C.hx, fun t ht hst => ?_, fun y hy h1 h2 => ?_, fun n => ?_,
      fun n => ?_⟩
    · have ht := (hI t).1 ht
      rw [hE t ht]; exact hin t ht hst
    · have hy := (hI _).1 hy
      rw [hE _ hy, hE _ (low_alive hy (h2.trans h1.le))]
      exact C.off _ hy h1 _ h2
    · obtain ⟨c, hc, h1⟩ := (tendsto_late_iff ho hl hne).1 hlim n
      exact ⟨c, (hI _).2 hc, fun t ht hct => by
        rw [hxx, ← dist_eq_norm]; exact h1 t ((hI t).1 ht) hct⟩
    · obtain ⟨c, hc, h1⟩ := hinf n
      exact ⟨c, (hI _).2 hc, fun t ht hct => by rw [hE t ((hI t).1 ht)]; exact h1 t ((hI t).1 ht) hct⟩

/-- A landing at infinity has a rational cut. -/
theorem lands_pol {γ : Ray} (h : Nice U γ) (hU : properData U m) (hW : W.good p U m) {j : ℤ} {x : ℝ}
    (hl : W.lands U p γ j x) (hnp : Ray.lands U 0 γ pole) : ∃ s : ℚ, PolCut W U γ s x := by
  obtain ⟨hWb, -, -, -, hbc, hba, -⟩ := hW
  obtain ⟨hx, -, h1, h2⟩ := hl
  have hF := h.fine
  have hne : (Alive U γ).Nonempty := ⟨_, N25_6Fin.endTime_alive 0⟩
  have ho := isOpen_alive hF.walks
  rw [arm_I] at h1 h2
  obtain ⟨c, hc⟩ := hne
  have h6 : ∀ᶠ t in late (Alive U γ), t ∈ Alive U γ ∧ c < t := N25_6Fin.late_mem hc
  have h7 : ∀ᶠ t in late (Alive U γ), posAt U γ t ∈ W.f '' halfDisk W.r := by
    filter_upwards [h2, h6] with t ⟨b1, b2⟩ b3
    have b1 : (Ray.atClock (around U 0) γ t).η t + 0 ∈ _ := b1
    rw [N25_6Fin.around_zero, add_zero] at b1
    exact b1
  obtain ⟨s, C, -⟩ := exists_cut hF hWb hbc hba hU.2.2.1 hx h7 (by
    refine h1.congr' ?_
    filter_upwards [h6] with t ht using arm_pos hF ht.1) (q := fun _ => True) (.of_forall fun _ => trivial)
  refine ⟨s, C, fun n => ?_⟩
  have h3 := N25_6Fin.tendsto_of_lands hnp
  rw [N25_6Fin.around_zero] at h3
  have hcl : IsClosed (pt '' closedBall (0 : ℂ) n) :=
    ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed
  have h4 := h3.eventually (hcl.isOpen_compl.mem_nhds (by rintro ⟨w, -, h⟩; exact OnePoint.coe_ne_infty _ h))
  obtain ⟨d, hd, h5⟩ := (late_iff ho (fun t ht => low_alive ht) ⟨_, C.mem⟩).1 h4
  refine ⟨d, hd, fun t ht hdt => ?_⟩
  by_contra h8
  refine h5 t ht hdt ⟨posAt U γ t, mem_closedBall_zero_iff.2 (not_le.1 h8).le, ?_⟩
  show pt (posAt U γ t) = pt (posAt U γ t + 0)
  rw [add_zero]

/-- **Step 0.** -/
theorem noPole : NoPole := by
  intro p U m W hp hq hU hW
  obtain ⟨hstd, hstdQ, hnice⟩ := max_std hp hq hU
  have hprob := (rec_lawG hp hq hU 0 0).1
  have h1 : ∀ᵐ x ∂maximal p U m, ∀ (n₀ : ℕ) (s : ℚ), (s : ℝ) < Ray.endTime U x.1 n₀ → ¬ ∃ y, PolCut W U x.1 s y := by
    refine ae_all_iff.2 fun n₀ => ae_all_iff.2 fun s => ?_
    exact ae_of_past hp hq hU n₀ s (B := fun γ => ∃ y, PolCut W U γ s y)
      (fun Q _ hQ hn => polCut_null hW hQ hn s) fun κ e R =>
        (fibre_pole hp hq hU hW R).mono fun y hy ⟨x, hx⟩ => hy x hx
  have h2 : ∀ᵐ x ∂maximal p U m, ∀ (s : ℚ) y, ¬ PolCut W U x.1 s y := by
    filter_upwards [h1, (rec_lawG hp hq hU 0 0).2.1] with x hx hF s y hC
    obtain ⟨n₀, hn⟩ := hF.1.walks.level hC.1.mem
    exact hx n₀ s hn ⟨y, hC⟩
  have h4 : ∀ᵐ γ ∂(maximal p U m).map Prod.fst, ∀ (s : ℚ) y, ¬ PolCut W U γ s y :=
    N22_1Fin.ae_map_of_ae' measurable_fst hstd hstdQ h2
  filter_upwards [hnice.and h4] with γ ⟨hn, h3⟩ j x hl hnp
  obtain ⟨s, C⟩ := lands_pol hn hU hW hl hnp
  exact h3 s x C

/-- **Step 2.** -/
theorem overshoot : Overshoot := overshoot_of noPole

end IGBlueprint.Lib.N27_6Fin
