import IGBlueprint.Lib.N13_4FinZer
import IGBlueprint.Lib.N13_4FinBan
import IGBlueprint.Lib.N13_3FinKer

/-!
# Node 13.4: the rest of a stationary path is clear of the marks

`exists_mid`: a path is the attachment of its middle piece to its end segments. `clear_det`: if a path avoids small disks at
the nonzero marks of the profile, and keeps a distance from the real line after its first end segment, then in the chart of
that segment it is clear of all the marks. `hit_small`, `nu_clear`: a stationary path has both properties up to a small
probability.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal Classical

namespace IGBlueprint.Lib.N13_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N13_1Fin IGBlueprint.Lib.N7_2Fin
open IGBlueprint.Lib.N17_2Chart (aff)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

/-- **A path is the attachment of its middle piece.** -/
theorem exists_mid {F A B h₁ h₂ : SphereMap} {a b : Curve} {r₁ r₂ : Side → ℝ → ℝ} {G : Channel} (hG : G.good) {n : ℝ} {e : StubPair}
    (hF : F '' half = G.region) (T : Two F e A B a b h₁ h₂ r₁ r₂) {x : Curve} (hx : G.admitted e n x) :
    ∃ C, Middle C ∧ e.attach (C.map B) = x := by
  obtain ⟨τ, σ, h⟩ := adm hx
  obtain ⟨-, β, hβ, eB⟩ := charts_rel hG hx.2.1 T hF
  refine ⟨(G.betweenStubs e x).map (aff β 0), middle_aff hβ h.m₂, ?_⟩
  have h1 : ((G.betweenStubs e x).map (aff β 0)).map B = x.part σ τ := by
    rw [map_aff_map h.m₂.1.2.2 hβ T.fB.cont, ← h.p₂]
    exact (N17_2Chart.map_congr h.m₂.1.2.2 eB).symm
  rw [h1]
  exact h.cut.attach h.simple

/-- **The rest of a path is clear of the marks**, if the path avoids the nonzero marks and keeps off the real line. -/
theorem clear_det {S : Shp} {κ : ℝ} (hκ : 0 < κ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ h : ℝ, 0 < h ∧ h ≤ 1 ∧ ∃ n₀ : ℝ, ∀ n, n₀ ≤ n → ∀ {A B h₁ h₂ : SphereMap} {a b : Curve} {r₁ r₂ : Side → ℝ → ℝ} {x : Curve},
      Middle x → ∀ T : Two id (takeStubs n x) A B a b h₁ h₂ r₁ r₂, Nr h₁ (176 * Real.exp (-n)) → Ev κ n x →
        (∀ s i, ∀ w ∈ ball ((S.x s i : ℝ) : ℂ) δ, pt w ∉ x.trace) →
        ∀ C, Middle C → (takeStubs n x).attach (C.map B) = x → Clr h (yy b h₂ C) (T.S₁ S) := by
  obtain ⟨η, hη, hη1, H⟩ := zero_clear hκ
  set M : ℝ := 1 + (∑ i, |S.x .left i| + ∑ i, |S.x .right i|) with hM
  have hpos : ∀ s i, |S.x s i| + 1 ≤ M := fun s i => by
    have h : ∀ s, 0 ≤ ∑ i, |S.x s i| := fun s => Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h1 := Finset.single_le_sum (f := fun i => |S.x s i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have hl := h .left
    have hr := h .right
    cases s
    · linarith
    · linarith
  have hM1 : 1 ≤ M := by
    have h : ∀ s, 0 ≤ ∑ i, |S.x s i| := fun s => Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith [h .left, h .right]
  set h : ℝ := min η (δ / (2 * M)) with hh
  have hh0 : 0 < h := lt_min hη (by positivity)
  have hhη : h ≤ η := min_le_left _ _
  have hhδ : h * M ≤ δ / 2 := by
    calc h * M ≤ δ / (2 * M) * M := mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)
      _ = δ / 2 := by field_simp
  refine ⟨h, hh0, hhη.trans hη1.le, max 1 (-Real.log (min 1 δ / 1056)), fun n hn {A B h₁ h₂ a b r₁ r₂ x} hx T hN hE hoff C hC hxC => ?_⟩
  have hn0 : 0 < n := lt_of_lt_of_le one_pos ((le_max_left _ _).trans hn)
  set ρ := Real.exp (-n) with hρ
  have hρ0 : 0 < ρ := Real.exp_pos _
  have hρ1 : 1056 * ρ ≤ min 1 δ := by
    have h1 : ρ ≤ min 1 δ / 1056 := by
      rw [← Real.exp_log (show 0 < min 1 δ / 1056 by positivity)]
      exact Real.exp_le_exp.2 (by linarith [(le_max_right _ _).trans hn])
    rw [le_div_iff₀ (by norm_num)] at h1; linarith
  have hρ2 : 1056 * ρ ≤ 1 := hρ1.trans (min_le_left _ _)
  have hρ3 : 1056 * ρ ≤ δ := hρ1.trans (min_le_right _ _)
  have hadm := N13_3Fin.adm_none hx hn0
  have he := hadm.2.1
  set y := yy b h₂ C with hy
  have hyM : Middle y := yy_mid T.sb T.s₂ hC
  -- the path after the first end segment
  have hya : ∀ p ∈ y.trace, h₁ p ∈ x.trace := fun p hp => by
    have h1 := T.xi_eq hC
    rw [hxC] at h1
    obtain ⟨p1, p2, -, -, -⟩ := T.fA.path hyM
    rw [h1, N7_3Fin.trace_join (by rw [p2, T.A0]), (N7_3Fin.map_facts hyM.1.2.2 T.fA.cont).2.2]
    exact .inr ⟨p, hp, T.hA (hyM.1.2.2 hp)⟩
  have hyb : ∀ z : ℂ, z ≠ 0 → pt z ∈ y.trace → pt z ∈ half := fun z hz hp => by
    rcases N9_3Fin.trace_split _ hp with h1 | h1 | h1
    · exact hyM.2.2 h1
    · rw [hyM.1.1] at h1; exact absurd (OnePoint.coe_injective h1) hz
    · rw [hyM.1.2.1] at h1; exact absurd h1 (OnePoint.coe_ne_infty _)
  intro s i z hz hzy
  have hz : z ∈ ball ((s.sign * r₁ s (|S.posn s i|) : ℝ) : ℂ) (h * |s.sign * r₁ s (|S.posn s i|)|) := by
    have e := x₁_eq T (S := S) s i
    rw [← e]; exact hz
  revert hz
  refine Fin.cases (fun hz => ?_) (fun i hz => ?_) i
  · rw [show S.posn s 0 = 0 from rfl, abs_zero] at hz
    refine H T.sa T.s₁ hN hyM (fun z hz0 hzy w hw hwn => ?_) s z (ball_subset_ball ?_ hz) hzy
    · obtain ⟨τ, σ, hc⟩ := adm hadm
      have hq := hya _ hzy
      rw [hw] at hq
      obtain ⟨v, hv, hvw⟩ := hq
      have hτv : τ ≤ v := by
        by_contra hcon
        push Not at hcon
        have h2 : pt w ∈ (takeStubs n x).1.trace := by
          rw [← hc.cut.e1, N15_1.trace_part x le_rfl hc.cut.t0.le hc.cut.tI.2]
          exact ⟨v, ⟨hv.1, hcon.le⟩, hvw⟩
        have h3 := T.ea
        rw [N1_1.map_id] at h3
        have h4 := T.s₁.chart.1.1.2.2.1.mapsTo (hyb z hz0 hzy)
        rw [hw, h3] at h4
        exact h4.2 h2
      refine hE.far hc.cut.t0.le hτv hv.2 (fun hlow => ?_) hvw hwn
      have h5 : (takeStubs n x).1.finish ∈ atLevel (-n) := he.2.2.2.2.2.2.1
      rw [hc.cut.fin1] at h5
      exact h5.2 hlow
    · exact mul_le_mul_of_nonneg_right hhη (abs_nonneg _)
  · set X := S.x s i with hX
    have hXs : X = s.sign * |X| := by
      have h1 : 0 < s.sign * X := S.mem s i
      have h2 := N13_1Fin.abs_sign_mul s X
      rw [← h2, abs_of_pos h1, ← mul_assoc]
      cases s <;> norm_num [Side.sign]
    rw [show S.posn s i.succ = X from rfl] at hz
    set x₁ : ℝ := s.sign * r₁ s |X| with hx₁
    have h1 := place_near T.s₁ hN s (abs_nonneg X)
    have h2 : |x₁ - X| ≤ 176 * ρ := by
      rw [hx₁]
      nth_rw 2 [hXs]
      rw [← mul_sub, N13_1Fin.abs_sign_mul]; exact h1
    have h3 : |x₁| ≤ |X| + 176 * ρ := by
      have := abs_sub_abs_le_abs_sub x₁ X; linarith
    have h4 : h * |x₁| ≤ δ / 2 := by
      refine (mul_le_mul_of_nonneg_left (h3.trans ?_) hh0.le).trans hhδ
      linarith [hpos s i]
    obtain ⟨w, hw, hwz⟩ := hN z (mem_hbar (hyM.1.2.2 hzy))
    refine hoff s i w ?_ (hw ▸ hya _ hzy)
    rw [mem_ball, dist_eq_norm] at hz ⊢
    have h5 : ‖(x₁ : ℂ) - X‖ ≤ 176 * ρ := by
      rw [← Complex.ofReal_sub, Complex.norm_real]; exact h2
    calc ‖w - X‖ = ‖(w - z) + (z - x₁) + (x₁ - X)‖ := by congr 1; ring
      _ ≤ ‖w - z‖ + ‖z - x₁‖ + ‖(x₁ : ℂ) - X‖ := norm_add₃_le
      _ < δ := by linarith

/-- The path comes into the disk. -/
def Hit (x : ℝ) (δ : ℝ) : Set Curve := {c | ∃ w ∈ ball (x : ℂ) δ, pt w ∈ c.trace}

theorem hit_eq (x δ : ℝ) : Hit x δ = {c | N10_9Fin.Occ c.rep {y | y.1 ∈ pt '' ball (x : ℂ) δ}} := by
  ext c
  constructor
  · rintro ⟨w, hw, u, hu, e⟩
    exact ⟨⟨u, hu⟩, ⟨u, hu⟩, ⟨u, hu⟩, le_rfl, le_rfl, w, hw, (Eq.symm e).trans (N17_2Chart.run_coe c ⟨u, hu⟩)⟩
  · rintro ⟨u, _, _, _, _, w, hw, e⟩
    exact ⟨w, hw, u, u.2, (N17_2Chart.run_coe c u).trans e.symm⟩

theorem measurableSet_hit (x δ : ℝ) : MeasurableSet (Hit x δ) := by
  rw [hit_eq]
  exact N10_9Fin.measurableSet_occ_rep ((OnePoint.isOpenMap_coe _ isOpen_ball).preimage continuous_fst)

/-- **A law on middle paths rarely comes into a small disk at a nonzero real point.** -/
theorem hit_small {ν : Measure Curve} [IsProbabilityMeasure ν] (hm : ∀ᵐ x ∂ν, Middle x) {x : ℝ} (hx : x ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ν (Hit x δ) ≤ ENNReal.ofReal ε := by
  set E : ℕ → Set Curve := fun j => Hit x (1 / ((j : ℝ) + 1)) with hE
  have hanti : Antitone E := fun i j hij c ⟨w, hw, h⟩ => ⟨w, ball_subset_ball (one_div_le_one_div_of_le (by positivity)
    (by have : (i : ℝ) ≤ j := by exact_mod_cast hij
        linarith)) hw, h⟩
  have h1 := tendsto_measure_iInter_atTop (μ := ν) (s := E) (fun j => (measurableSet_hit _ _).nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩
  have h2 : ν (⋂ j, E j) = 0 := by
    refine measure_mono_null (fun c hc => ?_) (ae_iff.1 hm)
    intro hcm
    rw [mem_iInter] at hc
    have hcl : IsClosed (pt ⁻¹' c.trace) :=
      (isCompact_Icc.image (N17_2Window.continuous_run c)).isClosed.preimage OnePoint.continuous_coe
    have h3 : (x : ℂ) ∈ closure (pt ⁻¹' c.trace) := Metric.mem_closure_iff.2 fun ε' hε' => by
      obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε'
      obtain ⟨w, hw, h⟩ := hc j
      exact ⟨w, h, by rw [dist_comm]; exact (mem_ball.1 hw).trans hj⟩
    rw [hcl.closure_eq] at h3
    rcases N9_3Fin.trace_split _ (show pt (x : ℂ) ∈ c.trace from h3) with h4 | h4 | h4
    · exact N7_3Fin.realPt_not_half x (hcm.2.2 h4)
    · rw [hcm.1.1] at h4
      exact hx (Complex.ofReal_eq_zero.1 (OnePoint.coe_injective h4))
    · rw [hcm.1.2.1] at h4; exact OnePoint.coe_ne_infty _ h4
  rw [h2] at h1
  obtain ⟨j, hj⟩ := (h1.eventually (ge_mem_nhds (ENNReal.ofReal_pos.2 hε))).exists
  exact ⟨_, by positivity, hj⟩

end IGBlueprint.Lib.N13_4Fin
