import IGBlueprint.Lib.N79_1FedRchMea
import IGBlueprint.Lib.N79_1CovPai
import IGBlueprint.Lib.N79_1CloEdg
import IGBlueprint.Lib.N43_2FinAsm
import IGBlueprint.Lib.N8_1FinChn

/-!
# `ReachStep` of node 79.1 from its two parts

`reachStep_of : FieldStep → CornStep → ReachStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N79_1FedRch

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N79_1Fed (Lands ReachStep)
open IGBlueprint.Lib.N25_6Fin (Alive posAt)
open IGBlueprint.Lib.N43_2Fin (ae_fine_half version isProb_law)

variable {k : ℝ} {b : Steps} {z : ℂ}

/-- The coordinates of the ray are continuous. -/
theorem ae_cont (hk : flowing k) (hb : b.valid) (hz : z ∈ H) : ∀ᵐ G ∂b.law, ∀ n, halfRay k 0 b z G n ∈ N20_0.planeCont := by
  have hs := N43_1Fin.sample_proper (h := id) N43_1Fin.half_greenian.2.1 (version (θ := 0) hk hb hz).2
  have hE := N43_1Fin.exitLaws_around hk N43_1Fin.half_greenian.1 N43_1Fin.half_greenian.2.1 N43_1Fin.half_greenian.2.2.1
    (N25_6Fin.mean_spec hb).1 hz (0 * (Seed.flow k 0 0).σ)
  filter_upwards [N25_1Fin.rg_proper hE hs] with G hG n
  obtain ⟨h1, h2, h3⟩ := (hG.adm n).good
  exact ⟨⟨h1, h2⟩, h3⟩

/-- The ends of the lines. -/
theorem ae_ends (hk : flowing k) (hb : b.valid) : ∀ᵐ G ∂b.law, ∀ y : ℚ, (b.word k y 0).ready → (b.line k y 0 G).run 0 = pt ((y:ℝ):ℂ) ∧
    (b.line k y 0 G).run 1 ∉ half := by
  refine ae_all_iff.2 fun y => ?_
  by_cases hy : (b.word k y 0).ready
  swap
  · exact Eventually.of_forall fun _ h => absurd h hy
  obtain ⟨_, _, -, h1⟩ := N79_1Cov.line_facts hk hb hy
  filter_upwards [h1, N79Edges.ae_start_trace hk.1 hb y 0] with G ⟨_, _, _, a2, _⟩ h2 _
  refine ⟨h2.1, ?_⟩
  rcases a2 with a2 | ⟨x, a2, -⟩
  · rw [a2]; exact N17_2Comp.pole_not_mem_half
  · rw [a2]; exact (N4_5B.realPt_mem_frontier x).2

/-- A chart of a corner is near the corner near the origin. -/
theorem corn_near {Ψ : ℂ → ℂ} {α : ℂ → ℝ} {r x₀ : ℝ} {e : Side} (hC : Corn Ψ α r x₀ e) {η : ℝ} (hη : 0 < η) : ∃ ε > 0, ε < r ∧
    ∀ ζ ∈ closure (halfDisk ε), ‖Ψ ζ - x₀‖ < η ∧ 0 ≤ (Ψ ζ).im ∧ (ζ ≠ 0 → Ψ ζ ≠ x₀) := by
  have hr : 0 < r := two_pos.trans hC.two
  have h0 : (0:ℂ) ∈ closure (halfDisk r) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    refine ⟨((min ε r / 2 : ℝ) : ℂ) * Complex.I, ⟨?_, ?_⟩, ?_⟩
    · show 0 < (((min ε r / 2 : ℝ) : ℂ) * Complex.I).im
      simp [hε, hr]
    · rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith [min_le_right ε r]
    · rw [dist_zero_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith [min_le_left ε r]
  obtain ⟨ε, hε, h1⟩ := Metric.continuousWithinAt_iff.1 (hC.cont 0 h0) η hη
  have hsub : ∀ ε' : ℝ, 0 < ε' → ε' ≤ r → closure (halfDisk ε') ⊆ closure (halfDisk r) := fun ε' _ h => closure_mono fun ζ hζ => ⟨hζ.1, ball_subset_ball h hζ.2⟩
  have hm : 0 < min ε r / 2 := by positivity
  have hmr : min ε r / 2 < r := by linarith [min_le_right ε r]
  refine ⟨min ε r / 2, hm, hmr, fun ζ hζ => ?_⟩
  have h2 := hsub _ hm hmr.le hζ
  have h3 : ‖ζ‖ ≤ min ε r / 2 := by
    have := closure_mono (show halfDisk (min ε r / 2) ⊆ ball 0 (min ε r / 2) from fun _ h => h.2) hζ
    exact mem_closedBall_zero_iff.1 (closure_ball_subset_closedBall this)
  refine ⟨?_, ?_, fun h4 h5 => h4 (hC.inj h2 h0 (h5.trans hC.zero.symm))⟩
  · have := h1 h2 (by rw [dist_zero_right]; linarith [min_le_left ε r])
    rwa [hC.zero, dist_eq_norm] at this
  · have h4 : Ψ ζ ∈ closure H := closure_mono hC.up.image_subset (hC.cont.image_closure ⟨ζ, h2, rfl⟩)
    have h5 : closure H ⊆ {ζ : ℂ | 0 ≤ ζ.im} := closure_minimal (fun ζ (h : 0 < ζ.im) => h.le) (isClosed_le continuous_const Complex.continuous_im)
    exact h5 h4

theorem reachStep_of (hF : FieldStep) (hCo : CornStep) : ReachStep := by
  intro k hk b hb z hz
  have hP := isProb_law hk hb
  have s2 : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  obtain ⟨κ, hκ, hF⟩ := hF k hk b hb z hz
  obtain ⟨T, hT, hCo⟩ := hCo k hk b hb
  have hev : ∀ᵐ G ∂b.law, ∀ (e : Side) (c₁ ρ₁ s₀ : ℚ), (∀ᵐ h ∂κ (halfRay k 0 b z G), (halfRay k 0 b z G, h) ∈ Evn k b z e c₁ ρ₁ s₀) →
      (halfRay k 0 b z G, G) ∈ Evn k b z e c₁ ρ₁ s₀ := by
    refine ae_all_iff.2 fun e => ae_all_iff.2 fun c₁ => ae_all_iff.2 fun ρ₁ => ae_all_iff.2 fun s₀ => ?_
    exact N8_1Fin.ae_of_given_on hκ (R := {γ | ∀ᵐ h ∂κ γ, (γ, h) ∈ Evn k b z e c₁ ρ₁ s₀}) (measurableSet_evn hk b z e c₁ ρ₁ s₀) fun _ h => h
  filter_upwards [hF, hev, ae_of_ae_map hκ.1 hκ.2.2.2.1, ae_kernel hκ hT, ae_fine_half (θ := 0) hk hb hz, ae_cont hk hb hz, ae_ends hk hb]
    with G g1 g2 g3 g4 g5 g6 g7
  intro v u t x₀ w e hL ρ hρ
  obtain ⟨Ψ, α, r, hC, hlaw, harc⟩ := g1 v u t x₀ w e hL
  set γ := halfRay k 0 b z G with hγ
  -- the ray
  set A : Set ℝ := Alive (around hWin z) γ with hA
  set P : ℝ → ℂ := fun s => posAt (around hWin z) γ s + z with hPd
  have hAc : A.OrdConnected := N25_6Fin.ordConnected_alive
  have hPc : ContinuousOn P A := ((N28_2Fin.Fine.isPath (U := hWin) (z := z) (p := .flow k 0 0) (θ := 0) (j := 0) g5).cont).congr fun s hs => (g5.pos_eq hs).symm
  have hPH : MapsTo P A H := fun s hs => N25_6Fin.mem_around_hWin.1 (g5.walks.pos_mem hs)
  obtain ⟨⟨f, f1, f2, f3⟩, -⟩ := hL.along
  have hvf : ∀ r ∈ Ico u t, f r ∈ A ∧ v.pos r = P (f r) := fun r hr => ⟨(f3 r hr).1, (f3 r hr).2.trans rfl⟩
  have hx0H : (x₀ : ℂ) ∉ H := fun h => lt_irrefl (0:ℝ) (by have h' : 0 < (x₀ : ℂ).im := h; rwa [Complex.ofReal_im] at h')
  have hut := hL.lt
  have huI : u ∈ Ico u t := ⟨le_rfl, hut⟩
  have hvl : Tendsto v.pos (𝓝[<] t) (𝓝 (x₀ : ℂ)) := by
    rw [← hL.last]
    exact (hL.cont t ⟨hut.le, le_rfl⟩).mono_left (nhdsWithin_le_iff.2 (mem_of_superset (Ioo_mem_nhdsLT hut) Ioo_subset_Icc_self))
  obtain ⟨k1, k2, k3, -⟩ := N79_1FedWgt.late_clock hAc hPc hPH hx0H hut hvl f1 f2 hvf
  have hAo : ∀ a ∈ A, ∃ a' ∈ A, a < a' := fun a ha => by
    obtain ⟨r, hr, h⟩ := k1 a ha
    exact ⟨_, (hvf r hr).1, h⟩
  have hlv : ∀ r : ℚ, lvz z γ r ↔ (r : ℝ) ∈ A := fun r => by
    show (∃ n, (r:ℝ) ≤ N25_6.tailEndVersion (around hWin z) γ n) ↔ _
    rw [N25_6.tailEndVersion_eq g6]; rfl
  have hQ : ∀ r : ℚ, lvz z γ r → ptz z γ r = P r := fun r hr => N25_6.tailPointVersion_eq g6 ((hlv r).1 hr)
  -- the constants
  have hvu : v.pos u ≠ x₀ := fun h => hx0H (by rw [← h, (hvf u huI).2]; exact hPH (hvf u huI).1)
  set ρ' := min ρ ‖v.pos u - x₀‖ with hρ'
  have hρ0 : 0 < ρ' := lt_min hρ (norm_pos_iff.2 (sub_ne_zero.2 hvu))
  obtain ⟨c₁, c1, c2⟩ := exists_rat_btwn (show x₀ < x₀ + ρ' / 4 by linarith)
  obtain ⟨ρ₁, r1, r2⟩ := exists_rat_btwn (show ρ' / 4 < ρ' / 2 by linarith)
  have hcx : ‖(x₀ : ℂ) - ((c₁:ℝ):ℂ)‖ < ρ' / 4 := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]; constructor <;> linarith
  have hbox : ∀ ζ ∈ box c₁ ρ₁, ‖ζ - x₀‖ < ρ' := fun ζ hζ => by
    have h1 : ‖ζ - ((c₁:ℝ):ℂ)‖ ≤ ρ₁ := by rw [← dist_eq_norm]; exact hζ.1
    have h2 := norm_sub_le_norm_sub_add_norm_sub ζ ((c₁:ℝ):ℂ) (x₀:ℂ)
    rw [norm_sub_rev ((c₁:ℝ):ℂ) (x₀:ℂ)] at h2
    linarith
  have hu : v.pos u ∉ box c₁ ρ₁ := fun h => absurd (hbox _ h) (not_lt.2 (min_le_right _ _))
  obtain ⟨a₁, ha₁, hfa⟩ := hAo _ (hvf u huI).1
  obtain ⟨s₀, s1, s3⟩ := exists_rat_btwn hfa
  have hs₀ : (s₀:ℝ) ∈ A := hAc.out (hvf u huI).1 ha₁ ⟨s1.le, s3.le⟩
  obtain ⟨r₀, hr₀, hfr⟩ := k1 _ hs₀
  -- the early part of the arc is off the corner
  obtain ⟨η, hη, hηv⟩ : ∃ η > 0, ∀ r ∈ Icc u r₀, η ≤ ‖v.pos r - x₀‖ := by
    have h1 : ContinuousOn (fun r => ‖v.pos r - x₀‖) (Icc u r₀) :=
      ((hL.cont.mono (Icc_subset_Icc_right hr₀.2.le)).sub continuousOn_const).norm
    obtain ⟨m, hm, h2⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hr₀.1) h1
    have h3 : m ∈ Ico u t := ⟨hm.1, hm.2.trans_lt hr₀.2⟩
    exact ⟨_, norm_pos_iff.2 (sub_ne_zero.2 fun h => hx0H (by rw [← h, (hvf m h3).2]; exact hPH (hvf m h3).1)), fun r hr => h2 hr⟩
  have hmar : 0 < (ρ₁:ℝ) - ‖(x₀ : ℂ) - ((c₁:ℝ):ℂ)‖ := by linarith
  obtain ⟨ε, hε, hεr, hnear⟩ := corn_near hC (lt_min hη hmar)
  have hin : ∀ ζ ∈ closure (halfDisk ε), Ψ ζ ∈ box c₁ ρ₁ := fun ζ hζ => by
    obtain ⟨h1, h2, -⟩ := hnear ζ hζ
    refine ⟨?_, h2⟩
    rw [mem_closedBall, dist_eq_norm]
    have := norm_sub_le_norm_sub_add_norm_sub (Ψ ζ) (x₀:ℂ) ((c₁:ℝ):ℂ)
    linarith [min_le_right η ((ρ₁:ℝ) - ‖(x₀ : ℂ) - ((c₁:ℝ):ℂ)‖)]
  -- the event under the conditional law
  have hE : (γ, G) ∈ Evn k b z e c₁ ρ₁ s₀ := by
    refine g2 e c₁ ρ₁ s₀ ?_
    filter_upwards [hCo Ψ α r x₀ w e hC hL.data hL.range (κ γ) g3 g4 hlaw] with h hh
    obtain ⟨y, y1, y2, y3, s, hs, ⟨a, ha, haε, hsa⟩, hbef⟩ := hh (min ε ((ρ₁:ℝ) - ‖(x₀ : ℂ) - ((c₁:ℝ):ℂ)‖)) (lt_min hε hmar)
    have hcl : ∀ ζ ∈ closure (halfDisk (min ε ((ρ₁:ℝ) - ‖(x₀ : ℂ) - ((c₁:ℝ):ℂ)‖))), ζ ∈ closure (halfDisk ε) :=
      closure_mono fun ζ hζ => ⟨hζ.1, ball_subset_ball (min_le_left _ _) hζ.2⟩
    refine ⟨y, y3, ?_, ?_⟩
    · have h1 : |x₀ - (c₁:ℝ)| = ‖(x₀ : ℂ) - ((c₁:ℝ):ℂ)‖ := by rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have h2 := abs_sub_le (y:ℝ) x₀ c₁
      linarith [y2.trans_le (min_le_right _ _)]
    · have haε' := haε.trans_le (min_le_left _ _)
      obtain ⟨r', hr', hr'e⟩ := harc ⟨(a:ℂ), ⟨a, ⟨ha, haε'.trans hεr⟩, rfl⟩, rfl⟩
      have haC : (a:ℂ) ∈ closure (halfDisk ε) := by
        have h1 : (a:ℂ) ∈ ball (0:ℂ) ε := by rw [mem_ball_zero_iff, Complex.norm_real]; exact haε'
        have h2 := isOpen_ball.inter_closure ⟨h1, N27_1Fin.real_closure_H a⟩
        rwa [inter_comm] at h2
      have hrr : r₀ < r' := by
        by_contra hn
        have h1 := hηv r' ⟨hr'.1.le, not_lt.1 hn⟩
        rw [hr'e] at h1
        exact absurd ((hnear _ haC).1.trans_le (min_le_left _ _)) (not_lt.2 h1)
      have hr'I : r' ∈ Ico u t := ⟨hr'.1.le, hr'.2⟩
      refine hit_of_gets hAc hAo hPc k3 hlv hQ y1 (hvf r' hr'I).1 (hfr.trans (f1 hr₀ hr'I hrr)) hs ?_ (fun σ hσ => ?_)
        ⟨f u, (hvf u huI).1, f1 huI hr'I hr'.1⟩
      · rw [hsa, ← hr'e, (hvf r' hr'I).2]
      · obtain ⟨ζ, z1, z2, z3⟩ := hbef σ hσ
        exact ⟨Ψ ζ, hin ζ (hcl ζ z1), (hnear ζ (hcl ζ z1)).2.2 z2, z3⟩
  -- the meeting
  obtain ⟨y, y1, y2, y3⟩ := hE
  obtain ⟨h1, τ, r', h2, h3⟩ := meet_of_hit hAc hAo hPc hPH k3 hlv hQ hut hL.cont hL.last hvf s1.le
    (fun a ha hle => by obtain ⟨r, hr, h⟩ := k2 u huI a ha hle; exact ⟨r, hr, h⟩) hu (g7 y y1).1 (g7 y y1).2 y3
  refine ⟨y, τ, r', h1, ?_, y1, h2, fun σ hσ => ?_⟩
  · have h4 : |x₀ - (c₁:ℝ)| = ‖(x₀ : ℂ) - ((c₁:ℝ):ℂ)‖ := by rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have h5 := abs_sub_le (y:ℝ) c₁ x₀
    rw [abs_sub_comm (c₁:ℝ) x₀] at h5
    linarith [min_le_left ρ ‖v.pos u - x₀‖]
  · obtain ⟨ζ, z1, z2⟩ := h3 σ hσ
    exact ⟨ζ, z2, z1.2, (hbox ζ z1).trans_le (min_le_left _ _)⟩

end IGBlueprint.Lib.N79_1FedRch
