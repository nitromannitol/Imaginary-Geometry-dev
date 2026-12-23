import IGBlueprint.Lib.N79_1ForTx2
import IGBlueprint.Lib.N79_1ForPlr
import IGBlueprint.Lib.N79_1FofRay
import IGBlueprint.Lib.N79_1DiskCharts
import IGBlueprint.Lib.N79_1FstGen

/-!
# Node 79.1, second line: what the rays read of the chart and of the field

`Moves f Z φ`: the rays of the field `φ` move with the chart `f` of the punctured disc, on every piece of it, for the seeds `Z` (the text of `ForeChartStep`).
It reads `f` on the punctured disc only, and `φ` on the discs off 0. The same holds for `seedPts` and `Clause`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Fch

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1FollowedTransfer IGBlueprint.Lib.N79_1ChartClause IGBlueprint.Lib.N79_1RadialRay
open IGBlueprint.Lib.N79_1For (seedPts)
open IGBlueprint.Lib.N79_1ForP (ofFun_on)

/-- The rays of `φ` from `Z` move with the chart `f`, on every rational piece. -/
def Moves (q s : ℝ) (f : ℂ → ℂ) (Z : ℕ → ℂ) (φ : DiskField) : Prop :=
  ∀ (R : ℕ) (c0 : ℂ) (r0 : ℚ) (ℓ1 ℓ2 : ℂ → ℂ), 0 < R → ratPoint c0 →
    closedBall c0 r0 ⊆ D \ {0} → (∀ u ∈ closedBall c0 (r0 : ℝ), ‖f u‖ < R) →
    DifferentiableOn ℂ ℓ1 (ball c0 r0) → DifferentiableOn ℂ ℓ2 (ball c0 r0) →
    (∀ u ∈ ball c0 (r0 : ℝ), Complex.exp (ℓ1 u) = u / (f u / (R : ℂ))) →
    (∀ u ∈ ball c0 (r0 : ℝ), deriv (fun x => f x / (R : ℂ)) u = Complex.exp (-(ℓ2 u))) →
    ∀ φ' : DiskField,
      (∀ (c : ℂ) (η : ℝ), ball c η ⊆ ball c0 r0 → restrictField (win (ball c η)) φ =
        pullAdd (win (ball c η)) (fun x => f x / (R : ℂ)) (fun u => chi q * (ℓ2 u).im - s * (ℓ1 u).im) φ') →
      ChartsIn q s (fun x => f x / (R : ℂ)) (fun u => -(ℓ2 u).im) Z (ball c0 r0) φ'

/-- Two fields agree on the discs off 0. -/
def Off (φ φ₂ : DiskField) : Prop := ∀ (c : ℂ) (η : ℝ), ball c η ⊆ D \ {0} → restrictField (win (ball c η)) φ = restrictField (win (ball c η)) φ₂

theorem Off.symm {φ φ₂ : DiskField} (h : Off φ φ₂) : Off φ₂ φ := fun c η hc => (h c η hc).symm

theorem pts (c : ℂ) (η : ℝ) : points (win (ball c η)) = ball c η := isOpen_ball.interior_eq

/-- One change of a ray reads the chart on the closed window. -/
theorem chartAt_map {k s : ℝ} {G G' : ℂ → ℂ} {a0 : ℂ → ℝ} {z c c' : ℂ} {δ η ε δ' η' ε' β β' : ℚ} {φ' : DiskField}
    (h : EqOn G G' (closedBall c ε)) (hc : ChartAt k s G a0 z c c' δ η ε δ' η' ε' β β' φ') : ChartAt k s G' a0 z c c' δ η ε δ' η' ε' β β' φ' := by
  intro a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 φ hφ
  have hδε : ball c (δ : ℝ) ⊆ ball c ε := ball_subset_ball (a1.trans a2).le
  have hηε : ball c (η : ℝ) ⊆ ball c ε := ball_subset_ball a2.le
  have hb : EqOn G G' (ball c ε) := h.mono ball_subset_closedBall
  have hz : G z = G' z := hb (hδε a3)
  have hd : ∀ u ∈ ball c (ε : ℝ), deriv G' u = deriv G u := fun u hu =>
    (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hu) hb.symm).deriv_eq
  have hφ2 : restrictField (win (ball c η)) φ = pullAdd (win (ball c η)) G (correction k s β β' G a0) φ' := by
    rw [hφ]
    refine N14_1.pullAdd_congrOn (fun u hu => ?_) (fun u hu => ?_) φ'
    · rw [pts] at hu; exact (hb (hηε hu)).symm
    · rw [pts] at hu; simp only [correction, hb (hηε hu)]
  obtain ⟨R, hR, hRm, e1, σ, hσ, e2⟩ := hc a1 a2 a3 a4 a5 (by rw [hz]; exact a6) a7 (a8.congr hb) (a9.congr hb.symm) (fun u hu => by rw [hb hu]; exact a10 u hu)
    (by rw [(hb.mono hδε).image_eq]; exact a11) ⟨a12.1, fun u hu => by rw [← hd u hu]; exact a12.2 u hu⟩ a13 (fun u hu => by rw [hb hu]; exact a14 u hu) φ hφ2
  refine ⟨R, hR, hRm, e1, σ, hσ, ?_⟩
  rw [← hz, e2]
  refine ofFun_on fun u hu => ?_
  have hin : σ * u ∈ unitInterval := ⟨mul_nonneg hσ.1.le hu.1, (mul_le_mul hσ.2 hu.2 hu.1 zero_le_one).trans_eq (one_mul 1)⟩
  exact congrArg pt (h (hRm hin))

/-- **`Moves` reads the chart on the punctured disc and the field off 0.** -/
theorem Moves.congr {q s : ℝ} {f f' : ℂ → ℂ} {Z : ℕ → ℂ} {φ φ₂ : DiskField} (h : Moves q s f Z φ) (hf : EqOn f f' (D \ {0})) (hφ : Off φ φ₂) :
    Moves q s f' Z φ₂ := by
  intro R c0 r0 ℓ1 ℓ2 hR hc0 hcl hbd hd1 hd2 e1 e2 φ' hrel
  have hU : ball c0 (r0 : ℝ) ⊆ D \ {0} := ball_subset_closedBall.trans hcl
  have hG : EqOn (fun x => f x / (R : ℂ)) (fun x => f' x / (R : ℂ)) (D \ {0}) := fun u hu => by simp only [hf hu]
  have hch := h R c0 r0 ℓ1 ℓ2 hR hc0 hcl (fun u hu => by rw [hf (hcl hu)]; exact hbd u hu) hd1 hd2 (fun u hu => by rw [hf (hU hu)]; exact e1 u hu)
    (fun u hu => by
      rw [← e2 u hu]
      exact (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hu) (hG.mono hU)).deriv_eq) φ' (fun c η hc => by
      rw [hφ c η (hc.trans hU), hrel c η hc]
      refine N14_1.pullAdd_congrOn (fun u hu => ?_) (fun _ _ => rfl) φ'
      rw [pts] at hu
      exact (hG (hU (hc hu))).symm)
  intro n c c' δ η ε δ' η' ε' β β' hc hc' hB
  by_cases hε : (0 : ℝ) < ε
  · refine chartAt_map (hG.mono ?_) (hch n c c' δ η ε δ' η' ε' β β' hc hc' hB)
    rw [← closure_ball c hε.ne']
    exact (closure_mono hB).trans (closure_ball_subset_closedBall.trans hcl)
  · intro a1 a2 a3
    exact absurd ((pos_of_mem_ball a3).trans (a1.trans a2)) hε

/-- The seeds read the chart on the punctured disc. -/
theorem seedPts_congr {f f' : ℂ → ℂ} (hf : EqOn f f' (D \ {0})) (hi : InjOn f (D \ {0})) (w : ℕ → ℂ) : seedPts f w = seedPts f' w := by
  funext n
  unfold seedPts
  rw [← hf.image_eq]
  split_ifs with h
  · obtain ⟨u, hu, e⟩ := h
    rw [← e, hi.leftInvOn_invFunOn hu, hf hu, (hi.congr hf).leftInvOn_invFunOn hu]
  · rfl

/-- The clause reads the field off 0. -/
theorem clause_off {k s : ℝ} {Ω : Set ℂ} (hΩ : Ω ⊆ D \ {0}) {Z : ℕ → ℂ} {W : Angle} {φ φ₂ : DiskField} (hφ : Off φ φ₂) {t : ℝ≥0}
    (h : Clause k s Ω Z W φ t) : Clause k s Ω Z W φ₂ t := by
  intro N hN e he
  obtain ⟨n, c, δ, η, ε, β, a, b, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h N hN e he
  refine ⟨n, c, δ, η, ε, β, a, b, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, ?_⟩
  have hsub : ball c (ε : ℝ) ⊆ D \ {0} := fun x hx => hΩ (h4 hx).2
  have hV : win (ball c (ε : ℝ)) ≤ dWin := interior_mono (hsub.trans sdiff_subset)
  rwa [← N79_1Fof.ray_congr hV (by exact_mod_cast h3) (pts c ε).superset h12 (hφ c ε hsub)]

/-- A pull back reads the field on a window which contains the image. -/
theorem pull_through {B V : Window} {g : ℂ → ℂ} {h : ℂ → ℝ} (hV : V ≤ dWin) (hd : DifferentiableOn ℂ g (points B)) (hi : InjOn g (points B))
    (hm : MapsTo g (points B) (points V)) (hh : ContinuousOn h (points B)) (φ : DiskField) :
    pullAdd B g h (restrictField V φ) = pullAdd B g h φ := by
  rw [← N27_1.Q025.Items.Transfer.pullAdd_restrict hV φ,
    N4_6FieldCompose.pullAdd_comp differentiableOn_id (injOn_id _) (fun w hw => hV hw) continuousOn_const hd hi hm hh φ]
  exact N14_1.pullAdd_congrOn (fun _ _ => rfl) (fun w _ => by simp) φ

/-- **The turned fields of two fields which agree on the punctured disc agree off 0.** -/
theorem turn_off {φ φ₂ : DiskField} (h : restrictField punctured φ = restrictField punctured φ₂) (c a : ℝ) :
    Off (pullAdd dWin (fun u => cis c * u) (fun _ => a) φ) (pullAdd dWin (fun u => cis c * u) (fun _ => a) φ₂) := by
  have hc0 : cis c ≠ 0 := Complex.exp_ne_zero _
  have key : ∀ (x : ℂ) (η : ℝ), ball x η ⊆ D \ {0} → ∀ ψ : DiskField, restrictField (win (ball x η)) (pullAdd dWin (fun u => cis c * u) (fun _ => a) ψ) =
      pullAdd (win (ball x η)) (fun u => cis c * u) (fun _ => a) (restrictField punctured ψ) := by
    intro x η hx ψ
    have hle : win (ball x η) ≤ dWin := interior_mono (hx.trans sdiff_subset)
    obtain ⟨b1, b2⟩ := N36_2Fin.Rad.bij_turn c
    have hm : MapsTo (fun u => cis c * u) (points (win (ball x η))) (points punctured) := fun u hu => by
      rw [pts] at hu
      rw [PlaneTurn.points_punctured]
      have h1 := N36_2Fin.Rad.turn_mem c (hx hu).1
      exact ⟨h1, mul_ne_zero hc0 (hx hu).2⟩
    rw [pull_through (interior_mono sdiff_subset) (b1.mono hle) (b2.injOn.mono hle) hm continuousOn_const,
      ← N27_1.Q025.Items.Transfer.pullAdd_restrict hle, N4_6FieldCompose.pullAdd_comp b1 b2.injOn b2.mapsTo continuousOn_const differentiableOn_id (injOn_id _)
      (fun w hw => hle hw) continuousOn_const ψ]
    exact N14_1.pullAdd_congrOn (fun _ _ => rfl) (fun w _ => by simp) ψ
  intro x η hx
  rw [key x η hx, key x η hx, h]

end IGBlueprint.Lib.N79_1Fch
