import IGBlueprint.Lib.N79_1FedMrgMet
import IGBlueprint.Lib.N79_1FedMrgTop
import IGBlueprint.Lib.N79_1FedRchAsm

/-!
# `CornerStep` and `HitStep` of node 79.1 without `MergeStep`

`ReachStep'`: `ReachStep` with the additional conclusion that the line has not been at the landing point before the meeting.
`reachStep'_of : FieldStep → CornStep → ReachStep'`: it has the same two parts as `ReachStep`. `cornerStep_of' : ReachStep' → CornerStep` by `merge_off`.
`hitStep_of' : TailStep → FieldStep → CornStep → HitStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N79_1FedMrg

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1FedRch
open IGBlueprint.Lib.N79_1Fed (Lands FirstMeet ReachStep CornerStep TailStep HitStep)
open IGBlueprint.Lib.N25_6Fin (Alive posAt)
open IGBlueprint.Lib.N43_2Fin (ae_fine_half version isProb_law)

/-- **`ReachStep` with a line which is off the landing point before the meeting.** -/
def ReachStep' : Prop := ∀ k : ℝ, flowing k → ∀ b : Steps, b.valid → ∀ z ∈ H, ∀ᵐ G ∂b.law,
  ∀ (v : Passage) (u t x₀ w : ℝ) (e : Side), Lands k b G z v u t x₀ w e → ∀ ρ : ℝ, 0 < ρ →
    ∃ (y : ℚ) (τ r : ℝ), (y : ℝ) - x₀ ∈ e.ray ∧ |(y : ℝ) - x₀| < ρ ∧ (b.word k y 0).ready ∧ FirstMeet (b.line k y 0 G) v u t τ r ∧
      (∀ σ ∈ Ico 0 τ, (b.line k y 0 G).run σ ≠ pt (x₀ : ℂ)) ∧
      ∀ σ ∈ Icc 0 τ, ∃ ζ : ℂ, (b.line k y 0 G).run σ = pt ζ ∧ 0 ≤ ζ.im ∧ ‖ζ - x₀‖ < ρ

theorem ReachStep'.reach (h : ReachStep') : ReachStep := fun k hk b hb z hz => by
  filter_upwards [h k hk b hb z hz] with G g v u t x₀ w e hL ρ hρ
  obtain ⟨y, τ, r, h1, h2, h3, h4, -, h5⟩ := g v u t x₀ w e hL ρ hρ
  exact ⟨y, τ, r, h1, h2, h3, h4, h5⟩

/-- **`CornerStep` from this part alone.** -/
theorem cornerStep_of' (h1 : ReachStep') : CornerStep := by
  intro k hk b hb z hz
  filter_upwards [h1 k hk b hb z hz, merge_off hk hb hz] with G g1 g2
  intro v u t x₀ w c ε a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 ρ hρ
  obtain ⟨e, he⟩ : ∃ e : Side, Lands k b G z v u t x₀ w e := by
    rcases a8 with a8 | a8
    · exact ⟨.left, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩
    · exact ⟨.right, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩
  obtain ⟨y, τ, r, b1, b2, b3, b4, boff, b5⟩ := g1 v u t x₀ w e he (min ρ (ε - |x₀ + c|)) (lt_min hρ (by linarith))
  obtain ⟨a', b', c1, c2, c3, c4⟩ := g2 v u t x₀ w e he y τ r c ε b1 b3 b4 boff fun σ hσ => by
    obtain ⟨ζ, d1, d2, d3⟩ := b5 σ hσ
    refine ⟨ζ, d1, d2, ?_⟩
    have d4 : ζ + c = (ζ - x₀) + ((x₀ + c : ℝ) : ℂ) := by push_cast; ring
    have d5 := norm_add_le (ζ - x₀) ((x₀ + c : ℝ) : ℂ)
    rw [← d4, Complex.norm_real, Real.norm_eq_abs] at d5
    linarith [d3.trans_le (min_le_right _ _)]
  exact ⟨y, a', b', b2.trans_le (min_le_left _ _), b3, c1, c2, c3, c4⟩

/-- `N79_1FedRch.reachStep_of` with the stronger conclusion. Same proof, with `meet_off`. -/
theorem reachStep'_of (hF : FieldStep) (hCo : CornStep) : ReachStep' := by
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
  obtain ⟨h1, τ, r', h2, h2', h3⟩ := meet_off hAc hAo hPc hPH k3 hlv hQ hut hL.cont hL.last hvf s1.le
    (fun a ha hle => by obtain ⟨r, hr, h⟩ := k2 u huI a ha hle; exact ⟨r, hr, h⟩) hu (g7 y y1).1 (g7 y y1).2 y3
  refine ⟨y, τ, r', h1, ?_, y1, h2, h2', fun σ hσ => ?_⟩
  · have h4 : |x₀ - (c₁:ℝ)| = ‖(x₀ : ℂ) - ((c₁:ℝ):ℂ)‖ := by rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have h5 := abs_sub_le (y:ℝ) c₁ x₀
    rw [abs_sub_comm (c₁:ℝ) x₀] at h5
    linarith [min_le_left ρ ‖v.pos u - x₀‖]
  · obtain ⟨ζ, z1, z2⟩ := h3 σ hσ
    exact ⟨ζ, z2, z1.2, (hbox ζ z1).trans_le (min_le_left _ _)⟩

/-- **`HitStep` from the parts, without `MergeStep`.** -/
theorem hitStep_of' (h1 : TailStep) (h2 : FieldStep) (h3 : CornStep) : HitStep :=
  IGBlueprint.Lib.N79_1Fed.hitStep_of h1 (cornerStep_of' (reachStep'_of h2 h3))

end IGBlueprint.Lib.N79_1FedMrg
