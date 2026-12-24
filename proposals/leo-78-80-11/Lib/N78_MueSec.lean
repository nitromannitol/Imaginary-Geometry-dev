import IGBlueprint.Lib.N78_MueFit

/-!
# Node 78.1, `pair_agree_boundary`: the turn read from the secants of the lower lift

`HeldTurn` has no turn for a chamber which is cut off from the outer edge by the lower lift and has no arc of the bank (TEXT CHANGE): a held path may touch
the bank twice at the same place, after one and after two turns. `SecantTurn`: the argument of the divided differences of the chart along the positive side is
`logSecants` of the lower lift. `sec_low`: the secants of the lower piece, extended, are those of the lower line of the frame.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N78_Mue

open IGBlueprint IGBlueprint.E3 N29_1 N29_2 N29_5Fin N79_1RulHld N79_1RulWal
open IGBlueprint.Lib.N79_1Cross (ext)

/-- The argument `τ` of the derivative of the chart is the value on the diagonal of an argument `T` of the divided differences, and on the positive side `T` is
the argument of the secants of the lifted path `B`. -/
def SecantTurn (I : AnnularCut) (B : Curve) (D : Chamber) (τ : ℂ → ℝ) : Prop :=
  Lift QuantumZipper.H (localCoord D.chart) τ ∧ ∃ T : ℂ → ℂ → ℝ, PairLift (closure QuantumZipper.H) (localCoord D.chart) T ∧
    (∀ z ∈ QuantumZipper.H, Tendsto (T z) (𝓝[≠] z) (𝓝 (τ z))) ∧
      ∀ x y : ℝ, 0 < x → x < y → ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, D.chart (realPt x) = B.run s → D.chart (realPt y) = B.run t →
        logSecants univ (I.extendedLine B).pos s t = T x y

/-- **The corrected turn of a chamber**: the third alternative is new. A chamber which the lower lift cuts off from the outer edge and which has no arc of the
bank (the held path touches the bank twice at one place) reads its turn from the secants of the lower lift. -/
def HeldTurn' (I : AnnularCut) (B C : Curve) (D : Chamber) (τ : ℂ → ℝ) : Prop :=
  ChartTurn I B C D τ ∨ (¬ SideReached I B C D ∧ PocketTurn I D τ) ∨
    (¬ SideReached I B C D ∧ (¬ ∃ x : ℝ, x ≠ 0 ∧ ∀ᶠ ξ in 𝓝 x, D.chart (realPt ξ) ∈ I.base) ∧ SecantTurn I B D τ)

variable {B : Curve} {F Fh : ℝ → ℂ} {T T₁ M Y h h₀ : ℝ}

/-- The time on the lower line of a point of the curve. -/
theorem low_time (hF : Side1 F T M Y) (hR : N79_1RulHld.Reads B F M) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ u ≤ T, F u = value (B.run s) ∧ B.run s = pt (value (B.run s)) ∧ (value (B.run s)).re ∈ Icc 0 M := by
  have h1 : B.run s ∈ B.trace := ⟨s, hs, rfl⟩
  obtain ⟨z, hz⟩ := exists_pt (fun h => hR.pole (h ▸ h1) : B.run s ≠ pole)
  have e : value (B.run s) = z := by rw [hz]; rfl
  rw [hz] at h1
  obtain ⟨⟨u, hu⟩, h2⟩ := (hR.mem z).1 h1
  refine ⟨u, ?_, by rw [e, hu], by rw [e, hz], by rwa [e]⟩
  by_contra h3
  have := hF.re_right (not_le.1 h3).le
  rw [hu] at this; linarith [h2.2, not_le.1 h3]

/-- The lower piece is a crossing curve. -/
theorem arm_low (hF : Side1 F T M Y) (hl : ∀ t ≤ 0, F t = (t : ℂ) + (h₀ : ℂ) * Complex.I) (hT : 0 < T) (hM : 0 < M) (hR : N79_1RulHld.Reads B F M)
    (hB : B.Simple) (h0 : B.start = pt ((h₀ : ℂ) * Complex.I)) : Arm B h₀ M Y := by
  have inv : ∀ t, Function.invFun F (F t) = t := Function.leftInverse_invFun hF.proper.inj
  set θ : ℝ → ℝ := fun s => Function.invFun F (value (B.run s)) with hθ
  have run : ∀ s ∈ Icc (0 : ℝ) 1, θ s ≤ T ∧ F (θ s) = value (B.run s) := fun s hs => by
    obtain ⟨u, hu, e, -⟩ := low_time hF hR hs
    have : θ s = u := by simp only [hθ]; rw [← e, inv]
    rw [this]; exact ⟨hu, e⟩
  have fin : ∀ s ∈ Icc (0 : ℝ) 1, B.run s = pt (value (B.run s)) := fun s hs => by obtain ⟨u, -, -, e, -⟩ := low_time hF hR hs; exact e
  have hv : ContinuousOn (fun s => value (B.run s)) (Icc 0 1) := by
    refine pt_emb.isInducing.continuousOn_iff.2 (ContinuousOn.congr (f := B.run) ?_ fun s hs => (fin s hs).symm)
    rw [N79_1Cross.run_eq]; exact (B.rep.continuous.comp continuous_projIcc).continuousOn
  have hc : ContinuousOn θ (Icc 0 1) := (continuousOn_time hF.proper).comp hv fun s hs => ⟨θ s, (run s hs).2⟩
  have hi : InjOn θ (Icc 0 1) := fun s hs t ht e => hB hs ht (by rw [fin s hs, fin t ht, ← (run s hs).2, ← (run t ht).2, e])
  have z0 : θ 0 = 0 := by
    have : value (B.run 0) = F 0 := by rw [show B.run 0 = _ from h0, hl 0 le_rfl]; simp [value, pt]
    simp only [hθ]; rw [this, inv]
  have FT : F T = (M : ℂ) + (Y : ℂ) * Complex.I := by rw [hF.right T le_rfl]; simp
  obtain ⟨s₁, hs₁, e₁⟩ : pt (F T) ∈ B.trace := (hR.mem _).2 ⟨⟨T, rfl⟩, by rw [FT]; simpa using hM.le⟩
  have t1 : θ s₁ = T := by simp only [hθ]; rw [e₁]; exact inv T
  have one : s₁ = 1 := by
    rcases hc.strictMonoOn_of_injOn_Icc' zero_le_one hi with hm | hm
    · by_contra h1
      have h2 := hm hs₁ (right_mem_Icc.2 zero_le_one) (lt_of_le_of_ne hs₁.2 h1)
      linarith [(run 1 (right_mem_Icc.2 zero_le_one)).1]
    · have h2 := hm.antitoneOn (left_mem_Icc.2 zero_le_one) hs₁ hs₁.1
      rw [t1, z0] at h2; exact absurd h2 (not_le.2 hT)
  refine ⟨hB, h0, ?_, hR.pole, fun t ht => ?_, fun t ht ht' => ?_, hM⟩
  · show B.run 1 = _; rw [← one, e₁, FT]
  · obtain ⟨u, -, -, -, e⟩ := low_time hF hR ht; exact e
  · refine (hi ht hs₁ ?_).trans one
    rw [t1]
    refine le_antisymm (run t ht).1 (not_lt.1 fun h1 => ?_)
    have := hF.re _ h1
    rw [(run t ht).2, ht'] at this; exact lt_irrefl _ this

/-- **The secants of the lower piece are those of the lower line.** -/
theorem sec_low (P : Arm B h₀ M Y) (hF : Side1 F T M Y) (hl : ∀ t ≤ 0, F t = (t : ℂ) + (h₀ : ℂ) * Complex.I)
    (hR : N79_1RulHld.Reads B F M) (X : N79_1RulWal.Fin F Fh T T₁ M Y h) {s t u v : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (huv : u < v)
    (e : B.run s = pt (Fh u)) (e' : B.run t = pt (Fh v)) : s < t ∧ logSecants univ (ext B) s t = logSecants univ Fh u v := by
  have inv : ∀ t, Function.invFun F (F t) = t := Function.leftInverse_invFun hF.proper.inj
  have hr : range (ext B) ⊆ range F := by
    rintro _ ⟨r, rfl⟩
    rcases le_total r 0 with h1 | h1
    · exact ⟨r, by rw [P.ext_left h1, hl r h1]⟩
    rcases le_total r 1 with h2 | h2
    · obtain ⟨u, -, e, -⟩ := low_time hF hR ⟨h1, h2⟩
      exact ⟨u, by rw [e, Arm.ext_mid ⟨h1, h2⟩]⟩
    · refine ⟨T + (r - 1), ?_⟩
      rw [P.ext_right h2, hF.right _ (by linarith)]; push_cast; ring
  set φ : ℝ → ℝ := fun r => Function.invFun F (ext B r) with hφ
  have heq : ∀ r, ext B r = F (φ r) := fun r => (Function.invFun_eq (hr ⟨r, rfl⟩)).symm
  have hc : Continuous φ := (continuousOn_time hF.proper).comp_continuous P.proper.cont fun r => hr ⟨r, rfl⟩
  have hi : Function.Injective φ := fun a b h1 => P.proper.inj (by rw [heq a, heq b]; exact congrArg F h1)
  have neg : ∀ r ≤ 0, φ r = r := fun r hr' => by simp only [hφ]; rw [P.ext_left hr', ← hl r hr', inv]
  have hm : StrictMono φ := (hc.strictMono_of_inj hi).resolve_right fun ha => by
    have := ha (show (-1 : ℝ) < 0 by norm_num)
    rw [neg _ le_rfl, neg _ (by norm_num)] at this; norm_num at this
  have hle : ∀ r ∈ Icc (0 : ℝ) 1, φ r ≤ T := fun r hr' => by
    obtain ⟨u, hu, e, -⟩ := low_time hF hR hr'
    have : φ r = u := by simp only [hφ]; rw [Arm.ext_mid hr', ← e, inv]
    rwa [this]
  have val : ∀ r ∈ Icc (0 : ℝ) 1, ∀ w, B.run r = pt (Fh w) → φ r = w := fun r hr' w hw => by
    refine X.proper.inj ?_
    rw [X.early _ (hle r hr'), ← heq, Arm.ext_mid hr', hw]; rfl
  have es := val s hs u e
  have et := val t ht v e'
  have hst : s < t := hm.lt_iff_lt.1 (by rwa [es, et])
  refine ⟨hst, sec_meet P.proper X.proper hst huv ?_ ?_ fun r hrs w hw h1 => ?_⟩
  · rw [heq, es, X.early _ (es ▸ hle s hs)]
  · rw [heq, et, X.early _ (et ▸ hle t ht)]
  · have h2 : φ r ≤ φ s := hm.monotone hrs
    rw [heq, ← X.early _ (h2.trans (hle s hs))] at h1
    have h3 := X.proper.inj h1
    rw [es] at h2; linarith

end IGBlueprint.Lib.N78_Mue
