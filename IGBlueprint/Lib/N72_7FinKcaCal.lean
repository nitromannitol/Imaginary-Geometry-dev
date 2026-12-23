import IGBlueprint.Lib.N72_7FinFcaCal
import IGBlueprint.Lib.N72_7FinFnrLoc

/-!
# Node 72.7, `CarryP`: the calibration

`line_cal`: `R` comes to the line at the time `κ` and then runs on the line to the left. Its image under `Φ` is the piece of `B` with the clock `σ`. On the line the secants of `R`
are `π` and those of `B` are the turn of the chart and `π`: so the turn between the two is the turn of the chart, also just before `κ`. (`Fca.foot_cal` without a target.)
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N72_7Fin.Kca

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_5Fin (SecantLift Calibrated chord_sec)
open IGBlueprint.Lib.N47_2FinLaw (ar0 ar0_argOf ar0_neg argMul)
open IGBlueprint.Lib.N72_7Fin.Fnr (Bl Dl)
open QuantumZipper (H Hbar)

/-- **The calibration.** -/
theorem line_cal {R B : Curve} (hR : R.Simple) (hRh : halfChord R) (hB : B.Simple) {Φ : SphereMap} {a : ℂ → ℝ} {κ η : ℝ} (hη : 0 < η)
    (hI : Icc (κ - η) (κ + η) ⊆ Ioo 0 1) {σ : ℝ → ℝ} (s1 : ContinuousOn σ (Icc (κ - η) (κ + η))) (s2 : StrictMonoOn σ (Icc (κ - η) (κ + η)))
    (s3 : ∀ t ∈ Icc (κ - η) (κ + η), σ t ∈ Ioo (0 : ℝ) 1 ∧ B.run (σ t) = Φ (R.run t))
    {α : ℝ → ℝ → ℝ} (hα : SecantLift B α) {A : ℂ × ℂ → ℝ} {ρ b₀ : ℝ} (hd : ∀ z ∈ H, A (z, z) = a z) (hAc : ContinuousOn A (Dl b₀ ρ))
    (hA : ∀ z ∈ Dl b₀ ρ, z.1 ≠ z.2 → ArgOf (A z) ((localCoord Φ z.2 - localCoord Φ z.1) / (z.2 - z.1)))
    (hlap : ∀ y₁ y₂ : ℝ, y₂ < y₁ → y₁ ≤ b₀ → b₀ - ρ < y₂ → ∀ t₁ ∈ Ioo (0 : ℝ) 1, ∀ t₂ ∈ Ioo (0 : ℝ) 1, B.run t₁ = Φ (realPt y₁) → B.run t₂ = Φ (realPt y₂) →
      α t₁ t₂ = A (y₁, y₂) + π)
    (up : ∀ t ∈ Ico (κ - η) κ, value (R.run t) ∈ H) (low : ∀ t ∈ Icc κ (κ + η), ∃ y : ℝ, value (R.run t) = y)
    (dec : ∀ o ∈ Icc κ (κ + η), ∀ o' ∈ Icc κ (κ + η), o < o' → (value (R.run o')).re < (value (R.run o)).re) (hz0 : value (R.run κ) = b₀)
    (near : ∀ t ∈ Icc (κ - η) (κ + η), ‖value (R.run t) - (b₀ : ℝ)‖ < ρ) :
    Calibrated Φ a B R (Ioo (σ (κ - η)) (σ (κ + η))) (Ioo (κ - η) (κ + η)) := by
  have hp := Real.pi_pos
  obtain ⟨β, hβ, -⟩ := chord_sec hR hRh
  set Z : ℝ → ℂ := fun t => value (R.run t) with hZ
  have inI : ∀ t ∈ Icc (κ - η) (κ + η), t ∈ Ico (0 : ℝ) 1 := fun t ht => Ioo_subset_Ico_self (hI ht)
  have eR : ∀ t ∈ Icc (κ - η) (κ + η), R.run t = pt (Z t) := fun t ht => (N17_2Chart.pt_value (chord_fin hR hRh (inI t ht))).symm
  have Zc : ContinuousOn Z (Icc (κ - η) (κ + η)) := fun t ht =>
    ((WindSwap.continuousAt_value (chord_fin hR hRh (inI t ht))).comp (N17_2Window.continuous_run R).continuousAt).continuousWithinAt
  have Zi : ∀ t ∈ Icc (κ - η) (κ + η), 0 ≤ (Z t).im := fun t ht => chord_up hR hRh (inI t ht)
  have Zinj : ∀ o ∈ Icc (κ - η) (κ + η), ∀ o' ∈ Icc (κ - η) (κ + η), o < o' → Z o ≠ Z o' := fun o ho o' ho' hlt e =>
    hlt.ne (hR (Ico_subset_Icc_self (inI o ho)) (Ico_subset_Icc_self (inI o' ho')) (by rw [eR o ho, eR o' ho', e]))
  have Br : ∀ t ∈ Icc (κ - η) (κ + η), value (B.run (σ t)) = localCoord Φ (Z t) := fun t ht => by rw [(s3 t ht).2, eR t ht]; rfl
  set T : Set (ℝ × ℝ) := {q | κ - η < q.1 ∧ q.1 < q.2 ∧ q.2 < κ + η} with hT
  have T1 : ∀ q ∈ T, q.1 ∈ Icc (κ - η) (κ + η) := fun q hq => ⟨hq.1.le, (hq.2.1.trans hq.2.2).le⟩
  have T2 : ∀ q ∈ T, q.2 ∈ Icc (κ - η) (κ + η) := fun q hq => ⟨(hq.1.trans hq.2.1).le, hq.2.2.le⟩
  have Tc : IsPreconnected T := by
    refine Convex.isPreconnected fun q hq q' hq' c c' hc hc' hcc => ?_
    have hlt : ∀ {u u' v v' : ℝ}, u < v → u' < v' → c * u + c' * u' < c * v + c' * v' := fun {u u' v v'} h1 h2 => by
      rcases hc.eq_or_lt with h0 | h0
      · have : c' = 1 := by linarith
        rw [← h0, this]; linarith
      · nlinarith [mul_lt_mul_of_pos_left h1 h0, mul_le_mul_of_nonneg_left h2.le hc']
    refine ⟨?_, hlt hq.2.1 hq'.2.1, ?_⟩
    · have := hlt hq.1 hq'.1
      calc κ - η = c * (κ - η) + c' * (κ - η) := by rw [← add_mul, hcc, one_mul]
        _ < _ := this
    · have := hlt hq.2.2 hq'.2.2
      calc _ < c * (κ + η) + c' * (κ + η) := this
        _ = κ + η := by rw [← add_mul, hcc, one_mul]
  have mΔ : ∀ q ∈ T, (Z q.1, Z q.2) ∈ Dl b₀ ρ := fun q hq =>
    ⟨⟨Zi _ (T1 q hq), near _ (T1 q hq)⟩, ⟨Zi _ (T2 q hq), near _ (T2 q hq)⟩, Or.inl (Zinj _ (T1 q hq) _ (T2 q hq) hq.2.1)⟩
  have sdR : ∀ q ∈ T, q ∈ secantDomain (Ico (0 : ℝ) 1) := fun q hq => ⟨inI _ (T1 q hq), inI _ (T2 q hq), hq.2.1⟩
  have sdB : ∀ q ∈ T, (σ q.1, σ q.2) ∈ secantDomain (Ico (0 : ℝ) 1) := fun q hq =>
    ⟨Ioo_subset_Ico_self (s3 _ (T1 q hq)).1, Ioo_subset_Ico_self (s3 _ (T2 q hq)).1, s2 (T1 q hq) (T2 q hq) hq.2.1⟩
  have cG : ContinuousOn (fun q : ℝ × ℝ => A (Z q.1, Z q.2)) T := hAc.comp ((Zc.comp continuousOn_fst T1).prodMk (Zc.comp continuousOn_snd T2)) mΔ
  have cα : ContinuousOn (fun q : ℝ × ℝ => α (σ q.1) (σ q.2)) T := hα.1.1.comp ((s1.comp continuousOn_fst T1).prodMk (s1.comp continuousOn_snd T2)) sdB
  -- the image of a secant
  have arg : ∀ q ∈ T, ArgOf (A (Z q.1, Z q.2) + β q.1 q.2) (value (B.run (σ q.2)) - value (B.run (σ q.1))) := fun q hq => by
    have hne := Zinj _ (T1 q hq) _ (T2 q hq) hq.2.1
    have g1 := hA _ (mΔ q hq) hne
    have g2 : ArgOf (β q.1 q.2) (Z q.2 - Z q.1) := hβ.1.2 _ (sdR q hq)
    have g5 := argMul g1 g2
    dsimp only at g5
    rw [div_mul_cancel₀ _ (sub_ne_zero.2 hne.symm)] at g5
    rw [Br _ (T1 q hq), Br _ (T2 q hq)]; exact g5
  have mκ : κ ∈ Icc (κ - η) (κ + η) := ⟨by linarith, by linarith⟩
  -- on the line
  have start : α (σ κ) (σ (κ + η / 2)) = A (Z κ, Z (κ + η / 2)) + β κ (κ + η / 2) := by
    have hq : ((κ, κ + η / 2) : ℝ × ℝ) ∈ T := ⟨by linarith, by linarith, by linarith⟩
    have m2 : κ + η / 2 ∈ Icc κ (κ + η) := ⟨by linarith, by linarith⟩
    have m1 : κ ∈ Icc κ (κ + η) := ⟨le_rfl, by linarith⟩
    obtain ⟨y₂, e2⟩ := low _ m2
    have hy : y₂ < b₀ := by have := dec _ m1 _ m2 (by linarith); rwa [hz0, e2, Complex.ofReal_re, Complex.ofReal_re] at this
    have e1' : Z κ = b₀ := hz0
    have e2' : Z (κ + η / 2) = y₂ := e2
    have bπ : β κ (κ + η / 2) = π := by
      have g1 := real_sec hR hRh hβ (hI mκ) (by rw [hz0]; simp) (κ + η / 2) ⟨by linarith, (hI (T2 _ hq)).2⟩
      have g2 : ArgOf (β κ (κ + η / 2)) (Z (κ + η / 2) - Z κ) := hβ.1.2 _ (sdR _ hq)
      have g3 : ArgOf π (Z (κ + η / 2) - Z κ) := by
        have hlt : y₂ - b₀ < 0 := by linarith
        have g4 := ar0_argOf (w := ((y₂ - b₀ : ℝ) : ℂ)) (by exact_mod_cast hlt.ne)
        rw [ar0_neg hlt] at g4
        rw [e1', e2']; push_cast at g4; exact g4
      exact N62_8Fin.argOf_pi g2 g3 (by rw [abs_lt]; constructor <;> linarith [g1.1, g1.2])
    have b3 : b₀ - ρ < y₂ := by
      have h3 := near _ (T2 _ hq)
      dsimp only at h3
      rw [e2, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt] at h3
      linarith [h3.1]
    have g5 := hlap b₀ y₂ hy le_rfl b3 _ (s3 κ mκ).1 _ (s3 _ (T2 _ hq)).1 (by rw [(s3 κ mκ).2, eR κ mκ, e1']; rfl) (by rw [(s3 _ (T2 _ hq)).2, eR _ (T2 _ hq), e2']; rfl)
    rw [g5, bπ, e1', e2']
  have key : ∀ q ∈ T, α (σ q.1) (σ q.2) = A (Z q.1, Z q.2) + β q.1 q.2 := fun q hq =>
    N5_3LiftBase.arg_lifts_eqOn Tc (f := fun q : ℝ × ℝ => value (B.run (σ q.2)) - value (B.run (σ q.1))) (a := fun q => α (σ q.1) (σ q.2))
      (b := fun q => A (Z q.1, Z q.2) + β q.1 q.2) cα (cG.add (hβ.1.1.mono sdR)) (fun q hq => hα.1.2 _ (sdB q hq)) arg (z₀ := (κ, κ + η / 2))
      ⟨by linarith, by linarith, by linarith⟩ start hq
  -- just before
  set v := κ - η / 2 with hv
  have mv' : v ∈ Icc (κ - η) (κ + η) := ⟨by linarith, by linarith⟩
  have hvH : Z v ∈ H := up v ⟨by linarith, by linarith⟩
  have cd : ContinuousAt A (Z v, Z v) := by
    refine hAc.continuousAt ?_
    have oB : IsOpen (H ∩ ball ((b₀ : ℝ) : ℂ) ρ) := N59_2Fin.isOpen_uh.inter isOpen_ball
    have hB : Z v ∈ H ∩ ball ((b₀ : ℝ) : ℂ) ρ := ⟨hvH, by rw [mem_ball, dist_eq_norm]; exact near v mv'⟩
    refine mem_of_superset ((oB.prod oB).mem_nhds ⟨hB, hB⟩) fun y hy => ?_
    have g1 : 0 < y.1.im := hy.1.1
    have g2 : 0 < y.2.im := hy.2.1
    exact ⟨⟨g1.le, by have := hy.1.2; rwa [mem_ball, dist_eq_norm] at this⟩, ⟨g2.le, by have := hy.2.2; rwa [mem_ball, dist_eq_norm] at this⟩, Or.inr g1⟩
  have hκv : σ v ∈ Ioo (σ (κ - η)) (σ (κ + η)) := ⟨s2 ⟨le_rfl, by linarith⟩ mv' (by linarith), s2 mv' ⟨by linarith, le_rfl⟩ (by linarith)⟩
  refine ⟨α, β, hα, hβ, σ v, hκv, v, ⟨by linarith, by linarith⟩, (s3 v mv').2.symm, fun ε hε => ?_⟩
  obtain ⟨δ₁, d1, h1⟩ := Metric.continuousAt_iff.1 cd (ε / 2) (half_pos hε)
  obtain ⟨δ₂, d2, h2⟩ := Metric.continuousAt_iff.1 (Zc.continuousAt (Icc_mem_nhds (show κ - η < v by linarith) (show v < κ + η by linarith))) δ₁ d1
  obtain ⟨hv0, hv1⟩ := (s3 v mv').1
  set δ := min (min δ₁ δ₂) (min (η / 2) (min (σ v) (1 - σ v))) with hδ
  have e1 : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have e2 : δ ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
  have e3 : δ ≤ η / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have e4 : δ ≤ σ v := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have e5 : δ ≤ 1 - σ v := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨δ, lt_min (lt_min d1 d2) (lt_min (half_pos hη) (lt_min hv0 (by linarith))), fun s hs s' hs' o ho o' ho' q1 q2 z hz hzv => ?_⟩
  have ho2 : o' ∈ Ioo (v - δ) (v + δ) := ⟨ho.1.trans ho'.1, ho'.2⟩
  have hs2 : s' ∈ Ioo (σ v - δ) (σ v + δ) := ⟨hs.1.trans hs'.1, hs'.2⟩
  have hq : ((o, o') : ℝ × ℝ) ∈ T := ⟨show κ - η < o by linarith [ho.1], ho'.1, show o' < κ + η by linarith [ho'.2]⟩
  have same : ∀ {s o}, s ∈ Ioo (σ v - δ) (σ v + δ) → o ∈ Icc (κ - η) (κ + η) → Φ (R.run o) = B.run s → s = σ o := fun {s o} h3 h4 h5 =>
    hB ⟨by linarith [h3.1], by linarith [h3.2]⟩ (Ioo_subset_Icc_self (s3 o h4).1) (h5.symm.trans (s3 o h4).2.symm)
  have cl : ∀ {o}, o ∈ Ioo (v - δ) (v + δ) → dist (Z o) (Z v) < δ₁ := fun {o} h3 => h2 (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [h3.1, h3.2])
  have g1 := key _ hq
  dsimp only at g1
  rw [same hs (T1 _ hq) q1, same hs2 (T2 _ hq) q2, g1]
  have g2 := h1 (x := (Z o, Z o')) (by rw [Prod.dist_eq]; exact max_lt (cl ho) (cl ho2))
  have hzd : dist z (Z v) < δ₁ := by rw [dist_eq_norm]; exact lt_of_lt_of_le hzv e1
  have g3 := h1 (x := (z, z)) (by rw [Prod.dist_eq]; exact max_lt hzd hzd)
  rw [Real.dist_eq, abs_lt] at g2 g3
  rw [hd z hz] at g3
  rw [abs_lt]; constructor <;> linarith [g2.1, g2.2, g3.1, g3.2]

end IGBlueprint.Lib.N72_7Fin.Kca
