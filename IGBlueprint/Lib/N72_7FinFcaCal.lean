import IGBlueprint.Lib.N72_7FinFcaChr
import IGBlueprint.Lib.N72_7FinCrtAsm
import IGBlueprint.Lib.N47_2FinLawEsc

/-!
# Node 72.7, `CarryStepH`: the calibration

`foot_cal`: `R` comes to the line beyond `-m` at the time `κ` and then runs on the line. Its image under `Φ ∘ mv m x₀` is the piece of `B` with the clock `σ`. On the line the secants
of `B` are known (`hlap`), those of `R` are `π`. So the turn between the two is the turn of the chart, also just before `κ`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N72_7Fin.Fca

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_5Fin (SecantLift Calibrated chord_sec)
open IGBlueprint.Lib.N47_2FinLaw (ar0 ar0_argOf ar0_mem ar0_cont ar0_neg ar0_eq_arg argMul argDiv)
open IGBlueprint.Lib.N44_2Fin (psi psi_val psi_real psi_inj H_ne')
open QuantumZipper (H Hbar)

variable {m x₀ : ℝ}

theorem mc_sub {z w : ℂ} (hz : z ≠ -m) (hw : w ≠ -m) : mc m x₀ w - mc m x₀ z = ((m * m : ℝ) : ℂ) * (w - z) / ((z + m) * (w + m)) := by
  have h1 : z + m ≠ 0 := fun e => hz (by linear_combination e)
  have h2 : w + m ≠ 0 := fun e => hw (by linear_combination e)
  have h1' : (m : ℂ) + z ≠ 0 := by rwa [add_comm]
  have h2' : (m : ℂ) + w ≠ 0 := by rwa [add_comm]
  rw [mc, mc, psi_val hz, psi_val hw]
  push_cast
  field_simp
  ring

/-- **The calibration at the foot.** -/
theorem foot_cal {R B : Curve} (hR : R.Simple) (hRh : halfChord R) (hB : B.Simple) {Φ : SphereMap} {a : ℂ → ℝ} (hm : 0 < m) {κ η : ℝ} (hη : 0 < η)
    (hI : Icc (κ - η) (κ + η) ⊆ Ioo 0 1) {σ : ℝ → ℝ} (s1 : ContinuousOn σ (Icc (κ - η) (κ + η))) (s2 : StrictMonoOn σ (Icc (κ - η) (κ + η)))
    (s3 : ∀ t ∈ Icc (κ - η) (κ + η), σ t ∈ Ioo (0 : ℝ) 1 ∧ B.run (σ t) = (Φ ∘ mv m x₀) (R.run t))
    {α : ℝ → ℝ → ℝ} (hα : SecantLift B α) {A : ℂ × ℂ → ℝ} {ρ b₀ : ℝ} (hd : ∀ z ∈ H, A (z, z) = a z)
    (hAc : ContinuousOn A {z : ℂ × ℂ | z.1 ∈ {z : ℂ | 0 ≤ z.im ∧ ‖z - (b₀ : ℝ)‖ < ρ} ∧ z.2 ∈ {z : ℂ | 0 ≤ z.im ∧ ‖z - (b₀ : ℝ)‖ < ρ} ∧ (z.1 ≠ z.2 ∨ 0 < z.1.im)})
    (hA : ∀ z ∈ {z : ℂ × ℂ | z.1 ∈ {z : ℂ | 0 ≤ z.im ∧ ‖z - (b₀ : ℝ)‖ < ρ} ∧ z.2 ∈ {z : ℂ | 0 ≤ z.im ∧ ‖z - (b₀ : ℝ)‖ < ρ} ∧ (z.1 ≠ z.2 ∨ 0 < z.1.im)},
      z.1 ≠ z.2 → ArgOf (A z) ((localCoord Φ z.2 - localCoord Φ z.1) / (z.2 - z.1)))
    (hlap : ∀ y₁ y₂ : ℝ, y₂ < y₁ → y₁ ≤ b₀ → b₀ - ρ < y₂ → ∀ t₁ ∈ Ioo (0 : ℝ) 1, ∀ t₂ ∈ Ioo (0 : ℝ) 1, B.run t₁ = Φ (realPt y₁) → B.run t₂ = Φ (realPt y₂) →
      α t₁ t₂ = A (y₁, y₂) - π)
    (up : ∀ t ∈ Ico (κ - η) κ, value (R.run t) ∈ H) (low : ∀ t ∈ Icc κ (κ + η), ∃ y : ℝ, y < -m ∧ value (R.run t) = y)
    (dec : ∀ o ∈ Icc κ (κ + η), ∀ o' ∈ Icc κ (κ + η), o < o' → (value (R.run o')).re < (value (R.run o)).re) (hz0 : mc m x₀ (value (R.run κ)) = b₀)
    (near : ∀ t ∈ Icc (κ - η) (κ + η), ‖mc m x₀ (value (R.run t)) - (b₀ : ℝ)‖ < ρ) :
    Calibrated (Φ ∘ mv m x₀) (fun z => a (mc m x₀ z) + targetArgument m z) B R (Ioo (σ (κ - η)) (σ (κ + η))) (Ioo (κ - η) (κ + η)) := by
  have hp := Real.pi_pos
  obtain ⟨β, hβ, -⟩ := chord_sec hR hRh
  set Δ : Set (ℂ × ℂ) := {z | z.1 ∈ {z : ℂ | 0 ≤ z.im ∧ ‖z - (b₀ : ℝ)‖ < ρ} ∧ z.2 ∈ {z : ℂ | 0 ≤ z.im ∧ ‖z - (b₀ : ℝ)‖ < ρ} ∧ (z.1 ≠ z.2 ∨ 0 < z.1.im)} with hΔ
  set Z : ℝ → ℂ := fun t => value (R.run t) with hZ
  have inI : ∀ t ∈ Icc (κ - η) (κ + η), t ∈ Ico (0 : ℝ) 1 := fun t ht => Ioo_subset_Ico_self (hI ht)
  have eR : ∀ t ∈ Icc (κ - η) (κ + η), R.run t = pt (Z t) := fun t ht => (N17_2Chart.pt_value (chord_fin hR hRh (inI t ht))).symm
  have Zc : ContinuousOn Z (Icc (κ - η) (κ + η)) := fun t ht =>
    ((WindSwap.continuousAt_value (chord_fin hR hRh (inI t ht))).comp (N17_2Window.continuous_run R).continuousAt).continuousWithinAt
  have Zi : ∀ t ∈ Icc (κ - η) (κ + η), 0 ≤ (Z t).im := fun t ht => chord_up hR hRh (inI t ht)
  have Zn : ∀ t ∈ Icc (κ - η) (κ + η), Z t ≠ -m := fun t ht => by
    rcases lt_or_ge t κ with h | h
    · exact H_ne' (up t ⟨ht.1, h⟩)
    · obtain ⟨y, h1, h2⟩ := low t ⟨h, ht.2⟩
      show value (R.run t) ≠ _
      rw [h2]; intro e
      have : y = -m := by exact_mod_cast e
      exact h1.ne this
  have Zinj : ∀ o ∈ Icc (κ - η) (κ + η), ∀ o' ∈ Icc (κ - η) (κ + η), o < o' → Z o ≠ Z o' := fun o ho o' ho' hlt e =>
    hlt.ne (hR (Ico_subset_Icc_self (inI o ho)) (Ico_subset_Icc_self (inI o' ho')) (by rw [eR o ho, eR o' ho', e]))
  have Cc : ∀ z : ℂ, z ≠ -m → ContinuousAt (mc m x₀) z := fun z hz => (N44_2Fin.psi_deriv hz).continuousAt.add continuousAt_const
  have Mc : ContinuousOn (fun t => mc m x₀ (Z t)) (Icc (κ - η) (κ + η)) := fun t ht => (Cc _ (Zn t ht)).comp_continuousWithinAt (Zc t ht)
  have Cr : ∀ y : ℝ, y ≠ -m → mc m x₀ y = ((m * y / (m + y) + x₀ : ℝ) : ℂ) := fun y hy => by rw [mc, psi_real hy]; push_cast; rfl
  have Mi : ∀ t ∈ Icc (κ - η) (κ + η), 0 ≤ (mc m x₀ (Z t)).im := fun t ht => by
    rcases lt_or_ge t κ with h | h
    · exact (mc_H hm.ne' (up t ⟨ht.1, h⟩)).le
    · obtain ⟨y, h1, h2⟩ := low t ⟨h, ht.2⟩
      show 0 ≤ (mc m x₀ (value (R.run t))).im
      rw [h2, Cr y h1.ne, Complex.ofReal_im]
  have sh : ∀ z : ℂ, z ≠ -m → z + m ≠ 0 := fun z hz e => hz (by linear_combination e)
  have si : ∀ z : ℂ, 0 ≤ z.im → 0 ≤ (z + m).im := fun z hz => by rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact hz
  -- the turn of the chart
  set G : ℂ × ℂ → ℝ := fun q => A (mc m x₀ q.1, mc m x₀ q.2) - (ar0 (q.1 + m) + ar0 (q.2 + m)) with hG
  have Br : ∀ t ∈ Icc (κ - η) (κ + η), value (B.run (σ t)) = localCoord Φ (mc m x₀ (Z t)) := fun t ht => by
    rw [(s3 t ht).2, eR t ht]
    show value (Φ (mv m x₀ (pt (Z t)))) = value (Φ (pt _))
    rw [mv_pt (Zn t ht)]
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
  have mne : ∀ q ∈ T, mc m x₀ (Z q.1) ≠ mc m x₀ (Z q.2) := fun q hq e =>
    Zinj _ (T1 q hq) _ (T2 q hq) hq.2.1 (psi_inj hm.ne' (Zn _ (T1 q hq)) (Zn _ (T2 q hq)) (add_right_cancel e))
  have mΔ : ∀ q ∈ T, (mc m x₀ (Z q.1), mc m x₀ (Z q.2)) ∈ Δ := fun q hq => ⟨⟨Mi _ (T1 q hq), near _ (T1 q hq)⟩, ⟨Mi _ (T2 q hq), near _ (T2 q hq)⟩, Or.inl (mne q hq)⟩
  have sdR : ∀ q ∈ T, q ∈ secantDomain (Ico (0 : ℝ) 1) := fun q hq => ⟨inI _ (T1 q hq), inI _ (T2 q hq), hq.2.1⟩
  have sdB : ∀ q ∈ T, (σ q.1, σ q.2) ∈ secantDomain (Ico (0 : ℝ) 1) := fun q hq =>
    ⟨Ioo_subset_Ico_self (s3 _ (T1 q hq)).1, Ioo_subset_Ico_self (s3 _ (T2 q hq)).1, s2 (T1 q hq) (T2 q hq) hq.2.1⟩
  have p1 : ContinuousOn (fun q : ℝ × ℝ => Z q.1) T := Zc.comp continuousOn_fst T1
  have p2 : ContinuousOn (fun q : ℝ × ℝ => Z q.2) T := Zc.comp continuousOn_snd T2
  have a1 : ContinuousOn (fun q : ℝ × ℝ => ar0 (Z q.1 + m)) T := fun q hq =>
    ContinuousAt.comp_continuousWithinAt (g := ar0) (ar0_cont (si _ (Zi _ (T1 q hq))) (sh _ (Zn _ (T1 q hq)))) ((p1 q hq).add continuousWithinAt_const)
  have a2 : ContinuousOn (fun q : ℝ × ℝ => ar0 (Z q.2 + m)) T := fun q hq =>
    ContinuousAt.comp_continuousWithinAt (g := ar0) (ar0_cont (si _ (Zi _ (T2 q hq))) (sh _ (Zn _ (T2 q hq)))) ((p2 q hq).add continuousWithinAt_const)
  have cG : ContinuousOn (fun q : ℝ × ℝ => G (Z q.1, Z q.2)) T :=
    (hAc.comp ((Mc.comp continuousOn_fst T1).prodMk (Mc.comp continuousOn_snd T2)) mΔ).sub (a1.add a2)
  have cα : ContinuousOn (fun q : ℝ × ℝ => α (σ q.1) (σ q.2)) T := hα.1.1.comp ((s1.comp continuousOn_fst T1).prodMk (s1.comp continuousOn_snd T2)) sdB
  -- the image of a secant
  have arg : ∀ q ∈ T, ArgOf (G (Z q.1, Z q.2) + β q.1 q.2) (value (B.run (σ q.2)) - value (B.run (σ q.1))) := fun q hq => by
    have g1 := hA _ (mΔ q hq) (mne q hq)
    have g2 : ArgOf (β q.1 q.2) (Z q.2 - Z q.1) := hβ.1.2 _ (sdR q hq)
    have g3 := argMul (ar0_argOf (sh _ (Zn _ (T1 q hq)))) (ar0_argOf (sh _ (Zn _ (T2 q hq))))
    have g4 := argDiv (argMul (N4_5X.argOf_pos (mul_pos hm hm)) g2) g3
    rw [← mc_sub (x₀ := x₀) (Zn _ (T1 q hq)) (Zn _ (T2 q hq))] at g4
    have g5 := argMul g1 g4
    have hne : mc m x₀ (Z q.2) - mc m x₀ (Z q.1) ≠ 0 := sub_ne_zero.2 (mne q hq).symm
    rw [div_mul_cancel₀ _ hne] at g5
    rw [Br _ (T1 q hq), Br _ (T2 q hq)]
    convert g5 using 1
    show A _ - _ + _ = A _ + _
    ring
  have mκ : κ ∈ Icc (κ - η) (κ + η) := ⟨by linarith, by linarith⟩
  -- on the line
  have start : α (σ κ) (σ (κ + η / 2)) = G (Z κ, Z (κ + η / 2)) + β κ (κ + η / 2) := by
    have hq : ((κ, κ + η / 2) : ℝ × ℝ) ∈ T := ⟨by linarith, by linarith, by linarith⟩
    have m2 : κ + η / 2 ∈ Icc κ (κ + η) := ⟨by linarith, by linarith⟩
    have m1 : κ ∈ Icc κ (κ + η) := ⟨le_rfl, by linarith⟩
    obtain ⟨y₁, h1, e1⟩ := low _ m1
    obtain ⟨y₂, h2, e2⟩ := low _ m2
    have hy : y₂ < y₁ := by have := dec _ m1 _ m2 (by linarith); rwa [e1, e2, Complex.ofReal_re, Complex.ofReal_re] at this
    have e1' : Z κ = y₁ := e1
    have e2' : Z (κ + η / 2) = y₂ := e2
    have n1 : m + y₁ < 0 := by linarith
    have n2 : m + y₂ < 0 := by linarith
    have bπ : β κ (κ + η / 2) = π := by
      have g1 := real_sec hR hRh hβ (hI mκ) (by rw [e1]; simp) (κ + η / 2) ⟨by linarith, (hI (T2 _ hq)).2⟩
      have g2 : ArgOf (β κ (κ + η / 2)) (Z (κ + η / 2) - Z κ) := hβ.1.2 _ (sdR _ hq)
      have g3 : ArgOf π (Z (κ + η / 2) - Z κ) := by
        have hlt : y₂ - y₁ < 0 := by linarith
        have g4 := ar0_argOf (w := ((y₂ - y₁ : ℝ) : ℂ)) (by exact_mod_cast hlt.ne)
        rw [ar0_neg hlt] at g4
        rw [e1', e2']; push_cast at g4; exact g4
      exact N62_8Fin.argOf_pi g2 g3 (by rw [abs_lt]; constructor <;> linarith [g1.1, g1.2])
    have q1 : ar0 (Z κ + m) = π := by rw [e1', ← Complex.ofReal_add]; exact ar0_neg (by linarith)
    have q2 : ar0 (Z (κ + η / 2) + m) = π := by rw [e2', ← Complex.ofReal_add]; exact ar0_neg (by linarith)
    have c1 := Cr y₁ (by linarith : y₁ ≠ -m)
    have c2 := Cr y₂ (by linarith : y₂ ≠ -m)
    set u₁ := m * y₁ / (m + y₁) + x₀ with hu₁
    set u₂ := m * y₂ / (m + y₂) + x₀ with hu₂
    have b1 : u₁ = b₀ := by
      have h3 : mc m x₀ (y₁ : ℂ) = b₀ := by rw [← e1]; exact hz0
      rw [c1] at h3; exact_mod_cast h3
    have b2 : u₂ < u₁ := by
      have h3 : u₁ - u₂ = m * m * (y₁ - y₂) / ((m + y₁) * (m + y₂)) := by
        rw [hu₁, hu₂]; have := n1.ne; have := n2.ne; field_simp; ring
      have h4 : 0 < u₁ - u₂ := by rw [h3]; exact div_pos (mul_pos (mul_pos hm hm) (by linarith)) (mul_pos_of_neg_of_neg n1 n2)
      linarith
    have b3 : b₀ - ρ < u₂ := by
      have h3 := near _ (T2 _ hq)
      dsimp only at h3
      rw [e2, c2, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt] at h3
      linarith [h3.1]
    have r : ∀ t ∈ Icc (κ - η) (κ + η), ∀ y u : ℝ, Z t = y → mc m x₀ (y : ℂ) = (u : ℝ) → B.run (σ t) = Φ (realPt u) := fun t ht y u h3 h4 => by
      rw [(s3 t ht).2, eR t ht]
      show Φ (mv m x₀ (pt (Z t))) = _
      rw [mv_pt (Zn t ht), h3, h4]; rfl
    have g5 := hlap u₁ u₂ b2 b1.le b3 _ (s3 κ mκ).1 _ (s3 _ (T2 _ hq)).1 (r κ mκ y₁ u₁ e1' c1) (r _ (T2 _ hq) y₂ u₂ e2' c2)
    rw [g5, bπ]
    show _ = A (mc m x₀ (Z κ), mc m x₀ (Z (κ + η / 2))) - (ar0 (Z κ + m) + ar0 (Z (κ + η / 2) + m)) + π
    rw [q1, q2, e1', e2', c1, c2]; ring
  have key : ∀ q ∈ T, α (σ q.1) (σ q.2) = G (Z q.1, Z q.2) + β q.1 q.2 := fun q hq =>
    N5_3LiftBase.arg_lifts_eqOn Tc (f := fun q : ℝ × ℝ => value (B.run (σ q.2)) - value (B.run (σ q.1))) (a := fun q => α (σ q.1) (σ q.2))
      (b := fun q => G (Z q.1, Z q.2) + β q.1 q.2) cα (cG.add (hβ.1.1.mono sdR)) (fun q hq => hα.1.2 _ (sdB q hq)) arg (z₀ := (κ, κ + η / 2))
      ⟨by linarith, by linarith, by linarith⟩ start hq
  -- just before
  set v := κ - η / 2 with hv
  have mv' : v ∈ Icc (κ - η) (κ + η) := ⟨by linarith, by linarith⟩
  have hvH : Z v ∈ H := up v ⟨by linarith, by linarith⟩
  have oH := N59_2Fin.isOpen_uh
  have cd : ContinuousAt G (Z v, Z v) := by
    have m1 : ContinuousAt (mc m x₀) (Z v) := Cc _ (Zn v mv')
    have hmH := mc_H (x₀ := x₀) hm.ne' hvH
    have nΔ : Δ ∈ 𝓝 (mc m x₀ (Z v), mc m x₀ (Z v)) := by
      have oB : IsOpen (H ∩ ball ((b₀ : ℝ) : ℂ) ρ) := oH.inter isOpen_ball
      have hB : mc m x₀ (Z v) ∈ H ∩ ball ((b₀ : ℝ) : ℂ) ρ := ⟨hmH, by rw [mem_ball, dist_eq_norm]; exact near v mv'⟩
      refine mem_of_superset ((oB.prod oB).mem_nhds ⟨hB, hB⟩) fun y hy => ?_
      have g1 : 0 < y.1.im := hy.1.1
      have g2 : 0 < y.2.im := hy.2.1
      exact ⟨⟨g1.le, by have := hy.1.2; rwa [mem_ball, dist_eq_norm] at this⟩, ⟨g2.le, by have := hy.2.2; rwa [mem_ball, dist_eq_norm] at this⟩, Or.inr g1⟩
    have c1 : ContinuousAt (fun q : ℂ × ℂ => (mc m x₀ q.1, mc m x₀ q.2)) (Z v, Z v) :=
      (ContinuousAt.comp (f := Prod.fst) (x := (Z v, Z v)) m1 continuousAt_fst).prodMk (ContinuousAt.comp (f := Prod.snd) (x := (Z v, Z v)) m1 continuousAt_snd)
    have c2 : ContinuousAt (fun w : ℂ => ar0 (w + m)) (Z v) :=
      ContinuousAt.comp (g := ar0) (f := fun w : ℂ => w + m) (ar0_cont (si _ (Zi v mv')) (sh _ (Zn v mv'))) (by fun_prop)
    exact (ContinuousAt.comp (f := fun q : ℂ × ℂ => (mc m x₀ q.1, mc m x₀ q.2)) (x := (Z v, Z v)) (hAc.continuousAt nΔ) c1).sub
      ((ContinuousAt.comp (f := Prod.fst) (x := (Z v, Z v)) c2 continuousAt_fst).add (ContinuousAt.comp (f := Prod.snd) (x := (Z v, Z v)) c2 continuousAt_snd))
  have diag : ∀ z ∈ H, G (z, z) = a (mc m x₀ z) + targetArgument m z := fun z hz => by
    show A (mc m x₀ z, mc m x₀ z) - (ar0 (z + m) + ar0 (z + m)) = _
    rw [hd _ (mc_H hm.ne' hz), ar0_eq_arg (si z (le_of_lt hz)) (sh z (H_ne' hz)), targetArgument, ite_eq_right (not_lt.2 hm.le)]; ring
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
  have same : ∀ {s o}, s ∈ Ioo (σ v - δ) (σ v + δ) → o ∈ Icc (κ - η) (κ + η) → (Φ ∘ mv m x₀) (R.run o) = B.run s → s = σ o := fun {s o} h3 h4 h5 =>
    hB ⟨by linarith [h3.1], by linarith [h3.2]⟩ (Ioo_subset_Icc_self (s3 o h4).1) (h5.symm.trans (s3 o h4).2.symm)
  have cl : ∀ {o}, o ∈ Ioo (v - δ) (v + δ) → dist (Z o) (Z v) < δ₁ := fun {o} h3 => h2 (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [h3.1, h3.2])
  have g1 := key _ hq
  dsimp only at g1
  rw [same hs (T1 _ hq) q1, same hs2 (T2 _ hq) q2, g1]
  have g2 := h1 (x := (Z o, Z o')) (by rw [Prod.dist_eq]; exact max_lt (cl ho) (cl ho2))
  have hzd : dist z (Z v) < δ₁ := by rw [dist_eq_norm]; exact lt_of_lt_of_le hzv e1
  have g3 := h1 (x := (z, z)) (by rw [Prod.dist_eq]; exact max_lt hzd hzd)
  rw [Real.dist_eq, abs_lt] at g2 g3
  rw [diag z hz] at g3
  dsimp only
  rw [abs_lt]; constructor <;> linarith [g2.1, g2.2, g3.1, g3.2]

end IGBlueprint.Lib.N72_7Fin.Fca
