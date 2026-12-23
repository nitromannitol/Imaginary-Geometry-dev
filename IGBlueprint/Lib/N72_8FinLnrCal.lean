import IGBlueprint.Lib.N72_5FinSec
import IGBlueprint.Lib.N72_7FinCrtAsm
import IGBlueprint.Lib.N72_7FinFnrLap
import IGBlueprint.Lib.N4_1GapLift

/-!
# Node 72.8, `LandRun`: the secants at a time in the open half-plane

`calib`: a walk `R` and a bank `B = f(R)` on a clock. If the walk is in the open half-plane at one inner time, then the argument of the chart, changed by full turns, is the turn between the
secants near this time.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N72_8Fin.Lnr

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_5Fin (Calibrated chord_sec)
open IGBlueprint.Lib.N72_7Fin (chord_fin)
open IGBlueprint.Lib.N72_7Fin.Fnr (exists_star amul)
open IGBlueprint.Lib.N4_2 (dd)
open IGBlueprint.Lib.N72_6Fin (dd_same dd_ne dd_mul)

/-- **The joint argument of the increments** on a disc. -/
theorem joint {F : ℂ → ℂ} {a : ℂ → ℝ} {z₀ : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hb : ball z₀ ρ ⊆ H) (hd : DifferentiableOn ℂ F H) (hi : InjOn F H) (ha : Lift H F a) :
    ∃ A : ℂ × ℂ → ℝ, ContinuousOn A (ball z₀ ρ ×ˢ ball z₀ ρ) ∧ A (z₀, z₀) = a z₀ ∧
      ∀ z ∈ ball z₀ ρ, ∀ w ∈ ball z₀ ρ, z ≠ w → ArgOf (A (z, w)) (dd F z w) := by
  have m0 : z₀ ∈ ball z₀ ρ := mem_ball_self hρ
  have hcv : Convex ℝ (ball z₀ ρ ×ˢ ball z₀ ρ) := (convex_ball _ _).prod (convex_ball _ _)
  obtain ⟨A, h1, h2, h3⟩ := exists_star (S := ball z₀ ρ ×ˢ ball z₀ ρ) (z₀ := (z₀, z₀)) (f := fun q => dd F q.1 q.2) (a₀ := a z₀)
    (fun z hz s hs => hcv ⟨m0, m0⟩ hz (by linarith [hs.2]) hs.1 (by ring))
    ((N4_2.continuousOn_dd N59_2Fin.isOpen_uh hd).mono (prod_mono hb hb)) (fun q hq => by
      by_cases e : q.1 = q.2
      · rw [← e, dd_same]; exact (ha.2 _ (hb hq.1)).1
      · rw [dd_ne e]; exact div_ne_zero (sub_ne_zero.2 fun h => e (hi (hb hq.1) (hb hq.2) h.symm)) (sub_ne_zero.2 (Ne.symm e))) ⟨m0, m0⟩ (by
      show ArgOf _ (dd F z₀ z₀); rw [dd_same]; exact ha.2 _ (hb m0))
  exact ⟨A, h1, h2, fun z hz w hw _ => h3 (z, w) ⟨hz, hw⟩⟩

/-- **The secants near an inner time.** -/
theorem calib {f : SphereMap} {a : ℂ → ℝ} {B R : Curve} (hBs : B.Simple) (hBh : halfChord B) (hRs : R.Simple) (hRh : halfChord R) (hfi : InjOn f (closure half))
    (hfd : DifferentiableOn ℂ (localCoord f) H) (hfp : ∀ z ∈ H, f (pt z) = pt (localCoord f z)) (ha : Lift H (localCoord f) a) {l r : ℝ} (hl : 0 < l) (hr : r < 1) {ψ : ℝ → ℝ}
    (k1 : ContinuousOn ψ (Icc l r)) (k2 : StrictMonoOn ψ (Icc l r)) (k3 : MapsTo ψ (Icc l r) (Ioo 0 1)) (k4 : ∀ s ∈ Icc l r, f (R.run (ψ s)) = B.run s) {t : ℝ} (ht : t ∈ Ioo l r)
    (hH : R.run (ψ t) ∈ half) : ∃ n : ℤ, Calibrated f (fun z => a z + n * fullTurn) B R (Ioo l r) (Ioo (ψ l) (ψ r)) := by
  have htI := Ioo_subset_Icc_self ht
  set X : ℝ → ℂ := fun s => value (R.run (ψ s)) with hX
  have mI : ∀ s ∈ Icc l r, ψ s ∈ Ico (0 : ℝ) 1 := fun s hs => Ioo_subset_Ico_self (k3 hs)
  have eR : ∀ s ∈ Icc l r, R.run (ψ s) = pt (X s) := fun s hs => (N17_2Chart.pt_value (chord_fin hRs hRh (mI s hs))).symm
  have hz₀ : X t ∈ H := by
    obtain ⟨z, hz, e⟩ := hH
    have : X t = z := by show value (R.run (ψ t)) = z; rw [← e]; rfl
    rw [this]; exact hz
  obtain ⟨ρ, hρ, hb⟩ := Metric.isOpen_iff.1 N59_2Fin.isOpen_uh _ hz₀
  have Xc : ContinuousOn X (Icc l r) := fun s hs =>
    (((WindSwap.continuousAt_value (chord_fin hRs hRh (mI s hs))).comp (N17_2Window.continuous_run R).continuousAt).comp_continuousWithinAt (k1 s hs))
  have Xt : ContinuousAt X t := Xc.continuousAt (Icc_mem_nhds ht.1 ht.2)
  have Fi : InjOn (localCoord f) H := fun z hz w hw e => by
    have := hfi (N4_5.pt_mem_closure_half (le_of_lt hz)) (N4_5.pt_mem_closure_half (le_of_lt hw)) (by rw [hfp z hz, hfp w hw, e])
    exact OnePoint.coe_injective this
  obtain ⟨A, A1, A2, A3⟩ := joint hρ hb hfd Fi ha
  have m0 : X t ∈ ball (X t) ρ := mem_ball_self hρ
  -- a small interval of times
  obtain ⟨δ, hδ, hsm⟩ := Metric.eventually_nhds_iff_ball.1 ((Xt.eventually (isOpen_ball.mem_nhds m0)).and (Ioo_mem_nhds ht.1 ht.2))
  have hsm' : ∀ s ∈ Ioo (t - δ) (t + δ), X s ∈ ball (X t) ρ ∧ s ∈ Ioo l r := fun s hs => hsm s (by rw [Real.ball_eq_Ioo]; exact hs)
  set K : Set (ℝ × ℝ) := {q | t - δ < q.1 ∧ q.1 < q.2 ∧ q.2 < t + δ} with hK
  have K1 : ∀ q ∈ K, q.1 ∈ Ioo (t - δ) (t + δ) := fun q hq => ⟨hq.1, hq.2.1.trans hq.2.2⟩
  have K2 : ∀ q ∈ K, q.2 ∈ Ioo (t - δ) (t + δ) := fun q hq => ⟨hq.1.trans hq.2.1, hq.2.2⟩
  have I1 : ∀ s ∈ Ioo (t - δ) (t + δ), s ∈ Icc l r := fun s hs => Ioo_subset_Icc_self (hsm' s hs).2
  have Kc : Convex ℝ K := by
    intro q hq q' hq' u v hu hv huv
    have e1 : (u • q + v • q').1 = u * q.1 + v * q'.1 := by simp
    have e2 : (u • q + v • q').2 = u * q.2 + v * q'.2 := by simp
    obtain ⟨a1, a2, a3⟩ := hq
    obtain ⟨b1, b2, b3⟩ := hq'
    obtain rfl : v = 1 - u := by linarith
    refine ⟨?_, ?_, ?_⟩
    · rw [e1]; nlinarith [mul_nonneg hu (sub_nonneg.2 a1.le), mul_nonneg hv (sub_nonneg.2 b1.le), mul_pos (sub_pos.2 a1) (sub_pos.2 b1)]
    · rw [e1, e2]
      rcases hu.eq_or_lt with h | h
      · rw [← h]; linarith
      · nlinarith [mul_pos h (sub_pos.2 a2), mul_nonneg hv (sub_nonneg.2 b2.le)]
    · rw [e2]; nlinarith [mul_nonneg hu (sub_nonneg.2 a3.le), mul_nonneg hv (sub_nonneg.2 b3.le), mul_pos (sub_pos.2 a3) (sub_pos.2 b3)]
  obtain ⟨α, hα, -⟩ := chord_sec hBs hBh
  obtain ⟨β, hβ, -⟩ := chord_sec hRs hRh
  have Bv : ∀ s ∈ Ioo (t - δ) (t + δ), value (B.run s) = localCoord f (X s) := fun s hs => by
    rw [← k4 s (I1 s hs), eR s (I1 s hs)]; rfl
  have dR : ∀ q ∈ K, ((ψ q.1, ψ q.2) : ℝ × ℝ) ∈ secantDomain (Ico (0 : ℝ) 1) := fun q hq =>
    ⟨mI _ (I1 _ (K1 q hq)), mI _ (I1 _ (K2 q hq)), k2 (I1 _ (K1 q hq)) (I1 _ (K2 q hq)) hq.2.1⟩
  have dB : ∀ q ∈ K, q ∈ secantDomain (Ico (0 : ℝ) 1) := fun q hq =>
    ⟨⟨hl.le.trans (I1 _ (K1 q hq)).1, (I1 _ (K1 q hq)).2.trans_lt hr⟩, ⟨hl.le.trans (I1 _ (K2 q hq)).1, (I1 _ (K2 q hq)).2.trans_lt hr⟩, hq.2.1⟩
  have hne : ∀ q ∈ K, X q.1 ≠ X q.2 := fun q hq e => by
    have h1 := hRs (Ico_subset_Icc_self (dR q hq).1) (Ico_subset_Icc_self (dR q hq).2.1) (by rw [eR _ (I1 _ (K1 q hq)), eR _ (I1 _ (K2 q hq)), e])
    exact (dR q hq).2.2.ne h1
  have c1 : ContinuousOn (fun q : ℝ × ℝ => (X q.1, X q.2)) K :=
    (Xc.comp continuousOn_fst fun q hq => I1 _ (K1 q hq)).prodMk (Xc.comp continuousOn_snd fun q hq => I1 _ (K2 q hq))
  have cα : ContinuousOn (fun q : ℝ × ℝ => α q.1 q.2) K := hα.1.1.mono dB
  have cβ : ContinuousOn (fun q : ℝ × ℝ => β (ψ q.1) (ψ q.2) + A (X q.1, X q.2)) K :=
    (hβ.1.1.comp (f := fun q : ℝ × ℝ => (ψ q.1, ψ q.2)) ((k1.comp continuousOn_fst fun q hq => I1 _ (K1 q hq)).prodMk (k1.comp continuousOn_snd fun q hq => I1 _ (K2 q hq))) dR).add
      (A1.comp c1 fun q hq => ⟨(hsm' _ (K1 q hq)).1, (hsm' _ (K2 q hq)).1⟩)
  have harg : ∀ q ∈ K, ArgOf (α q.1 q.2) (value (B.run q.2) - value (B.run q.1)) ∧ ArgOf (β (ψ q.1) (ψ q.2) + A (X q.1, X q.2)) (value (B.run q.2) - value (B.run q.1)) := fun q hq => by
    refine ⟨hα.1.2 q (dB q hq), ?_⟩
    rw [Bv _ (K1 q hq), Bv _ (K2 q hq), ← dd_mul (hne q hq)]
    exact amul (hβ.1.2 _ (dR q hq)) (A3 _ (hsm' _ (K1 q hq)).1 _ (hsm' _ (K2 q hq)).1 (hne q hq))
  have q0 : ((t, t + δ / 2) : ℝ × ℝ) ∈ K := ⟨by show t - δ < t; linarith, by show t < t + δ / 2; linarith, by show t + δ / 2 < t + δ; linarith⟩
  obtain ⟨n, hn⟩ := N27_3Fin.argOf_diff (harg _ q0).1 (harg _ q0).2
  have key : ∀ q ∈ K, α q.1 q.2 - β (ψ q.1) (ψ q.2) = A (X q.1, X q.2) + n * fullTurn := fun q hq => by
    have := N4_1Gap.lifts_sub_const Kc.isPreconnected cα cβ harg hq q0
    rw [hn] at this; linarith
  refine ⟨n, α, β, hα, hβ, t, ht, ψ t, ⟨k2 ⟨le_rfl, (ht.1.trans ht.2).le⟩ htI ht.1, k2 htI ⟨(ht.1.trans ht.2).le, le_rfl⟩ ht.2⟩, k4 t htI, fun ε hε => ?_⟩
  -- the limit
  have cA : ContinuousAt A (X t, X t) := A1.continuousAt ((isOpen_ball.prod isOpen_ball).mem_nhds ⟨m0, m0⟩)
  have cAX : ContinuousAt (fun q : ℝ × ℝ => A (X q.1, X q.2)) (t, t) :=
    ContinuousAt.comp (g := A) (f := fun q : ℝ × ℝ => (X q.1, X q.2)) cA
      ((ContinuousAt.comp (g := X) (f := Prod.fst) Xt continuousAt_fst).prodMk (ContinuousAt.comp (g := X) (f := Prod.snd) Xt continuousAt_snd))
  have ca : ContinuousAt a (X t) := ha.1.continuousAt (N59_2Fin.isOpen_uh.mem_nhds hz₀)
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.continuousAt_iff.1 cAX (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, h2⟩ := Metric.continuousAt_iff.1 ca (ε / 2) (half_pos hε)
  have hψ := k3 htI
  obtain ⟨η, hη, g1, g2, g3, g4, g5⟩ : ∃ η > 0, η ≤ δ ∧ η ≤ δ₁ ∧ η ≤ δ₂ ∧ η ≤ ψ t ∧ η ≤ 1 - ψ t :=
    ⟨min δ (min δ₁ (min δ₂ (min (ψ t) (1 - ψ t)))), lt_min hδ (lt_min hδ₁ (lt_min hδ₂ (lt_min hψ.1 (sub_pos.2 hψ.2)))), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))),
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))⟩
  refine ⟨η, hη, fun s hs s' hs' o ho o' ho' e1 e2 z hz hzv => ?_⟩
  have hq : ((s, s') : ℝ × ℝ) ∈ K := ⟨by show t - δ < s; linarith [hs.1], hs'.1, by show s' < t + δ; linarith [hs'.2]⟩
  have o1 : ∀ o₁ s₁ : ℝ, s₁ ∈ Ioo (t - δ) (t + δ) → o₁ ∈ Icc (0 : ℝ) 1 → f (R.run o₁) = B.run s₁ → o₁ = ψ s₁ := fun o₁ s₁ h3 h4 h5 => by
    have h6 := mI s₁ (I1 _ h3)
    refine hRs h4 (Ico_subset_Icc_self h6) (hfi (hRh.2.2 ⟨o₁, h4, rfl⟩) (hRh.2.2 ⟨_, Ico_subset_Icc_self h6, rfl⟩) ?_)
    rw [h5, k4 _ (I1 _ h3)]
  have p1 : o = ψ s := o1 o s (K1 _ hq) ⟨by linarith [ho.1], by linarith [ho.2]⟩ e1
  have p2 : o' = ψ s' := o1 o' s' (K2 _ hq) ⟨by linarith [ho.1, ho'.1], by linarith [ho'.2]⟩ e2
  rw [p1, p2]
  have k := key _ hq
  have q1 := h1 (x := (s, s')) (by
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
    exact ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, by linarith [hs.1, hs'.1], by linarith [hs'.2]⟩)
  have q2 := h2 (x := z) (by rw [dist_eq_norm]; exact hzv.trans_le g3)
  dsimp only at q1 k ⊢
  rw [Real.dist_eq, A2, abs_lt] at q1
  rw [Real.dist_eq, abs_lt] at q2
  rw [abs_lt]
  constructor <;> linarith [q1.1, q1.2, q2.1, q2.2]

end IGBlueprint.Lib.N72_8Fin.Lnr
