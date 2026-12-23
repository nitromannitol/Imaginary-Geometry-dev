import IGBlueprint.Lib.N78_MvrLnd
import IGBlueprint.Lib.N78_MvaDef
import IGBlueprint.Lib.N78_MpkLaw
import IGBlueprint.Lib.N78_McoLim
import IGBlueprint.Lib.N62_2FinBan
import IGBlueprint.Lib.N43_5FinNea

/-!
# Node 78.1, `RaySidesStep`: one seed line alone

`raySides_of`: the clauses `SideValues`, `SeedTie`, `LandTie` for one ray with banks. `mean_eq`: the harmonic part of a record of the ray is the mean given
the ray. `raySidesStep`: the step.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Mvr

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N62_2Fin IGBlueprint.Lib.N43_2Fin IGBlueprint.Lib.N43_3Fin.Rsm
open IGBlueprint.Lib.N25_6Fin (Alive)
open IGBlueprint.Lib.N78_Mva (RaySides RaySidesStep Rec)

variable {z : ℂ} {γ : Ray} {c : Curve} {p : Sph} {k θ : ℝ} {m : ℂ → ℝ}

theorem frontier_off (h : p ∈ frontier half) : p ∉ half := by
  have ho : IsOpen half := OnePoint.isOpenEmbedding_coe.isOpenMap _ QuantumZipper.isOpen_H
  rw [ho.frontier_eq] at h
  exact h.2

/-- A chart of a component of the complement of the ray. -/
theorem chart_of (h : Wlk z γ c p) {φ : ℂ → ℂ} {a : ℂ → ℝ} (hc : IsChart c.finiteTrace φ a) {s t : ℝ}
    (hφ : ContinuousOn φ (H ∪ (fun x : ℝ => (x : ℂ)) '' Ioo s t)) :
    Cht z γ φ s t ∧ MapsTo φ H (H \ c.finiteTrace) ∧ Lift H φ a := by
  obtain ⟨z₀, -, hd, hi, him, hl⟩ := hc
  have hm : MapsTo φ H (H \ c.finiteTrace) := fun y hy => connectedComponentIn_subset _ _ (him ▸ mem_image_of_mem φ hy)
  refine ⟨⟨h.fine, hd, hi, fun y hy => ⟨fun h0 => (hm hy).2 ?_, fun u hu h0 => (hm hy).2 ?_⟩, hφ⟩, hm, hl⟩
  · exact (h.trace _).2 (Or.inr (Or.inl (congrArg pt h0)))
  · exact (h.trace _).2 (Or.inr (Or.inr ⟨u, hu, congrArg pt h0⟩))

/-- **The clauses for one ray.** -/
theorem raySides_of (hz : z ∈ H) (h : Wlk z γ c p) (hc : Ray.limitPath hWin z γ = c) (hS : Sit k θ z γ (H \ c.finiteTrace) m)
    (hl : ∀ y : ℝ, Ray.lands hWin z γ (realPt y) → Tendsto (fun t => pt (N43_1Fin.pos hWin z γ t)) (late (Alive (around hWin z) γ)) (𝓝 (realPt y))) :
    RaySides k θ z c.finiteTrace m γ := by
  have hp := frontier_off h.front
  unfold RaySides
  rw [hc]
  refine ⟨?_, ?_, ?_⟩
  · intro z₀ hz₀ φ hd hi him a ha s t hst hφ τ hτ hτc
    obtain ⟨h1, h2, h3⟩ := chart_of h ⟨z₀, hz₀, hd, hi, him, ha⟩ hφ
    refine ⟨fun hmo => ?_, fun hmo => ?_⟩
    · obtain ⟨r, hr⟩ := exists_time (d := .left) h hp (f := φ) ⟨hτc, hτ⟩ fun x hx y hy hxy => hmo hx hy hxy
      obtain ⟨n, hn⟩ := run_val hS h1 h2 h3 hr hst
      refine ⟨-n, fun x hx => ?_⟩
      have h4 := hn x hx
      have e : vl k θ .left n = -lam k - θ * chi k + 2 * π * chi k * ((-n : ℤ) : ℝ) := by
        show -lam k - θ * chi k - n * (2 * π * chi k) = _
        push_cast; ring
      rw [e] at h4
      exact h4
    · obtain ⟨r, hr⟩ := exists_time (d := .right) h hp (f := φ) ⟨hτc, hτ⟩ fun x hx y hy hxy => hmo hy hx hxy
      obtain ⟨n, hn⟩ := run_val hS h1 h2 h3 hr hst
      refine ⟨-n, fun x hx => ?_⟩
      have h4 := hn x hx
      have e : vl k θ .right n = lam k - θ * chi k + 2 * π * chi k * ((-n : ℤ) : ℝ) := by
        show lam k - θ * chi k - n * (2 * π * chi k) = _
        push_cast; ring
      rw [e] at h4
      exact h4
  · intro φ a hch s x0 t hs ht hφ _ hb hf
    obtain ⟨h1, h2, h3⟩ := chart_of h hch hφ
    obtain ⟨r₁, hr₁⟩ := time_bwd h hp hb
    obtain ⟨r₂, hr₂⟩ := time_fwd h hp hf
    obtain ⟨n, a1, a2⟩ := seed_val hS h1 h2 h3 ⟨hs, ht⟩ hr₁ hr₂
    refine ⟨n, fun x hx => ?_, fun x hx => ?_⟩
    · have h4 := a1 x hx
      have e : vl k θ .right (n + 1) = lam k - θ * chi k - 2 * π * chi k * ((n : ℝ) + 1) := by
        show lam k - θ * chi k - ((n + 1 : ℤ) : ℝ) * (2 * π * chi k) = _
        push_cast; ring
      rw [e] at h4
      exact h4
    · have h4 := a2 x hx
      have e : vl k θ .left n = -lam k - θ * chi k - 2 * π * chi k * (n : ℝ) := by
        show -lam k - θ * chi k - (n : ℝ) * (2 * π * chi k) = _
        ring
      rw [e] at h4
      exact h4
  · rintro y ⟨-, hy, hj⟩ φ a hch s x0 t hs ht hφ h0 n₀
    obtain ⟨h1, h2, h3⟩ := chart_of h hch hφ
    have hL : Lnd z γ y := ⟨hz, h.fine, OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff.2 (hl y hy)⟩
    have hmH : MapsTo φ H H := fun x hx => (h2 hx).1
    refine ⟨fun hw hr => ?_, fun hr hw => ?_⟩
    · obtain ⟨r, hr⟩ := time_bwd h hp hr
      intro x hx
      have h4 := land_val hS h1 h2 hmH h3 hL ⟨hs, ht⟩ h0 hj hr (Ioo_subset_Ioo_left hs.le) ht rfl
        (Ioo_subset_Ioo_right ht.le) hs (Or.inr rfl) hw x hx
      have e : vl k θ .right (n₀ - (if 0 < y then 0 else 1) + Side.right.select 0 1) =
          lam k - θ * chi k - 2 * π * chi k * ((n₀ : ℝ) + if 0 < y then 1 else 0) := by
        show lam k - θ * chi k - ((n₀ - (if 0 < y then 0 else 1) + 1 : ℤ) : ℝ) * (2 * π * chi k) = _
        split_ifs <;> push_cast <;> ring
      rw [e] at h4
      exact h4
    · obtain ⟨r, hr⟩ := time_fwd h hp hr
      intro x hx
      have h4 := land_val hS h1 h2 hmH h3 hL ⟨hs, ht⟩ h0 hj hr (Ioo_subset_Ioo_right ht.le) hs rfl
        (Ioo_subset_Ioo_left hs.le) ht (Or.inl rfl) hw x hx
      have e : vl k θ .left (n₀ - (if 0 < y then 0 else 1) + Side.left.select 0 1) =
          -lam k - θ * chi k - 2 * π * chi k * ((n₀ : ℝ) - if 0 < y then 0 else 1) := by
        show -lam k - θ * chi k - ((n₀ - (if 0 < y then 0 else 1) + 0 : ℤ) : ℝ) * (2 * π * chi k) = _
        split_ifs <;> push_cast <;> ring
      rw [e] at h4
      exact h4

/-- **The harmonic part of a record is the mean given the record.** -/
theorem mean_eq {q : ℝ} {w : Word} {K : Type} [MeasurableSpace K] {F : HField → K} {T : K → Set ℂ} {g : K → ℂ → ℝ} (R : Rec (w.field q) F T g)
    {M : HField → HField} {A : HField → Set ℂ} (hM : GreenGiven (w.field q) (readSigma (w.field q) F) id M A) (hA : ∀ h, IsOpen (A h) ∧ A h ⊆ H) :
    (fun h => regular hWin (g (F h))) =ᵐ[w.field q] M := by
  have hgff := N78_Mco.gff_word q w
  have hP : IsProbabilityMeasure (w.field q) := hgff.1
  refine N30_2AmbientMean.ae_eq_of_tests fun φ => ?_
  have hi : Integrable (fun h : HField => h φ) (w.field q) := N26_1Fin.gff_integrable hgff φ
  have h1 := N4_5M.condExp_of_greenGiven R.green (ae_of_all _ fun h => ⟨R.opens _, sdiff_subset⟩) φ hi
  have h2 := N4_5M.condExp_of_greenGiven hM (ae_of_all _ hA) φ hi
  have h3 := N42_1Fin.condExp_readSigma (P := w.field q) R.meas hi
  exact h1.symm.trans (h3.symm.trans h2)

theorem bnk_congr {S : Set ℂ} {m m' : ℂ → ℝ} (he : ∀ y ∈ S, m y = m' y) {e : PlaneRay} {q : ℝ} (h : Bnk k θ z S m e q) : Bnk k θ z S m' e q := by
  intro f R hf hb hm hx y hy
  refine (h f R hf hb hm hx y hy).congr' ?_
  have h1 : ∀ᶠ w in 𝓝[H] (y : ℂ), w ∈ halfDisk R := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.isOpen_ball.mem_nhds
      (show (y : ℂ) ∈ Metric.ball (0 : ℂ) R by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact abs_lt.2 hy))] with w h1 h2
    exact ⟨h1, by simpa using h2⟩
  filter_upwards [h1] with w hw
  rw [he _ (hm hw)]

/-- **One seed line alone.** -/
theorem raySidesStep : RaySidesStep := by
  intro q w z θ hq _ hz g R
  set b := N7_1H.stepsOf q w with hbd
  have hb : b.valid := N7_1H.stepsOf_valid q w
  have hlaw : b.law = w.field q := N43_2Fin.law_stepsOf w
  have hsl : seedLine q w z θ = halfRay q θ b z := by
    unfold seedLine halfRay
    exact congrArg Classical.epsilon (funext fun F => propext (N78_Mpk.seedLine_iff hz F))
  obtain ⟨M, hM, hMh, -, hC⟩ := exists_mean (θ := θ) hq hb hz
  have hW := ae_wlk (θ := θ) hq hb hz
  have hB := ae_bnk (θ := θ) hq hb hz hMh hC
  have hco := ae_complement (θ := θ) hq hb hz
  rw [hlaw] at hM hMh hW hB hco
  rw [← hsl] at hM
  have hEq := mean_eq R hM fun h => ⟨((run q θ b z).complement h).isOpen, complement_le h⟩
  filter_upwards [hW, hB, hco, hMh, hEq, R.harm, R.int, N78_Mco.seedCurve_eq (w := w) (θ := θ) hq hz] with h ⟨p, h1⟩ h2 h3 h4 h5 h6 h7 h8
  have hc : N62_2Fin.curveOf z (seedLine q w z θ h) = halfPath q θ b z h := by rw [h8, N78_Mpk.seedCurve_eq hz]
  rw [hc] at h6 ⊢
  have hr : seedLine q w z θ h = halfRay q θ b z h := congrFun hsl h
  have hm : ∀ y ∈ H \ (halfPath q θ b z h).finiteTrace, hvalue (M h) y = g (seedLine q w z θ h) y := fun y hy => by
    rw [← h5]
    exact N26_2.hvalue_eq (hc ▸ R.opens (seedLine q w z θ h)) sdiff_subset h6 (fun φ _ => N25_2.regular_apply h7 φ) hy
  rw [hr] at hm ⊢
  refine raySides_of hz h1 rfl ⟨hq, fun u hu => ?_⟩ fun y hy => lands_iff.1 hy
  obtain ⟨e, he, hR, hbk⟩ := h2 u hu
  exact ⟨e, he, hR, bnk_congr hm hbk⟩

end IGBlueprint.Lib.N78_Mvr
