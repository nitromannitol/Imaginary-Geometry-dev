import IGBlueprint.Lib.N5_2G
import IGBlueprint.Lib.N6_3Cut
import IGBlueprint.Lib.N6_3Open
import IGBlueprint.Lib.N17_2Rev

/-!
# Node 6.3: merged flow lines have the same terminal germ

IG.tex 2394-2396: once the graph `B` from `y` meets `A` it merges with it, so the terminal germ of
`A` is that of `B`. Deterministic part, for two regular paths of infinite lifetime that agree as
curves after a contact (IG I, Thm 1.5(ii), `InteractingSLE.AgreeAsCurvesAfter`):

* `stub_cutR`: the stub of a raw curve is that of any prefix that has already left the ball;
* `stub_rev_eq`: the reversed completed curves have the same small stubs, by reversing the tail
  identity `N5_2.tails_eq`;
* `germ_rev_iff`, `germ_of_agree`: hence their reversals lie in the same germ sets
  (`N6_3.germ_congr`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N6_3MergeGerm
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N6_3 IGBlueprint.Lib.CurveBorel

attribute [local instance] CurveBorel.sphMetric

local notation "I" => unitInterval

theorem revRaw_revRaw (q : RawCurve) : N17_2Rev.revRaw (N17_2Rev.revRaw q) = q := by
  ext u
  rw [N17_2Rev.revRaw_apply, N17_2Rev.revRaw_apply, unitInterval.symm_symm]

/-- **The stub of a raw curve is the stub of a prefix that has left the ball.** -/
theorem stub_cutR {p : RawCurve} {σ : I} {r : ℝ} (hr : 0 < r) (hσ : (0 : ℝ) < σ)
    (hhit : ∃ u ≤ σ, r ≤ sdist (p 0) (p u)) :
    (Curve.ofRaw (cutR p σ)).stub r = (Curve.ofRaw p).stub r := by
  set U := outside (p 0) r with hUdef
  have hU : IsClosed U := isClosed_outside _ _
  obtain ⟨u₀, hu₀σ, hu₀⟩ := hhit
  have hu₀U : p u₀ ∈ U := by rw [hUdef, outside_eq]; exact hu₀
  obtain ⟨τ, hτ, hmin⟩ := exists_first_raw p hU ⟨u₀, hu₀U⟩
  have hτσ : τ ≤ σ := (hmin u₀ hu₀U).trans hu₀σ
  have hτσ' : (τ : ℝ) ≤ σ := hτσ
  have hσ0 : (σ : ℝ) ≠ 0 := hσ.ne'
  let τ' : I := ⟨(τ : ℝ) / σ, div_nonneg τ.2.1 hσ.le, (div_le_one hσ).2 hτσ'⟩
  have htm : N2_9.tmul σ τ' = τ := Subtype.ext (by
    show (σ : ℝ) * ((τ : ℝ) / σ) = τ
    field_simp)
  have hτ' : cutR p σ τ' ∈ U := by rw [cutR_apply, htm]; exact hτ
  have hmin' : ∀ x, cutR p σ x ∈ U → τ' ≤ x := fun x hx => by
    rw [cutR_apply] at hx
    have h1 : (τ : ℝ) ≤ (σ : ℝ) * x := hmin _ hx
    show (τ : ℝ) / σ ≤ x
    rw [div_le_iff₀ hσ]
    linarith [mul_comm (σ : ℝ) (x : ℝ)]
  have hne : ∀ {z : Sph}, z ∈ U → z ≠ p 0 := fun {z} hz he => by
    rw [hUdef, outside_eq] at hz
    have h2 : r ≤ sdist (p 0) z := hz
    rw [he, sdist_self] at h2
    linarith
  have hc0 : cutR p σ 0 = p 0 := by
    rw [cutR_apply]
    congr 1
    exact Subtype.ext (mul_zero _)
  have hL : 0 < Curve.clock p 1 := clock_pos_of_ne (hne hτ)
  have hL' : 0 < Curve.clock (cutR p σ) 1 := clock_pos_of_ne (u := τ') (by rw [hc0]; exact hne hτ')
  show (Curve.ofRaw (cutR p σ)).through (outside (Curve.ofRaw (cutR p σ)).start r) =
    (Curve.ofRaw p).through (outside (Curve.ofRaw p).start r)
  rw [N4_3Rep.start_ofRaw, N4_3Rep.start_ofRaw, hc0, ← hUdef, through_ofRaw hL' hτ' hmin',
    through_ofRaw hL hτ hmin]
  congr 1
  ext x
  rw [cutR_apply, cutR_apply, cutR_apply]
  congr 1
  apply Subtype.ext
  show (σ : ℝ) * ((τ : ℝ) / σ * x) = τ * x
  field_simp

/-- The reversed completed curve has the same small stubs as the reversal of any of its tails. -/
theorem stub_rev_tail {η : ℝ≥0 → ℂ} (hη : N5_2.Regular η ⊤) (σ₀ : ℝ≥0) {r : ℝ} (hr : 0 < r)
    (hrσ : r ≤ sdist pole (pt (η σ₀))) :
    (completedTrace η ⊤).rev.stub r =
      (Curve.ofFun (fun x => N5_2.ctFun η ⊤ (N1_2.psi σ₀ + (1 - N1_2.psi σ₀) * x))).rev.stub r := by
  have hF : ContinuousOn (N5_2.ctFun η ⊤) I := N5_2.continuousOn_ctFun hη
  have hU0 : 0 ≤ N1_2.psi σ₀ := (N1_2.psi_mem (NNReal.coe_nonneg σ₀)).1
  have hU1 : N1_2.psi σ₀ < 1 := N1_2.psi_lt_one (NNReal.coe_nonneg σ₀)
  set U := N1_2.psi σ₀ with hUdef
  set p : RawCurve := Classical.epsilon fun p : RawCurve => ∀ u : I, p u = N5_2.ctFun η ⊤ u
    with hpdef
  have hp : ∀ u : I, p u = N5_2.ctFun η ⊤ u := N1_2.ofFun_spec hF
  set R := N17_2Rev.revRaw p with hRdef
  let σ₁ : I := ⟨1 - U, by linarith, by linarith⟩
  have hσ₁ : (0 : ℝ) < σ₁ := by show (0 : ℝ) < 1 - U; linarith
  have hA : (completedTrace η ⊤).rev = Curve.ofRaw R := N17_2Rev.rev_ofRaw p
  have hT : Curve.ofFun (fun x => N5_2.ctFun η ⊤ (U + (1 - U) * x)) =
      Curve.ofRaw (N17_2Rev.revRaw (cutR R σ₁)) := by
    refine N1_2.ofFun_eq_ofRaw fun u => ?_
    rw [N17_2Rev.revRaw_apply, cutR_apply, hRdef, N17_2Rev.revRaw_apply, hp]
    congr 1
    show 1 - (1 - U) * (1 - (u : ℝ)) = U + (1 - U) * u
    ring
  rw [hA, hT, N17_2Rev.rev_ofRaw, revRaw_revRaw]
  symm
  refine stub_cutR hr hσ₁ ⟨σ₁, le_rfl, ?_⟩
  rw [hRdef, N17_2Rev.revRaw_apply, N17_2Rev.revRaw_apply, hp, hp]
  have e0 : ((unitInterval.symm (0 : I) : I) : ℝ) = 1 := by simp
  have e1 : ((unitInterval.symm σ₁ : I) : ℝ) = U := by
    show 1 - (1 - U) = U
    ring
  rw [e0, e1, N5_2.ctFun_one, hUdef, N5_2.ctFun_psi]
  exact hrσ

/-- **Reversed merged curves have the same small stubs.** -/
theorem stub_rev_eq {η₁ η₂ : ℝ≥0 → ℂ} (h₁ : N5_2.Regular η₁ ⊤) (h₂ : N5_2.Regular η₂ ⊤)
    {s₀ t₀ : ℝ≥0}
    (e : {s : ℝ≥0 // s₀ ≤ s ∧ (s : ℝ≥0∞) ≤ ⊤} ≃o {t : ℝ≥0 // t₀ ≤ t ∧ (t : ℝ≥0∞) ≤ ⊤})
    (he : ∀ s, η₂ (e s) = η₁ s) {r : ℝ} (hr : 0 < r)
    (hr₁ : r ≤ sdist pole (pt (η₁ s₀))) (hr₂ : r ≤ sdist pole (pt (η₂ t₀))) :
    (completedTrace η₁ ⊤).rev.stub r = (completedTrace η₂ ⊤).rev.stub r := by
  rw [stub_rev_tail h₁ s₀ hr hr₁, stub_rev_tail h₂ t₀ hr hr₂, N5_2.tails_eq h₁ e he]

theorem sdist_pole_pos (z : ℂ) : 0 < sdist pole (pt z) :=
  (dist_pos.2 (OnePoint.infty_ne_coe z)).trans_le (dist_le_sdist _ _)

/-- **Reversed merged curves lie in the same germ sets.** -/
theorem germ_rev_iff {η₁ η₂ : ℝ≥0 → ℂ} (h₁ : N5_2.Regular η₁ ⊤) (h₂ : N5_2.Regular η₂ ⊤)
    {s₀ t₀ : ℝ≥0}
    (e : {s : ℝ≥0 // s₀ ≤ s ∧ (s : ℝ≥0∞) ≤ ⊤} ≃o {t : ℝ≥0 // t₀ ≤ t ∧ (t : ℝ≥0∞) ≤ ⊤})
    (he : ∀ s, η₂ (e s) = η₁ s) (G : Set Curve) (hG : Germ stubSeq G) :
    (completedTrace η₁ ⊤).rev ∈ G ↔ (completedTrace η₂ ⊤).rev ∈ G := by
  obtain ⟨M, hM⟩ := exists_nat_one_div_lt (lt_min (sdist_pole_pos (η₁ s₀)) (sdist_pole_pos (η₂ t₀)))
  have hM' : rad M < min (sdist pole (pt (η₁ s₀))) (sdist pole (pt (η₂ t₀))) := hM
  exact germ_congr hG M (stub_rev_eq h₁ h₂ e he (rad_pos M)
    (hM'.le.trans (min_le_left _ _)) (hM'.le.trans (min_le_right _ _)))

/-- **Two regular paths of infinite lifetime that agree as curves after a contact have
reversals in the same germ sets.** -/
theorem germ_of_agree {η₁ η₂ : ℝ≥0 → ℂ} (h₁ : N5_2.Regular η₁ ⊤) (h₂ : N5_2.Regular η₂ ⊤)
    {s₀ t₀ : ℝ≥0}
    (hA : InteractingSLE.AgreeAsCurvesAfter η₁ ⊤ s₀ η₂ ⊤ t₀) (G : Set Curve)
    (hG : Germ stubSeq G) :
    (completedTrace η₁ ⊤).rev ∈ G ↔ (completedTrace η₂ ⊤).rev ∈ G := by
  obtain ⟨a, c, ha₀, -, hc₀, -, hac, e, he⟩ := hA
  have hboth : a = ⊤ ∧ c = ⊤ := by
    rcases hac with ha | hc
    · exact ⟨ha, N5_2.top_of_iso e ha hc₀⟩
    · exact ⟨N5_2.top_of_iso e.symm hc ha₀, hc⟩
  obtain ⟨rfl, rfl⟩ := hboth
  exact germ_rev_iff h₁ h₂ e he G hG

end IGBlueprint.Lib.N6_3MergeGerm
