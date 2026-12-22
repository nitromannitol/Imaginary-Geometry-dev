import IGBlueprint.Lib.N27_3K1Bank
import IGBlueprint.Lib.N27_3K1FreeDef

/-!
# Node 27.3, piece K1: the joint law of the field given two stopped rays

`jointLawM_free`, `jointLawM`: given the records of the pasts of two ordinary rays and the mean, the field in the part of the
window left open is the Gaussian field with the harmonic density `g` of the mean, and at the prime end of the
tip of each ray which is not a limit of the rest of the other past, `g` agrees with the mean of this ray alone.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_3K1

open IGBlueprint IGBlueprint.Lib.N27_3Fin LQGMetric
open IGBlueprint.Lib.N25_1Fin (mem_around)

variable {U : Window} {n : ℕ}

/-- The closed set in which the charts at the tip are looked at. -/
def box (U : Window) (z : ℂ) (n : ℕ) : Set ℂ := (· + z) '' closure (points (exhauster (around U z) (n + 1)))

theorem isClosed_box (U : Window) (z : ℂ) (n : ℕ) : IsClosed (box U z n) :=
  (Homeomorph.addRight z).isClosedMap _ isClosed_closure

theorem box_sub {z : ℂ} (hE : Exhausts (around U z) (exhauster (around U z))) : box U z n ⊆ points U := by
  rintro _ ⟨w, hw, rfl⟩
  exact mem_around.1 ((hE.1 (n + 1)).1.2.2.2 hw)

/-- **A small chart at the tip avoids the other past.** -/
theorem exists_radius {z : ℂ} {T : PlaneRay → ℝ} {e : PlaneRay} (H : Past U z n T e)
    (hE : Exhausts (around U z) (exhauster (around U z))) {K : Set ℂ}
    (ht : tipOf z (rcdAt T e) ∉ closure (K \ hul z (rcdAt T e))) :
    ∃ j : ℕ, ∀ w ∈ halfDisk (1 / ((j : ℝ) + 1)), N27_3Fin.bank z (rcdAt T e) w ∈ box U z n ∧
      N27_3Fin.bank z (rcdAt T e) w ∈ points U \ (hul z (rcdAt T e) ∪ K) := by
  set r := rcdAt T e
  set O : Set ℂ := (· + z) '' points (exhauster (around U z) (n + 1))
  have hO : IsOpen O := (Homeomorph.addRight z).isOpenMap _ (exhauster (around U z) (n + 1)).isOpen
  have hp : tipOf z r ∈ O := by
    have h1 : tipOf z r ∈ hul z r := ⟨_, mem_insert_of_mem _ ⟨_, mem_Iic.2 le_rfl, rfl⟩, rfl⟩
    rw [hul_rcd] at h1
    obtain ⟨w, hw, e1⟩ := h1
    exact ⟨w, (hE.1 n).2.2 (H.sub hw), e1⟩
  have h1 := N27_3K2.bank_tendsto (z := z) H.rgeo 0
  rw [N27_3K2.bank_tip H.rgeo] at h1
  have h2 := h1.eventually ((hO.inter isClosed_closure.isOpen_compl).mem_nhds ⟨hp, ht⟩)
  obtain ⟨ρ, hρ, h3⟩ := Metric.mem_nhdsWithin_iff.1 h2
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hρ
  refine ⟨j, fun w hw => ?_⟩
  have h4 : N27_3Fin.bank z r w ∈ O ∩ (closure (K \ hul z r))ᶜ := h3 ⟨by
    rw [Complex.ofReal_zero]; exact ball_subset_ball hj.le hw.2, hw.1⟩
  have h5 : N27_3Fin.bank z r w ∈ box U z n := image_mono subset_closure h4.1
  have h6 := bank_off (z := z) H.rgeo hw.1
  refine ⟨h5, box_sub hE h5, ?_⟩
  rintro (h7 | h7)
  · exact h6 h7
  · exact h4.2 (subset_closure ⟨h7, h6⟩)

/-- The value of a difference of two fields with harmonic densities. -/
theorem hvalue_sub {M N : Fld U} {A : Set ℂ} (hA : IsOpen A) (hAU : A ⊆ points U) {g g' : ℂ → ℝ}
    (hg : Harmonic A g) (hg' : Harmonic A g') (hM : Represents M A g) (hN : Represents N A g') {w : ℂ}
    (hw : w ∈ A) : hvalue (M - N) w = g w - g' w := by
  refine N26_2.hvalue_eq hA hAU (g := fun w => g w - g' w) (fun w hw => (hg w hw).sub (hg' w hw))
    (fun φ hφ => ?_) hw
  have c1 := N27_1Fin.integrable_harm (fun w hw => (hg w hw).1.continuousAt.continuousWithinAt) φ hφ
  have c2 := N27_1Fin.integrable_harm (fun w hw => (hg' w hw).1.continuousAt.continuousWithinAt) φ hφ
  show M φ - N φ = _
  rw [hM φ hφ, hN φ hφ, ← integral_sub c1 c2]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  beta_reduce; ring

/-- **27.3, piece K1, in windows which need not contain the origin.** -/
theorem jointLawM_free {k : ℝ} (hk : flowing k) : JointLawMFree k := by
  intro Ω _ U m P z θ h γ hp1 hp2 hp3 hp4 hf n T hT R
  have hp : Dom U m := ⟨hp1, hp2, hp3, hp4⟩
  have S : Two P k U m z θ h γ n T := ⟨hp, hf, hT⟩
  have := S.prob
  obtain ⟨M₀, hM⟩ := S.split
  obtain ⟨M, hMm, he, hg⟩ := green_of_split (N42_1Fin.readSigma_le _) S.meas_h hM
  have hMm' : Measurable M := hMm.mono (N42_1Fin.readSigma_le _) le_rfl
  obtain ⟨K, hK, hKg⟩ := S.exists_kernel hMm' (S.green_recs hMm' he hg)
  refine ⟨M, K, hMm', hK, ?_⟩
  have hE : ∀ i, Exhausts (around U (z i)) (exhauster (around U (z i))) := fun i =>
    (laws_around hk hp (S.fam.2.2.2.2.1 i).1 0).ex
  choose M₁ hM₁ hg₁ using S.one_split
  have hodd : ∀ᵐ x ∂P, ∀ (i : Fin 2) (j : ℕ),
      MapsTo (N27_3Fin.bank (z i) (rcdAt (T i) (γ x i n))) (halfDisk (1 / ((j : ℝ) + 1)))
        (box U (z i) n ∩ points (rest U z fun i => rcdAt (T i) (γ x i n))) →
      ∀ u ∈ Ioo 0 (1 / ((j : ℝ) + 1)), oddAcross u
        (hvalue (M₀ x - M₁ i x) ∘ N27_3Fin.bank (z i) (rcdAt (T i) (γ x i n))) :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun j => S.bank_odd i hM (hM₁ i) (isClosed_box U (z i) n)
      (box_sub (hE i)) (by positivity) (by
        rw [div_le_one (by positivity)]
        linarith [Nat.cast_nonneg (α := ℝ) j])
  have hg₁' := ae_all_iff.2 hg₁
  filter_upwards [he, hM.2.2.2.1, hKg, hodd, hg₁', S.pasts] with x h1 h2 h3 h4 h5 h6
  obtain ⟨g, g1, g2⟩ := h2
  have hr : points (rest U z (R x)) = points U \ (hul (z 0) (R x 0) ∪ hul (z 1) (R x 1)) :=
    (U.isOpen.sdiff ((h6 0).hul_closed.union (h6 1).hul_closed)).interior_eq
  refine ⟨g, g1, h3 g g1 (h1 ▸ g2), fun i ht => ?_⟩
  obtain ⟨j, hj⟩ := exists_radius (h6 i) (hE i) ht
  have hu : hul (z i) (R x i) ∪ hul (z i.rev) (R x i.rev) = hul (z 0) (R x 0) ∪ hul (z 1) (R x 1) := by
    fin_cases i
    · rfl
    · exact union_comm _ _
  have hin : ∀ w ∈ halfDisk (1 / ((j : ℝ) + 1)), N27_3Fin.bank (z i) (R x i) w ∈ points (rest U z (R x)) :=
    fun w hw => by rw [hr, ← hu]; exact (hj w hw).2
  obtain ⟨g', e1, e2, e3⟩ := h5 i
  set δ : ℝ := 1 / ((j : ℝ) + 1)
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have h7 := h4 i j (fun w hw => ⟨(hj w hw).1, hin w hw⟩) (δ / 2) ⟨by linarith, by linarith⟩
  refine ⟨δ / 2, by linarith, fun t ht' => ?_⟩
  have h8 := N27_1Fin.oddAcross_lim h7 t ht'
  have h9 := h8.add (e3 t ⟨by linarith [ht'.1], by linarith [ht'.2]⟩)
  rw [add_zero] at h9
  have hsub : points (rest U z (R x)) ⊆ points U \ hul (z i) (R x i) := fun w hw => by
    rw [hr, ← hu] at hw
    exact ⟨hw.1, fun h => hw.2 (.inl h)⟩
  have hball : ball (t : ℂ) (δ / 2) ∈ 𝓝 (t : ℂ) := ball_mem_nhds _ (by linarith)
  refine h9.congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hball] with w hw hwb
  have hwδ : w ∈ halfDisk δ := by
    refine ⟨hw, mem_ball_zero_iff.2 ?_⟩
    have a1 : ‖w - t‖ < δ / 2 := by rw [← dist_eq_norm]; exact hwb
    have a2 : ‖w‖ ≤ ‖w - t‖ + ‖(t : ℂ)‖ := by simpa using norm_add_le (w - t) t
    have a3 : |t| < δ / 2 := abs_lt.2 ht'
    rw [Complex.norm_real, Real.norm_eq_abs] at a2
    linarith
  have hv := hvalue_sub (rest U z (R x)).isOpen (fun w hw => (hsub hw).1) g1 (fun w hw => e1 w (hsub hw))
    g2 (fun φ hφ => e2 φ (hφ.trans hsub)) (hin w hwδ)
  show hvalue (M₀ x - M₁ i x) (N27_3Fin.bank (z i) (R x i) w) + _ = _
  rw [hv]
  show g _ - g' _ + (g' _ - _) = g _ - _
  ring

/-- **27.3, piece K1.** -/
theorem jointLawM {k : ℝ} (hk : flowing k) : JointLawM k := jointLawM_of_free (jointLawM_free hk)

end IGBlueprint.Lib.N27_3K1
