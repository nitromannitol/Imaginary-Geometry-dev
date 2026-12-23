import IGBlueprint.Lib.N34_5FinPinBk
import IGBlueprint.Lib.N48_2FinEnv

/-!
# Node 48.2: the difference of the indices of two rays with one angle

`idx_core`: the two rays have a common end, and along a common arc their arguments agree (31.5). `idx_ae`: outside a null set the difference of
the ground indices is a function of the two rays.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N48_2Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N32_1Fin hiding CodeStep
open IGBlueprint.Lib.N32_3Fin (Smp id_law)
open IGBlueprint.Lib.N34_5Fin
open IGBlueprint.Lib.N34_5Fin.Pin (arg_match ray_info line_cont)

/-- **The difference of the indices**, from the arguments along a common arc. -/
theorem idx_core {k θ : ℝ} (hk : flowing k) {E₁ E₂ : PlaneRay} (h₁ : Nice E₁) (h₂ : Nice E₂) {z₁ z₂ : ℂ} {s t : ℝ}
    (M : Mat (pos E₁ z₁) (pos E₂ z₂) s t) {U : Window} (hU : points U = univ) {a₁ a₂ b₁ b₂ : ℤ}
    (ha : (Passage.ray ⊤ z₁ (E₁.addIndex a₁).sequence k θ).bankDeltas (Passage.ray ⊤ z₂ (E₂.addIndex a₂).sequence k θ) (0 : Fld U) k θ θ)
    (hb : (Passage.ray ⊤ z₁ (E₁.addIndex b₁).sequence k θ).bankDeltas (Passage.ray ⊤ z₂ (E₂.addIndex b₂).sequence k θ) (0 : Fld U) k θ θ) :
    a₂ - a₁ = b₂ - b₁ := by
  obtain ⟨e, he⟩ := M
  have hmx : ∀ r, max r s ∈ Ici s := fun r => le_max_right r s
  set T : ℝ → ℝ := fun r => e ⟨max r s, hmx r⟩ with hT
  have hI : ∀ r ∈ Ioo (s + 2 - 1) (s + 2 + 1), max r s = r := fun r hr => max_eq_left (by linarith [hr.1])
  have hc : Continuous T := continuous_subtype_val.comp (e.continuous.comp (by fun_prop))
  have hm : StrictMonoOn T (Ioo (s + 2 - 1) (s + 2 + 1)) := fun r hr r' hr' h => by
    refine e.strictMono (?_ : max r s < max r' s)
    rwa [hI r hr, hI r' hr']
  have key : ∀ n₁ n₂ : ℤ, (Passage.ray ⊤ z₁ (E₁.addIndex n₁).sequence k θ).bankDeltas (Passage.ray ⊤ z₂ (E₂.addIndex n₂).sequence k θ)
      (0 : Fld U) k θ θ → ∀ᶠ r in 𝓝[>] (s + 2), logSecants univ (line E₁ 0) (s + 2) r + expTurn (line E₁ 0 (s + 2)) (line E₁ 0 r) + n₁ * fullTurn =
        logSecants univ (line E₂ 0) (T (s + 2)) (T r) + expTurn (line E₂ 0 (T (s + 2))) (line E₂ 0 (T r)) + n₂ * fullTurn := fun n₁ n₂ h => by
    obtain ⟨I₁, p₁, r₁, g₁⟩ := ray_info h₁ n₁ z₁ k θ
    obtain ⟨I₂, p₂, r₂, g₂⟩ := ray_info h₂ n₂ z₂ k θ
    have := arg_match (N31_5Fin.chi_pos hk) I₁ I₂ r₁ r₂ (by
        rw [p₁]; exact (Complex.continuous_exp.comp (line_cont h₁ _)).add continuous_const) (by
        rw [p₂]; exact (Complex.continuous_exp.comp (line_cont h₂ _)).add continuous_const)
      (by rw [N31_5Fin.offset_ray, N31_5Fin.offset_ray]) hU h one_pos (T₁ := id) (T₂ := T) (t := s + 2) continuousOn_id hc.continuousOn
      strictMonoOn_id hm fun r hr => by
        rw [p₁, p₂]
        have h1 := he ⟨max r s, hmx r⟩
        have h2 : pos E₂ z₂ (T r) = pos E₁ z₁ r := by rw [hT]; rw [h1]; show pos E₁ z₁ (max r s) = _; rw [hI r hr]
        show Complex.exp (line E₁ n₁ r) + z₁ = Complex.exp (line E₂ n₂ (T r)) + z₂
        rw [N31_6Fin.exp_line h₁, N31_6Fin.exp_line h₂]
        exact h2.symm
    filter_upwards [this] with r hr
    rw [g₁, g₂, line_deck E₁ n₁, line_deck E₁ n₁, line_deck E₂ n₂, line_deck E₂ n₂, N29_1.expTurn_deck, N29_1.expTurn_deck] at hr
    simp only [id] at hr
    linarith
  obtain ⟨r, h3, h4⟩ := ((key _ _ ha).and (key _ _ hb)).exists
  have h5 : ((a₂ - a₁ : ℤ) : ℝ) * fullTurn = ((b₂ - b₁ : ℤ) : ℝ) * fullTurn := by push_cast; linarith
  exact_mod_cast mul_right_cancel₀ (show fullTurn ≠ 0 from by unfold fullTurn; positivity) h5

/-- **The difference of the ground indices is a function of the two rays.** -/
theorem idx_ae {k : ℝ} {F : WPField (sd k).r → PlaneRay} {u : ℂ} {q : ℕ → ℂ} {L R : ℕ → PlaneField → Ray} (B : Base k u q L R)
    (hF : PlaneVersion (sd k) F) (i m : ℕ) : ∃ D : Set PlaneField, (∀ᵐ h ∂plaw (sd k), h ∈ D) ∧ ∀ x ∈ D, ∀ y ∈ D,
      rays F (π / 2) x (q i) = rays F (π / 2) y (q i) → rays F (π / 2) x (q m) = rays F (π / 2) y (q m) →
        (L m x).groundIndex - (L i x).groundIndex = (L m y).groundIndex - (L i y).groundIndex := by
  have hP : IsProbabilityMeasure (plaw (sd k)) := isProb_plaw (good B.flow)
  have o1 := IGBlueprint.n31_5 (plaw (sd k)) hP k (π / 2) (π / 2) B.flow (.plane (period k)) (.plane (period k)) (q i) (q m) id id
    (L i) (L m) (B.left i).2 (B.left m).2
  refine ⟨{h | World k (rays F (π / 2) h) (rays F (-π / 2) h) (range q) ∧ ∃ a b : ℤ, L i h = ((rays F (π / 2) h (q i)).addIndex a).sequence ∧
    L m h = ((rays F (π / 2) h (q m)).addIndex b).sequence ∧ (Passage.ray ⊤ (q i) (L i h) k (π / 2)).bankDeltas
      (Passage.ray ⊤ (q m) (L m h) k (π / 2)) (0 : Fld ((⊤ : Window) ⊓ ⊤)) k (π / 2) (π / 2)}, ?_, ?_⟩
  · filter_upwards [o1, worldStep B.flow hF (range q) (countable_range q), sample_ray B.flow hF (id_law k) (N32_3Fin.Smp.ray B.flow (B.left i).2),
      sample_ray B.flow hF (id_law k) (N32_3Fin.Smp.ray B.flow (B.left m).2)] with h h1 h2 ⟨a, h3⟩ ⟨b, h4⟩
    have h5 := h1.1
    rw [sub_self] at h5
    exact ⟨h2, a, b, h3, h4, h5⟩
  · rintro x ⟨Wx, a₁, a₂, hx1, hx2, hx⟩ y ⟨Wy, b₁, b₂, hy1, hy2, hy⟩ e1 e2
    have N₁ := Wx.nL _ (mem_range_self i)
    have N₂ := Wx.nL _ (mem_range_self m)
    obtain ⟨s, t, M⟩ := Wx.mL _ (mem_range_self i) _ (mem_range_self m)
    rw [hx1, hx2] at hx
    rw [hy1, hy2, ← e1, ← e2] at hy
    have h := idx_core B.flow N₁ N₂ M (U := (⊤ : Window) ⊓ ⊤) (eq_univ_of_forall fun x => ⟨trivial, trivial⟩) hx hy
    rw [hx1, hx2, hy1, hy2, ← e1, ← e2, N29_7Fin.groundIndex_sequence N₁, N29_7Fin.groundIndex_sequence N₂,
      N29_7Fin.groundIndex_sequence N₁, N29_7Fin.groundIndex_sequence N₂]
    omega

end IGBlueprint.Lib.N48_2Fin
