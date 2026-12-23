import IGBlueprint.Lib.N79_1FobEqu
import IGBlueprint.Lib.N79_1FobNoi
import IGBlueprint.Lib.N40_2RepOrg

/-!
# Node 79.1, second line: the mean of the survey is the survivor mean

`mean_eq`: the free arc by `ArcStep`, the banks by `HeightStep` and `BirthStep`, the growth by `GrowStep`, and `eq_of_same`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Fob

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Fog IGBlueprint.Lib.N79_1F IGBlueprint.Lib.N24_2Fin

variable {p : PairParameters}

theorem Same.symm {r : Radial} {t : ℝ≥0} {θ : ℝ} {f g : ℂ → ℝ} (h : Same r t θ f g) : Same r t θ g f := by
  have h1 := h.neg
  rw [neg_zero] at h1
  exact h1.congr fun w => neg_sub _ _

theorem Same.trans {r : Radial} {t : ℝ≥0} {θ : ℝ} {f g l : ℂ → ℝ} (h : Same r t θ f g) (h' : Same r t θ g l) : Same r t θ f l := by
  have h1 := h.add h'
  rw [add_zero] at h1
  exact h1.congr fun w => sub_add_sub_cancel _ _ _

theorem cis_turn (θ : ℝ) (n : ℤ) : cis (θ + n * (2 * π)) = cis θ := by
  unfold cis
  exact Complex.exp_eq_exp_iff_exists_int.2 ⟨n, by push_cast; ring⟩

/-- The two lines have lifts which fit the field. -/
theorem ae_lifts (hp : p.good) : ∀ᵐ k ∂wpField (ps p).r, ∃ i j : ℤ, Lifts p k i j := by
  have hg := ps_good hp
  have hq : (ps p).q < 4 := hp.1.2
  have hr := N21_2.seed_r_pos hg
  have h1 : ∀ᵐ h ∂wpField (ps p).r, (planeVersion (ps p) (h.raise p.d)).generated ∧
      ∃ i : ℤ, ((planeVersion (ps p) (h.raise p.d)).addIndex i).aligned (ps p) (h.raise p.d).rep := by
    have h0 := N40_2Rep.ae_version_aligned hg hq
    rw [← N29_1.wpField_map_raise hg p.d] at h0
    exact ae_of_ae_map (N29_1.measurable_modField_raise hr p.d).aemeasurable h0
  filter_upwards [N40_2Rep.ae_version_aligned hg hq, h1] with h ⟨_, i, hi⟩ ⟨hG, j, hj⟩
  obtain ⟨n, hn⟩ := N21_2.reduce_eq_iff.1 (N21_2.reduce_rep hr (h.raise p.d))
  refine ⟨i, j + n, hi, ?_⟩
  have h3 := N29_1.aligned_add_int (N24_5Ray.atTip_of_generated hG 0).1 hj n
  rwa [← hn] at h3

/-- The order of the marks of a path of the word of the second line. -/
theorem marks_order {r : Radial} {w v α β : ℝ} (h : Marked r (forceWord w v α β)) (t : ℝ≥0) :
    r.W t ≤ r.V 0 t ∧ r.V 0 t ≤ r.V 1 t ∧ r.V 1 t ≤ r.V 2 t + 2 * π ∧ r.V 2 t + 2 * π ≤ r.W t + 2 * π := by
  obtain ⟨-, -, -, h4⟩ := h
  have ho := (h4 t).1
  have e0 : (r.atCut (forceWord w v α β) t).gap (0 : Fin 3) = r.V 0 t - r.W t := by
    show r.V 0 t + 2 * π * ((0 : ℤ) : ℝ) - r.W t = _
    push_cast; ring
  have e1 : (r.atCut (forceWord w v α β) t).gap (1 : Fin 3) = r.V 1 t - r.W t := by
    show r.V 1 t + 2 * π * ((0 : ℤ) : ℝ) - r.W t = _
    push_cast; ring
  have e2 : (r.atCut (forceWord w v α β) t).gap (2 : Fin 3) = r.V 2 t + 2 * π - r.W t := by
    show r.V 2 t + 2 * π * ((1 : ℤ) : ℝ) - r.W t = _
    push_cast; ring
  have a1 := ho.1 (show (0 : Fin 3) ≤ (1 : Fin 3) by decide)
  have a2 := ho.1 (show (1 : Fin 3) ≤ (2 : Fin 3) by decide)
  have b0 := (ho.2 (0 : Fin 3)).1
  have b2 := (ho.2 (2 : Fin 3)).2
  rw [e0] at a1 b0
  rw [e1] at a1 a2
  rw [e2] at a2 b2
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- **The mean of the survey is the survivor mean.** -/
theorem mean_eq (hp : p.good) (h3 : HeightStep) (h4 : ArcStep) (h5 : GrowStep) (h6 : BirthStep) {v : ℝ} {Y : Smp p → Radial} {φ : Smp p → DiskField}
    (hYm : Measurable Y) (hY : ∀ᵐ k ∂wpField (ps p).r, Carries p v k (Y k)) (hφ : Starts p v φ) {t : ℝ≥0} {M : Smp p → ℂ → ℝ} (hM : Cut p Y φ t M)
    (hB : ∀ᵐ k ∂wpField (ps p).r,
      (∀ θ ∈ Ioo ((Y k).V 0 t) ((Y k).V 2 t + 2 * π), θ ≠ (Y k).V 1 t → Same (Y k) t θ (M k) ((fore p v (gap p k)).harmonic p.q (cst p))) ∧
      ∀ i j : ℤ, Lifts p k i j → ∀ T : ℝ≥0 → ℝ, Clock p v k (Y k) T → ∀ θ : ℝ, ∀ u : ℝ≥0, Born (Y k) t θ u → ∀ a : ℚ, T u < a → (a : ℝ) < T t →
        Same (Y k) t θ (M k) (lineMean p v k i j a)) :
    ∀ᵐ k ∂wpField (ps p).r, ∀ z ∈ (Y k).dom t, M k z = (Y k).survivorMean (fore p v (gap p k)) p.q 0 (cst p) t z := by
  obtain ⟨B, hBd⟩ := fore_bdd p v
  have hdom : ∀ᵐ k ∂wpField (ps p).r, IsOpen ((Y k).dom t) ∧ (Y k).dom t ⊆ D := hY.mono fun k hk =>
    ⟨RadGen.isOpen_radialDomain (hk.marked.1.1.comp continuous_real_toNNReal).continuousOn, fun _ h => RadSew.radialDomain_subset_D h⟩
  have hgr := h5 (Gt p Y t) (wpField (ps p).r) φ (fun k => (fore p v (gap p k)).harmonic p.q (cst p)) M (fun k => (Y k).dom t) B
    (N21_3.readSigma_le _ _) (noise hp hφ) (hY.mono fun k hk => ⟨fore_cont v _, fun z _ => hBd _ hk.mem z⟩)
    (by filter_upwards [hdom, hM.harm] with k a b using ⟨a.1, a.2, b⟩) hM.char
  filter_upwards [hY, hgr, hB, h3 p hp v Y hYm hY, h6 p hp v Y hYm hY, ae_lifts hp, hM.harm] with k hk hg hb hh hbt hl hharm
  obtain ⟨i, j, hij⟩ := hl
  obtain ⟨T, hT1, hT2, hT3⟩ := hk.line
  set r := Y k with hr
  obtain ⟨o1, o2, o3, o4⟩ := marks_order hk.marked t
  set N : Set ℝ := {θ : ℝ | θ ∈ Ioo (r.W t) (r.V 0 t) ∪ Ioo (r.V 2 t + 2 * π) (r.W t + 2 * π) ∧ ∀ u, ¬Born r t θ u} with hN
  have hE : (cis '' ({r.W t, r.V 0 t, r.V 1 t, r.V 2 t + 2 * π} ∪ N)).Finite := ((by simp : Set.Finite _).union (hbt t)).image _
  refine eq_of_same hk.marked.1.1 (hk.gen t) hharm hg _ _ _ hE fun θ₀ hθ₀ => ?_
  -- the representative in the window of the driver
  obtain ⟨n, hn⟩ : ∃ n : ℤ, θ₀ + n * (2 * π) ∈ Ioc (r.W t) (r.W t + 2 * π) := by
    refine ⟨-toIocDiv Real.two_pi_pos (r.W t) θ₀, ?_⟩
    have h := sub_toIocDiv_zsmul_mem_Ioc Real.two_pi_pos (r.W t) θ₀
    rw [zsmul_eq_mul] at h
    push_cast
    rw [neg_mul, ← sub_eq_add_neg]; exact h
  set θ := θ₀ + n * (2 * π) with hθ
  have hc : cis θ = cis θ₀ := cis_turn θ₀ n
  have hne : ∀ y ∈ ({r.W t, r.V 0 t, r.V 1 t, r.V 2 t + 2 * π} ∪ N : Set ℝ), θ ≠ y := fun y hy e => hθ₀ (hc ▸ ⟨y, hy, by rw [e]⟩)
  have hW : θ ≠ r.W t + 2 * π := fun e => hθ₀ (hc ▸ ⟨r.W t, Or.inl (by simp), by
    rw [e]; have := cis_turn (r.W t) 1; push_cast at this; rw [one_mul] at this; exact this.symm⟩)
  have hNb : θ ∉ N := fun h => hne θ (Or.inr h) rfl
  suffices h : Same r t θ (M k) (r.survivorMean (fore p v (gap p k)) p.q 0 (cst p) t) by
    unfold Same at h ⊢
    rwa [hc] at h
  have h2π : θ < r.W t + 2 * π := lt_of_le_of_ne hn.2 hW
  have bank : θ ∈ Ioo (r.W t) (r.V 0 t) ∪ Ioo (r.V 2 t + 2 * π) (r.W t + 2 * π) →
      Same r t θ (M k) (r.survivorMean (fore p v (gap p k)) p.q 0 (cst p) t) := fun h => by
    obtain ⟨u, hu⟩ : ∃ u, Born r t θ u := by
      by_contra h0
      exact hNb ⟨h, not_exists.1 h0⟩
    obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (hT2 hu.1 (hu.1.trans hu.2.1) hu.2.1)
    exact (hb.2 i j hij T ⟨hT1, hT2, hT3⟩ θ u hu a ha1 ha2).trans (hh i j hij T ⟨hT1, hT2, hT3⟩ t θ u hu a ha1 ha2)
  have g1 : θ ≠ r.V 0 t := hne _ (Or.inl (by simp))
  have g2 : θ ≠ r.V 1 t := hne _ (Or.inl (by simp))
  have g3 : θ ≠ r.V 2 t + 2 * π := hne _ (Or.inl (by simp))
  rcases lt_or_gt_of_ne g1 with h | h
  · exact bank (Or.inl ⟨hn.1, h⟩)
  rcases lt_or_gt_of_ne g3 with h' | h'
  · have hx : v + gap p k - v ∈ Ioo 0 (2 * π) := by rw [add_sub_cancel_left]; exact hk.mem
    exact (hb.1 θ ⟨h, h'⟩ g2).trans (h4 p.q (cst p) (v + gap p k) v p.right p.left r hp.1.1 hx hk.marked hk.gen t θ ⟨h, h'⟩ g2).symm
  · exact bank (Or.inr ⟨h', h2π⟩)

end IGBlueprint.Lib.N79_1Fob
