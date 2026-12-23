import IGBlueprint.Lib.N61_3FinCht

/-!
# Node 61.3: there is a cap for every compact set off the arc of the marks
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N61_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N33_1Fin (hd dh)
open IGBlueprint.Lib.N61_2Fin (pos ang pos_mono ang_mono ang_mem pos_ang ang_pos hd_real)
open IGBlueprint.Lib.N37_3Mu

variable {g β m M ρ : ℝ} {p : Prm}

/-- The radius of the cap, a little smaller. -/
def rr (p : Prm) (j : ℕ) : ℝ := p.2.2.1 - 1 / ((j : ℝ) + 1)

theorem rr_lt (p : Prm) (j : ℕ) : rr p j < p.2.2.1 := by unfold rr; have : 0 < 1 / ((j : ℝ) + 1) := by positivity
                                                         linarith

theorem ang_up (hg : g ∈ Ioo 0 (2 * π)) : ang (up g) 0 = 2 * π - g := by rw [N61_2Fin.ang_zero, up_arg hg]; ring

theorem bk_lt (hg : g ∈ Ioo m M) (hm : 0 < m) (hM : M < 2 * π) {x : ℝ} : x ∈ Bk g m M ↔ ang (up g) x ∈ Ioo (M - g) (m + 2 * π - g) := by
  have hg' : g ∈ Ioo 0 (2 * π) := ⟨hm.trans hg.1, hg.2.trans hM⟩
  have hu := up_mem hg'
  have a1 : M - g ∈ Ioo 0 (2 * π) := ⟨by linarith [hg.2], by linarith [hg.1, hg'.1]⟩
  have a2 : m + 2 * π - g ∈ Ioo 0 (2 * π) := ⟨by linarith [hg'.2], by linarith [hg.1]⟩
  constructor
  · intro h
    have h1 := ang_mono hu h.1
    have h2 := ang_mono hu h.2
    rw [ang_pos hu a1] at h1
    rw [ang_pos hu a2] at h2
    exact ⟨h1, h2⟩
  · intro h
    have h1 := pos_mono hu a1 (ang_mem hu x) h.1
    have h2 := pos_mono hu (ang_mem hu x) a2 h.2
    rw [pos_ang hu] at h1 h2
    exact ⟨h1, h2⟩

theorem zero_mem_bk (hg : g ∈ Ioo m M) (hm : 0 < m) (hM : M < 2 * π) : (0 : ℝ) ∈ Bk g m M := by
  have hg' : g ∈ Ioo 0 (2 * π) := ⟨hm.trans hg.1, hg.2.trans hM⟩
  rw [bk_lt hg hm hM, ang_up hg']
  constructor <;> linarith

/-- **A cap for a compact set.** -/
theorem exists_cap (hg : g ∈ Ioo m M) (hm : 0 < m) (hM : M < 2 * π) {F : Set ℂ} (hF : IsCompact F) (hsub : ∀ z ∈ F, ‖z‖ ≤ 1)
    (hav : ∀ z ∈ F, ∀ θ ∈ Icc (β - g + m) (β - g + M), z ≠ cis θ) : ∃ p, Ok g m M p ∧ ∃ j : ℕ, F ⊆ chO g β '' Reg p (rr p j) := by
  have hg' : g ∈ Ioo 0 (2 * π) := ⟨hm.trans hg.1, hg.2.trans hM⟩
  have hu := up_mem hg'
  set f : ℂ → ℂ := fun z => dh (up g) (cis (-β) * z) with hf
  have hne : ∀ z ∈ F, 1 - cis (-β) * z ≠ 0 := fun z hz h => by
    refine hav z hz β ⟨by linarith [hg.1], by linarith [hg.2]⟩ ?_
    have h1 : cis (-β) * z = 1 := by linear_combination -h
    have := congrArg (fun x => cis β * x) h1
    simpa [← mul_assoc, N36_2Fin.Rad.cis_mul_neg] using this
  have hfc : ContinuousOn f F := by
    unfold f dh
    exact ((continuous_const.sub ((continuous_const.mul continuous_id).mul continuous_const)).continuousOn).div
      (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn hne
  have hK := hF.image_of_continuousOn hfc
  have hinv : ∀ z ∈ F, chO g β (f z) = z := fun z hz => by
    unfold chO f
    rw [N33_1Fin.hd_dh hu (hne z hz), ← mul_assoc, N36_2Fin.Rad.cis_mul_neg, one_mul]
  have him : ∀ z ∈ F, 0 < (f z).im ∨ (f z).im = 0 ∧ (f z).re ∈ Bk g m M := fun z hz => by
    have h1 : ‖cis (-β) * z‖ = ‖z‖ := by rw [norm_mul, N36_2Fin.Rad.norm_cis, one_mul]
    rcases (hsub z hz).eq_or_lt with h2 | h2
    · have h3 : (f z).im = 0 := by
        show (dh (up g) (cis (-β) * z)).im = 0
        rw [N33_1Fin.dh_im, Complex.normSq_eq_norm_sq, h1, h2]; simp
      refine Or.inr ⟨h3, ?_⟩
      have e : (((f z).re : ℝ) : ℂ) = f z := Complex.ext (by simp) (by simpa using h3.symm)
      have h4 := hinv z hz
      rw [← e, chO_real hg'] at h4
      have h5 := ang_mem hu (f z).re
      rw [bk_lt hg hm hM]
      by_contra h6
      rw [mem_Ioo, not_and_or, not_lt, not_lt] at h6
      rcases h6 with h6 | h6
      · exact hav z hz _ ⟨by linarith [hg.1, h5.1], by linarith⟩ h4.symm
      · refine hav z hz (β + ang (up g) (f z).re - 2 * π) ⟨by linarith, by linarith [hg.2, h5.2]⟩ ?_
        refine h4.symm.trans ?_
        rw [sub_eq_add_neg, N36_2Fin.Rad.cis_add _ (-(2 * π)), N49_1Fin.cis_neg, N49_1Fin.cis_two_pi, inv_one, mul_one]
    · exact Or.inl (show (0 : ℝ) < _ from N33_1Fin.dh_mem hu (N33_1Fin.mem_D.2 (by rw [h1]; exact h2)))
  -- an interval for the real points
  have hI := zero_mem_bk hg hm hM
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (isOpen_Ioo : IsOpen (Bk g m M)) 0 hI
  set Kr : Set ℝ := Complex.re '' (f '' F ∩ {w | w.im = 0}) ∪ {-(δ / 2), δ / 2} with hKr
  have hKc : IsCompact Kr := ((hK.inter_right (isClosed_eq Complex.continuous_im continuous_const)).image Complex.continuous_re).union
    (Set.toFinite _).isCompact
  have hKne : Kr.Nonempty := ⟨δ / 2, Or.inr (by simp)⟩
  have hKI : Kr ⊆ Bk g m M := by
    rintro x (⟨_, ⟨⟨z, hz, rfl⟩, h0⟩, rfl⟩ | hx)
    · rcases him z hz with h | h
      · exact absurd h0 h.ne'
      · exact h.2
    · refine hball ?_
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]
      rcases hx with rfl | rfl
      · rw [abs_neg, abs_of_pos (half_pos hδ)]; linarith
      · rw [abs_of_pos (half_pos hδ)]; linarith
  obtain ⟨l, hl, hl'⟩ := hKc.exists_isLeast hKne
  obtain ⟨r, hr, hr'⟩ := hKc.exists_isGreatest hKne
  have hl0 : l < 0 := (hl' (Or.inr (by simp) : -(δ / 2) ∈ Kr)).trans_lt (by linarith)
  have hr0 : 0 < r := lt_of_lt_of_le (by linarith) (hr' (Or.inr (by simp) : δ / 2 ∈ Kr))
  obtain ⟨a, s, R, k, hG, hR⟩ := exists_params hK hl0 hr0 (fun w hw => by
    obtain ⟨z, hz, rfl⟩ := hw
    rcases him z hz with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h.1, hl' (Or.inl ⟨_, ⟨⟨z, hz, rfl⟩, h.1⟩, rfl⟩), hr' (Or.inl ⟨_, ⟨⟨z, hz, rfl⟩, h.1⟩, rfl⟩)⟩) isOpen_Ioo ordConnected_Ioo
    (hKI hl) (hKI hr)
  let q : Prm := (a, s, R, k)
  have hq : Ok g m M q := hG
  refine ⟨q, hq, ?_⟩
  have hnn : ∀ z ∈ F, 0 ≤ (f z).im := fun z hz => (him z hz).elim le_of_lt fun h => h.1.ge
  rcases F.eq_empty_or_nonempty with hF0 | hF0
  · exact ⟨0, by rw [hF0]; exact empty_subset _⟩
  have hGc : Continuous (gG q) := by
    have h1 := (shH (m := q.1) (k := q.2.2.2) (eps_pos hq).ne').symm.continuous
    exact h1.congr fun z => by
      apply (shH (m := q.1) (k := q.2.2.2) (eps_pos hq).ne').injective
      rw [Homeomorph.apply_symm_apply, shH_apply]
      exact (gF_gG hq z).symm
  obtain ⟨_, ⟨z₀, hz₀, rfl⟩, hmax⟩ := hK.exists_isMaxOn (hF0.image _) (hGc.norm.continuousOn)
  have h1 : ‖gG q (f z₀)‖ < R := hR _ ⟨z₀, hz₀, rfl⟩
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt (sub_pos.2 h1)
  refine ⟨j, fun z hz => ⟨f z, ⟨hnn z hz, ?_⟩, hinv z hz⟩⟩
  have h2 : ‖gG q (f z)‖ ≤ ‖gG q (f z₀)‖ := hmax ⟨z, hz, rfl⟩
  show _ ≤ (R : ℝ) - 1 / ((j : ℝ) + 1)
  linarith

end IGBlueprint.Lib.N61_3Fin
