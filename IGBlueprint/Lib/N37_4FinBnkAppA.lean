import IGBlueprint.Lib.N33_1FinIClk
import IGBlueprint.Lib.N5_4FinPt
import InteractingSLE.Spec.Sec5.Aux61RestartSlit
import QuantumZipper.Proofs.RS.OnePointFinalKoebe

/-!
# Node 37.4, part `Approach`: a slit off a closed set

`arc_reach`: a curve in `H` from `0` off a closed set can be replaced by a simple arc. `slit_blow`: this arc has a chordal driver which swallows the
end point `u` of the arc exactly at the end of the arc, and the conformal radius at `u` goes to `0` there (Koebe).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open QuantumZipper (fwdMap fwdHull logDerivFwd fwdMapInv H)
open QuantumZipper.FwdClock (fwdLogCR)

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint.Lib.N33_1Fin (ck Blow)

/-- `z` is the end of a simple arc from `0` in `H` off `A`. -/
def AppArc (A : Set ℂ) (z : ℂ) : Prop := ∃ α : ℝ → ℂ, ContinuousOn α (Icc 0 1) ∧ InjOn α (Icc 0 1) ∧ α 0 = 0 ∧ α 1 = z ∧ ∀ t ∈ Ioc (0 : ℝ) 1, α t ∈ H \ A

variable {A : Set ℂ}

theorem app_zero : (0 : ℂ) ∉ H := fun h => lt_irrefl (0 : ℝ) (by simpa using (show 0 < (0 : ℂ).im from h))

/-- An arc continued by a segment, which it meets only at its end. -/
theorem AppArc.glue {α : ℝ → ℂ} {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) (hc : ContinuousOn α (Icc 0 s)) (hi : InjOn α (Icc 0 s)) (h0 : α 0 = 0)
    (hA : ∀ t ∈ Ioc (0 : ℝ) s, α t ∈ H \ A) {z : ℂ} (hz : z ≠ α s) (hseg : segment ℝ (α s) z ⊆ H \ A)
    (hd : ∀ t ∈ Ico (0 : ℝ) s, α t ∉ segment ℝ (α s) z) : AppArc A z := by
  let l : ℝ → ℂ := fun t => α s + (((2 * t - 1 : ℝ)) : ℂ) * (z - α s)
  have hl : ∀ t ∈ Icc (1 / 2 : ℝ) 1, l t ∈ segment ℝ (α s) z := fun t ht => by
    rw [segment_eq_image']
    exact ⟨2 * t - 1, ⟨by linarith [ht.1], by linarith [ht.2]⟩, by simp only [l, Complex.real_smul]⟩
  let β : ℝ → ℂ := fun t => if t ≤ 1 / 2 then α (2 * s * t) else l t
  have hm : ∀ t ∈ Icc (0 : ℝ) (1 / 2), 2 * s * t ∈ Icc 0 s := fun t ht =>
    ⟨by have := hs.1; have := ht.1; positivity, by nlinarith [hs.1, ht.2]⟩
  have hhalf : α (2 * s * (1 / 2)) = l (1 / 2) := by
    simp only [l]; rw [show 2 * s * (1 / 2) = s by ring]; norm_num
  have hβ1 : ∀ t, t ≤ 1 / 2 → β t = α (2 * s * t) := fun t ht => ite_eq_left ht
  have hβ2 : ∀ t, 1 / 2 ≤ t → β t = l t := fun t ht => by
    rcases ht.eq_or_lt with rfl | h
    · rw [hβ1 _ le_rfl, hhalf]
    · exact ite_eq_right (not_le.2 h)
  refine ⟨β, ?_, ?_, ?_, ?_, ?_⟩
  · have e : Icc (0 : ℝ) 1 = Icc 0 (1 / 2) ∪ Icc (1 / 2) 1 := (Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm
    rw [e]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
    · exact (hc.comp (by fun_prop) hm).congr fun t ht => hβ1 t ht.2
    · exact (show Continuous l by fun_prop).continuousOn.congr fun t ht => hβ2 t ht.1
  · have key : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, a < b → β a ≠ β b := by
      intro a ha b hb hab he
      rcases le_total b (1 / 2) with h | h
      · rw [hβ1 a (hab.le.trans h), hβ1 b h] at he
        have := hi (hm a ⟨ha.1, hab.le.trans h⟩) (hm b ⟨hb.1, h⟩) he
        nlinarith [hs.1]
      rcases le_or_gt (1 / 2) a with h' | h'
      · rw [hβ2 a h', hβ2 b h] at he
        have h3 : (((2 * a - 1 : ℝ)) : ℂ) * (z - α s) = (((2 * b - 1 : ℝ)) : ℂ) * (z - α s) := add_left_cancel he
        have h4 := Complex.ofReal_injective (mul_right_cancel₀ (sub_ne_zero.2 hz) h3)
        linarith
      · rw [hβ1 a h'.le, hβ2 b h] at he
        refine hd (2 * s * a) ⟨(hm a ⟨ha.1, h'.le⟩).1, by nlinarith [hs.1]⟩ ?_
        rw [he]; exact hl b ⟨h, hb.2⟩
    intro a ha b hb he
    rcases lt_trichotomy a b with h | h | h
    · exact absurd he (key a ha b hb h)
    · exact h
    · exact absurd he.symm (key b hb a ha h)
  · rw [hβ1 0 (by norm_num), mul_zero, h0]
  · rw [hβ2 1 (by norm_num)]; simp only [l]; norm_num
  · intro t ht
    rcases le_total t (1 / 2) with h | h
    · rw [hβ1 t h]
      exact hA _ ⟨by have := hs.1; have := ht.1; positivity, (hm t ⟨ht.1.le, h⟩).2⟩
    · rw [hβ2 t h]; exact hseg (hl t ⟨h, ht.2⟩)

/-- In a ball off `A` all points are reached as soon as one is. -/
theorem AppArc.ball {p : ℂ} {r : ℝ} (hB : closedBall p r ⊆ H \ A) {y z : ℂ} (hy : y ∈ closedBall p r) (hz : z ∈ closedBall p r)
    (h : AppArc A y) : AppArc A z := by
  obtain ⟨α, hc, hi, h0, h1, hA⟩ := h
  let T : Set ℝ := Icc 0 1 ∩ α ⁻¹' closedBall p r
  have hT : IsCompact T := isCompact_Icc.of_isClosed_subset (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_closedBall) inter_subset_left
  obtain ⟨s, hs, hsm⟩ := hT.exists_isLeast ⟨1, ⟨zero_le_one, le_rfl⟩, by show α 1 ∈ closedBall p r; rw [h1]; exact hy⟩
  have hsb : α s ∈ closedBall p r := hs.2
  have hs0 : 0 < s := by
    refine lt_of_le_of_ne hs.1.1 fun h => ?_
    have h2 := (hB hsb).1
    rw [← h, h0] at h2
    exact app_zero h2
  have hsub : Icc 0 s ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right hs.1.2
  have hoff : ∀ t ∈ Ico (0 : ℝ) s, α t ∉ closedBall p r := fun t ht hn => absurd (hsm ⟨⟨ht.1, ht.2.le.trans hs.1.2⟩, hn⟩) (not_le.2 ht.2)
  by_cases hzs : z = α s
  · refine ⟨fun t => α (s * t), ?_, ?_, by simp [h0], by simp [hzs], fun t ht => hA _ ⟨mul_pos hs0 ht.1, ?_⟩⟩
    · exact hc.comp (by fun_prop) fun t ht => ⟨mul_nonneg hs0.le ht.1, by nlinarith [hs.1.2, ht.1, ht.2]⟩
    · intro a ha b hb he
      have := hi ⟨mul_nonneg hs0.le ha.1, by nlinarith [hs.1.2, ha.1, ha.2]⟩ ⟨mul_nonneg hs0.le hb.1, by nlinarith [hs.1.2, hb.1, hb.2]⟩ he
      exact mul_left_cancel₀ hs0.ne' this
    · nlinarith [hs.1.2, ht.1, ht.2]
  · have hseg : segment ℝ (α s) z ⊆ closedBall p r := (convex_closedBall p r).segment_subset hsb hz
    exact glue ⟨hs0, hs.1.2⟩ (hc.mono hsub) (hi.mono hsub) h0 (fun t ht => hA t ⟨ht.1, ht.2.trans hs.1.2⟩) hzs (hseg.trans hB)
      fun t ht hn => hoff t ht (hseg hn)

/-- **A curve off `A` can be replaced by a simple arc.** -/
theorem arc_reach (hA : IsClosed A) (h0 : (0 : ℂ) ∉ A) {γ : ℝ → ℂ} (hc : ContinuousOn γ (Icc 0 1)) (hγ0 : γ 0 = 0)
    (hγ : ∀ t ∈ Ioc (0 : ℝ) 1, γ t ∈ H \ A) : AppArc A (γ 1) := by
  have hHo : IsOpen (H \ A) := (isOpen_lt continuous_const Complex.continuous_im : IsOpen H).sdiff hA
  obtain ⟨r, hr, hrA⟩ := Metric.isOpen_iff.1 hA.isOpen_compl 0 h0
  -- the points near `0`
  have hnear : ∀ z ∈ H, ‖z‖ < r → AppArc A z := fun z hz hzr => by
    have hz0 : z ≠ 0 := fun h => app_zero (h ▸ hz)
    refine ⟨fun t => (t : ℂ) * z, by fun_prop, fun a _ b _ he => Complex.ofReal_injective (mul_right_cancel₀ hz0 he), by simp, by simp,
      fun t ht => ⟨?_, fun hn => hrA ?_ hn⟩⟩
    · show 0 < ((t : ℂ) * z).im
      rw [Complex.im_ofReal_mul]; exact mul_pos ht.1 hz
    · rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
      nlinarith [norm_nonneg z, ht.2]
  -- the reached times are open and closed
  have hball : ∀ z ∈ H \ A, ∃ r > 0, closedBall z r ⊆ H \ A := fun z hz => Metric.nhds_basis_closedBall.mem_iff.1 (hHo.mem_nhds hz)
  let R : Set ℂ := {z | AppArc A z}
  have hR1 : ∀ z ∈ H \ A, AppArc A z → ∀ᶠ y in 𝓝 z, AppArc A y := fun z hz h => by
    obtain ⟨r, hr, hB⟩ := hball z hz
    filter_upwards [closedBall_mem_nhds z hr] with y hy using h.ball hB (mem_closedBall_self hr.le) hy
  have hR2 : ∀ z ∈ H \ A, ¬ AppArc A z → ∀ᶠ y in 𝓝 z, ¬ AppArc A y := fun z hz h => by
    obtain ⟨r, hr, hB⟩ := hball z hz
    filter_upwards [closedBall_mem_nhds z hr] with y hy hn using h (hn.ball hB hy (mem_closedBall_self hr.le))
  have hP : IsPreconnected (γ '' Ioc 0 1) := isPreconnected_Ioc.image _ (hc.mono Ioc_subset_Icc_self)
  by_contra hn
  obtain ⟨t, ht, htr⟩ : ∃ t ∈ Ioc (0 : ℝ) 1, ‖γ t‖ < r := by
    have h1 : Tendsto (fun t => ‖γ t‖) (𝓝[Ioc 0 1] 0) (𝓝 0) := by
      have := (hc 0 ⟨le_rfl, zero_le_one⟩).norm.mono Ioc_subset_Icc_self
      simpa [ContinuousWithinAt, hγ0] using this
    have : (𝓝[Ioc (0 : ℝ) 1] 0).NeBot := left_nhdsWithin_Ioc_neBot one_pos
    obtain ⟨t, h2, h3⟩ := ((h1.eventually (gt_mem_nhds hr)).and self_mem_nhdsWithin).exists
    exact ⟨t, h3, h2⟩
  obtain ⟨z, ⟨s, hs, rfl⟩, h2, h3⟩ := hP {z | ∀ᶠ y in 𝓝 z, AppArc A y} {z | ∀ᶠ y in 𝓝 z, ¬ AppArc A y} isOpen_setOfPred_eventually_nhds isOpen_setOfPred_eventually_nhds
    (by
      rintro _ ⟨s, hs, rfl⟩
      by_cases h : AppArc A (γ s)
      · exact Or.inl (hR1 _ (hγ s hs) h)
      · exact Or.inr (hR2 _ (hγ s hs) h))
    ⟨γ t, ⟨t, ht, rfl⟩, hR1 _ (hγ t ht) (hnear _ (hγ t ht).1 htr)⟩ ⟨γ 1, ⟨1, ⟨one_pos, le_rfl⟩, rfl⟩, hR2 _ (hγ 1 ⟨one_pos, le_rfl⟩) hn⟩
  exact h3.self_of_nhds h2.self_of_nhds

/-- **Koebe**: a point of the hull near `z` makes the conformal radius at `z` small. -/
theorem koebe_hull {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0) {s : ℝ} (hs : 0 ≤ s) {p z : ℂ} (hp : p ∈ fwdHull W s) (hz : z ∈ H \ fwdHull W s) :
    QuantumZipper.CA.Koebe.koebeCovConst * Real.exp (fwdLogCR W s z) ≤ dist z p := by
  have hgz : fwdMap W s z ∈ H := QuantumZipper.FwdHolo.mapsTo_fwdMap hW hs hz
  have hfg : fwdMapInv W s (fwdMap W s z) = z := QuantumZipper.RS.fwdMapInv_fwdMap hW hW0 hs hz
  have hg := QuantumZipper.FwdHolo.hasDerivAt_fwdMap hW hs hz
  have hf : HasDerivAt (fwdMapInv W s) (deriv (fwdMapInv W s) (fwdMap W s z)) (fwdMap W s z) :=
    (QuantumZipper.RS.differentiableAt_fwdMapInv hW hW0 hs hgz).hasDerivAt
  have hopen : IsOpen (H \ fwdHull W s) := QuantumZipper.FwdHolo.isOpen_compl_fwdHull hW hs
  have hcomp : HasDerivAt (fwdMapInv W s ∘ fwdMap W s) (deriv (fwdMapInv W s) (fwdMap W s z) * Complex.exp (logDerivFwd W s z)) z := hf.comp z hg
  have hid : HasDerivAt (fwdMapInv W s ∘ fwdMap W s) 1 z := by
    refine (hasDerivAt_id z).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hz] with w hw
    exact QuantumZipper.RS.fwdMapInv_fwdMap hW hW0 hs hw
  have hnorm : ‖deriv (fwdMapInv W s) (fwdMap W s z)‖ = Real.exp (-(logDerivFwd W s z).re) := by
    have h1 := congrArg norm (hcomp.unique hid)
    rw [norm_mul, Complex.norm_exp, norm_one] at h1
    rw [Real.exp_neg]; exact eq_inv_of_mul_eq_one_left h1
  have hK := QuantumZipper.CA.Koebe.infDist_compl_image_ge (QuantumZipper.RS.differentiableOn_fwdMapInv hW hW0 hs)
    (QuantumZipper.RS.injOn_fwdMapInv hW hW0 hs) (z := fwdMap W s z) hgz
  have himg : fwdMapInv W s '' {z : ℂ | 0 < z.im} = H \ fwdHull W s := QuantumZipper.RS.image_fwdMapInv_H hW hW0 hs
  rw [hfg, himg, hnorm] at hK
  have hexp : Real.exp (fwdLogCR W s z) = (fwdMap W s z).im * Real.exp (-(logDerivFwd W s z).re) := by
    rw [fwdLogCR, Real.exp_sub, Real.exp_log hgz, Real.exp_neg, div_eq_mul_inv]
  rw [hexp, ← mul_assoc]
  exact hK.trans (infDist_le_dist_of_mem fun h => h.2 hp)

/-- **The slit.** A chordal driver which swallows `u` by its tip, with all earlier hulls in a closed set `S` off `A`. -/
theorem slit_blow (hA : IsClosed A) (h0 : (0 : ℂ) ∉ A) {γ : ℝ → ℂ} (hc : ContinuousOn γ (Icc 0 1)) (hγ0 : γ 0 = 0)
    (hγ : ∀ t ∈ Ioc (0 : ℝ) 1, γ t ∈ H \ A) : ∃ (W : ℝ → ℝ) (τ : ℝ) (S : Set ℂ), Blow W (γ 1) τ ∧ IsClosed S ∧ (0 : ℂ) ∈ S ∧ Disjoint S A ∧
      ∀ t < τ, fwdHull W t ⊆ S := by
  obtain ⟨α, ac, ai, a0, a1, aA⟩ := arc_reach hA h0 hc hγ0 hγ
  have hu : γ 1 ∈ H := (hγ 1 ⟨one_pos, le_rfl⟩).1
  obtain ⟨W, hW, hW0, σ, hσ0, hσm, hσc, hσ⟩ := InteractingSLE.Sec5.Aux61Restart.exists_driver_of_compact_slit one_pos ac ai a0 fun t ht => (aA t ht).1
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hhull : ∀ s ∈ Icc (0 : ℝ) 1, fwdHull W (σ s) = α '' Ioc 0 s := fun s hs => (hσ s hs).2.1
  have hsurj : ∀ t, 0 ≤ t → t < σ 1 → ∃ s ∈ Ico (0 : ℝ) 1, σ s = t := fun t ht ht1 => by
    obtain ⟨s, hs, e⟩ := intermediate_value_Icc zero_le_one hσc ⟨by rw [hσ0]; exact ht, ht1.le⟩
    refine ⟨s, ⟨hs.1, lt_of_le_of_ne hs.2 fun h => ?_⟩, e⟩
    rw [h] at e; exact ht1.ne' e
  have hσ1 : 0 < σ 1 := hσ0 ▸ hσm h01 h11 one_pos
  have hlive : ∀ t, 0 ≤ t → t < σ 1 → γ 1 ∈ H \ fwdHull W t := fun t ht ht1 => by
    obtain ⟨s, hs, rfl⟩ := hsurj t ht ht1
    refine ⟨hu, ?_⟩
    rw [hhull s ⟨hs.1, hs.2.le⟩]
    rintro ⟨r, hr, e⟩
    rw [← a1] at e
    exact absurd (ai ⟨hr.1.le, hr.2.trans hs.2.le⟩ h11 e) (hr.2.trans_lt hs.2).ne
  have hdead : γ 1 ∈ fwdHull W (σ 1) := by rw [hhull 1 h11, ← a1]; exact ⟨1, ⟨one_pos, le_rfl⟩, rfl⟩
  refine ⟨W, σ 1, α '' Icc 0 1, ⟨hW, hW0, hu, hlive, fun t ht => QuantumZipper.fwdHull_mono.1 ht hdead, fun M => ?_⟩,
    (isCompact_Icc.image_of_continuousOn ac).isClosed, ⟨0, h01, a0⟩, ?_, fun t ht => ?_⟩
  · have hc0 := QuantumZipper.CA.Koebe.koebeCovConst_pos
    have hlim : Tendsto (fun s => dist (γ 1) (α s)) (𝓝[Ioo 0 1] 1) (𝓝 0) := by
      have h1 := ((ac 1 h11).mono Ioo_subset_Icc_self).tendsto.dist (tendsto_const_nhds (x := γ 1))
      rw [a1, dist_self] at h1
      exact h1.congr fun s => dist_comm _ _
    have : (𝓝[Ioo (0 : ℝ) 1] 1).NeBot := right_nhdsWithin_Ioo_neBot one_pos
    obtain ⟨s, h1, h2⟩ := ((hlim.eventually (gt_mem_nhds (mul_pos hc0 (Real.exp_pos (Real.log (γ 1).im - M))))).and self_mem_nhdsWithin).exists
    have hsI : s ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self h2
    have hs1 : σ s < σ 1 := hσm hsI h11 h2.2
    have h3 := koebe_hull hW hW0 (hσ s hsI).1 (p := α s) (by rw [hhull s hsI]; exact ⟨s, ⟨h2.1, le_rfl⟩, rfl⟩) (hlive _ (hσ s hsI).1 hs1)
    have h4 := Real.exp_lt_exp.1 (lt_of_mul_lt_mul_left (h3.trans_lt h1) hc0.le)
    exact ⟨σ s, (hσ s hsI).1, hs1, by unfold ck; linarith⟩
  · rw [disjoint_left]
    rintro _ ⟨t, ht, rfl⟩ hn
    rcases ht.1.eq_or_lt with h | h
    · rw [← h, a0] at hn; exact h0 hn
    · exact (aA t ⟨h, ht.2⟩).2 hn
  · exact (QuantumZipper.fwdHull_mono.1 ht.le).trans (by rw [hhull 1 h11]; exact image_mono Ioc_subset_Icc_self)

end IGBlueprint.Lib.N37_4Fin
