import IGBlueprint.Lib.N27_1FinDsC

/-!
# Node 27.1: the bank chart of the receiver and its boundary values

`exists_chart`: at an isolated visit before the live time `q` the receiver has a bank chart, on either side,
in any neighbourhood of the visit; this chart is a bank chart of the remaining domain, and the mean of the
field given the receiver's past has the constant value `d.sign * lam k` on its real points, after the
subtraction of the argument of the chart. The hypothesis on the mean is the conclusion of piece Q14.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Lib.N27_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_7Fin (Psi Lam)

variable {U : Window} {z : ℂ} {k θ : ℝ} {γ : Ray} {e : PlaneRay} {q s : ℝ} {d : Side}

/-- The values of the mean `m` at the banks of the past of `e`, as in `N27_1Q14.posterior`. -/
def BankValue (k : ℝ) (z : ℂ) (θ : ℝ) (a : Passage) (W : Window) (m : ℂ → ℝ) (e : PlaneRay) (q : ℝ) : Prop :=
  ∀ (d : Side) (q' : ℚ) (y₀ r : ℝ), (q' : ℝ) < q → 0 < r →
    (∀ u ∈ Ioo (-r) r, y₀ + u + e.U q' ∈ d.select (Ioo (-e.X q') 0) (Ioo 0 (2 * π - e.X q'))) →
    ∀ F : ℂ ≃ₜ ℂ, F '' (Complex.ofReal '' Ioo (-1) 1) ⊆ a.earlier q' → F '' (H ∩ D) ⊆ points W →
    ∀ t ∈ Ioo (-1 : ℝ) 1, ∀ u ∈ Ioo (-r) r,
    Tendsto (fun w => Complex.exp (N29_7Fin.Psi e q' (y₀ + w)) + z) (𝓝[halfDisk r] (u : ℂ))
      (𝓝[F '' (H ∩ D)] (F t)) →
    Tendsto (fun w => m (Complex.exp (N29_7Fin.Psi e q' (y₀ + w)) + z) + θ * chi k -
        chi k * (N29_7Fin.Lam e q' (y₀ + w, y₀ + w) + (N29_7Fin.Psi e q' (y₀ + w)).im))
      (𝓝[halfDisk r] (u : ℂ)) (𝓝 (d.sign * lam k))

theorem exists_chart (hR : Reads U z γ e q) (he : N29_7Fin.Fine e) (hsq : s < q)
    (hs : (Passage.ray U z γ k θ).isolatedIn ((Passage.ray U z γ k θ).I ∩ Iic q) s) {f : Flattening}
    (hf : f.straight (Passage.ray U z γ k θ) s) {W : Window} {m : ℂ → ℝ}
    (hW : points W = points U \ (Passage.ray U z γ k θ).earlier q)
    (hbank : BankValue k z θ (Passage.ray U z γ k θ) W m e q) {O : Set ℂ} (hO : IsOpen O) (hOU : O ⊆ points U)
    (hsO : (Passage.ray U z γ k θ).pos s ∈ O) (d : Side) :
    ∃ (r : ℝ) (φ : ℂ → ℂ) (A : ℂ → ℂ → ℝ) (T : ℝ → ℝ),
      Bank d e ((Homeomorph.addRight z).trans f.F) (fun a b => f.L (a + z) (b + z)) q s r φ A T ∧
      bankChart (points W) r (fun w => φ w + z) ∧ Lift (halfDisk r) (fun w => φ w + z) (fun w => A w w) ∧
      (∀ x ∈ Ioo (-r) r, Tendsto (fun w => m (φ w + z) - chi k * (A w w - θ)) (𝓝[halfDisk r] (x : ℂ))
        (𝓝 (d.sign * lam k))) ∧
      (∀ w ∈ shd r, φ w + z ∈ O) ∧
      ∀ x ∈ Ioo (-r) r, ∀ N ∈ 𝓝 (T x), e.η (T x) ∉ closure (e.η '' (Iic q \ N)) := by
  obtain ⟨δ, ε, hS⟩ := hR.str he hsq hs hf
  set F := (Homeomorph.addRight z).trans f.F with hFd
  have hηc : Continuous e.η := by
    have : e.η = fun t => cexp (e.tipLog t) := funext fun t => (he.exp t).symm
    rw [this]; exact Complex.continuous_exp.comp he.cont
  obtain ⟨t, y₀, r₀, T, hst, htq, hloc, hT0, hball, htI, hFt, hB⟩ := exists_Bank he hS d
  set φ := ph e t y₀ with hφd
  have hsI : s ∈ Icc (s - δ) (s + δ) := ⟨by linarith [hS.dpos], by linarith [hS.dpos]⟩
  have hFs : F (e.η s) = 0 := hS.zero
  have hη : 0 < (F (e.η t)).re := by
    have := hS.mono hsI (Ioo_subset_Icc_self htI) hst
    simpa [hFs] using this
  have hpE : ∀ p, p + z ∉ (Passage.ray U z γ k θ).earlier q ↔ p ≠ 0 ∧ ∀ u ≤ q, p ≠ e.η u := fun p => by
    rw [hR.earlier he le_rfl]
    constructor
    · intro hh
      refine ⟨fun h0 => hh (.inl (by rw [h0, zero_add])), fun u hu hp => hh (.inr ⟨u, hu, by rw [hp]⟩)⟩
    · rintro ⟨h0, h1⟩ (h2 | ⟨u, hu, h2⟩)
      · exact h0 (by simpa using h2)
      · exact h1 u hu (add_right_cancel h2).symm
  -- the size of the collar
  have hO' : {v | F.symm v + z ∈ O} ∈ 𝓝 (0 : ℂ) := by
    refine (hO.preimage (F.symm.continuous.add continuous_const)).mem_nhds ?_
    show F.symm 0 + z ∈ O
    rw [← hFs, F.symm_apply_apply, ← hR.pos (k := k) (θ := θ) he hsq.le]
    exact hsO
  obtain ⟨ε₂, hε₂, hb₂⟩ := Metric.mem_nhds_iff.1 hO'
  set ε' := min ε₂ (min ε (F (e.η t)).re) with hε'
  have h0ε : 0 < ε' := lt_min hε₂ (lt_min hS.epos hη)
  have hεε : ε' ≤ ε := (min_le_right _ _).trans (min_le_left _ _)
  have hεt : ε' ≤ (F (e.η t)).re := (min_le_right _ _).trans (min_le_right _ _)
  have hS' := hS.shrink h0ε hεε
  have hεc : (ε' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h0ε.ne'
  have hinO : ∀ p, F p ∈ ball (0 : ℂ) ε' → p + z ∈ O := fun p hp => by
    have := hb₂ (ball_subset_ball (min_le_left _ _) hp)
    rwa [mem_ofPred_eq, F.symm_apply_apply] at this
  -- the size of the chart
  have h0r : (0 : ℂ) ∈ shd r₀ := ⟨by simp, by simpa using hB.rpos⟩
  have hφ0 : φ 0 = e.η s := by
    have := (hB.time 0 ⟨by linarith [hB.rpos], hB.rpos⟩).2
    rw [hB.zero] at this
    simpa using this
  have hFφ : ContinuousOn (fun w => F (φ w)) (shd r₀) := F.continuous.comp_continuousOn hB.cont
  have h1 : ∀ᶠ w in 𝓝[shd r₀] (0 : ℂ), F (φ w) ∈ ball (0 : ℂ) ε' := by
    refine hFφ 0 h0r (isOpen_ball.mem_nhds ?_)
    show F (φ 0) ∈ _
    rw [hφ0, hFs]; exact mem_ball_self h0ε
  obtain ⟨r₁, hr₁, hb₁⟩ := Metric.mem_nhdsWithin_iff.1 h1
  set r := min r₀ r₁ with hr
  have h0 : 0 < r := lt_min hB.rpos hr₁
  have hr0 : r ≤ r₀ := min_le_left _ _
  have hFb : ∀ w ∈ shd r, F (φ w) ∈ ball (0 : ℂ) ε' := fun w hw =>
    hb₁ ⟨mem_ball_zero_iff.2 (hw.2.trans_le (min_le_right _ _)), shd_sub hr0 hw⟩
  have hB' := hB.shrink h0 hr0
  have hin : ∀ w ∈ halfDisk r, φ w + z ∈ points W := fun w hw => by
    rw [hW]
    exact ⟨hOU (hinO _ (hFb w (half_shd hw))), (hpE _).2 (hB'.out w hw)⟩
  refine ⟨r, φ, Ar e t y₀, fun x => T (y₀ + x), hB', ⟨h0, hB'.diff.add_const _, ?_, hin, ?_⟩, ⟨?_, ?_⟩, ?_,
    fun w hw => hinO _ (hFb w hw), ?_⟩
  · exact fun v hv w hw h => hB'.inj (half_shd hv) (half_shd hw) (add_right_cancel h)
  · -- compact sets are left at the real points
    intro x hx L hL hLc
    have h2 : φ (x : ℂ) + z ∉ L := fun hh => by
      have h3 := hW ▸ hL hh
      have h4 := hB'.time x hx
      exact ((hpE _).1 h3.2).2 _ h4.1.le h4.2
    have h3 : Tendsto (fun w => φ w + z) (𝓝[halfDisk r] (x : ℂ)) (𝓝 (φ (x : ℂ) + z)) :=
      ((hB'.cont _ (real_shd hx)).mono half_shd).add_const z
    exact h3 (hLc.isClosed.isOpen_compl.mem_nhds h2)
  · exact hB'.acont.comp (f := fun w : ℂ => (w, w)) (by fun_prop) fun w hw =>
      ⟨half_shd hw, half_shd hw, fun _ => hw.1⟩
  · intro w hw
    rw [deriv_add_const]
    exact hB'.adiag w hw
  · -- the boundary values
    intro x hx
    have hbk := hbank d t y₀ r htq h0 (fun u hu => by
      have h2 := hloc.bank u (Ioo_subset_Ioo (by linarith) hr0 hu)
      cases d
      · exact h2
      · exact h2) (collar d F z hεc) ?_ ?_ ((F (φ x)).re / ε') ?_ x hx ?_
    · refine hbk.congr' (Eventually.of_forall fun w => ?_)
      show _ = m (φ w + z) - chi k * (Lam e t (y₀ + w, y₀ + w) + expTurn (Psi e t (y₀ + w)) (Psi e t (y₀ + w)) - θ)
      have h2 : expTurn (Psi e t (y₀ + w)) (Psi e t (y₀ + w)) = (Psi e t (y₀ + w)).im := by
        unfold expTurn; simp
      rw [h2, hφd]
      unfold ph
      ring
    · -- the axis of the collar is in the past at the time `t`
      rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      rw [hR.earlier he htq.le, collar_apply, flip_real, ← Complex.ofReal_mul]
      have h2 : ε' * v ∈ Ioo (-ε') ε' := ⟨by nlinarith [hv.1], by nlinarith [hv.2]⟩
      obtain ⟨u, hu, hue⟩ := hS'.cover _ h2
      have h3 : u < t := by
        refine (hS.time_lt (Ioo_subset_Icc_self hu) (Ioo_subset_Icc_self htI)).1 ?_
        rw [hue, Complex.ofReal_re]
        exact h2.2.trans_le hεt
      refine .inr ⟨u, h3.le, ?_⟩
      show e.η u + z = _
      rw [← hue, F.symm_apply_apply]
    · -- the collar is in the remaining domain
      rintro _ ⟨v, hv, rfl⟩
      have h2 : F (F.symm (ε' * flip d v)) = ε' * flip d v := F.apply_symm_apply _
      have h3 : F (F.symm (ε' * flip d v)) ∈ ball (0 : ℂ) ε' := by
        rw [h2, mem_ball_zero_iff, norm_mul, flip_norm, Complex.norm_real, Real.norm_of_nonneg h0ε.le]
        have : ‖v‖ < 1 := mem_ball_zero_iff.1 hv.2
        nlinarith
      rw [collar_apply, hW]
      refine ⟨hOU (hinO _ h3), (hpE _).2 ⟨fun h4 => ?_, fun u hu h4 => ?_⟩⟩
      · rw [h4] at h3; exact hS'.seed h3
      · rw [h4] at h3 h2
        have h5 := hS.flat u (Ioo_subset_Icc_self (hS'.away u hu h3))
        rw [h2, Complex.im_ofReal_mul, flip_im] at h5
        have h6 : 0 < v.im := hv.1
        rcases side_ne_zero d with h7 | h7 <;> rw [h7] at h5 <;> nlinarith
    · have h2 := hFb _ (real_shd hx)
      have h3 : |(F (φ x)).re| < ε' := (Complex.abs_re_le_norm _).trans_lt (mem_ball_zero_iff.1 h2)
      rw [abs_lt] at h3
      exact ⟨by rw [lt_div_iff₀ h0ε]; linarith, by rw [div_lt_iff₀ h0ε]; linarith⟩
    · have h2 : collar d F z hεc (((F (φ x)).re / ε' : ℝ) : ℂ) = φ x + z := by
        rw [← collar_eq (d := d) (z := z) (F := F) hεc (φ x)]
        congr 1
        have h3 : F (φ x) = ((F (φ x)).re : ℂ) :=
          Complex.ext (by simp) (by simpa using hB'.real x hx)
        rw [h3, ← Complex.ofReal_div, flip_real, Complex.ofReal_re]
      rw [h2]
      refine tendsto_nhdsWithin_iff.2 ⟨((hB'.cont _ (real_shd hx)).mono half_shd).add_const z, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with w hw
      refine ⟨flip d (F (φ w) / ε'), ⟨?_, ?_⟩, collar_eq hεc _⟩
      · show 0 < (flip d (F (φ w) / ε')).im
        rw [flip_im, Complex.div_ofReal_im]
        have h3 := hB'.side w hw
        rw [← mul_div_assoc, ← neg_div]
        exact div_pos (by linarith) h0ε
      · refine mem_ball_zero_iff.2 ?_
        rw [flip_norm, norm_div, Complex.norm_real, Real.norm_of_nonneg h0ε.le, div_lt_one h0ε]
        exact mem_ball_zero_iff.1 (hFb w (half_shd hw))
  · intro x hx
    have h2 := hB'.time x hx
    refine hS.iso_near hηc h2.1.le ?_
    rw [← h2.2]
    exact ball_subset_ball hεε (hFb _ (real_shd hx))

end IGBlueprint.Lib.N27_1Fin
