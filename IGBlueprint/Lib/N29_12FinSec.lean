import IGBlueprint.Lib.N28_2FinCo
import IGBlueprint.Lib.N29_1Secants
import IGBlueprint.RegularStarts

/-!
# Node 29.12: secant angles of a regular path

`exists_secants`: a continuous path which is a local arc at every positive time has a continuous
angle of the secants near every positive time. Hence `offRay_localArc`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N29_12Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin

/-- The radii of the simple neighborhoods of a time. -/
def simp (f : ℝ → ℂ) (s : ℝ) : Set ℝ := {r | 0 ≤ r ∧ r ≤ 1 ∧ InjOn f (Icc (s - r) (s + r))}

def rad (f : ℝ → ℂ) (s : ℝ) : ℝ := sSup (simp f s)

variable {f : ℝ → ℂ}

theorem zero_mem_simp (s : ℝ) : (0 : ℝ) ∈ simp f s := by
  refine ⟨le_rfl, zero_le_one, ?_⟩
  rw [sub_zero, add_zero, Icc_self]
  exact injOn_singleton _ _

theorem bdd_simp (s : ℝ) : BddAbove (simp f s) := ⟨1, fun _ h => h.2.1⟩

theorem rad_nonneg (s : ℝ) : 0 ≤ rad f s := le_csSup (bdd_simp s) (zero_mem_simp s)

theorem rad_sub_le (s t : ℝ) : rad f s - |s - t| ≤ rad f t := by
  rw [sub_le_iff_le_add]
  refine csSup_le ⟨0, zero_mem_simp s⟩ fun r hr => ?_
  rcases le_or_gt r |s - t| with h | h
  · linarith [rad_nonneg (f := f) t]
  · have h1 := abs_le.1 (le_refl |s - t|)
    have : r - |s - t| ∈ simp f t := ⟨by linarith, by linarith [abs_nonneg (s - t), hr.2.1],
      hr.2.2.mono (Icc_subset_Icc (by linarith) (by linarith))⟩
    have h2 : r - |s - t| ≤ rad f t := le_csSup (bdd_simp t) this
    linarith

theorem continuous_rad : Continuous (rad f) := by
  refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun s t => ?_)
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, abs_le]
  have h1 := rad_sub_le (f := f) s t
  have h2 := rad_sub_le (f := f) t s
  rw [abs_sub_comm] at h2
  constructor <;> linarith

theorem injOn_rad {s r : ℝ} (hr : r < rad f s) : InjOn f (Icc (s - r) (s + r)) := by
  obtain ⟨r', h1, h2⟩ := exists_lt_of_lt_csSup ⟨0, zero_mem_simp s⟩ hr
  exact h1.2.2.mono (Icc_subset_Icc (by linarith) (by linarith))

theorem rad_pos {s : ℝ} (h : LocArc f s) : 0 < rad f s := by
  obtain ⟨d, hd, -, hi⟩ := h
  have : min d 1 ∈ simp f s := ⟨le_min hd.le zero_le_one, min_le_right _ _,
    hi.mono (Icc_subset_Icc (by linarith [min_le_left d 1]) (by linarith [min_le_left d 1]))⟩
  exact (lt_min hd one_pos).trans_le (le_csSup (bdd_simp s) this)

theorem exists_secants (hc : Continuous f) (hl : ∀ s > 0, LocArc f s) :
    ∃ g : ℝ → ℝ → ℝ, ∀ s : ℝ, 0 < s →
      ∃ r : ℝ, 0 < r ∧ r < s ∧ liftedSecants (Icc (s - r) (s + r)) f g := by
  let δ : ℝ → ℝ := fun s => rad f s / 2
  have hδ : ∀ s > 0, 0 < δ s := fun s hs => half_pos (rad_pos (hl s hs))
  have hδc : Continuous δ := continuous_rad.div_const _
  let D : Set (ℝ × ℝ) := Ioi 0 ×ˢ Ioo 0 1
  let B : ℝ × ℝ → ℂ := fun p => f (p.1 + p.2 * δ p.1) - f p.1
  have hDo : IsOpen D := isOpen_Ioi.prod isOpen_Ioo
  have hDc : Convex ℝ D := (convex_Ioi 0).prod (convex_Ioo 0 1)
  have : ContractibleSpace D := hDc.contractibleSpace ⟨(1, 1/2), by norm_num [D]⟩
  have hBc : Continuous B := (hc.comp (continuous_fst.add
    (continuous_snd.mul (hδc.comp continuous_fst)))).sub (hc.comp continuous_fst)
  have hne : ∀ s > 0, ∀ t, s < t → t < s + δ s → f t - f s ≠ 0 := fun s hs t h1 h2 => by
    have h3 := injOn_rad (f := f) (s := s) (r := δ s) (by have := hδ s hs; simp only [δ] at *; linarith)
    exact sub_ne_zero.2 fun h => h1.ne' (h3 ⟨by linarith [hδ s hs], h2.le⟩
      ⟨by linarith [hδ s hs], by linarith [hδ s hs]⟩ h)
  have hneB : ∀ p ∈ D, B p ≠ 0 := fun p hp => by
    have h1 := hδ p.1 hp.1
    exact hne p.1 hp.1 _ (by nlinarith [hp.2.1]) (by nlinarith [hp.2.2])
  obtain ⟨L, hL, hLexp⟩ := Complex.exists_continuousOn_eqOn_exp_comp
    (U := D) (show SimplyConnectedSpace D from inferInstance) hDo hBc.continuousOn (by
      rintro ⟨p, hp, h⟩
      exact hneB p hp h)
  let m : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, (p.2 - p.1) / δ p.1)
  refine ⟨fun s t => (L (m (s, t))).im, fun s hs => ?_⟩
  have hρ := rad_pos (hl s hs)
  have hr : 0 < min (rad f s / 8) (s / 2) := lt_min (by linarith) (by linarith)
  refine ⟨_, hr, (min_le_right _ _).trans_lt (by linarith), ?_⟩
  set r := min (rad f s / 8) (s / 2)
  have r1 : r ≤ rad f s / 8 := min_le_left _ _
  have r2 : r ≤ s / 2 := min_le_right _ _
  have key : ∀ p ∈ secantDomain (Icc (s - r) (s + r)), 0 < p.1 ∧ p.2 < p.1 + δ p.1 ∧ m p ∈ D := by
    rintro ⟨a, b⟩ ⟨ha, hb, hab⟩
    dsimp only at ha hb hab ⊢
    have h0 : 0 < a := by linarith [ha.1]
    have h1 := rad_sub_le (f := f) s a
    have h2 : |s - a| ≤ r := abs_le.2 ⟨by linarith [ha.2], by linarith [ha.1]⟩
    have h3 : b - a < δ a := by simp only [δ]; linarith [ha.1, hb.2]
    exact ⟨h0, by linarith, h0, div_pos (by linarith) (hδ a h0), (div_lt_one (hδ a h0)).2 h3⟩
  constructor
  · have hm : ContinuousOn m (secantDomain (Icc (s - r) (s + r))) :=
      continuousOn_fst.prodMk ((continuousOn_snd.sub continuousOn_fst).div
        (hδc.comp continuous_fst).continuousOn fun p hp => (hδ _ (key p hp).1).ne')
    exact Complex.continuous_im.comp_continuousOn (hL.comp hm fun p hp => (key p hp).2.2)
  · intro p hp
    obtain ⟨h0, h1, h2⟩ := key p hp
    have hBm : B (m p) = f p.2 - f p.1 := by
      show f (p.1 + (p.2 - p.1) / δ p.1 * δ p.1) - f p.1 = _
      rw [div_mul_cancel₀ _ (hδ _ h0).ne', add_sub_cancel]
    have hexp : Complex.exp (L (m p)) = f p.2 - f p.1 := (hLexp h2).trans hBm
    refine ⟨hne p.1 h0 p.2 hp.2.2 h1, ?_⟩
    have hnorm : ‖f p.2 - f p.1‖ = Real.exp (L (m p)).re := by rw [← hexp, Complex.norm_exp]
    rw [hnorm, ← hexp, Complex.exp_eq_exp_re_mul_sin_add_cos, cis, Complex.exp_mul_I]
    simp

/-- **A regular path is a local arc in the sense of the frozen definitions.** -/
theorem offRay_localArc {a : OffRay} (hc : Continuous a.u) (hl : ∀ s > 0, LocArc a.pos s) :
    ∀ s : ℝ, 0 < s → a.passage.localArc s := fun s hs => by
  have hpos : Continuous a.pos := Complex.continuous_exp.comp hc
  have h1 := Classical.epsilon_spec (p := fun g : ℝ → ℝ → ℝ => ∀ s : ℝ, 0 < s →
    ∃ r : ℝ, 0 < r ∧ r < s ∧ liftedSecants (Icc (s-r) (s+r)) a.pos g) (exists_secants hpos hl) s hs
  obtain ⟨r, hr, hrs, h2⟩ := h1
  obtain ⟨d, hd, -, hi⟩ := hl s hs
  have e1 : Icc (s - min r d) (s + min r d) ⊆ Icc (s - r) (s + r) :=
    Icc_subset_Icc (by linarith [min_le_left r d]) (by linarith [min_le_left r d])
  have e2 : Icc (s - min r d) (s + min r d) ⊆ Icc (s - d) (s + d) :=
    Icc_subset_Icc (by linarith [min_le_right r d]) (by linarith [min_le_right r d])
  have e3 : secantDomain (Icc (s - min r d) (s + min r d)) ⊆ secantDomain (Icc (s - r) (s + r)) :=
    fun p hp => ⟨e1 hp.1, e1 hp.2.1, hp.2.2⟩
  exact ⟨min r d, lt_min hr hd, fun q hq => show (0 : ℝ) < q by linarith [hq.1, min_le_left r d],
    hpos.continuousOn, hi.mono e2, h2.1.mono e3, fun p hp => h2.2 p (e3 hp)⟩

end IGBlueprint.Lib.N29_12Fin
