import IGBlueprint.Lib.N5_4FinArc
import InteractingSLE.Foundations.Loewner.YuanCharacterisationSimple
import InteractingSLE.Foundations.Loewner.YuanCorollary13Finite
import InteractingSLE.Foundations.SLE.SpaceFilling.SwallowReal
import InteractingSLE.Spec.Supplement.Aux10FullClock
import InteractingSLE.Spec.ZhanGT4.D9Clear
import InteractingSLE.Spec.ZhanGT4.A2TipSepGeom

/-!
# Node 5.4, unforced launch: the driver of the crosscut

The crosscut is a Loewner chain up to and including its landing time `τ`, with a continuous driver
`U` (`exists_slit`). Points outside the closed pocket stay alive up to `τ`; the real points of the
pocket are swallowed exactly at `τ`; and in the chart at any time `s < τ` every negative point is
alive up to the landing (`Slit.neg_alive`).
-/

set_option autoImplicit false
noncomputable section

open Set Metric Bornology Filter Topology Complex
open scoped ComplexConjugate

namespace IGBlueprint.Lib.N5_4Fin

open QuantumZipper (H Hbar IsForwardSol fwdHull fwdMap fwdMapInv)
open QuantumZipper.RS (shiftDrive)
open InteractingSLE (fillH IsLoewnerTraceLT RealSwallowAt)
open InteractingSLE.WangWu
open InteractingSLE.Foundations.ThetaCurve (arc)

/-- The crosscut `η` (from `0` to `x₀`, pocket `D`) in capacity time, driven by `U` up to its
landing time `τ`. -/
structure Slit (U : ℝ → ℝ) (τ : ℝ) (η : ℝ → ℂ) (x₀ : ℝ) (D : Set ℂ) : Prop where
  hU : Continuous U
  hU0 : U 0 = 0
  hτ : 0 < τ
  hx₀ : 0 < x₀
  cont : ContinuousOn η (Icc 0 τ)
  inj : InjOn η (Icc 0 τ)
  zero : η 0 = 0
  one : η τ = x₀
  mem : MapsTo η (Ioo 0 τ) H
  hull : ∀ T ∈ Ico 0 τ, fwdHull U T = η '' Ioc 0 T
  hull_end : fwdHull U τ = η '' Ioo 0 τ ∪ D ∩ H
  hDo : IsOpen D
  hDc : IsPreconnected D
  hDb : IsBounded D
  hDconj : ∀ z ∈ D, conj z ∈ D
  hDreal : ∀ x : ℝ, (x : ℂ) ∈ D ↔ x ∈ Ioo 0 x₀
  hDcl : ∀ z ∈ closure D, 0 ≤ z.im → z ∈ D ∨ z ∈ η '' Icc 0 τ
  hDη : Disjoint D (η '' Icc 0 τ)

/-- **The crosscut is a Loewner chain up to its landing.** -/
theorem exists_slit {γ : ℝ → ℂ} {x₀ : ℝ} (h : Arc γ x₀) :
    ∃ U τ η, Slit U τ η x₀ (pocket γ) ∧ η '' Icc 0 τ = γ '' Icc 0 1 := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hfill : ∀ t ∈ Ico (0 : ℝ) 1, fillH (γ '' Icc 0 t) = γ '' Ioc 0 t := fun t ht =>
    InteractingSLE.YuanCharacterisation.fillH_image_eq ht.1
      (h.cont.mono (Icc_subset_Icc_right ht.2.le)) (h.inj.mono (Icc_subset_Icc_right ht.2.le))
      (by rw [h.zero]; simp) fun u hu => h.mem ⟨hu.1, hu.2.trans_lt ht.2⟩
  have hmono : StrictMonoOn (fun t => fillH (γ '' Icc 0 t)) (Icc 0 1) := by
    intro s hs t ht hst
    refine lt_of_le_of_ne (InteractingSLE.fillH_mono (image_mono (Icc_subset_Icc_right hst.le)))
      fun e => ?_
    have hm0 : 0 < (s + t) / 2 := by linarith [hs.1]
    have hm1 : (s + t) / 2 < 1 := by linarith [ht.2]
    have h1 : γ ((s + t) / 2) ∈ fillH (γ '' Icc 0 t) :=
      ⟨h.mem ⟨hm0, hm1⟩, Or.inl (subset_closure ⟨_, ⟨hm0.le, by linarith⟩, rfl⟩)⟩
    have e' : fillH (γ '' Icc 0 s) = fillH (γ '' Icc 0 t) := e
    rw [← e', hfill s ⟨hs.1, hst.trans_le ht.2⟩] at h1
    obtain ⟨u, hu, hue⟩ := h1
    have := h.inj ⟨hu.1.le, by linarith [hu.2, hs.2]⟩ ⟨hm0.le, hm1.le⟩ hue
    linarith [hu.2]
  -- push the arc into the open half-plane
  set m : ℂ → ℝ := fun z => min 1 ‖z‖ with hm
  have hmc : Continuous m := continuous_const.min continuous_norm
  have hm1 : ∀ z, |m z| ≤ 1 := fun z => by
    rw [abs_of_nonneg (le_min zero_le_one (norm_nonneg z))]; exact min_le_left _ _
  have hmL : ∀ z w, |m z - m w| ≤ ‖z - w‖ := fun z w => by
    refine (abs_min_sub_min_le_max 1 ‖z‖ 1 ‖w‖).trans ?_
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
    exact abs_norm_sub_norm_le z w
  set e : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 2) with he
  have he0 : ∀ n, 0 < e n := fun n => by positivity
  have he1 : ∀ n, e n < 1 := fun n => by
    rw [he]; simp only
    rw [div_lt_one (by positivity)]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  set G : ℕ → ℝ → ℂ := fun n t => γ t + ((e n * m (γ t) : ℝ) : ℂ) * I with hG
  have hGim : ∀ n t, (G n t).im = (γ t).im + e n * m (γ t) := fun n t => by simp [hG]
  have hγ0 : ∀ t ∈ Ioc (0 : ℝ) 1, 0 < m (γ t) := fun t ht => by
    refine lt_min zero_lt_one (norm_pos_iff.2 fun h0 => ?_)
    have := h.inj ⟨ht.1.le, ht.2⟩ h01 (h0.trans h.zero.symm)
    exact ht.1.ne' this
  have hs : ∀ n, ContinuousOn (G n) (Icc 0 1) ∧ InjOn (G n) (Icc 0 1) ∧ G n 0 = 0 ∧
      ∀ t ∈ Ioc (0 : ℝ) 1, G n t ∈ H := by
    refine fun n => ⟨?_, ?_, ?_, ?_⟩
    · exact h.cont.add (((continuous_ofReal.comp (continuous_const.mul hmc)).comp_continuousOn
        h.cont).mul continuousOn_const)
    · intro s hs t ht hst
      refine h.inj hs ht ?_
      have h1 : γ s - γ t = ((e n * (m (γ t) - m (γ s)) : ℝ) : ℂ) * I := by
        have : γ s + ((e n * m (γ s) : ℝ) : ℂ) * I = γ t + ((e n * m (γ t) : ℝ) : ℂ) * I := hst
        push_cast at this ⊢
        linear_combination this
      have h2 : ‖γ s - γ t‖ ≤ e n * ‖γ s - γ t‖ := by
        calc ‖γ s - γ t‖ = |e n * (m (γ t) - m (γ s))| := by
              rw [h1, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs]
          _ = e n * |m (γ t) - m (γ s)| := by rw [abs_mul, abs_of_pos (he0 n)]
          _ ≤ e n * ‖γ s - γ t‖ := by
              rw [norm_sub_rev]; exact mul_le_mul_of_nonneg_left (hmL _ _) (he0 n).le
      have h3 : ‖γ s - γ t‖ = 0 := by
        nlinarith [norm_nonneg (γ s - γ t), he1 n]
      exact sub_eq_zero.1 (norm_eq_zero.1 h3)
    · simp [hG, h.zero, hm]
    · intro t ht
      show 0 < (G n t).im
      rw [hGim]
      exact add_pos_of_nonneg_of_pos (h.im_nonneg ⟨ht.1.le, ht.2⟩) (mul_pos (he0 n) (hγ0 t ht))
  have hu : TendstoUniformlyOn G γ atTop (Icc 0 1) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hlim : Tendsto e atTop (𝓝 0) := by
      have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      refine squeeze_zero (fun n => (he0 n).le) (fun n => ?_) this
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    filter_upwards [hlim.eventually (gt_mem_nhds hε)] with n hn t _
    rw [dist_eq, norm_sub_rev, show G n t - γ t = ((e n * m (γ t) : ℝ) : ℂ) * I by simp [hG],
      norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (he0 n)]
    calc e n * |m (γ t)| ≤ e n * 1 := mul_le_mul_of_nonneg_left (hm1 _) (he0 n).le
      _ < ε := by rw [mul_one]; exact hn
  obtain ⟨U, hU, hU0, σ, hσ0, hσm, hσc, hσh⟩ :=
    InteractingSLE.YuanCharacterisation.exists_loewner_of_simpleApprox (η := γ) (S := 1)
      zero_lt_one h.cont h.zero hmono hs hu
  obtain ⟨ι, hιc, hιm, hισ, hσι, hιmono⟩ :=
    InteractingSLE.Aux10.exists_clock_inv zero_le_one hσm hσc hσ0
  have hτ : 0 < σ 1 := by rw [← hσ0]; exact hσm h01 h11 zero_lt_one
  have hτ' : σ 1 ∈ Icc 0 (σ 1) := ⟨hτ.le, le_rfl⟩
  have h0' : (0 : ℝ) ∈ Icc 0 (σ 1) := ⟨le_rfl, hτ.le⟩
  have hι0 : ι 0 = 0 := by have := hισ 0 h01; rwa [hσ0] at this
  have hι1 : ι (σ 1) = 1 := hισ 1 h11
  have hιs : StrictMonoOn ι (Icc 0 (σ 1)) := fun a ha b hb hab =>
    lt_of_le_of_ne (hιmono ha hb hab.le) fun e => by
      have := congrArg σ e; rw [hσι a ha, hσι b hb] at this; exact hab.ne this
  have himg : ∀ T ∈ Icc 0 (σ 1), ι '' Icc 0 T = Icc 0 (ι T) := fun T hT => by
    rw [(hιc.mono (Icc_subset_Icc_right hT.2)).image_Icc_of_monotoneOn hT.1
      (hιmono.mono (Icc_subset_Icc_right hT.2)), hι0]
  have himgo : ∀ T ∈ Icc 0 (σ 1), ι '' Ioc 0 T = Ioc 0 (ι T) := fun T hT => by
    refine subset_antisymm ?_ fun u hu => ?_
    · rintro _ ⟨a, ha, rfl⟩
      have ha' : a ∈ Icc 0 (σ 1) := ⟨ha.1.le, ha.2.trans hT.2⟩
      exact ⟨by rw [← hι0]; exact hιs h0' ha' ha.1, hιmono ha' hT ha.2⟩
    · have : u ∈ ι '' Icc 0 T := by rw [himg T hT]; exact ⟨hu.1.le, hu.2⟩
      obtain ⟨a, ha, rfl⟩ := this
      refine ⟨a, ⟨lt_of_le_of_ne ha.1 fun e => ?_, ha.2⟩, rfl⟩
      rw [← e, hι0] at hu; exact lt_irrefl _ hu.1
  have himgoo : ι '' Ioo 0 (σ 1) = Ioo 0 1 := by
    refine subset_antisymm ?_ fun u hu => ?_
    · rintro _ ⟨a, ha, rfl⟩
      have ha' : a ∈ Icc 0 (σ 1) := ⟨ha.1.le, ha.2.le⟩
      exact ⟨by rw [← hι0]; exact hιs h0' ha' ha.1, by rw [← hι1]; exact hιs ha' hτ' ha.2⟩
    · have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2.le⟩
      refine ⟨σ u, ⟨?_, hσm hu' h11 hu.2⟩, hισ u hu'⟩
      rw [← hσ0]; exact hσm h01 hu' hu.1
  refine ⟨U, σ 1, γ ∘ ι, ⟨hU, hU0, hτ, h.pos, h.cont.comp hιc hιm, h.inj.comp hιs.injOn hιm, ?_,
    ?_, ?_, ?_, ?_, h.isOpen_pocket, h.isPreconnected_pocket, h.isBounded_pocket,
    fun z hz => h.conj_mem_pocket hz, fun x => h.real_mem_pocket, ?_, ?_⟩, ?_⟩
  · simp [hι0, h.zero]
  · simp [hι1, h.one]
  · intro a ha
    refine h.mem ?_
    rw [← himgoo]; exact ⟨a, ha, rfl⟩
  · intro T hT
    have hT' : T ∈ Icc 0 (σ 1) := ⟨hT.1, hT.2.le⟩
    have h1 : ι T < 1 := by rw [← hι1]; exact hιs hT' hτ' hT.2
    have h2 := hσh (ι T) (hιm hT')
    rw [hσι T hT'] at h2
    rw [h2, hfill _ ⟨(hιm hT').1, h1⟩, image_comp, himgo T hT']
  · rw [hσh 1 h11, image_comp, himgoo]
    exact h.fillH_eq
  · intro z hz him
    rw [image_comp, himg _ hτ', hι1]
    have h1 : z ∈ pocket γ ∪ dbl γ := by
      rw [pocket, ← closure_jordanIn h.isJordan]; exact hz
    refine h1.imp id fun h2 => ?_
    rcases him.lt_or_eq with hp | h0
    · exact (h.mem_dbl_of_im_pos hp).1 h2
    · have e : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [← h0])
      rw [e] at h2 ⊢
      rcases h.real_mem_dbl.1 h2 with e' | e' <;> rw [e']
      · simpa using h.zero_mem_arc
      · exact h.one_mem_arc
  · rw [image_comp, himg _ hτ', hι1]
    exact Set.disjoint_left.2 fun z hz hc => hz.1 (Or.inl hc)
  · rw [image_comp, himg _ hτ', hι1]

end IGBlueprint.Lib.N5_4Fin
