import IGBlueprint.Lib.N60_3FinJor
import IGBlueprint.Lib.N60_3FinDsc
import IGBlueprint.Lib.N60_3FinEnd
import IGBlueprint.Lib.N60_3FinAcc
import IGBlueprint.Lib.N49_3FinTop
import InteractingSLE.Foundations.Loewner.YuanFiber

/-!
# Node 60.3: the root has one access (`RootStep`)

By `two_access`, a second access of the root gives a half-line of accesses none of which is a tip of the last piece of the path, apart from
the root. An arc of these from the root to the root is a part of one simple arm.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal

namespace IGBlueprint.Lib.N60_3Fin

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem arcStep : ArcStep := arcStep_of accessStep

theorem real_clH (y : ℝ) : (y : ℂ) ∈ closure H := mem_clH (by simp)

theorem dsc_real_cont {d : Fusion} (h : DscFacts d) : Continuous fun y : ℝ => dsc d y :=
  h.cont.comp_continuous Complex.continuous_ofReal real_clH

theorem dsc_real_lim {d : Fusion} (h : DscFacts d) {l : Filter ℝ} (hl : l ≤ cocompact ℝ) :
    Tendsto (fun y : ℝ => dsc d y) l (𝓝 (dend d)) :=
  h.lim.comp (tendsto_inf.2 ⟨(Complex.isometry_ofReal.isClosedEmbedding.tendsto_cocompact).mono_left hl,
    tendsto_principal.2 (Eventually.of_forall real_clH)⟩)

theorem later_dsc {d : Fusion} (hF : Fused d) {t : ℝ≥0} {y : ℝ} (h : Fusion.chart d (realPt y) ∈ later d t) :
    ∃ s ∈ Icc t (Fusion.time d), (Fusion.r d).tip s = dsc d y := by
  obtain ⟨s, hs, e⟩ := h
  refine ⟨s, hs, OnePoint.coe_injective (N36_2Fin.inj_toHalf hF.pos (e.trans ((dsc_facts hF).back y (real_clH y)).symm))⟩

theorem rootStep : RootStep := by
  intro d hF hlate x₀ hx
  have hD := dsc_facts hF
  have hu := hF.pos
  have hinj := N36_2Fin.inj_toHalf hu
  set F := dsc d with hFd
  set p := dend d with hp
  set T := Fusion.time d with hT
  have hT0 : (0 : ℝ) < T := NNReal.coe_pos.2 hF.marked.1.1
  have hFx : F x₀ = p := OnePoint.coe_injective (hinj ((hD.back x₀ (real_clH x₀)).trans (hx.trans hD.fin.symm)))
  -- the path
  set γ : ℝ → ℂ := fun t => (Fusion.r d).tip ((T : ℝ) * t).toNNReal with hγ
  have hγc : Continuous γ := hF.whole.tip_cont.comp (continuous_real_toNNReal.comp (continuous_const.mul continuous_id))
  have hle : ∀ t ∈ Icc (0 : ℝ) 1, ((T : ℝ) * t).toNNReal ≤ T := fun t ht =>
    Real.toNNReal_le_iff_le_coe.2 (by nlinarith [ht.2])
  have hγV : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∉ F '' H := fun t ht => hD.path _ (hle t ht)
  have hγ1 : γ 1 = p := by simp only [hγ, mul_one, Real.toNNReal_coe]; rfl
  have hpV : p ∉ F '' H := hγ1 ▸ hγV 1 ⟨zero_le_one, le_rfl⟩
  obtain ⟨θ, hθ, hexp⟩ := N49_3Fin.exists_lift hγc.continuousOn fun t ht e => hγV t ht (e ▸ hD.zero)
  obtain ⟨s₁, hs₁, K, hpK, hK, σ, hσ, hray⟩ := two_access hD.cont hD.inj hD.opn hpV hD.lim hFx hD.real hD.zero hγc.continuousOn hγV hγ1
    hθ.continuousOn hexp (hF.turn θ hθ.continuousOn hexp)
  -- a late comparison
  obtain ⟨c, t, ht, hL⟩ := hlate ((T : ℝ) * s₁).toNNReal ((Real.toNNReal_lt_iff_lt_coe (mul_nonneg hT0.le hs₁.1)).2 (by nlinarith [hs₁.2]))
  have hst : (T : ℝ) * s₁ < t := (Real.toNNReal_lt_iff_lt_coe (mul_nonneg hT0.le hs₁.1)).1 ht.1
  have hoff : ∀ y : ℝ, 0 < σ * (y - x₀) → F y ≠ p → Fusion.chart d (realPt y) ∉ later d t := fun y hy hne h => by
    obtain ⟨s, hs, e⟩ := later_dsc hF h
    have hsT : s ≠ T := fun h' => hne (by rw [hFd, ← e, h']; rfl)
    have hsT' : (s : ℝ) < T := NNReal.coe_lt_coe.2 (lt_of_le_of_ne hs.2 hsT)
    have hts : (t : ℝ) ≤ s := NNReal.coe_le_coe.2 hs.1
    refine hK (s / T) ⟨(lt_div_iff₀ hT0).2 (by linarith), (div_lt_one hT0).2 hsT'⟩ ?_
    have : γ (s / T) = F y := by
      simp only [hγ]; rw [mul_div_cancel₀ _ hT0.ne', Real.toNNReal_coe]; exact e
    rw [this]; exact (hray y hy).resolve_left hne
  -- a point of the half-line which is not the root
  have hG := dsc_real_cont hD
  obtain ⟨y₀, hy₀, hne⟩ : ∃ y₀ : ℝ, 0 < σ * (y₀ - x₀) ∧ F y₀ ≠ p := by
    have hcb : ContinuousOn F QuantumZipper.Hbar := by rw [← closure_H]; exact hD.cont
    rcases hσ with rfl | rfl
    · obtain ⟨m, hm, h⟩ := exists_ne_of_injOn hD.hol hcb hD.inj (show x₀ < x₀ + 1 by linarith) p
      exact ⟨m, by linarith [hm.1], h⟩
    · obtain ⟨m, hm, h⟩ := exists_ne_of_injOn hD.hol hcb hD.inj (show x₀ - 1 < x₀ by linarith) p
      exact ⟨m, by linarith [hm.2], h⟩
  set C := awayI (fun y : ℝ => F y) p y₀ with hC
  have hCray : ∀ y ∈ C, 0 < σ * (y - x₀) := fun y hy => by
    by_contra hn
    refine hy x₀ ?_ hFx
    rw [mem_uIcc]
    rcases hσ with rfl | rfl
    · exact Or.inr ⟨by linarith, by linarith⟩
    · exact Or.inl ⟨by linarith, by linarith⟩
  obtain ⟨s, τ, hτ, hτm⟩ := arcStep d c t C hF hL away_conn ⟨y₀, away_self hne⟩ fun y hy => hoff y (hCray y hy) (away_ne hy)
  obtain ⟨l, hl, hl1, hl2⟩ := end_up hG (dsc_real_lim hD atTop_le_cocompact) hne
  obtain ⟨l', hl', hl1', hl2'⟩ := end_down hG (dsc_real_lim hD atBot_le_cocompact) hne
  have hback : ∀ m : Filter ℝ, Tendsto (fun y : ℝ => F y) m (𝓝 p) → Tendsto (fun y : ℝ => Fusion.chart d (realPt y)) m (𝓝 (Fusion.past d).finish) :=
    fun m hm => by
      have h1 : Continuous fun w : ℂ => diskToHalf d.u (pt w) := (N59_2Fin.continuous_diskToHalf d.u hu).comp OnePoint.continuous_coe
      have h2 := (h1.tendsto p).comp hm
      rw [hD.fin] at h2
      exact h2.congr fun y => hD.back y (real_clH y)
  have hy₀C : y₀ ∈ C := away_self hne
  obtain ⟨y₁, hy₁, hy₁C⟩ := (hl2 y₀ hy₀C).exists
  have hcl : ∀ a : ℝ, IsClosed {v : ℝ | s.sign * v ≤ a} := fun a => isClosed_le (continuous_const.mul continuous_id) continuous_const
  have hcl' : ∀ a : ℝ, IsClosed {v : ℝ | a ≤ s.sign * v} := fun a => isClosed_le continuous_const (continuous_const.mul continuous_id)
  obtain ⟨v, hv, hv1, hv2⟩ := lim_run (A := arm d c s) (τ := τ) (hcl (s.sign * τ y₁))
    ((hl2 y₁ hy₁C).mono fun y hy => ⟨Ioo_subset_Icc_self (hτ y hy.2).1, (hτ y hy.2).2⟩) (hback l hl1)
    ((hl2 y₁ hy₁C).mono fun y hy => (hτm hy₁C hy.2 hy.1).le)
  obtain ⟨v', hv', hv1', hv2'⟩ := lim_run (A := arm d c s) (τ := τ) (hcl' (s.sign * τ y₀))
    ((hl2' y₀ hy₀C).mono fun y hy => ⟨Ioo_subset_Icc_self (hτ y hy.2).1, (hτ y hy.2).2⟩) (hback l' hl1')
    ((hl2' y₀ hy₀C).mono fun y hy => (hτm hy.2 hy₀C hy.1).le)
  have e := arm_simple hL s hv hv' (hv1.trans hv1'.symm)
  have h1 : s.sign * τ y₁ < s.sign * τ y₀ := hτm hy₀C hy₁C hy₁
  have h2 : s.sign * v ≤ s.sign * τ y₁ := hv2
  have h3 : s.sign * τ y₀ ≤ s.sign * v' := hv2'
  rw [e] at h2; linarith

end IGBlueprint.Lib.N60_3Fin
