import IGBlueprint.Lib.N77_2FinOwn

/-!
# Node 77.2: the lifted future is a chordal Loewner trace

`Slot.own_future`: the lifted path in the half-plane has a continuous future at each of its times. By the characterization of
Loewner traces it is driven by a continuous function (`Slot.exists_driver`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function
open scoped Real

namespace IGBlueprint.Lib.N77_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N33_1Fin
open InteractingSLE (fillH)
open InteractingSLE.YuanCharacterisation (IsBdryExt HasContinuousOwnFuture)

namespace Slot

variable {γ : ℝ → ℂ} {s₀ S₁ : ℝ} {F : SphereMap} {J : Sph → ℂ} {β : ℝ → ℂ} {ζ q u : ℂ} {Z : Set ℂ}

/-- The lifted path in the half-plane with the clock starting at `0`. -/
def tr (β : ℝ → ℂ) (u ζ : ℂ) (s₀ v : ℝ) : ℂ := hp u ζ (β (s₀ + v))

theorem image_tr (β : ℝ → ℂ) (u ζ : ℂ) (s₀ v : ℝ) :
    tr β u ζ s₀ '' Icc 0 v = (fun t => hp u ζ (β t)) '' Icc s₀ (s₀ + v) := by
  have : Icc s₀ (s₀ + v) = (fun r => s₀ + r) '' Icc 0 v := by rw [image_const_add_Icc, add_zero]
  rw [this, image_image]; rfl

variable (h : Slot γ s₀ S₁ F J β ζ q u Z)
include h

theorem tr_cont : ContinuousOn (tr β u ζ s₀) (Icc 0 (S₁ - s₀)) :=
  h.x_cont.comp (by fun_prop) fun v hv => ⟨by linarith [hv.1], by linarith [hv.2]⟩

omit h in
theorem tr_zero (h : Slot γ s₀ S₁ F J β ζ q u Z) : tr β u ζ s₀ 0 = 0 := by
  rw [tr, add_zero]; exact h.base

theorem tr_bar : MapsTo (tr β u ζ s₀) (Icc 0 (S₁ - s₀)) QuantumZipper.Hbar := fun v hv =>
  (h.x_spec (by linarith [hv.1]) (by linarith [hv.2])).1

theorem fill_mono : StrictMonoOn (fun v => fillH (tr β u ζ s₀ '' Icc 0 v)) (Icc 0 (S₁ - s₀)) := by
  intro v hv v' hv' hlt
  have a1 : s₀ ≤ s₀ + v := by linarith [hv.1]
  have a2 : s₀ + v ≤ S₁ := by linarith [hv.2]
  have b1 : s₀ ≤ s₀ + v' := by linarith [hv'.1]
  have b2 : s₀ + v' ≤ S₁ := by linarith [hv'.2]
  show fillH _ ⊂ fillH _
  rw [image_tr, image_tr]
  refine ⟨fun w hw => ?_, fun hsub => ?_⟩
  · by_contra hn
    have h3 := (h.mem_iff b1 b2 hw.1).2 hn
    exact (h.mem_iff a1 a2 hw.1).1 (ex_anti γ (by linarith) h3) hw
  · obtain ⟨r, hr, hrE⟩ := h.fut.dense (s₀ + v) (s₀ + v) (s₀ + v') le_rfl (by linarith)
    have c1 : s₀ ≤ r := by linarith [hr.1]
    have c2 := h.x_H c1 (ex_anti γ a1 hrE)
    have c3 := (h.x_spec c1 (by linarith [hr.2])).2.2
    have c4 : hp u ζ (β r) ∉ fillH ((fun t => hp u ζ (β t)) '' Icc s₀ (s₀ + v)) :=
      (h.mem_iff a1 a2 c2).1 (by rw [c3]; exact hrE)
    refine c4 (hsub ?_)
    by_contra hn
    have c5 := (h.mem_iff b1 b2 c2).2 hn
    rw [c3] at c5
    exact not_mem_of_ex c5 (Or.inr ⟨r, le_of_lt hr.2, rfl⟩)

theorem own_future : HasContinuousOwnFuture (tr β u ζ s₀) (S₁ - s₀) := by
  intro v hv
  set t := s₀ + v with ht
  have a1 : s₀ ≤ t := by linarith [hv.1]
  have a2 : t < S₁ := by linarith [hv.2]
  obtain ⟨E, hE, -, hEq⟩ := InteractingSLE.YuanCharacterisation.exists_isBdryExt_invExt hv.1
    (h.tr_cont.mono (Icc_subset_Icc_right hv.2.le)) (h.tr_bar.mono_left (Icc_subset_Icc_right hv.2.le)) h.tr_zero
  have hA : fillH (tr β u ζ s₀ '' Icc 0 v) = fillH ((fun t => hp u ζ (β t)) '' Icc s₀ t) := by rw [image_tr]
  obtain ⟨β', hβc, hβ⟩ := h.fut.exists_beta (h.big_extended a1 a2.le hA hE) (h.big_inv_cont a1 a2.le hA hE)
    (h.big_inv a1 a2.le hA hE)
  have hne : ∀ r, t ≤ r → r ≤ S₁ → β' r ≠ 1 := fun r h1 h2 e => by
    have h3 := (hβ r h1).2
    rw [e, big_one] at h3
    exact (h.miss r (a1.trans h1) h2).1 (OnePoint.coe_injective h3).symm
  let f : ℝ → ℂ := fun r => dh Complex.I (β' r)
  have hfc : ContinuousOn f (Icc t S₁) := dhI_cont.comp (hβc.mono Icc_subset_Ici_self) fun r hr => hne r hr.1 hr.2
  have hfb : ∀ r ∈ Icc t S₁, f r ∈ QuantumZipper.Hbar := fun r hr => dhI_bar (hβ r hr.1).1
  have hEc : ContinuousOn (fun r => E (f r)) (Icc t S₁) := hE.continuousOn.comp hfc hfb
  have hxc : ContinuousOn (fun r => hp u ζ (β r)) (Icc t S₁) := h.x_cont.mono (Icc_subset_Icc_left a1)
  have key : ∀ r ∈ Icc t S₁, pt (γ r) ∈ Ex γ t → E (f r) = hp u ζ (β r) := by
    intro r hr hrE
    have h3 := (hβ r hr.1).2
    rw [big_ne F u ζ q E (hne r hr.1 hr.2)] at h3
    have h4 : β' r ∈ D := by
      refine mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 (hβ r hr.1).1).lt_of_ne fun e => ?_)
      exact bdry (h.big_extended a1 a2.le hA hE) (β' r) e (by rw [(hβ r hr.1).2]; exact hrE)
    have h5 := h.x_spec (a1.trans hr.1) hr.2
    exact h.F_inj (hE.mem _ (dhI_H h4)).1.1 (h.x_H (a1.trans hr.1) (ex_anti γ a1 hrE)) (h3.trans h5.2.2.symm)
  have all : ∀ r ∈ Icc t S₁, E (f r) = hp u ζ (β r) := by
    intro r hr
    by_contra hn
    have h3 : ∀ᶠ r' in 𝓝[Icc t S₁] r, E (f r') ≠ hp u ζ (β r') :=
      ((hEc r hr).sub (hxc r hr)).eventually_ne (sub_ne_zero.2 hn) |>.mono fun _ h4 => sub_ne_zero.1 h4
    obtain ⟨ε, hε, h4⟩ := Metric.mem_nhdsWithin_iff.1 h3
    have h5 : max t (r - ε / 2) < min S₁ (r + ε / 2) := by
      refine max_lt (lt_min a2 (by linarith [hr.1])) (lt_min (by linarith [hr.2]) (by linarith))
    obtain ⟨r', hr', hrE⟩ := h.fut.dense t _ _ (le_max_left _ _) h5
    have h6 : r' ∈ Icc t S₁ := ⟨(le_max_left _ _).trans hr'.1.le, hr'.2.le.trans (min_le_left _ _)⟩
    refine h4 ⟨?_, h6⟩ (key r' h6 hrE)
    have h7 := (le_max_right t (r - ε / 2)).trans_lt hr'.1
    have h8 := hr'.2.trans_le (min_le_right S₁ (r + ε / 2))
    rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
  have shift : ∀ w ∈ Icc v (S₁ - s₀), s₀ + w ∈ Icc t S₁ := fun w hw => ⟨by linarith [hw.1], by linarith [hw.2]⟩
  refine ⟨fun w => f (s₀ + w), hfc.comp (by fun_prop) shift, fun w hw => hfb _ (shift w hw), fun w hw => ?_⟩
  rw [hEq (hfb _ (shift w hw))]
  exact all _ (shift w hw)

/-- **The lifted future is a chordal Loewner trace after a change of time.** -/
theorem exists_driver : ∃ W : ℝ → ℝ, Continuous W ∧ W 0 = 0 ∧ ∃ σ : ℝ → ℝ, σ 0 = 0 ∧
    StrictMonoOn σ (Icc 0 (S₁ - s₀)) ∧ ContinuousOn σ (Icc 0 (S₁ - s₀)) ∧
    ∀ t ∈ Icc 0 (S₁ - s₀), QuantumZipper.fwdHull W (σ t) = fillH (tr β u ζ s₀ '' Icc 0 t) :=
  InteractingSLE.YuanCharacterisation.exists_loewner_of_hasContinuousOwnFuture (sub_pos.2 h.lt) h.tr_cont h.tr_zero
    h.tr_bar h.fill_mono h.own_future

end Slot

end IGBlueprint.Lib.N77_2Fin
