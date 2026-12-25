import IGBlueprint.Lib.N29_7WallsBase
import IGBlueprint.Lib.N37_4FinPck
import IGBlueprint.Lib.N40_3FinWall
import IGBlueprint.Lib.N73_1FinSym
import IGBlueprint.Lib.N79_1RingUnique
import IGBlueprint.S76QuantumData

/-!
# Piece 16.C4, part A: a cell between a line and its translate gives a piece of the slit plane, with its times

The library compactifies the logarithmic plane to the closed diamond (`pk`, `lineArc`), on the time line `[0,1]`. `proj` is the exponential in these
coordinates, with values on the sphere, continuous up to the two ends `-1 ↦ 0`, `1 ↦ ∞`. A curve is `Clocked` by a line `L` if it is `proj ∘ lineArc L`
up to an increasing change of time `θ`. `cellPiece`: a cell (two consecutive contacts, the ends `0`, `∞` allowed) gives a chart from `(ℍ; 0, ∞)`
whose right bank runs along `L` and whose left bank runs along `L + 2πi`. There is no distinction between `W < k/2` and `W ≥ k/2`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology IGBlueprint IGBlueprint.Lib
open InteractingSLE.WangWu (jordanIn)
open QuantumZipper.CA (cayley cayleyInv)
open scoped Real Classical

namespace MoT.S16C4

open IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin

/-! ### The projection of the diamond to the sphere -/

/-- The exponential in diamond coordinates, with `-1 ↦ 0` and `1 ↦ ∞`. -/
def proj (w : ℂ) : Sph := if w ∈ Diam then pt (Complex.exp (unpk w)) else if w.re < 0 then pt 0 else pole

theorem proj_mem {w : ℂ} (h : w ∈ Diam) : proj w = pt (Complex.exp (unpk w)) := ite_eq_left h

theorem proj_neg : proj (-1) = pt 0 := by
  unfold proj; rw [ite_eq_right neg_one_notMem_Diam, ite_eq_left (by simp)]

theorem proj_one : proj 1 = pole := by
  unfold proj; rw [ite_eq_right one_notMem_Diam, ite_eq_right (by simp)]

theorem norm_exp_unpk (w : ℂ) : ‖Complex.exp (unpk w)‖ = Real.exp (spread w.re) := by
  rw [Complex.norm_exp]; congr 1; simp [unpk]

theorem continuousOn_proj : ContinuousOn proj (insert 1 (insert (-1) Diam)) := by
  have hpi := Real.pi_pos
  have hin : ∀ w ∈ Diam, -1 < w.re ∧ w.re < 1 := fun w hw => abs_lt.1 (diam_bounds hw).1
  have hE : ∀ w ∈ Diam, ContinuousWithinAt proj Diam w := fun w hw => by
    have h1 : ContinuousOn (fun w => pt (Complex.exp (unpk w))) Diam :=
      OnePoint.continuous_coe.comp_continuousOn (Complex.continuous_exp.comp_continuousOn continuousOn_unpk)
    exact (h1 w hw).congr (fun x hx => proj_mem hx) (proj_mem hw)
  have hev : ∀ p : ℂ, (fun w => pt (Complex.exp (unpk w))) =ᶠ[𝓝[Diam] p] proj := fun p => by
    filter_upwards [self_mem_nhdsWithin] with w hw using (proj_mem hw).symm
  have hneg : ContinuousWithinAt proj Diam (-1) := by
    show Tendsto proj _ (𝓝 (proj (-1)))
    rw [proj_neg]
    refine Tendsto.congr' (hev _) ((OnePoint.continuous_coe.tendsto _).comp ?_)
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_exp_unpk]
    refine Real.tendsto_exp_atBot.comp ?_
    refine Real.tendsto_tan_neg_pi_div_two.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have h1 : Continuous fun w : ℂ => π / 2 * w.re := by fun_prop
      have h2 := h1.tendsto (-1)
      simp only [Complex.neg_re, Complex.one_re, mul_neg, mul_one] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with w hw
      show -(π / 2) < π / 2 * w.re
      nlinarith [(hin w hw).1]
  have hone : ContinuousWithinAt proj Diam 1 := by
    show Tendsto proj _ (𝓝 (proj 1))
    rw [proj_one]
    refine Tendsto.congr' (hev _) (N1_1.tendsto_pole_of_norm ?_)
    simp only [norm_exp_unpk]
    refine Real.tendsto_exp_atTop.comp ?_
    refine Real.tendsto_tan_pi_div_two.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have h1 : Continuous fun w : ℂ => π / 2 * w.re := by fun_prop
      have h2 := h1.tendsto 1
      simp only [Complex.one_re, mul_one] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with w hw
      show π / 2 * w.re < π / 2
      nlinarith [(hin w hw).2]
  rintro w (rfl | rfl | hw) <;> rw [continuousWithinAt_insert, continuousWithinAt_insert]
  · exact hone
  · exact hneg
  · exact hE w hw

theorem proj_arc_mid {L : ℝ → ℂ} {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : proj (lineArc L s) = pt (Complex.exp (L (lt s))) := by
  rw [proj_mem (lineArc_mem hs), lineArc_mid hs, unpk_pk]

/-- The line and its translate have the same projection. -/
theorem proj_deck {L : ℝ → ℂ} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : proj (lineArc (deck 1 ∘ L) s) = proj (lineArc L s) := by
  rcases Icc_cases hs with rfl | rfl | h
  · rw [lineArc_zero, lineArc_zero]
  · rw [lineArc_one, lineArc_one]
  · rw [proj_arc_mid h, proj_arc_mid h, Function.comp_apply, N29_5Fin.exp_deck]

/-! ### The times along a bank -/

/-- A bank parametrized by the distance and the same arc parametrized by time. -/
theorem exists_times {c u : ℝ → ℂ} {s s' : ℝ} (hs : s < s') (hc : ContinuousOn c (Ici 0)) (hci : InjOn c (Ici 0))
    (hu : ContinuousOn u (Icc s s')) (hui : InjOn u (Icc s s')) (hr : c '' Ioi 0 = u '' Ioo s s') (h0 : c 0 = u s) :
    ∃ τ : ℝ → ℝ, ContinuousOn τ (Ioi 0) ∧ StrictMonoOn τ (Ioi 0) ∧ τ '' Ioi 0 = Ioo s s' ∧ ∀ x > 0, u (τ x) = c x := by
  set I := Function.invFunOn u (Icc s s') with hI
  have hIc : ContinuousOn I (u '' Icc s s') := continuousOn_invFunOn isCompact_Icc hu hui
  have hIu : ∀ t ∈ Icc s s', I (u t) = t := fun t h => hui.leftInvOn_invFunOn h
  have hsm : s ∈ Icc s s' := left_mem_Icc.2 hs.le
  have hcm : ∀ x > 0, ∃ t ∈ Ioo s s', u t = c x := fun x hx => by
    have : c x ∈ u '' Ioo s s' := hr ▸ mem_image_of_mem _ hx
    exact this
  have hτ : ∀ x > 0, I (c x) ∈ Ioo s s' ∧ u (I (c x)) = c x := fun x hx => by
    obtain ⟨t, h, he⟩ := hcm x hx
    rw [← he, hIu t (Ioo_subset_Icc_self h)]; exact ⟨h, rfl⟩
  have hτ0 : I (c 0) = s := by rw [h0, hIu s hsm]
  have hmaps : MapsTo c (Ici 0) (u '' Icc s s') := fun x hx => by
    rcases (show (0 : ℝ) ≤ x from hx).eq_or_lt with rfl | h
    · exact ⟨s, hsm, h0.symm⟩
    · obtain ⟨t, h, he⟩ := hcm x h; exact ⟨t, Ioo_subset_Icc_self h, he⟩
  have hτc : ContinuousOn (fun x => I (c x)) (Ici 0) := hIc.comp hc hmaps
  have hval : ∀ x ∈ Ici (0 : ℝ), u (I (c x)) = c x := fun x hx => by
    rcases (show (0 : ℝ) ≤ x from hx).eq_or_lt with rfl | h
    · rw [hτ0, h0]
    · exact (hτ x h).2
  have hτi : InjOn (fun x => I (c x)) (Ici 0) := fun x hx y hy he => hci hx hy (by rw [← hval x hx, ← hval y hy]; exact congrArg u he)
  refine ⟨fun x => I (c x), hτc.mono Ioi_subset_Ici_self, fun x hx y hy hxy => ?_, ?_, fun x hx => (hτ x hx).2⟩
  · have h1 : StrictMonoOn (fun x => I (c x)) (Icc 0 y) := (hτc.mono Icc_subset_Ici_self).strictMonoOn_of_injOn_Icc (le_of_lt hy)
      (by show I (c 0) ≤ I (c y); rw [hτ0]; exact (hτ y hy).1.1.le) (hτi.mono Icc_subset_Ici_self)
    exact h1 ⟨le_of_lt hx, hxy.le⟩ (right_mem_Icc.2 (le_of_lt hy)) hxy
  · refine Subset.antisymm (by rintro _ ⟨x, hx, rfl⟩; exact (hτ x hx).1) fun t ht => ?_
    obtain ⟨x, hx, he⟩ : u t ∈ c '' Ioi 0 := hr ▸ mem_image_of_mem u ht
    exact ⟨x, hx, by show I (c x) = t; rw [he, hIu t (Ioo_subset_Icc_self ht)]⟩

/-! ### Curves clocked by a line -/

/-- The curve `c` runs along the projection of the line `L`, which is below its translate; `θ` is the time of `c` as a function of the time of
the compactified line. -/
structure Clocked (L : ℝ → ℂ) (c : Curve) (θ : ℝ → ℝ) : Prop where
  line : ProperLine L
  below : Below L (deck 1 ∘ L)
  cont : Continuous θ
  mono : StrictMonoOn θ (Icc 0 1)
  zero : θ 0 = 0
  one : θ 1 = 1
  run : ∀ s ∈ Icc (0 : ℝ) 1, c.run (θ s) = proj (lineArc L s)

namespace Clocked
variable {L : ℝ → ℂ} {c : Curve} {θ : ℝ → ℝ} (K : Clocked L c θ)
include K

theorem line' : ProperLine (deck 1 ∘ L) := N29_2.properLine_deck K.line 1

theorem image_Ioo {p q : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1) (hpq : p < q) : θ '' Ioo p q = Ioo (θ p) (θ q) := by
  have hs : Icc p q ⊆ Icc 0 1 := Icc_subset_Icc hp.1 hq.2
  refine Subset.antisymm ?_ (intermediate_value_Ioo hpq.le K.cont.continuousOn)
  rintro _ ⟨x, hx, rfl⟩
  have hx' := hs (Ioo_subset_Icc_self hx)
  exact ⟨K.mono hp hx' hx.1, K.mono hx' hq hx.2⟩

theorem mem_Icc {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : θ s ∈ Icc (0 : ℝ) 1 := by
  constructor
  · rw [← K.zero]; exact K.mono.monotoneOn (left_mem_Icc.2 zero_le_one) hs hs.1
  · rw [← K.one]; exact K.mono.monotoneOn hs (right_mem_Icc.2 zero_le_one) hs.2

theorem surj {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ∃ s ∈ Icc (0 : ℝ) 1, θ s = t := by
  have h1 := intermediate_value_Icc (zero_le_one (α := ℝ)) K.cont.continuousOn
  rw [K.zero, K.one] at h1; exact h1 ht

theorem surj' {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : ∃ s ∈ Ioo (0 : ℝ) 1, θ s = t := by
  have h1 := K.image_Ioo (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_lt_one
  rw [K.zero, K.one] at h1; exact (h1.symm ▸ ht : t ∈ θ '' Ioo 0 1)

theorem mem_Ioo {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : θ s ∈ Ioo (0 : ℝ) 1 := by
  have h1 := K.image_Ioo (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_lt_one
  rw [K.zero, K.one] at h1; exact h1 ▸ mem_image_of_mem θ hs

/-- The trace is the image of the line, with the two ends. -/
theorem mem_trace {z : ℂ} : pt z ∉ c.trace ↔ z ∈ Slit L := by
  rw [← not_iff_not, not_not]
  constructor
  · rintro ⟨t, ht, he⟩ h
    obtain ⟨s, hs, rfl⟩ := K.surj ht
    rw [K.run s hs] at he
    rcases Icc_cases hs with rfl | rfl | h1
    · rw [lineArc_zero, proj_neg] at he
      exact h (Or.inl (OnePoint.coe_injective he).symm)
    · rw [lineArc_one, proj_one] at he
      exact OnePoint.infty_ne_coe _ he
    · rw [proj_arc_mid h1] at he
      exact h (Or.inr ⟨_, ⟨lt s, rfl⟩, OnePoint.coe_injective he⟩)
  · intro h
    rcases not_not.1 h with rfl | ⟨_, ⟨x, rfl⟩, rfl⟩
    · exact ⟨θ 0, K.mem_Icc (left_mem_Icc.2 zero_le_one), by rw [K.run 0 (left_mem_Icc.2 zero_le_one), lineArc_zero, proj_neg]⟩
    · obtain ⟨s, hs, rfl⟩ := N29_5Fin.exists_lt x
      exact ⟨θ s, K.mem_Icc (Ioo_subset_Icc_self hs), by rw [K.run s (Ioo_subset_Icc_self hs), proj_arc_mid hs]⟩

theorem pole_trace : pole ∈ c.trace :=
  ⟨θ 1, K.mem_Icc (right_mem_Icc.2 zero_le_one), by rw [K.run 1 (right_mem_Icc.2 zero_le_one), lineArc_one, proj_one]⟩

end Clocked

end MoT.S16C4
