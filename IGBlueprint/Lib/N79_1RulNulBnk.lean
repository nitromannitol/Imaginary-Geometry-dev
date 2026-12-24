import IGBlueprint.Lib.N79_1RulNulBdy
import IGBlueprint.Lib.N79_1RulRaiPts
import IGBlueprint.Lib.N79_1RulNeaCmp
import IGBlueprint.Lib.N79_1RulLevAna

/-!
# `NullStep` (step 1b of 79.1): the chart of a component gives charts on the sides of the held line

`two_of`: the held line and its next copy. `clear_iff`: the strip without the lifts. `comp_of`: a component of it in the gap.
`exists_bank`: where the chart of a component runs along a lift of the held line, it is, moved, a `Bank`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology

namespace IGBlueprint.Lib.N79_1RulNul

open IGBlueprint N29_1 N29_5Fin N79_1RulWal N79_1RulHld N79_1Rul N79_1Rul.Law N79_1Rul.Rai N79_1Rul.Nea
open IGBlueprint.Lib.N79_1Cross (ext)
open IGBlueprint.Lib.N79_1PosSta (E cover map_facts)

variable {I : AnnularCut} {A : Curve} {e Y M : ℝ}

theorem line_of (P : Arm A e M Y) (j : ℤ) : Line (deck j ∘ ext A) (e + fullTurn * j) M (Y + fullTurn * j) where
  proper := N29_2.properLine_deck P.proper j
  left := fun t ht => by
    show deck j (ext A t) = _
    rw [P.ext_left ht]; unfold deck; push_cast; ring
  right := fun t ht => by
    show deck j (ext A t) = _
    rw [P.ext_right ht]; unfold deck; push_cast; ring
  lt := fun t ht => by
    show (deck j (ext A t)).re < M
    have := P.re_lt ht
    simpa [deck] using this
  nonneg := fun t ht => by
    show 0 ≤ (deck j (ext A t)).re
    have := P.re_nonneg ht
    simpa [deck] using this

theorem two_of (P : Arm A e M Y) (h : Below (ext A) (deck 1 ∘ ext A)) :
    Two (ext A) (deck 1 ∘ ext A) (e + fullTurn * (0 : ℤ)) (e + fullTurn * (1 : ℤ)) M (Y + fullTurn * (0 : ℤ)) (Y + fullTurn * (1 : ℤ)) where
  F := by have := line_of P 0; rwa [deck_zero_comp] at this
  G := line_of P 1
  b := h
  wide := P.wide

theorem clear_iff (hI : I.marked) (P : Arm A e I.modulus Y) {w : ℂ} : w ∈ clear I A ↔ w ∈ Rm (ext A) I.modulus := by
  obtain ⟨-, -, h⟩ := off_spec hI P
  exact ⟨fun hw => (h w hw.1).1 hw.2, fun hw => ⟨hw.1, (h w hw.1).2 hw⟩⟩

theorem isOpen_strip : IsOpen I.openStrip := isOpen_Ioo.preimage Complex.continuous_re

theorem isOpen_clear (hI : I.marked) (P : Arm A e I.modulus Y) : IsOpen (clear I A) :=
  (cover hI).diff.continuousOn.isOpen_inter_preimage isOpen_strip (off_spec hI P).1

/-- **A component of the strip without the lifts**, at a point of the gap. -/
theorem comp_of (hI : I.marked) (P : Arm A e I.modulus Y) (h : Below (ext A) (deck 1 ∘ ext A)) {w : ℂ} (hw : w ∈ clear I A)
    (hG : w ∈ Gap (ext A) (deck 1 ∘ ext A)) : Comp (ext A) (deck 1 ∘ ext A) I.modulus (connectedComponentIn (clear I A) w) := by
  set U := connectedComponentIn (clear I A) w with hU
  have hUc : U ⊆ clear I A := connectedComponentIn_subset _ _
  have hUp : IsPreconnected U := isPreconnected_connectedComponentIn
  have hwU : w ∈ U := mem_connectedComponentIn hw
  have off : ∀ z ∈ U, ∀ n : ℤ, z ∉ range (deck n ∘ ext A) := fun z hz => ((clear_iff hI P).1 (hUc hz)).2
  refine ⟨⟨hUp, fun z hz => ⟨?_, ?_⟩, fun z hz => (hUc hz).1⟩, (isOpen_clear hI P).connectedComponentIn, ⟨w, hwU⟩, fun z hz hzG hre => ?_⟩
  · exact stay_up P.proper hUp (fun x hx => by have := off x hx 0; rwa [deck_zero_comp] at this) hwU hG.1 hz
  · exact stay_down (N29_2.properLine_deck P.proper 1) hUp (fun x hx => off x hx 1) hwU hG.2 hz
  · have hzc : z ∈ clear I A := (clear_iff hI P).2 ⟨hre, gap_free P.proper h hzG⟩
    have h1 : IsPreconnected (insert z U) := hUp.subset_closure (subset_insert _ _) (insert_subset hz subset_closure)
    exact h1.subset_connectedComponentIn (mem_insert_of_mem _ hwU) (insert_subset hzc hUc) (mem_insert _ _)

theorem deck_back (j : ℤ) (z : ℂ) : deck (-j) (deck j z) = z := by unfold deck; push_cast; ring

theorem look_dk (j : ℤ) (w : ℂ) : look I (deck j w) = look I w := by unfold look; rw [I.logPoint_deck]

/-- **A chart on one side of the held line.** -/
theorem exists_bank (P : Arm A e M Y) {φ : ℂ → ℂ} (hc : ContinuousOn φ (closure H)) (hi : InjOn φ (closure H)) (hd : DifferentiableOn ℂ φ H)
    (hm : MapsTo φ H (clear I A)) (j : ℤ) {x : ℝ} (hx : ∀ᶠ y : ℝ in 𝓝 x, φ y ∈ (deck j ∘ ext A) '' Ioo 0 1) :
    ∃ (s : Side) (r : ℝ), Bank I A s 0 1 r (fun z => deck (-j) (φ (z + x))) := by
  obtain ⟨δ, hδ, hx⟩ := Metric.eventually_nhds_iff.1 hx
  set r := δ / 2 with hrd
  have hr : 0 < r := half_pos hδ
  set f : ℂ → ℂ := fun z => deck (-j) (φ (z + x)) with hf
  have hHc : closure H = {z : ℂ | 0 ≤ z.im} := Complex.closure_setOfPred_lt_im 0
  have sh : ∀ z ∈ closure (halfDisk r), z + (x : ℂ) ∈ closure H := fun z hz => by
    rw [hHc]; show 0 ≤ (z + (x : ℂ)).im
    rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact (N27_6Fin.clHalf_sub hz).1
  have sh' : ∀ z ∈ halfDisk r, z + (x : ℂ) ∈ H := fun z hz => by
    show 0 < (z + (x : ℂ)).im
    rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact hz.1
  have rl : ∀ y : ℝ, ((y : ℂ) + (x : ℂ)) ∈ closure H := fun y => by rw [hHc]; simp
  have hdk : Continuous (deck (-j)) := by unfold deck; fun_prop
  have dinj : ∀ {z w : ℂ}, deck (-j) z = deck (-j) w → z = w := fun h => by unfold deck at h; linear_combination h
  have hcf : ContinuousOn f (closure (halfDisk r)) := hdk.comp_continuousOn (hc.comp (by fun_prop) sh)
  have hif : InjOn f (closure (halfDisk r)) := fun z hz w hw h => add_right_cancel (hi (sh z hz) (sh w hw) (dinj h))
  -- the real points
  have hre : ∀ y ∈ Icc (-r) r, ∃ s ∈ Ioo (0 : ℝ) 1, f (y : ℝ) = ext A s := fun y hy => by
    obtain ⟨s, hs, he⟩ := hx (y := y + x) (by rw [Real.dist_eq, add_sub_cancel_right]; exact (abs_le.2 hy).trans_lt (by linarith))
    refine ⟨s, hs, ?_⟩
    show deck (-j) (φ ((y : ℂ) + (x : ℂ))) = _
    rw [← Complex.ofReal_add, ← he]; exact deck_back j _
  set τ : ℝ → ℝ := fun y => Function.invFun (ext A) (f (y : ℝ)) with hτ
  have inv : ∀ s, Function.invFun (ext A) (ext A s) = s := Function.leftInverse_invFun P.proper.inj
  have hτe : ∀ y ∈ Icc (-r) r, ext A (τ y) = f (y : ℝ) := fun y hy => by
    obtain ⟨s, -, he⟩ := hre y hy
    simp only [hτ, he, inv]
  have hfr : Continuous fun y : ℝ => f (y : ℝ) :=
    hdk.comp (hc.comp_continuous (f := fun y : ℝ => (y : ℂ) + (x : ℂ)) (by fun_prop) rl)
  have hτc : ContinuousOn τ (Icc (-r) r) := (continuousOn_time P.proper).comp hfr.continuousOn fun y hy => by
    obtain ⟨s, -, he⟩ := hre y hy; exact ⟨s, he.symm⟩
  have hτi : InjOn τ (Icc (-r) r) := fun y hy y' hy' h => by
    have h1 : f (y : ℝ) = f (y' : ℝ) := by rw [← hτe y hy, ← hτe y' hy', h]
    have h2 := hi (rl y) (rl y') (dinj h1)
    exact_mod_cast add_right_cancel h2
  have mid : ∀ {s : ℝ}, s ∈ Ioo (0 : ℝ) 1 → ext A s = value (A.run s) := fun hs => Arm.ext_mid ⟨hs.1.le, hs.2.le⟩
  have hτs : ∀ y ∈ Icc (-r) r, ∀ s ∈ Ioo (0 : ℝ) 1, f (y : ℝ) = value (A.run s) → τ y = s := fun y _ s hs h => by
    simp only [hτ, h, ← mid hs, inv]
  have base : ∀ s : Side, (∀ y ∈ Icc (-r) r, ∀ y' ∈ Icc (-r) r, y < y' → s.select (τ y < τ y') (τ y' < τ y)) → Bank I A s 0 1 r f := by
    intro s h
    refine ⟨hr, hcf, hif, ?_, fun z hz => ?_, fun y hy => ?_, fun y hy y' hy' hlt a ha b hb e1 e2 => ?_⟩
    · have h1 : DifferentiableOn ℂ (fun z : ℂ => φ (z + x)) (halfDisk r) :=
        hd.comp (differentiable_id.add_const _).differentiableOn sh'
      have h2 : Differentiable ℂ (deck (-j)) := by unfold deck; fun_prop
      exact h2.comp_differentiableOn h1
    · have h1 := hm (sh' z hz)
      exact ⟨I.deck_mem_openStrip _ h1.1, by rw [look_dk]; exact h1.2⟩
    · obtain ⟨s, hs, he⟩ := hre y hy
      exact ⟨s, hs, he.trans (mid hs)⟩
    · have := h y hy y' hy' hlt
      rwa [hτs y hy a ha e1, hτs y' hy' b hb e2] at this
  rcases hτc.strictMonoOn_of_injOn_Icc' (by linarith) hτi with h | h
  · exact ⟨.left, r, base _ fun y hy y' hy' hlt => h hy hy' hlt⟩
  · exact ⟨.right, r, base _ fun y hy y' hy' hlt => h hy hy' hlt⟩

end IGBlueprint.Lib.N79_1RulNul
