import IGBlueprint.Lib.N77_2FinCuts
import IGBlueprint.Lib.N30_1FinRuleSelf
import IGBlueprint.Lib.N29_11FinSide
import IGBlueprint.Lib.N29_1Crossing

/-!
# Node 69.2: a line which does not cross its past, and its next lift

`f` is a proper line of the logarithm plane, `y = exp ∘ f + z` its projection. `Past f z`: up to the time `0` the path `y` does not cross its past (in the form
of `N30_1Fin.side_of_noCross`), and all double points of `y` have negative times. **`Past.contact`**: the common points of `f` and of `f + 2πi` are in the same
order on both lines. The planar part (`N29_5Fin.contact_lt`, `N29_1.exists_switch`, `N30_1Fin.no_switch_of_side`) is in the library.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N69_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet SidePair Switches)
open IGBlueprint.Lib.N29_5Fin (Below)
open IGBlueprint.Lib.N29_11Fin (prj prj_eq locArc_line switched_iff sd1 pair_sd)
open IGBlueprint.Lib.N28_2Fin (LocArc)

/-- The path up to the time `a` and its start. -/
def pastOf (y : ℝ → ℂ) (z : ℂ) (a : ℝ) : Set ℂ := insert z (y '' Iic a)

/-- The path `y` on `[a,b]` does not cross its past. -/
def FreeOn (y : ℝ → ℂ) (z : ℂ) (a b : ℝ) : Prop :=
  ¬ y '' Icc a b ⊆ pastOf y z a ∧ ∀ (G : ℂ ≃ₜ ℂ) (ε : ℝ), (∀ w, G w ∈ ball (0 : ℂ) ε → (G w).im = 0 → w ∈ pastOf y z a) →
    (∀ u ∈ Icc a b, G (y u) ∈ ball (0 : ℂ) ε) → (∀ u ∈ Icc a b, 0 ≤ (G (y u)).im) ∨ ∀ u ∈ Icc a b, (G (y u)).im ≤ 0

structure Past (f : ℝ → ℂ) (z : ℂ) : Prop where
  line : ProperLine f
  free : ∀ a b : ℝ, a < b → b < 0 → FreeOn (prj z f) z a b
  dbl : ∀ s t : ℝ, prj z f s = prj z f t → s ≠ t → s < 0 ∧ t < 0

variable {f : ℝ → ℂ} {z : ℂ}

theorem prj_cont (hf : ProperLine f) : Continuous (prj z f) := (Complex.continuous_exp.comp hf.cont).add continuous_const

theorem prj_deck' (n : ℤ) : prj z (deck n ∘ f) = prj z f := by
  funext t; show Complex.exp (deck n (f t)) + z = _; rw [N29_1.exp_deck]; rfl

namespace Past

variable (h : Past f z)
include h

/-- **A later visit is on one closed side.** -/
theorem later {r s : ℝ} (hrs : r < s) (hs : s < 0) (h0 : prj z f r = prj z f s) {F : Flattening} (hF : F.straight (N28_4Fin.pass (prj z f)) r) :
    ∃ δ > 0, (∀ u ∈ Icc (s - δ) (s + δ), 0 ≤ (F.F (prj z f u)).im) ∨ ∀ u ∈ Icc (s - δ) (s + δ), (F.F (prj z f u)).im ≤ 0 := by
  have hd : 0 < (s - r) / 3 := by linarith
  have hx := prj_cont (z := z) h.line
  have hr0 : F.F (prj z f r) = 0 := hF.2.1
  have h1 : ∀ᶠ w in 𝓝 (0 : ℂ), w.im = 0 → F.F.symm w ∈ prj z f '' Icc (r - (s - r) / 3) (r + (s - r) / 3) := by
    have h2 : Tendsto F.F.symm (𝓝 0) (𝓝 (prj z f r)) := by
      have := F.F.symm.continuous.tendsto (F.F (prj z f r))
      rwa [F.F.symm_apply_apply, hr0] at this
    filter_upwards [h2.eventually (N30_1Fin.flat_arc hx hd hF)] with w hw hw0
    exact hw (by rw [F.F.apply_symm_apply]; exact hw0)
  obtain ⟨ε, hε, h3⟩ := Metric.eventually_nhds_iff_ball.1 h1
  have h4 : ∀ᶠ u in 𝓝 s, F.F (prj z f u) ∈ ball (0 : ℂ) ε := by
    have h5 : Tendsto (fun u => F.F (prj z f u)) (𝓝 s) (𝓝 (F.F (prj z f s))) := (F.F.continuous.comp hx).tendsto s
    rw [← h0, hr0] at h5
    exact h5.eventually (ball_mem_nhds _ hε)
  obtain ⟨δ₀, hδ₀, h5⟩ := Metric.nhds_basis_closedBall.mem_iff.1 h4
  rw [Real.closedBall_eq_Icc] at h5
  obtain ⟨δ, hδ, d1, d2, d3⟩ : ∃ δ > 0, δ ≤ δ₀ ∧ δ ≤ (s - r) / 3 ∧ s + δ < 0 :=
    ⟨min (min δ₀ ((s - r) / 3)) (-s / 2), lt_min (lt_min hδ₀ hd) (by linarith), (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _), by linarith [min_le_right (min δ₀ ((s - r) / 3)) (-s / 2)]⟩
  refine ⟨δ, hδ, (h.free (s - δ) (s + δ) (by linarith) d3).2 F.F ε (fun w hw hw0 => ?_) fun u hu => ?_⟩
  · obtain ⟨v, hv, hv'⟩ := h3 _ hw hw0
    rw [F.F.symm_apply_apply] at hv'
    exact mem_insert_of_mem _ ⟨v, show v ≤ s - δ by linarith [hv.2], hv'⟩
  · exact h5 ⟨by linarith [hu.1], by linarith [hu.2]⟩

/-- **At a double point the path does not change the side.** -/
theorem no_switch {s t : ℝ} (hst : prj z f s = prj z f t) (hne : s ≠ t) {F : Flattening} (hF : F.straight (N28_4Fin.pass (prj z f)) s) :
    N30_1Fin.NoSwitch (fun u => (F.F (prj z f u)).im) t := by
  have hx := prj_cont (z := z) h.line
  obtain ⟨hs, ht⟩ := h.dbl s t hst hne
  rcases lt_or_gt_of_ne hne with h1 | h1
  · obtain ⟨δ, hδ, h2⟩ := h.later h1 ht hst hF
    have hm : Icc (t - δ) (t + δ) ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
    exact N30_1Fin.noSwitch_of_side (h2.imp (fun h3 => mem_of_superset hm fun u hu => h3 u hu) fun h3 => mem_of_superset hm fun u hu => h3 u hu)
  · obtain ⟨g, hg⟩ := N28_4Fin.exists_flat (locArc_line h.line z t)
    obtain ⟨δ, hδ, h2⟩ := h.later h1 hs hst.symm hg
    refine N30_1Fin.no_switch_of_side hx.continuousAt g.F F.F hg.2.1 (N30_1Fin.flat_real hg) (B := prj z f '' Icc (s - δ) (s + δ)) ?_ ?_
    · rw [← hst]; exact N30_1Fin.flat_arc hx hδ hF
    · refine h2.imp (fun h3 => Eventually.of_forall ?_) fun h3 => Eventually.of_forall ?_
      · rintro _ ⟨u, hu, rfl⟩; exact h3 u hu
      · rintro _ ⟨u, hu, rfl⟩; exact h3 u hu

omit h in
theorem up_ne (t : ℝ) {s : ℝ} (e : f s = deck 1 (f t)) : s ≠ t := by
  rintro rfl
  exact N29_5Fin.deck_ne (m := 0) (n := 1) (by norm_num) (f s) (by rw [← e]; simp [deck])

/-- **The two lines have no common arc.** -/
theorem no_arc {u v : ℝ} (huv : u < v) : ¬ (deck 1 ∘ f) '' Icc u v ⊆ range f := by
  intro hsub
  have hg := N77_2Fin.proper_deck h.line 1
  have hex : ∀ r, ∃ q, r ∈ Icc u v → f q = deck 1 (f r) := fun r => by
    by_cases hr : r ∈ Icc u v
    · obtain ⟨q, hq⟩ := hsub (mem_image_of_mem _ hr); exact ⟨q, fun _ => hq⟩
    · exact ⟨0, fun h2 => absurd h2 hr⟩
  choose R hR using hex
  have hRc : ContinuousOn R (Icc u v) := by
    obtain ⟨M, hM⟩ : ∃ M, ∀ r ∈ Icc u v, R r ∈ Icc (-M) M := by
      obtain ⟨C, hC⟩ := (isCompact_Icc.image (hg.cont)).isBounded.exists_norm_le
      obtain ⟨a, ha⟩ := (h.line.lo.eventually (eventually_lt_atBot (-C))).exists_forall_of_atBot
      obtain ⟨b, hb⟩ := (h.line.hi.eventually (eventually_gt_atTop C)).exists_forall_of_atTop
      refine ⟨max |a| |b|, fun r hr => ?_⟩
      have h1 := hC _ (mem_image_of_mem _ hr)
      rw [show (deck 1 ∘ f) r = f (R r) from (hR r hr).symm] at h1
      have h2 := abs_le.1 ((Complex.abs_re_le_norm _).trans h1)
      constructor
      · by_contra h3
        have := ha (R r) (by linarith [neg_abs_le a, le_max_left |a| |b|]); simp only [Function.comp] at this; linarith [h2.1]
      · by_contra h3
        have := hb (R r) (by linarith [le_abs_self b, le_max_right |a| |b|]); simp only [Function.comp] at this; linarith [h2.2]
    exact N30_1Fin.contOn_time (y := f) (c := -M) (d := M) h.line.cont.continuousOn h.line.inj.injOn hg.cont.continuousOn hM fun r hr => hR r hr
  have hne : ∀ r ∈ Icc u v, R r ≠ r := fun r hr => up_ne r (hR r hr)
  have hy : ∀ r ∈ Icc u v, prj z f (R r) = prj z f r := fun r hr => by
    rw [← prj_deck' (z := z) (f := f) 1]
    show prj z (deck 1 ∘ f) (R r) = Complex.exp (deck 1 (f r)) + z
    rw [prj_deck', ← hR r hr]; rfl
  have hneg : ∀ r ∈ Icc u v, r < 0 ∧ R r < 0 := fun r hr => (h.dbl _ _ (hy r hr) (hne r hr)).symm
  set m := (u + v) / 2 with hm
  have hmI : m ∈ Icc u v := ⟨by linarith, by linarith⟩
  have hmv : m < v := by linarith
  rcases lt_or_gt_of_ne (hne m hmI) with h1 | h1
  · -- the earlier times
    have h2 : ∀ᶠ r in 𝓝[Icc u v] m, R r < m := (hRc m hmI).eventually (gt_mem_nhds h1)
    obtain ⟨δ, hδ, h3⟩ := Metric.mem_nhdsWithin_iff.1 h2
    set b := min v (m + δ / 2) with hb
    have hmb : m < b := lt_min hmv (by linarith)
    have hbv : b ≤ v := min_le_left _ _
    refine (h.free m b hmb (hneg b ⟨by linarith, hbv⟩).1).1 ?_
    rintro _ ⟨r, hr, rfl⟩
    have hr' : r ∈ Icc u v := ⟨by linarith [hr.1], hr.2.trans hbv⟩
    have h4 : R r < m := h3 ⟨by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2, min_le_right v (m + δ / 2)], hr'⟩
    exact mem_insert_of_mem _ ⟨R r, h4.le, hy r hr'⟩
  · obtain ⟨c, hc1, hc2⟩ := exists_between h1
    have h2 : ∀ᶠ r in 𝓝[Icc u v] m, c < R r := (hRc m hmI).eventually (lt_mem_nhds hc2)
    obtain ⟨δ, hδ, h3⟩ := Metric.mem_nhdsWithin_iff.1 h2
    obtain ⟨b, hmb, hbv, hbδ, hbc⟩ : ∃ b, m < b ∧ b ≤ v ∧ b < m + δ ∧ b < c := by
      obtain ⟨b, h4, h5⟩ := exists_between (lt_min (lt_min hmv (show m < m + δ by linarith)) hc1)
      exact ⟨b, h4, (h5.trans_le ((min_le_left _ _).trans (min_le_left _ _))).le, h5.trans_le ((min_le_left _ _).trans (min_le_right _ _)), h5.trans_le (min_le_right _ _)⟩
    have hsubI : Icc m b ⊆ Icc u v := Icc_subset_Icc (by linarith) hbv
    have hbig : ∀ r ∈ Icc m b, c < R r := fun r hr => h3 ⟨by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2], hsubI hr⟩
    have hmI' : m ∈ Icc m b := ⟨le_rfl, hmb.le⟩
    have hbI' : b ∈ Icc m b := ⟨hmb.le, le_rfl⟩
    have hRne : R m ≠ R b := fun e => hmb.ne (hg.inj (by show deck 1 (f m) = deck 1 (f b); rw [← hR m hmI, ← hR b (hsubI hbI'), e]))
    set p := min (R m) (R b) with hp
    set q := max (R m) (R b) with hq
    have hpq : p < q := min_lt_max.2 hRne
    have hcp : c < p := lt_min (hbig m hmI') (hbig b hbI')
    have hq0 : q < 0 := max_lt (hneg m hmI).2 (hneg b (hsubI hbI')).2
    refine (h.free p q hpq hq0).1 ?_
    rintro _ ⟨r, hr, rfl⟩
    obtain ⟨r', hr', rfl⟩ := intermediate_value_uIcc (hRc.mono (by rw [uIcc_of_le hmb.le]; exact hsubI)) hr
    rw [uIcc_of_le hmb.le] at hr'
    exact mem_insert_of_mem _ ⟨r', by show r' ≤ p; linarith [hr'.2], (hy r' (hsubI hr')).symm⟩

/-- **The next lift is on one closed side of the line.** -/
theorem one_side : range (deck 1 ∘ f) ⊆ closure (upSet f) ∨ range (deck 1 ∘ f) ⊆ closure (downSet f) := by
  have hf := h.line
  have hg := N77_2Fin.proper_deck h.line 1
  have key : ∀ {S T : Set ℂ}, SidePair f S T → ∀ {u v : ℝ}, u < v → (deck 1 ∘ f) u ∈ S → (deck 1 ∘ f) v ∉ T := fun {S T} hST {u v} huv hu hv => by
    obtain ⟨t, -, ⟨s, hs⟩, hsw⟩ := N29_1.exists_switch hf hg.cont (fun u v huv => h.no_arc huv) hST huv hu hv
    obtain ⟨F, hF⟩ := N28_4Fin.exists_flat (locArc_line hf z s)
    have hy : prj z f s = prj z f t := by rw [prj_eq (b := deck 1 ∘ f) hs, prj_deck']
    have hn := h.no_switch hy (up_ne t hs) hF
    have hc : ∀ e : Side, ¬ Switches (deck 1 ∘ f) (sd1 f e) (sd1 f e.opp) t := fun e h1 => by
      have h2 := (switched_iff hf hg.cont hs hF e).2 h1
      rw [prj_deck'] at h2
      cases e
      · exact hn.1 (by simpa [Flattening.switched, Flattening.height, Side.sign, Side.opp, N28_4Fin.pass] using h2)
      · exact hn.2 (by simpa [Flattening.switched, Flattening.height, Side.sign, Side.opp, N28_4Fin.pass] using h2)
    rcases hST with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hc .left hsw
    · exact hc .right hsw
  obtain ⟨-, -, hdisj, hcov, -⟩ := hf.sides
  have hfr := hf.subset_closure_sides
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ := not_subset.1 h1
  obtain ⟨_, ⟨b, rfl⟩, hb⟩ := not_subset.1 h2
  have ha' : (deck 1 ∘ f) a ∈ downSet f := SidePair.mem hf (show SidePair f (upSet f) (downSet f) from Or.inl ⟨rfl, rfl⟩)
    (fun h => ha (hfr h).1) fun h => ha (subset_closure h)
  have hb' : (deck 1 ∘ f) b ∈ upSet f := SidePair.mem hf (show SidePair f (downSet f) (upSet f) from Or.inr ⟨rfl, rfl⟩)
    (fun h => hb (hfr h).2) fun h => hb (subset_closure h)
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · exact key (Or.inr ⟨rfl, rfl⟩) hlt ha' hb'
  · exact Set.disjoint_left.1 hdisj hb' ha'
  · exact key (Or.inl ⟨rfl, rfl⟩) hgt hb' ha'

/-- **The common points of the two lines are in the same order on both.** -/
theorem contact {x y x' y' : ℝ} (h1 : f x = deck 1 (f x')) (h2 : f y = deck 1 (f y')) : x < y ↔ x' < y' := by
  have hf := h.line
  have hg := N77_2Fin.proper_deck h.line 1
  have inj : x = y ↔ x' = y' := ⟨fun e => hg.inj (by show deck 1 (f x') = deck 1 (f y'); rw [← h1, ← h2, e]), fun e => hf.inj (by rw [h1, h2, e])⟩
  rcases h.one_side with hs | hs
  · have hb : Below f (deck 1 ∘ f) := N29_5Fin.below_of_up hf hg hs
    refine ⟨fun hl => N77_2Fin.contact_order hf hg hb h1 h2 hl, fun hl => ?_⟩
    rcases lt_trichotomy x y with h3 | h3 | h3
    · exact h3
    · exact absurd (inj.1 h3) hl.ne
    · exact absurd (N77_2Fin.contact_order hf hg hb h2 h1 h3) hl.not_gt
  · have hb : Below (deck 1 ∘ f) f := N29_5Fin.below_of_down hg hf hs
    refine ⟨fun hl => ?_, fun hl => N77_2Fin.contact_order hg hf hb h1.symm h2.symm hl⟩
    rcases lt_trichotomy x' y' with h3 | h3 | h3
    · exact h3
    · exact absurd (inj.2 h3) hl.ne
    · exact absurd (N77_2Fin.contact_order hg hf hb h2.symm h1.symm h3) hl.not_gt

end Past

end IGBlueprint.Lib.N69_2Fin
