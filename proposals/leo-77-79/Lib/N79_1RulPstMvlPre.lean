import IGBlueprint.Lib.N79_1RulPstMvlStr
import IGBlueprint.Lib.N79_1RulPstLoc

/-!
# `MoveLevel`: two lines with a common initial piece

`prefix_turn`: the secants of two lines have the same turn on a common initial piece. `stop_shore`: a chart at the common piece, read at the first line, is
in a smaller half disc a chart at the second line, with the same turn.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N79_1RulPstMvl

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Rul IGBlueprint.Lib.N79_1RulPstVal
open IGBlueprint.Lib.N79_1Rul.Law (off)
open IGBlueprint.Lib.N79_1Rul.Rai (look Fit real_mem half_mono clear)
open IGBlueprint.Lib.N79_1Rul.Ray (Rim notMem_off)
open IGBlueprint.Lib.N79_1RulOrd (Graph)
open IGBlueprint.Lib.N79_1Cross (ext)

variable {I : AnnularCut} {L L' C : Curve} {e : Side} {r M M' σ σ' : ℝ} {W W' : ℂ} {f : ℂ → ℂ} {T : ℂ → ℂ → ℝ} {a : ℂ → ℝ}

theorem part_val (hσ : σ ∈ Ioc (0 : ℝ) 1) (e1 : C = L.part 0 σ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : C.run x = L.run (σ * x) := by
  rw [e1, N48_3Fin.part_run L ⟨hσ.1.le, hσ.2⟩ hx]

theorem scale_mem (hσ : σ ∈ Ioc (0 : ℝ) 1) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : σ * x ∈ Ioo (0 : ℝ) 1 :=
  ⟨mul_pos hσ.1 hx.1, by nlinarith [hσ.1, hσ.2, hx.1, hx.2]⟩

/-- **The turn on a common initial piece.** -/
theorem prefix_turn (g : Graph M L W) (g' : Graph M' L' W') (hσ : σ ∈ Ioc (0 : ℝ) 1) (hσ' : σ' ∈ Ioc (0 : ℝ) 1) (e1 : C = L.part 0 σ)
    (e2 : C = L'.part 0 σ') {x y : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) (hxy : x < y) :
    logSecants univ (ext L) (σ * x) (σ * y) = logSecants univ (ext L') (σ' * x) (σ' * y) := by
  obtain ⟨⟨hc, ha⟩, hl⟩ := N29_1.logSecants_spec g.proper
  obtain ⟨⟨hc', ha'⟩, hl'⟩ := N29_1.logSecants_spec g'.proper
  -- the two lines in one clock
  set θ : ℝ → ℝ → ℝ := fun q x => min x 0 + q * max x 0 with hθ
  have θn : ∀ q x, x < 0 → θ q x = x := fun q x hx => by simp only [hθ]; rw [min_eq_left hx.le, max_eq_right hx.le, mul_zero, add_zero]
  have θp : ∀ q x, 0 ≤ x → θ q x = q * x := fun q x hx => by simp only [hθ]; rw [min_eq_right hx, max_eq_left hx, zero_add]
  have θm : ∀ q, 0 < q → StrictMono (θ q) := fun q hq u v huv => by
    rcases lt_or_ge u 0 with h1 | h1 <;> rcases lt_or_ge v 0 with h2 | h2
    · rw [θn _ _ h1, θn _ _ h2]; exact huv
    · rw [θn _ _ h1, θp _ _ h2]; exact h1.trans_le (mul_nonneg hq.le h2)
    · linarith
    · rw [θp _ _ h1, θp _ _ h2]; exact mul_lt_mul_of_pos_left huv hq
  have θc : ∀ q, Continuous (θ q) := fun q => by simp only [hθ]; fun_prop
  have z0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hst : value L.start = value L'.start := by
    have h1 := part_val hσ e1 z0
    have h2 := part_val hσ' e2 z0
    rw [mul_zero] at h1 h2
    exact congrArg value (h1.symm.trans h2)
  have hpos : ∀ x < 1, ext L (θ σ x) = ext L' (θ σ' x) := fun x hx => by
    rcases lt_or_ge x 0 with h1 | h1
    · rw [θn _ _ h1, θn _ _ h1, Graph.ext_neg _ h1, Graph.ext_neg _ h1, hst]
    · have h2 : x ∈ Icc (0 : ℝ) 1 := ⟨h1, hx.le⟩
      rw [θp _ _ h1, θp _ _ h1, Graph.ext_mid ⟨mul_nonneg hσ.1.le h2.1, by nlinarith [hσ.1, hσ.2, h2.1, h2.2]⟩,
        Graph.ext_mid ⟨mul_nonneg hσ'.1.le h2.1, by nlinarith [hσ'.1, hσ'.2, h2.1, h2.2]⟩, ← part_val hσ e1 h2, ← part_val hσ' e2 h2]
  let d : ℝ × ℝ → ℝ := fun z => logSecants univ (ext L) (θ σ z.1) (θ σ z.2) - logSecants univ (ext L') (θ σ' z.1) (θ σ' z.2)
  have hdom : ∀ q, 0 < q → MapsTo (fun z : ℝ × ℝ => (θ q z.1, θ q z.2)) (secantDomain (Iio 1)) (secantDomain univ) := fun q hq z hz =>
    ⟨mem_univ _, mem_univ _, θm q hq hz.2.2⟩
  have hdc : ContinuousOn d (secantDomain (Iio 1)) :=
    (hc.comp (((θc σ).comp continuous_fst).prodMk ((θc σ).comp continuous_snd)).continuousOn (hdom σ hσ.1)).sub
      (hc'.comp (((θc σ').comp continuous_fst).prodMk ((θc σ').comp continuous_snd)).continuousOn (hdom σ' hσ'.1))
  have hdi : ∀ z ∈ secantDomain (Iio (1 : ℝ)), ∃ j : ℤ, d z = j * fullTurn := fun z hz => by
    have h4 := ha _ (hdom σ hσ.1 hz)
    have h5 := ha' _ (hdom σ' hσ'.1 hz)
    simp only [hpos _ hz.1, hpos _ hz.2.1] at h4
    exact N79_2.argOf_sub h4 h5
  have hcn : IsPreconnected (secantDomain (Iio (1 : ℝ))) := (N28_2Fin.convex_secant (convex_Iio _)).isPreconnected
  -- far away the two turns are equal
  obtain ⟨s, ⟨h1, h2⟩, h3⟩ := (((hl (σ * y)).and (hl' (σ' * y))).and (eventually_lt_atBot (0 : ℝ))).exists
  have hy0 : θ σ y = σ * y ∧ θ σ' y = σ' * y := ⟨θp _ _ hy.1.le, θp _ _ hy.1.le⟩
  have hx0 : θ σ x = σ * x ∧ θ σ' x = σ' * x := ⟨θp _ _ hx.1.le, θp _ _ hx.1.le⟩
  have hs0 : ∀ q, θ q s = s := fun q => θn _ _ h3
  have h4 := N29_1.connected_turn_constant hcn hdc hdi (x := (x, y)) (y := (s, y)) ⟨hx.2, hy.2, hxy⟩ ⟨show s < 1 by linarith, hy.2, h3.trans hy.1⟩
  have h5 : d (s, y) = 0 := by
    show logSecants univ (ext L) (θ σ s) (θ σ y) - logSecants univ (ext L') (θ σ' s) (θ σ' y) = 0
    have e3 := hpos y hy.2
    have e4 := hpos s (by linarith)
    rw [hy0.1, hy0.2] at e3
    rw [hs0, hs0] at e4
    rw [hs0, hs0, hy0.1, hy0.2, h1, h2, e3, e4, sub_self]
  have h6 : logSecants univ (ext L) (θ σ x) (θ σ y) - logSecants univ (ext L') (θ σ' x) (θ σ' y) = 0 := h4.trans h5
  rw [hy0.1, hy0.2, hx0.1, hx0.2] at h6
  linarith

/-- The time on the piece of a time on the line. -/
theorem part_time (g : Graph M L W) (hσ : σ ∈ Ioc (0 : ℝ) 1) (e1 : C = L.part 0 σ) {x s : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hs : s ∈ Ioo (0 : ℝ) 1)
    (h : value (C.run x) = value (L.run s)) : s = σ * x := by
  rw [part_val hσ e1 (Ioo_subset_Icc_self hx)] at h
  exact (line_inj g (Ioo_subset_Icc_self (scale_mem hσ hx)) (Ioo_subset_Icc_self hs) h).symm

/-- **A chart at the piece.** -/
theorem stop_rim (hσ : σ ∈ Ioc (0 : ℝ) 1) (e1 : C = L.part 0 σ) {S : Set ℂ} (hS : S ⊆ clear I C) (b : Shore L S e σ r f) :
    Rim I C e 0 1 r f := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := b
  refine ⟨b1, b2, b3, b4, fun z hz => hS (b5 hz), fun x hx => ?_, fun x hx y hy hxy s hs t ht h1 h2 => ?_⟩
  · obtain ⟨s, hs, h1⟩ := b6 x hx
    have h2 : s / σ ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hs.1 hσ.1, (div_lt_one hσ.1).2 hs.2⟩
    exact ⟨s / σ, h2, by rw [h1, part_val hσ e1 (Ioo_subset_Icc_self h2), mul_div_cancel₀ _ hσ.1.ne']⟩
  · rw [part_val hσ e1 (Ioo_subset_Icc_self hs)] at h1
    rw [part_val hσ e1 (Ioo_subset_Icc_self ht)] at h2
    have h3 := b7 x hx y hy hxy _ (scale_mem hσ hs) _ (scale_mem hσ ht) h1 h2
    cases e
    · exact lt_of_mul_lt_mul_left h3 hσ.1.le
    · exact lt_of_mul_lt_mul_left h3 hσ.1.le

/-- **The chart at another line with this piece.** -/
theorem stop_shore (hI : I.marked) (g : Graph M L W) (g' : Graph M' L' W') (hσ : σ ∈ Ioc (0 : ℝ) 1) (hσ' : σ' ∈ Ioc (0 : ℝ) 1) (e1 : C = L.part 0 σ)
    (e2 : C = L'.part 0 σ') (b : Rim I C e 0 1 r f) (F : Fit I L e r f T a) :
    ∃ r' ∈ Ioc 0 r, Shore L' (bare I L') e 1 r' f ∧ Fit I L' e r' f T a := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := b
  have z0 : (0 : ℝ) ∈ Icc (-r) r := ⟨by linarith, b1.le⟩
  obtain ⟨s₀, hs₀, hf0⟩ := b6 0 z0
  -- the rest of the line is away from the centre
  have hLc : ContinuousOn (fun t => value (L'.run t)) (Icc 0 1) := (g'.proper.cont.continuousOn (s := Icc (0 : ℝ) 1)).congr fun _ ht => (Graph.ext_mid ht).symm
  have hsub : Icc σ' 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hσ'.1.le le_rfl
  have hK : IsClosed ((fun t => value (L'.run t)) '' Icc σ' 1) := (isCompact_Icc.image_of_continuousOn (hLc.mono hsub)).isClosed
  have h0 : f ((0 : ℝ) : ℂ) ∉ (fun t => value (L'.run t)) '' Icc σ' 1 := by
    rintro ⟨t, ht, h1⟩
    rw [hf0, part_val hσ' e2 (Ioo_subset_Icc_self hs₀)] at h1
    have h2 := line_inj g' (hsub ht) (Ioo_subset_Icc_self (scale_mem hσ' hs₀)) h1
    have h3 : σ' * s₀ < σ' := by nlinarith [hσ'.1, hs₀.2]
    linarith [ht.1]
  obtain ⟨η, hη, hb⟩ := Metric.mem_nhdsWithin_iff.1 ((b2 _ (real_mem b1 z0)).preimage_mem_nhdsWithin (hK.isOpen_compl.mem_nhds h0))
  have hm : 0 < min η r := lt_min hη b1
  have hle : min η r / 2 ≤ r := by linarith [min_le_right η r]
  have hI' : Icc (-(min η r / 2)) (min η r / 2) ⊆ Icc (-r) r := Icc_subset_Icc (by linarith) hle
  have hcl : closure (halfDisk (min η r / 2)) ⊆ closure (halfDisk r) := closure_mono (half_mono hle)
  have F' := F.shrink hle
  -- times
  have key : ∀ x ∈ Icc (-(min η r / 2)) (min η r / 2), ∀ s ∈ Ioo (0 : ℝ) 1, f (x : ℝ) = value (L'.run s) →
      ∃ q ∈ Ioo (0 : ℝ) 1, s = σ' * q ∧ f (x : ℝ) = value (C.run q) := fun x hx s hs h1 => by
    obtain ⟨q, hq, h2⟩ := b6 x (hI' hx)
    exact ⟨q, hq, part_time g' hσ' e2 hq hs (h2.symm.trans h1), h2⟩
  refine ⟨min η r / 2, ⟨by linarith, hle⟩, ⟨by linarith, b2.mono hcl, b3.mono hcl, b4.mono (half_mono hle), fun z hz => ?_, fun x hx => ?_,
    fun x hx y hy hxy s hs t ht h1 h2 => ?_⟩, F'.1, F'.2.1, fun x hx y hy s hs t ht h1 h2 hst => ?_⟩
  · have h1 := b5 (half_mono hle hz)
    refine ⟨h1.1, fun t ht h2 => ?_⟩
    rcases le_or_gt σ' t with h3 | h3
    · refine hb ⟨?_, subset_closure (half_mono hle hz)⟩ ⟨t, ⟨h3, ht.2⟩, h2.symm⟩
      rw [Complex.ofReal_zero, mem_ball_zero_iff]; linarith [mem_ball_zero_iff.1 hz.2, min_le_left η r]
    · have h4 : t / σ' ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ht.1 hσ'.1.le, (div_le_one hσ'.1).2 h3.le⟩
      have h5 : f z = value (C.run (t / σ')) := by rw [part_val hσ' e2 h4, mul_div_cancel₀ _ hσ'.1.ne']; exact h2
      rw [h5] at h1
      exact notMem_off hI h4 h1.1 h1.2
  · obtain ⟨q, hq, h2⟩ := b6 x (hI' hx)
    exact ⟨σ' * q, scale_mem hσ' hq, by rw [h2, part_val hσ' e2 (Ioo_subset_Icc_self hq)]⟩
  · obtain ⟨q, hq, rfl, h1'⟩ := key x hx s hs h1
    obtain ⟨q', hq', rfl, h2'⟩ := key y hy t ht h2
    have h3 := b7 x (hI' hx) y (hI' hy) hxy q hq q' hq' h1' h2'
    cases e
    · exact mul_lt_mul_of_pos_left h3 hσ'.1
    · exact mul_lt_mul_of_pos_left h3 hσ'.1
  · obtain ⟨q, hq, rfl, h1'⟩ := key x hx s hs h1
    obtain ⟨q', hq', rfl, h2'⟩ := key y hy t ht h2
    have h3 : q < q' := lt_of_mul_lt_mul_left hst hσ'.1.le
    rw [part_val hσ e1 (Ioo_subset_Icc_self hq)] at h1'
    rw [part_val hσ e1 (Ioo_subset_Icc_self hq')] at h2'
    have h4 : logSecants univ (ext L) (σ * q) (σ * q') = _ :=
      F'.2.2 x hx y hy _ (scale_mem hσ hq) _ (scale_mem hσ hq') h1' h2' (mul_lt_mul_of_pos_left h3 hσ.1)
    show logSecants univ (ext L') _ _ = _
    rw [← prefix_turn g g' hσ hσ' e1 e2 hq hq' h3, h4]

end IGBlueprint.Lib.N79_1RulPstMvl
