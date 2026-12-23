import IGBlueprint.Lib.N79_1FedLorTop
import IGBlueprint.Lib.N79_1RulBas

/-!
# `LiftOrder` of node 79.1: a line and its copies

`copy_order`: if the past of the path acts on its future as in a radial Loewner chain (`Touch`), then the path does not cross its copies.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N79_1FedLor

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N79_1RulOrd (Graph Tail deck_eq deck_deck deck_zero)
open IGBlueprint.Lib.N79_1Cross (ext)

variable {M : ℝ} {A : Curve} {W : ℂ}

/-- What the radial chain gives: at a contact with an earlier turn the path is locally on one side; in no interval of time does it run in the copies of
its earlier part; it does not come back to a copy of its start. -/
structure Touch (F : ℝ → ℂ) : Prop where
  half : ∀ m : ℤ, ∀ v t : ℝ, 0 < v → v < t → t < 1 → F t = deck m (F v) → Half F (deck m ∘ F) t
  free : ∀ m : ℤ, m ≠ 0 → ∀ a b : ℝ, 0 < a → a < b → b < 1 → ∃ t ∈ Ioo a b, ∀ v ∈ Icc 0 a, F t ≠ deck m (F v)
  start : ∀ m : ℤ, m ≠ 0 → ∀ t ∈ Ioo (0:ℝ) 1, F t ≠ deck m (F 0)

theorem deck_re (m : ℤ) (z : ℂ) : (deck m z).re = z.re := by rw [deck_eq]; simp

theorem deck_ne {m : ℤ} (hm : m ≠ 0) (z : ℂ) : z ≠ deck m z := fun e => by
  have h := congrArg Complex.im e
  rw [deck_eq] at h
  simp only [Complex.add_im, Complex.im_ofReal_mul, Complex.I_im, mul_one] at h
  have h1 : fullTurn * (m:ℝ) = 0 := by linarith
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exact Real.two_pi_pos.ne' h2
  · exact hm (by exact_mod_cast h2)

theorem deck_flip {m : ℤ} {z w : ℂ} (e : z = deck m w) : w = deck (-m) z := by rw [e, deck_deck, add_neg_cancel, deck_zero]

/-- The time of a common point with a copy. -/
theorem time_mem (g : Graph M A W) (T : Touch (ext A)) {m : ℤ} (hm : m ≠ 0) {t v : ℝ} (ht : t < 1) (e : ext A t = deck m (ext A v)) :
    t ∈ Ioo (0:ℝ) 1 ∧ v ∈ Ioo (0:ℝ) 1 ∧ v ≠ t := by
  have hre : (ext A t).re = (ext A v).re := by rw [e, deck_re]
  have hne : v ≠ t := fun h => deck_ne hm (ext A t) (by rw [← h] at e ⊢; exact e)
  have hneg : ∀ {a b : ℝ}, a < 0 → (ext A a).re = (ext A b).re → b = a := fun {a b} ha h => by
    rw [g.re_neg ha] at h
    rcases lt_or_ge b 0 with hb | hb
    · rw [g.re_neg hb] at h; exact h.symm
    · linarith [g.re_nonneg hb]
  have ht0 : 0 ≤ t := not_lt.1 fun h => hne (hneg h hre)
  have hv0 : 0 ≤ v := not_lt.1 fun h => hne (hneg h hre.symm).symm
  have hv1 : v < 1 := (g.time_of (g.re_nonneg hv0) (by rw [← hre]; exact (g.re_mid ⟨ht0, ht⟩).2)).2
  refine ⟨⟨lt_of_le_of_ne ht0 fun h => ?_, ht⟩, ⟨lt_of_le_of_ne hv0 fun h => ?_, hv1⟩, hne⟩
  · refine T.start (-m) (neg_ne_zero.2 hm) v ⟨lt_of_le_of_ne hv0 fun h' => hne (h'.symm.trans h), hv1⟩ ?_
    rw [h]; exact deck_flip e
  · refine T.start m hm t ⟨lt_of_le_of_ne ht0 fun h' => hne (h.symm.trans h'), ht⟩ ?_
    rw [h]; exact e

/-- **Locally on one side.** -/
theorem half_all (g : Graph M A W) (T : Touch (ext A)) {m : ℤ} (hm : m ≠ 0) {t : ℝ} (ht : t < 1) : Half (ext A) (deck m ∘ ext A) t := by
  have hf := (N79_1RulBas.lift_line g m).1
  have hF := g.proper
  by_cases h : ext A t ∈ range (deck m ∘ ext A)
  · obtain ⟨v, e⟩ := h
    have e : ext A t = deck m (ext A v) := e.symm
    obtain ⟨h1, h2, h3⟩ := time_mem g T hm ht e
    rcases lt_or_gt_of_ne h3 with h4 | h4
    · exact T.half m v t h2.1 h4 ht e
    · refine Half.swap ?_ hF hf e
      obtain ⟨O, o1, o2, o3⟩ := T.half (-m) t v h1.1 h4 h2.2 (deck_flip e)
      have hc : Continuous (deck m) := by
        have : deck m = fun z => z + ((fullTurn * m : ℝ) : ℂ) * Complex.I := funext (deck_eq m)
        rw [this]; fun_prop
      refine ⟨deck m '' O, o1.image _ hc.continuousOn, ?_, ?_⟩
      · rintro _ ⟨z, hz, rfl⟩ ⟨u, hu⟩
        exact o2 z hz ⟨u, (deck_flip hu).symm⟩
      · filter_upwards [o3] with s hs
        exact image_closure_subset_closure_image hc ⟨_, hs, rfl⟩
  · have ho : IsOpen (range (deck m ∘ ext A))ᶜ := (closed_emb hf).isClosed_range.isOpen_compl
    obtain ⟨ρ, hρ, hb⟩ := Metric.isOpen_iff.1 ho _ h
    refine ⟨ball (ext A t) ρ, (convex_ball _ _).isPreconnected, fun z hz => hb hz, ?_⟩
    filter_upwards [hF.cont.continuousAt.eventually_mem (ball_mem_nhds _ hρ)] with s hs
    exact subset_closure hs

/-- No interval of contacts with an earlier turn. -/
theorem no_run (g : Graph M A W) (T : Touch (ext A)) {m : ℤ} (hm : m ≠ 0) {a b t v : ℝ} (ht : t ∈ Ioo a b) (hb : b ≤ 1)
    (h : ∀ s ∈ Ioo a b, ext A s ∈ range (deck m ∘ ext A)) (hv : v < t) (e : ext A t = deck m (ext A v)) : False := by
  have hf := (N79_1RulBas.lift_line g m).1
  obtain ⟨h1, h2, -⟩ := time_mem g T hm (ht.2.trans_le hb) e
  obtain ⟨c, hvc, hct⟩ := exists_between hv
  have h3 := away hf (Iio_mem_nhds hvc)
  rw [show (deck m ∘ ext A) v = ext A t from e.symm, interior_Iio] at h3
  obtain ⟨l, u, hlu, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 (g.proper.cont.continuousAt.preimage_mem_nhds h3)
  set a' := max c (max l a) with ha'
  have hat : a' < t := max_lt hct (max_lt hlu.1 ht.1)
  obtain ⟨b', hb1, hb2⟩ := exists_between (lt_min hlu.2 ht.2)
  obtain ⟨s, hs, hoff⟩ := T.free m hm a' b' ((h2.1.trans hvc).trans_le (le_max_left _ _)) (hat.trans hb1) ((hb2.trans_le (min_le_right _ _)).trans_le hb)
  have ha1 : a ≤ a' := (le_max_right _ _).trans (le_max_right _ _)
  have hl1 : l ≤ a' := (le_max_left _ _).trans (le_max_right _ _)
  obtain ⟨w, hw⟩ := h s ⟨ha1.trans_lt hs.1, hs.2.trans (hb2.trans_le (min_le_right _ _))⟩
  have hs1 : s < 1 := hs.2.trans ((hb2.trans_le (min_le_right _ _)).trans_le hb)
  have hw : ext A s = deck m (ext A w) := hw.symm
  have hwc : w < c := by
    by_contra hn
    exact hsub ⟨hl1.trans_lt hs.1, hs.2.trans (hb2.trans_le (min_le_left _ _))⟩ ⟨w, hn, hw.symm⟩
  exact hoff w ⟨(time_mem g T hm hs1 hw).2.1.1.le, hwc.le.trans (le_max_left _ _)⟩ hw

/-- **The path is off its copies at a dense set of times.** -/
theorem dense_off (g : Graph M A W) (T : Touch (ext A)) {m : ℤ} (hm : m ≠ 0) (a b : ℝ) (hab : a < b) (hb : b ≤ 1) :
    ∃ s ∈ Ioo a b, ext A s ∉ range (deck m ∘ ext A) := by
  by_contra hn
  push Not at hn
  have later : ∀ s ∈ Ioo a b, ∀ v, ext A s = deck m (ext A v) → s < v := fun s hs v e => by
    refine lt_of_le_of_ne (not_lt.1 fun h => no_run g T hm hs hb hn h e) ?_
    exact ((time_mem g T hm (hs.2.trans_le hb) e).2.2).symm
  obtain ⟨t₁, h1, h1'⟩ := exists_between hab
  obtain ⟨t₂, h2, h2'⟩ := exists_between h1'
  have hsub : Icc t₁ t₂ ⊆ Ioo a b := fun s hs => ⟨h1.trans_le hs.1, hs.2.trans_lt h2'⟩
  have hf := (N79_1RulBas.lift_line g m).1
  have hc : IsPreconnected ((deck m ∘ ext A) ⁻¹' (ext A '' Icc t₁ t₂)) :=
    (isPreconnected_Icc.image _ g.proper.cont.continuousOn).preimage_of_isClosedMap hf.inj (closed_emb hf).isClosedMap (by
      rintro _ ⟨s, hs, rfl⟩; exact hn s (hsub hs))
  obtain ⟨v₁, e1⟩ := hn t₁ (hsub ⟨le_rfl, h2.le⟩)
  obtain ⟨v₂, e2⟩ := hn t₂ (hsub ⟨h2.le, le_rfl⟩)
  have hv : v₁ ≠ v₂ := fun e => h2.ne (g.proper.inj (by rw [← e1, ← e2, e]))
  have hm1 : v₁ ∈ (deck m ∘ ext A) ⁻¹' (ext A '' Icc t₁ t₂) := ⟨t₁, ⟨le_rfl, h2.le⟩, e1.symm⟩
  have hm2 : v₂ ∈ (deck m ∘ ext A) ⁻¹' (ext A '' Icc t₁ t₂) := ⟨t₂, ⟨h2.le, le_rfl⟩, e2.symm⟩
  obtain ⟨c, d, hcd, hC, hd⟩ : ∃ c d, c < d ∧ Icc c d ⊆ (deck m ∘ ext A) ⁻¹' (ext A '' Icc t₁ t₂) ∧ d < 1 := by
    have k1 : v₁ < 1 := (time_mem g T hm ((hsub ⟨le_rfl, h2.le⟩).2.trans_le hb) e1.symm).2.1.2
    have k2 : v₂ < 1 := (time_mem g T hm ((hsub ⟨h2.le, le_rfl⟩).2.trans_le hb) e2.symm).2.1.2
    rcases lt_or_gt_of_ne hv with h | h
    · exact ⟨v₁, v₂, h, hc.Icc_subset hm1 hm2, k2⟩
    · exact ⟨v₂, v₁, h, hc.Icc_subset hm2 hm1, k1⟩
  have hflip : ∀ v ∈ Ioo c d, ∃ s ∈ Icc t₁ t₂, ext A v = deck (-m) (ext A s) := fun v hv => by
    obtain ⟨s, hs, e⟩ := hC (Ioo_subset_Icc_self hv)
    exact ⟨s, hs, deck_flip e⟩
  obtain ⟨v, hv1⟩ := nonempty_Ioo.2 hcd
  obtain ⟨s, hs, e⟩ := hflip v hv1
  refine no_run g T (neg_ne_zero.2 hm) hv1 hd.le (fun w hw => ?_) (later s (hsub hs) v ?_) e
  · obtain ⟨s', -, e'⟩ := hflip w hw; exact ⟨s', e'.symm⟩
  · have := deck_flip e; rwa [neg_neg] at this

/-- **The path does not cross its copies.** -/
theorem copy_order (g : Graph M A W) (T : Touch (ext A)) {m : ℤ} (hm : m ≠ 0) :
    (0 < m → ∀ t < 1, ext A t ∉ upSet (deck m ∘ ext A)) ∧ (m < 0 → ∀ t < 1, ext A t ∉ downSet (deck m ∘ ext A)) := by
  obtain ⟨hf, ht, -⟩ := N79_1RulBas.lift_line g m
  have key := one_side (F := ext A) hf (T := 1) (fun t ht => half_all g T hm ht) (dense_off g T hm)
  have hn : (-1:ℝ) < 0 := by norm_num
  have hre : (ext A (-1)).re < 0 := by rw [g.re_neg hn]; exact hn
  have him : (ext A (-1)).im = W.im := by rw [Graph.ext_neg _ hn, g.start]; simp
  have hdi : (deck m W).im = W.im + fullTurn * m := by rw [deck_eq]; simp
  have hft : (0:ℝ) < fullTurn := Real.two_pi_pos
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 : ext A (-1) ∈ downSet (deck m ∘ ext A) := N79_1RulBas.below ht hf hre (by
      have : (0:ℝ) < m := by exact_mod_cast h
      rw [him, hdi]; nlinarith)
    exact key.resolve_right fun k => k (-1) (by norm_num) h1
  · have h1 : ext A (-1) ∈ upSet (deck m ∘ ext A) := ht.above hf hre (by
      have : (m:ℝ) < 0 := by exact_mod_cast h
      rw [him, hdi]; nlinarith)
    exact key.resolve_left fun k => k (-1) (by norm_num) h1

end IGBlueprint.Lib.N79_1FedLor
