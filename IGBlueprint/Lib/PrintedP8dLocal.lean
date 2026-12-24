import IGBlueprint.Lib.N29_12FinStrip
import IGBlueprint.Lib.N28_4FinBase
import IGBlueprint.Lib.N27_3FinSame
import IGBlueprint.Lib.N30_1FinRuleRun
import IGBlueprint.Lib.N28_4FinRule
import IGBlueprint.Lib.N29_11FinRule

/-!
# Two paths near a common point

`local_one_cross`: if the contact rule `Con` holds at every contact near a pair of times, with one
height difference, then there is at most one crossing near that pair. The paths are only assumed to
be simple arcs near the two times.

`con_of_rule`: the contact rule in positions (`Con`) from the two clauses "a common incoming arc is
matched" and "otherwise the local rule" at all contacts nearby.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.PrintedIV.P8d

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
  IGBlueprint.Lib.N29_12Fin IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib

/-- Two flattenings of a simple arc at a time have the same sides near the point. -/
theorem pass_sides {x : ℝ → ℂ} {s : ℝ} (hx : LocArc x s) {f f' : Flattening}
    (hf : f.straight (Lib.N28_4Fin.pass x) s) (hf' : f'.straight (Lib.N28_4Fin.pass x) s) :
    ∀ᶠ z in 𝓝 (x s), (0 < (f.F z).im ↔ 0 < (f'.F z).im) ∧ ((f.F z).im < 0 ↔ (f'.F z).im < 0) := by
  obtain ⟨d, hd, hc, -⟩ := hx
  have key : ∀ g : Flattening, g.straight (Lib.N28_4Fin.pass x) s →
      ∃ e > 0, ∀ r, 0 < r → r ≤ e → Straight g.F x s r := by
    rintro g ⟨-, h0, N, hN, hmono, hreal⟩
    obtain ⟨e, he, heN⟩ := Metric.mem_nhds_iff.1 hN
    refine ⟨e / 2, by linarith, fun r hr hre => ?_⟩
    have h2 : Icc (s - r) (s + r) ⊆ N := fun u hu => heN (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hu.1, hu.2])
    exact ⟨hr, h0, hmono.mono h2, fun u hu => hreal u (h2 hu)⟩
  obtain ⟨e₁, he₁, h1⟩ := key f hf
  obtain ⟨e₂, he₂, h2⟩ := key f' hf'
  have hr : 0 < min d (min e₁ e₂) := lt_min hd (lt_min he₁ he₂)
  have hF := h1 _ hr ((min_le_right _ _).trans (min_le_left _ _))
  have hF' := h2 _ hr ((min_le_right _ _).trans (min_le_right _ _))
  have hc' : ContinuousOn x (Icc (s - min d (min e₁ e₂)) (s + min d (min e₁ e₂))) :=
    hc.mono (Icc_subset_Icc (by linarith [min_le_left d (min e₁ e₂)])
      (by linarith [min_le_left d (min e₁ e₂)]))
  refine same_side hf.1 hf'.1 univ_mem f'.F.continuous.continuousOn hF hF' hc' ?_
  filter_upwards [hF'.on_arc hc'] with z hz h0
  obtain ⟨u, hu, rfl⟩ := hz h0
  exact hF.real u hu

/-- A flattening moved along the real axis. -/
def shiftFlat (f : Flattening) (c : ℂ) : Flattening :=
  ⟨f.F.trans (Homeomorph.addRight (-c)), f.L⟩

theorem shiftFlat_apply (f : Flattening) (c z : ℂ) : (shiftFlat f c).F z = f.F z - c := by
  simp [shiftFlat, sub_eq_add_neg]

theorem shiftFlat_straight {x : ℝ → ℂ} {s₀ s : ℝ} {f : Flattening} (hf : f.straight (Lib.N28_4Fin.pass x) s₀)
    {N : Set ℝ} (hN : N ∈ 𝓝 s) (hmono : StrictMonoOn (fun u => (f.F (x u)).re) N)
    (hreal : ∀ u ∈ N, (f.F (x u)).im = 0) :
    (shiftFlat f (f.F (x s))).straight (Lib.N28_4Fin.pass x) s := by
  have hs : (f.F (x s)).im = 0 := hreal s (mem_of_mem_nhds hN)
  refine ⟨⟨hf.1.1, fun z hz w hw hzw => ?_⟩, ?_, N, hN, fun a ha b hb hab => ?_, fun u hu => ?_⟩
  · have := hf.1.2 z hz w hw hzw
    simp only [shiftFlat_apply, sub_sub_sub_cancel_right]
    exact this
  · simp only [shiftFlat_apply, Lib.N28_4Fin.pass, sub_self]
  · simp only [shiftFlat_apply, Lib.N28_4Fin.pass, Complex.sub_re]
    have := hmono ha hb hab
    simp only at this
    linarith
  · simp only [shiftFlat_apply, Lib.N28_4Fin.pass, Complex.sub_im, hreal u hu, hs, sub_self]

/-- **At most one crossing near a common point.** -/
theorem local_one_cross {x y : ℝ → ℂ} {s₀ t₀ k D : ℝ} (hx : LocArc x s₀) (hy : LocArc y t₀)
    (hR : ∀ᶠ q in 𝓝 (s₀, t₀), x q.1 = y q.2 → Con k D x y q.1 q.2) :
    ∃ N ∈ 𝓝 (s₀, t₀), ({q : ℝ × ℝ | XP x y q.1 q.2} ∩ N).Subsingleton := by
  by_cases h0 : x s₀ = y t₀
  swap
  · have hc : ContinuousAt (fun q : ℝ × ℝ => x q.1 - y q.2) (s₀, t₀) :=
      (ContinuousAt.comp (x := (s₀, t₀)) (g := x) hx.contAt continuousAt_fst).sub
        (ContinuousAt.comp (x := (s₀, t₀)) (g := y) hy.contAt continuousAt_snd)
    refine ⟨_, hc.preimage_mem_nhds (isOpen_ne.mem_nhds (sub_ne_zero.2 h0)), ?_⟩
    rintro q ⟨hq, hq'⟩
    exact absurd (sub_eq_zero.2 hq.1) hq'
  obtain ⟨f, hf⟩ := exists_flat hx
  obtain ⟨-, hf0, N, hN, hmono, hreal⟩ := id hf
  replace hf0 : f.F (x s₀) = 0 := hf0
  change StrictMonoOn (fun u => (f.F (x u)).re) N at hmono
  change ∀ u ∈ N, (f.F (x u)).im = 0 at hreal
  obtain ⟨dx, hdx, hxc, hxi⟩ := hx
  obtain ⟨dy, hdy, hyc, hyi⟩ := hy
  obtain ⟨εN, hεN, hNb⟩ := Metric.mem_nhds_iff.1 hN
  obtain ⟨εR, hεR, hRb⟩ := Metric.eventually_nhds_iff_ball.1 hR
  set r := min dx (min (εN / 2) (εR / 2)) with hrdef
  have hr : 0 < r := lt_min hdx (lt_min (by linarith) (by linarith))
  have hr1 : r ≤ dx := min_le_left _ _
  have hr2 : r ≤ εN / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hr3 : r ≤ εR / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hIN : Icc (s₀ - r) (s₀ + r) ⊆ N := fun u hu => hNb (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hu.1, hu.2])
  have hxc' : ContinuousOn x (Icc (s₀ - r) (s₀ + r)) :=
    hxc.mono (Icc_subset_Icc (by linarith) (by linarith))
  have hxi' : InjOn x (Icc (s₀ - r) (s₀ + r)) :=
    hxi.mono (Icc_subset_Icc (by linarith) (by linarith))
  set g : ℝ → ℝ := fun u => (f.F (x u)).re with hgdef
  have hgc : ContinuousOn g (Icc (s₀ - r) (s₀ + r)) :=
    (Complex.continuous_re.comp f.F.continuous).comp_continuousOn hxc'
  have mI : ∀ u, |u - s₀| ≤ r → u ∈ Icc (s₀ - r) (s₀ + r) := fun u hu => by
    rw [abs_le] at hu; constructor <;> linarith [hu.1, hu.2]
  have ha : s₀ - r / 2 ∈ Icc (s₀ - r) (s₀ + r) := ⟨by linarith, by linarith⟩
  have hb : s₀ + r / 2 ∈ Icc (s₀ - r) (s₀ + r) := ⟨by linarith, by linarith⟩
  have h00 : s₀ ∈ Icc (s₀ - r) (s₀ + r) := ⟨by linarith, by linarith⟩
  have hg0 : g s₀ = 0 := by simp [hgdef, hf0]
  have hga : g (s₀ - r / 2) < 0 := hg0 ▸ hmono (hIN ha) (hIN h00) (by linarith)
  have hgb : 0 < g (s₀ + r / 2) := hg0 ▸ hmono (hIN h00) (hIN hb) (by linarith)
  have hyt : ∀ᶠ t in 𝓝 t₀, (f.F (y t)).re ∈ Ioo (g (s₀ - r / 2)) (g (s₀ + r / 2)) := by
    have hc : ContinuousAt (fun t => (f.F (y t)).re) t₀ :=
      ((Complex.continuous_re.comp f.F.continuous).continuousAt).comp
        (hyc.continuousAt (Icc_mem_nhds (by linarith) (by linarith)))
    refine hc.preimage_mem_nhds (isOpen_Ioo.mem_nhds ?_)
    change (f.F (y t₀)).re ∈ _
    rw [← h0, hf0]
    exact ⟨hga, hgb⟩
  obtain ⟨εy, hεy, hyb⟩ := Metric.eventually_nhds_iff_ball.1 hyt
  set b := min (dy / 2) (min (εy / 2) (εR / 2)) with hbdef
  have hbp : 0 < b := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hb1 : b ≤ dy / 2 := min_le_left _ _
  have hb2 : b ≤ εy / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hb3 : b ≤ εR / 2 := (min_le_right _ _).trans (min_le_right _ _)
  set J := Icc (t₀ - b) (t₀ + b) with hJ
  have hyc' : ContinuousOn y J := hyc.mono (Icc_subset_Icc (by linarith) (by linarith))
  have hyi' : InjOn y J := hyi.mono (Icc_subset_Icc (by linarith) (by linarith))
  set h : ℝ → ℝ := fun t => (f.F (y t)).im with hhdef
  have hhc : ContinuousOn h J :=
    (Complex.continuous_im.comp f.F.continuous).comp_continuousOn hyc'
  -- a real value of the second path lies on the first one
  have factA : ∀ t ∈ J, h t = 0 → ∃ s ∈ Icc (s₀ - r / 2) (s₀ + r / 2), x s = y t := by
    intro t ht h1
    have ht' := hyb t (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.1, ht.2])
    have hsub : Icc (s₀ - r / 2) (s₀ + r / 2) ⊆ Icc (s₀ - r) (s₀ + r) :=
      Icc_subset_Icc (by linarith) (by linarith)
    obtain ⟨s, hs, hgs⟩ := intermediate_value_Icc (by linarith : s₀ - r / 2 ≤ s₀ + r / 2)
      (hgc.mono hsub) ⟨ht'.1.le, ht'.2.le⟩
    refine ⟨s, hs, f.F.injective (Complex.ext hgs ?_)⟩
    rw [hreal s (hIN (hsub hs))]
    exact h1.symm
  have contact : ∀ s t, |s - s₀| < r → t ∈ J → x s = y t → Con k D x y s t := by
    intro s t hs ht he
    refine hRb (s, t) ?_ he
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    refine ⟨by linarith, abs_lt.2 ⟨?_, ?_⟩⟩ <;> linarith [ht.1, ht.2]
  -- the flattening at a contact and its heights
  have flat : ∀ s, |s - s₀| < r → (shiftFlat f (f.F (x s))).straight (Lib.N28_4Fin.pass x) s := by
    intro s hs
    rw [abs_lt] at hs
    have hI : Ioo (s₀ - r) (s₀ + r) ∈ 𝓝 s := Ioo_mem_nhds (by linarith) (by linarith)
    refine shiftFlat_straight hf hI (hmono.mono (Ioo_subset_Icc_self.trans hIN)) fun u hu => ?_
    exact hreal u (hIN (Ioo_subset_Icc_self hu))
  have height : ∀ s, |s - s₀| < r → ∀ (e : Side) u,
      (shiftFlat f (f.F (x s))).height e (Lib.N28_4Fin.pass y) u = -e.sign * h u := by
    intro s hs e u
    have : (f.F (x s)).im = 0 := hreal s (hIN (mI s hs.le))
    simp only [Flattening.height, shiftFlat_apply, Lib.N28_4Fin.pass, Complex.sub_im, this, sub_zero, hhdef]
  have arcx : ∀ s, |s - s₀| < r → LocArc x s := by
    intro s hs
    rw [abs_lt] at hs
    set c := min (s - (s₀ - r)) (s₀ + r - s) with hc
    have hsub : Icc (s - c) (s + c) ⊆ Icc (s₀ - r) (s₀ + r) :=
      Icc_subset_Icc (by linarith [min_le_left (s - (s₀ - r)) (s₀ + r - s)])
        (by linarith [min_le_right (s - (s₀ - r)) (s₀ + r - s)])
    exact ⟨c, lt_min (by linarith) (by linarith), hxc'.mono hsub, hxi'.mono hsub⟩
  have sides : ∀ s, |s - s₀| < r → ∀ t, x s = y t → t ∈ J → ∀ f' : Flattening,
      f'.straight (Lib.N28_4Fin.pass x) s → ∀ᶠ u in 𝓝 t, ∀ e : Side,
        (0 < f'.height e (Lib.N28_4Fin.pass y) u ↔ 0 < -e.sign * h u) := by
    intro s hs t he ht f' hf'
    have hyt' : ContinuousAt y t :=
      hyc.continuousAt (Icc_mem_nhds (by linarith [ht.1]) (by linarith [ht.2]))
    have h1 : Tendsto y (𝓝 t) (𝓝 (x s)) := he ▸ hyt'
    filter_upwards [h1 (pass_sides (arcx s hs) hf' (flat s hs))] with u hu e
    rw [← height s hs e u]
    cases e <;> simp only [Flattening.height, Side.sign, Lib.N28_4Fin.pass]
    · simpa using hu.1
    · simpa using hu.2
  -- switching in the coordinate `h`
  have sw : ∀ s, |s - s₀| < r → ∀ t, x s = y t → t ∈ J → ∀ f' : Flattening,
      f'.straight (Lib.N28_4Fin.pass x) s → ∀ e : Side, (f'.switched e (Lib.N28_4Fin.pass y) t ↔
        (∃ᶠ u in 𝓝[<] t, e.sign * h u < 0) ∧ ∃ᶠ u in 𝓝[>] t, 0 < e.sign * h u) := by
    intro s hs t he ht f' hf' e
    have key := sides s hs t he ht f' hf'
    have ho : e.opp.sign = -e.sign := by cases e <;> simp [Side.opp, Side.sign]
    unfold Flattening.switched
    refine and_congr (frequently_congr ((key.filter_mono nhdsWithin_le_nhds).mono fun u hu => ?_))
      (frequently_congr ((key.filter_mono nhdsWithin_le_nhds).mono fun u hu => ?_))
    · rw [hu e, neg_mul, neg_pos]
    · rw [hu e.opp, ho, neg_neg]
  -- crossings in the box
  have cross : ∀ s t, |s - s₀| < r → t ∈ J → XP x y s t →
      (¬ ∃ n : ℤ, D = n * period k) ∧ ∃ e, Dir k D e ∧
        (∃ᶠ u in 𝓝[<] t, e.sign * h u < 0) ∧ ∃ᶠ u in 𝓝[>] t, 0 < e.sign * h u := by
    rintro s t hs ht ⟨he, e, F, hF, hsw⟩
    have hS := (sw s hs t he ht F hF e).1 hsw
    have c := contact s t hs ht he
    have hD : ¬ ∃ n : ℤ, D = n * period k := by
      intro hD
      rcases (c.1 hD).side with hco | ⟨e', f', hf', hpos⟩
      · obtain ⟨u, hu, σ, hσ0, hσ⟩ := hco
        have hs' := abs_lt.1 hs
        set u' := min u (s₀ + r) with hu'
        have hsu : s < u' := lt_min hu (by linarith)
        have hsub : Icc s u' ⊆ Icc s u := Icc_subset_Icc le_rfl (min_le_left _ _)
        have htu : t < σ u' := hσ0 ▸ hσ.mono ⟨le_rfl, hu.le⟩ (hsub ⟨hsu.le, le_rfl⟩) hsu
        have hz : ∀ᶠ v in 𝓝[>] t, h v = 0 := by
          filter_upwards [Ioo_mem_nhdsGT htu] with v hv
          obtain ⟨w, hw, rfl⟩ := intermediate_value_Icc hsu.le (hσ.cont.mono hsub)
            (show v ∈ Icc (σ s) (σ u') from ⟨hσ0 ▸ hv.1.le, hv.2.le⟩)
          have hw1 : w ∈ Icc (s₀ - r) (s₀ + r) :=
            ⟨by linarith [hw.1], hw.2.trans (min_le_right _ _)⟩
          simp only [hhdef, hσ.pos w (hsub hw)]
          exact hreal w (hIN hw1)
        obtain ⟨v, hv1, hv2⟩ := (hS.2.and_eventually hz).exists
        rw [hv2, mul_zero] at hv1
        exact lt_irrefl _ hv1
      · have key := sides s hs t he ht f' hf'
        have hle : ∀ᶠ u in 𝓝 t, e'.sign * h u ≤ 0 := by
          have ho : e'.opp.sign = -e'.sign := by cases e' <;> simp [Side.opp, Side.sign]
          filter_upwards [key, hpos] with u hu hp
          have := height_nonneg_iff.1 hp
          rw [hu e'.opp, ho, neg_neg, not_lt] at this
          exact this
        have hee : e.sign = e'.sign ∨ e.sign = -e'.sign := by
          cases e <;> cases e' <;> simp [Side.sign]
        rcases hee with hee | hee
        · obtain ⟨v, hv1, hv2⟩ := (hS.2.and_eventually (hle.filter_mono nhdsWithin_le_nhds)).exists
          rw [hee] at hv1
          linarith
        · obtain ⟨v, hv1, hv2⟩ := (hS.1.and_eventually (hle.filter_mono nhdsWithin_le_nhds)).exists
          rw [hee, neg_mul] at hv1
          linarith
    exact ⟨hD, e, (c.2 hD).dir e _ (flat s hs) ((sw s hs t he ht _ (flat s hs) e).2 hS), hS⟩
  -- no two crossings at different times
  have main : ∀ s₁ t₁ s₂ t₂, |s₁ - s₀| < r → |s₂ - s₀| < r → |t₁ - t₀| < b → |t₂ - t₀| < b →
      XP x y s₁ t₁ → XP x y s₂ t₂ → t₁ < t₂ → False := by
    intro s₁ t₁ s₂ t₂ hs1 hs2 ht1 ht2 h1 h2 h12
    rw [abs_lt] at ht1 ht2
    have mJ : ∀ t, t₀ - b < t → t < t₀ + b → t ∈ J := fun t h h' => ⟨h.le, h'.le⟩
    obtain ⟨hD, e, hdir, -, hr1'⟩ := cross s₁ t₁ hs1 (mJ _ (by linarith) (by linarith)) h1
    obtain ⟨-, e₂, hdir2, hl2, -⟩ := cross s₂ t₂ hs2 (mJ _ (by linarith) (by linarith)) h2
    obtain rfl := hdir.unique hdir2
    have hσ0 : e.sign ≠ 0 := by cases e <;> simp [Side.sign]
    set G : ℝ → ℝ := fun u => e.sign * h u with hG
    have hGc : ContinuousOn G J := continuousOn_const.mul hhc
    have hGat : ∀ u, t₁ < u → u < t₂ → ContinuousAt G u := fun u h h' =>
      hGc.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
    obtain ⟨τp, hp1, hp2⟩ := (hr1'.and_eventually
      (Ioo_mem_nhdsGT (show t₁ < (t₁ + t₂) / 2 by linarith))).exists
    obtain ⟨τm, hm1, hm2⟩ := (hl2.and_eventually
      (Ioo_mem_nhdsLT (show (t₁ + t₂) / 2 < t₂ by linarith))).exists
    change 0 < G τp at hp1
    change G τm < 0 at hm1
    have hpm : τp < τm := hp2.2.trans hm2.1
    have hsub : Icc τp τm ⊆ J := Icc_subset_Icc (by linarith [hp2.1]) (by linarith [hm2.2])
    have inner : ∀ u ∈ Icc τp τm, ContinuousAt G u := fun u hu =>
      hGat u (hp2.1.trans_le hu.1) (hu.2.trans_lt hm2.2)
    -- the last positive time `α`
    set A := Icc τp τm ∩ G ⁻¹' Ioi 0 with hA
    have hAne : A.Nonempty := ⟨τp, ⟨le_rfl, hpm.le⟩, hp1⟩
    have hAbdd : BddAbove A := ⟨τm, fun u hu => hu.1.2⟩
    set α := sSup A with hα
    have hα1 : τp ≤ α := le_csSup hAbdd ⟨⟨le_rfl, hpm.le⟩, hp1⟩
    have hα2 : α ≤ τm := csSup_le hAne fun u hu => hu.1.2
    have hGα0 : 0 ≤ G α := by
      have hc : IsClosed (Icc τp τm ∩ G ⁻¹' Ici 0) :=
        (hGc.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
      have hAc : A ⊆ Icc τp τm ∩ G ⁻¹' Ici 0 := fun u hu => ⟨hu.1, le_of_lt (α := ℝ) hu.2⟩
      exact (closure_minimal hAc hc (csSup_mem_closure hAne hAbdd)).2
    have hGα : G α = 0 := by
      refine le_antisymm (not_lt.1 fun hpos => ?_) hGα0
      have hαm : α < τm := hα2.lt_of_ne fun h => by rw [h] at hpos; linarith
      have h1' : ∀ᶠ u in 𝓝[>] α, 0 < G u :=
        ((inner α ⟨hα1, hα2⟩).eventually (isOpen_Ioi.mem_nhds hpos)).filter_mono
          nhdsWithin_le_nhds
      obtain ⟨u, hu1, hu2⟩ := (h1'.and (Ioo_mem_nhdsGT hαm)).exists
      exact (le_csSup hAbdd ⟨⟨hα1.trans hu2.1.le, hu2.2.le⟩, hu1⟩).not_gt hu2.1
    have hαp : τp < α := hα1.lt_of_ne fun h => by rw [← h] at hGα; linarith
    have hαm : α < τm := hα2.lt_of_ne fun h => by rw [h] at hGα; linarith
    have hleft : ∃ᶠ u in 𝓝[<] α, 0 < G u := by
      refine (nhdsLT_basis α).frequently_iff.2 fun l hl => ?_
      obtain ⟨u, hu, hlu⟩ := exists_lt_of_lt_csSup hAne hl
      refine ⟨u, ⟨hlu, (le_csSup hAbdd hu).lt_of_ne fun h => ?_⟩, hu.2⟩
      have h2 : 0 < G u := hu.2
      rw [h, ← hα, hGα] at h2
      exact lt_irrefl _ h2
    -- the first negative time `β` after it
    set B := Icc α τm ∩ G ⁻¹' Iio 0 with hB
    have hBne : B.Nonempty := ⟨τm, ⟨hαm.le, le_rfl⟩, hm1⟩
    have hBbdd : BddBelow B := ⟨α, fun u hu => hu.1.1⟩
    set β := sInf B with hβ
    have hβ1 : α ≤ β := le_csInf hBne fun u hu => hu.1.1
    have hβ2 : β ≤ τm := csInf_le hBbdd ⟨⟨hαm.le, le_rfl⟩, hm1⟩
    have hsubB : Icc α τm ⊆ Icc τp τm := Icc_subset_Icc hα1 le_rfl
    have hGβ0 : G β ≤ 0 := by
      have hc : IsClosed (Icc α τm ∩ G ⁻¹' Iic 0) :=
        (hGc.mono (hsubB.trans hsub)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
      have hBc : B ⊆ Icc α τm ∩ G ⁻¹' Iic 0 := fun u hu => ⟨hu.1, le_of_lt (α := ℝ) hu.2⟩
      exact (closure_minimal hBc hc (csInf_mem_closure hBne hBbdd)).2
    have hGβ : G β = 0 := by
      refine le_antisymm hGβ0 (not_lt.1 fun hneg => ?_)
      have hαβ : α < β := hβ1.lt_of_ne fun h => by rw [← h, hGα] at hneg; exact lt_irrefl _ hneg
      have h1' : ∀ᶠ u in 𝓝[<] β, G u < 0 :=
        ((inner β (hsubB ⟨hβ1, hβ2⟩)).eventually (isOpen_Iio.mem_nhds hneg)).filter_mono
          nhdsWithin_le_nhds
      obtain ⟨u, hu1, hu2⟩ := (h1'.and (Ioo_mem_nhdsLT hαβ)).exists
      exact (csInf_le hBbdd ⟨⟨hu2.1.le, hu2.2.le.trans hβ2⟩, hu1⟩).not_gt hu2.2
    have hβm : β < τm := hβ2.lt_of_ne fun h => by rw [h] at hGβ; linarith
    have hright : ∃ᶠ u in 𝓝[>] β, G u < 0 := by
      refine (nhdsGT_basis β).frequently_iff.2 fun l hl => ?_
      obtain ⟨u, hu, hlu⟩ := exists_lt_of_csInf_lt hBne hl
      refine ⟨u, ⟨(csInf_le hBbdd hu).lt_of_ne fun h => ?_, hlu⟩, hu.2⟩
      have h2 : G u < 0 := hu.2
      rw [← h, hGβ] at h2
      exact lt_irrefl _ h2
    have hzero : ∀ u ∈ Icc α β, h u = 0 := by
      intro u hu
      have : G u = 0 := by
        rcases hu.1.eq_or_lt with h | h
        · rw [← h]; exact hGα
        rcases hu.2.eq_or_lt with h' | h'
        · rw [h']; exact hGβ
        have hum : u ≤ τm := hu.2.trans hβ2
        refine le_antisymm (not_lt.1 fun hp => ?_) (not_lt.1 fun hn => ?_)
        · exact (le_csSup hAbdd ⟨⟨hα1.trans h.le, hum⟩, hp⟩).not_gt h
        · exact (csInf_le hBbdd ⟨⟨h.le, hum⟩, hn⟩).not_gt h'
      exact (mul_eq_zero.1 this).resolve_left hσ0
    have hIJ : Icc α β ⊆ J := (Icc_subset_Icc hα1 hβ2).trans hsub
    set S := Icc (s₀ - r / 2) (s₀ + r / 2) with hSdef
    have hSI : S ⊆ Icc (s₀ - r) (s₀ + r) := Icc_subset_Icc (by linarith) (by linarith)
    have hSr : ∀ s ∈ S, |s - s₀| < r := fun s hs => by
      rw [abs_lt]; constructor <;> linarith [hs.1, hs.2]
    rcases hβ1.eq_or_lt with hab | hab
    · -- a crossing in the opposite direction
      have hαJ : α ∈ J := hIJ ⟨le_rfl, hβ1⟩
      obtain ⟨s, hs, hxs⟩ := factA α hαJ (hzero α ⟨le_rfl, hβ1⟩)
      have ho : e.opp.sign = -e.sign := by cases e <;> simp [Side.opp, Side.sign]
      have hsw : (shiftFlat f (f.F (x s))).switched e.opp (Lib.N28_4Fin.pass y) α := by
        refine (sw s (hSr s hs) α hxs hαJ _ (flat s (hSr s hs)) e.opp).2
          ⟨hleft.mono fun u hu => ?_, ?_⟩
        · rw [ho, neg_mul, neg_lt_zero]; exact hu
        · rw [← hab] at hright
          exact hright.mono fun u hu => by rw [ho, neg_mul, neg_pos]; exact hu
      have c := contact s α (hSr s hs) hαJ hxs
      have := ((c.2 hD).dir e.opp _ (flat s (hSr s hs)) hsw).unique hdir
      cases e <;> exact Side.noConfusion this
    · -- a common arc
      have hex : ∀ u, ∃ s, u ∈ Icc α β → s ∈ S ∧ x s = y u := fun u => by
        by_cases hu : u ∈ Icc α β
        · obtain ⟨s, hs, h⟩ := factA u (hIJ hu) (hzero u hu)
          exact ⟨s, fun _ => ⟨hs, h⟩⟩
        · exact ⟨0, fun h => absurd h hu⟩
      choose R hR' using hex
      have hyi2 : InjOn y (Icc α β) := hyi'.mono hIJ
      have hRc : ContinuousOn R (Icc α β) :=
        IGBlueprint.Lib.N30_1Fin.contOn_time (x := y) (y := x) (hxc'.mono hSI) (hxi'.mono hSI)
          (hyc'.mono hIJ) (fun u hu => (hR' u hu).1) fun u hu => (hR' u hu).2
      have hα' : α ∈ Icc α β := ⟨le_rfl, hβ1⟩
      have hβ' : β ∈ Icc α β := ⟨hβ1, le_rfl⟩
      have hRne : R α ≠ R β := fun h => hab.ne (hyi2 hα' hβ'
        (by rw [← (hR' α hα').2, ← (hR' β hβ').2, h]))
      have hbet : uIcc (R α) (R β) ⊆ R '' Icc α β := by
        have := intermediate_value_uIcc (hRc.mono (by rw [uIcc_of_le hβ1]))
        rwa [uIcc_of_le hβ1] at this
      have hQex : ∀ w, ∃ u, w ∈ uIcc (R α) (R β) → u ∈ Icc α β ∧ R u = w := fun w => by
        by_cases hw : w ∈ uIcc (R α) (R β)
        · obtain ⟨u, hu, h⟩ := hbet hw
          exact ⟨u, fun _ => ⟨hu, h⟩⟩
        · exact ⟨0, fun h => absurd h hw⟩
      choose Q hQ using hQex
      have hQpos : ∀ w ∈ uIcc (R α) (R β), y (Q w) = x w := fun w hw => by
        have h := (hR' (Q w) (hQ w hw).1).2
        rw [(hQ w hw).2] at h
        exact h.symm
      have huS : uIcc (R α) (R β) ⊆ S := uIcc_subset_Icc (hR' α hα').1 (hR' β hβ').1
      have hQc : ContinuousOn Q (uIcc (R α) (R β)) :=
        IGBlueprint.Lib.N30_1Fin.contOn_time (x := x) (y := y) (hyc'.mono hIJ) hyi2
          (hxc'.mono (huS.trans hSI)) (fun w hw => (hQ w hw).1) hQpos
      have hQi : InjOn Q (uIcc (R α) (R β)) := fun w hw w' hw' h => by
        rw [← (hQ w hw).2, ← (hQ w' hw').2, h]
      have hQα : Q (R α) = α := by
        have hm : R α ∈ uIcc (R α) (R β) := left_mem_uIcc
        exact hyi2 (hQ _ hm).1 hα' (by rw [hQpos _ hm, (hR' α hα').2])
      have hQβ : Q (R β) = β := by
        have hm : R β ∈ uIcc (R α) (R β) := right_mem_uIcc
        exact hyi2 (hQ _ hm).1 hβ' (by rw [hQpos _ hm, (hR' β hβ').2])
      rcases hRne.lt_or_gt with hlt | hlt
      · have hu : uIcc (R α) (R β) = Icc (R α) (R β) := uIcc_of_le hlt.le
        rw [hu] at hQc hQi hQpos
        have hmono : StrictMonoOn Q (Icc (R α) (R β)) := by
          rcases hQc.strictMonoOn_of_injOn_Icc' hlt.le hQi with h | h
          · exact h
          · have := h (left_mem_Icc.2 hlt.le) (right_mem_Icc.2 hlt.le) hlt
            rw [hQα, hQβ] at this
            exact absurd this hab.not_gt
        have c := contact (R α) α (hSr _ (hR' α hα').1) (hIJ hα') (hR' α hα').2
        exact (c.2 hD).out ⟨R β, hlt, Q, hQα, hQc, hmono, hQpos⟩
      · have hu : uIcc (R α) (R β) = Icc (R β) (R α) := uIcc_of_ge hlt.le
        rw [hu] at hQc hQi hQpos
        have hanti : StrictAntiOn Q (Icc (R β) (R α)) := by
          rcases hQc.strictMonoOn_of_injOn_Icc' hlt.le hQi with h | h
          · have := h (left_mem_Icc.2 hlt.le) (right_mem_Icc.2 hlt.le) hlt
            rw [hQα, hQβ] at this
            exact absurd this hab.not_gt
          · exact h
        have c := contact (R β) β (hSr _ (hR' β hβ').1) (hIJ hβ') (hR' β hβ').2
        refine (c.2 hD).rev ⟨R α, hlt, fun w => -Q w, by simp only [hQβ], hQc.neg,
          fun a ha b hb h => neg_lt_neg (hanti ha hb h), fun w hw => ?_⟩
        simp only [IGBlueprint.Lib.N28_2Fin.neg, neg_neg]
        exact hQpos w hw
  refine ⟨Ioo (s₀ - r) (s₀ + r) ×ˢ Ioo (t₀ - b) (t₀ + b),
    prod_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith))
      (Ioo_mem_nhds (by linarith) (by linarith)), ?_⟩
  rintro ⟨s₁, t₁⟩ ⟨h1, hs1, ht1⟩ ⟨s₂, t₂⟩ ⟨h2, hs2, ht2⟩
  have a1 : |s₁ - s₀| < r := abs_lt.2 ⟨by linarith [hs1.1], by linarith [hs1.2]⟩
  have a2 : |s₂ - s₀| < r := abs_lt.2 ⟨by linarith [hs2.1], by linarith [hs2.2]⟩
  have b1 : |t₁ - t₀| < b := abs_lt.2 ⟨by linarith [ht1.1], by linarith [ht1.2]⟩
  have b2 : |t₂ - t₀| < b := abs_lt.2 ⟨by linarith [ht2.1], by linarith [ht2.2]⟩
  rcases lt_trichotomy t₁ t₂ with h | h | h
  · exact (main s₁ t₁ s₂ t₂ a1 a2 b1 b2 h1 h2 h).elim
  · subst h
    have e : x s₁ = x s₂ := h1.1.trans h2.1.symm
    have := hxi' (mI _ a1.le) (mI _ a2.le) e
    rw [this]
  · exact (main s₂ t₂ s₁ t₁ a2 a1 b2 b1 h2 h1 h).elim

/-- A path that runs backwards along a second one meets it, just after the time, at points where the
incoming arcs do not run together and the second path is not to one side before the contact. -/
theorem no_reverse {a b : Passage} {k s t : ℝ} (ha : IsPath a) (hb : IsPath b) (hs : s ∈ a.I)
    (ht : t ∈ b.I)
    (hR : ∀ᶠ q in 𝓝 (s, t), a.pos q.1 = b.pos q.2 →
      (a.sameIn b q.1 q.2 → a.matchedIn b k q.1 q.2 ∧ a.matchedOut b k q.1 q.2) ∧
      (¬ a.sameIn b q.1 q.2 → a.rule b k q.1 q.2)) :
    ¬ Co a.pos (neg b.pos) s (-t) := by
  rintro ⟨u, hu, σ, σ0, hσ⟩
  have hJ : Icc s u ∈ 𝓝[≥] s := Icc_mem_nhdsGE hu
  have hσc : Tendsto σ (𝓝[>] s) (𝓝 (-t)) := by
    have h1 := hσ.cont s ⟨le_rfl, hu.le⟩
    rw [ContinuousWithinAt, σ0] at h1
    exact h1.mono_left (nhdsWithin_le_iff.2 (mem_of_superset (Ioc_mem_nhdsGT hu) Ioc_subset_Icc_self))
  have hpair : Tendsto (fun r => (r, -σ r)) (𝓝[>] s) (𝓝 (s, t)) := by
    have h2 := hσc.neg
    rw [neg_neg] at h2
    exact (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds h2
  have haI : ∀ᶠ r in 𝓝 s, r ∈ a.I := by
    obtain ⟨d, hd, hI, -⟩ := ha.arc s hs
    exact mem_of_superset (Icc_mem_nhds (by linarith) (by linarith)) hI
  obtain ⟨db, hdb, hbI, hbc, hbi, -⟩ := hb.arc t ht
  have hb' : ∀ᶠ q in 𝓝 t, q ∈ Ioo (t - db) (t + db) := Ioo_mem_nhds (by linarith) (by linarith)
  have ev : ∀ᶠ r in 𝓝[>] s, r ∈ Ioo s u ∧ r ∈ a.I ∧ -σ r ∈ Ioo (t - db) (t + db) ∧
      ∀ᶠ q in 𝓝 (r, -σ r), a.pos q.1 = b.pos q.2 →
        (a.sameIn b q.1 q.2 → a.matchedIn b k q.1 q.2 ∧ a.matchedOut b k q.1 q.2) ∧
        (¬ a.sameIn b q.1 q.2 → a.rule b k q.1 q.2) := by
    refine (show ∀ᶠ r in 𝓝[>] s, r ∈ Ioo s u from Ioo_mem_nhdsGT hu).and ((show ∀ᶠ r in 𝓝[>] s, r ∈ a.I from nhdsWithin_le_nhds haI).and ?_)
    exact (hpair.eventually (continuous_snd.tendsto (s, t) |>.eventually hb')).and
      (hpair.eventually hR.eventually_nhds)
  obtain ⟨r, hr, hra, hrt, hrR⟩ := ev.exists
  set τ := -σ r with hτ
  have hτI : τ ∈ b.I := hbI ⟨hrt.1.le, hrt.2.le⟩
  have hpos : b.pos τ = a.pos r := by
    have := hσ.pos r ⟨hr.1.le, hr.2.le⟩
    simpa only [neg] using this
  obtain ⟨hin, hrule⟩ := hrR.self_of_nhds hpos.symm
  have hrI : Icc s u ∈ 𝓝 r := Icc_mem_nhds hr.1 hr.2
  have hσr : ContinuousAt σ r := hσ.cont.continuousAt hrI
  have hns : ¬ a.sameIn b r τ := by
    intro h
    obtain ⟨v, hv, ρ, ρ0, hρ⟩ := (sameIn_iff ha hb hra hτI).1 h
    have hv' : -v < r := by linarith
    have hρc : Tendsto (fun q => ρ (-q)) (𝓝[<] r) (𝓝 (-τ)) := by
      have h1 := hρ.cont (-r) ⟨le_rfl, hv.le⟩
      rw [ContinuousWithinAt, ρ0] at h1
      refine h1.comp (tendsto_nhdsWithin_iff.2
        ⟨(continuous_neg.tendsto r).mono_left nhdsWithin_le_nhds, ?_⟩)
      filter_upwards [Ioo_mem_nhdsLT hv'] with q hq
      exact ⟨by linarith [hq.2], by linarith [hq.1]⟩
    have hτt : Ioo (t - db) (t + db) ∈ 𝓝 τ := Ioo_mem_nhds hrt.1 hrt.2
    have h1 : ∀ᶠ q in 𝓝[<] r, -ρ (-q) ∈ Ioo (t - db) (t + db) := by
      have := hρc.neg
      rw [neg_neg] at this
      exact this hτt
    have h2 : ∀ᶠ q in 𝓝[<] r, -σ q ∈ Ioo (t - db) (t + db) :=
      nhdsWithin_le_nhds (hσr.neg.preimage_mem_nhds hτt)
    obtain ⟨q, hq1, hq2, hq3, hq4⟩ := (h1.and (h2.and
      ((show ∀ᶠ q in 𝓝[<] r, q ∈ Ioo s r from Ioo_mem_nhdsLT hr.1).and
      (show ∀ᶠ q in 𝓝[<] r, q ∈ Ioo _ r from Ioo_mem_nhdsLT hv')))).exists
    have e1 : b.pos (-ρ (-q)) = a.pos q := by
      have := hρ.pos (-q) ⟨by linarith [hq4.2], by linarith [hq4.1]⟩
      simpa only [neg, neg_neg] using this
    have e2 : b.pos (-σ q) = a.pos q := by
      have := hσ.pos q ⟨hq3.1.le, (hq3.2.trans hr.2).le⟩
      simpa only [neg] using this
    have he : -ρ (-q) = -σ q :=
      hbi ⟨hq1.1.le, hq1.2.le⟩ ⟨hq2.1.le, hq2.2.le⟩ (e1.trans e2.symm)
    have m1 : ρ (-r) < ρ (-q) := hρ.mono ⟨le_rfl, hv.le⟩
      ⟨by linarith [hq4.2], by linarith [hq4.1]⟩ (by linarith [hq4.2])
    have m2 : σ q < σ r := hσ.mono ⟨hq3.1.le, (hq3.2.trans hr.2).le⟩ ⟨hr.1.le, hr.2.le⟩ hq3.2
    rw [ρ0] at m1
    linarith [neg_inj.1 he]
  obtain ⟨⟨e, d, hsig⟩, -, -⟩ := hrule hns
  obtain ⟨-, f, hf, hfrom, -⟩ := hsig
  obtain ⟨-, -, N, hN, -, hreal⟩ := hf
  obtain ⟨η, hη, hηN⟩ := Metric.mem_nhds_iff.1 (inter_mem hN hrI)
  set w := r + η / 2 with hw
  have hrw : r < w := by linarith
  have hI : ∀ q ∈ Icc r w, q ∈ N ∧ q ∈ Icc s u := fun q hq => hηN (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hq.1, hq.2])
  have hsub : Icc r w ⊆ Icc s u := fun q hq => (hI q hq).2
  have hlt : -σ w < τ := neg_lt_neg (hσ.mono (hsub ⟨le_rfl, hrw.le⟩) (hsub ⟨hrw.le, le_rfl⟩) hrw)
  have h0 : ∀ᶠ q in 𝓝[<] τ, f.height e b q = 0 := by
    filter_upwards [Ioo_mem_nhdsLT hlt] with q hq
    have hmem : q ∈ Icc (-σ w) (-σ r) := ⟨hq.1.le, hq.2.le⟩
    obtain ⟨p, hp, hpq⟩ := intermediate_value_Icc' hrw.le (hσ.cont.mono hsub).neg hmem
    have h3 : b.pos q = a.pos p := by
      have := hσ.pos p (hsub hp)
      simp only [neg] at this
      rw [← hpq]
      exact this
    unfold Flattening.height
    rw [h3, hreal p (hI p hp).1, mul_zero]
  obtain ⟨q, hq1, hq2⟩ := (hfrom.2.and_eventually h0).exists
  exact hq1.ne' hq2

/-- **The contact rule in positions.** The two clauses of the local rule at all contacts near a pair
of times give the form `Con`, with the difference of the offsets. -/
theorem con_of_rule {a b : Passage} {k s t : ℝ} (hk : flowing k) (ha : IsPath a) (hb : IsPath b)
    (hs : s ∈ a.I) (ht : t ∈ b.I) (h0 : a.pos s = b.pos t)
    (hR : ∀ᶠ q in 𝓝 (s, t), a.pos q.1 = b.pos q.2 →
      (a.sameIn b q.1 q.2 → a.matchedIn b k q.1 q.2 ∧ a.matchedOut b k q.1 q.2) ∧
      (¬ a.sameIn b q.1 q.2 → a.rule b k q.1 q.2)) :
    Con k (b.offset - a.offset) a.pos b.pos s t := by
  obtain ⟨hin, hrule⟩ := hR.self_of_nhds h0
  have la := ha.arc s hs
  have lb := hb.arc t ht
  have hp : a.pairedAt b s t := ⟨la, lb, h0⟩
  have hout : a.matchedOut b k s t → Co a.pos b.pos s t := fun ⟨u, hu, v, hv, h1, h2, h3⟩ =>
    (sameOut_iff ha hb hs ht).1 ⟨u, hu, v, hv, h1, h2, h3.1⟩
  have norev := no_reverse ha hb hs ht hR
  refine ⟨fun ⟨n, hn⟩ => ⟨fun h1 => ?_, ?_, norev⟩, fun hD => ⟨fun h1 => ?_, norev, ?_⟩⟩
  · exact hout (hin ((sameIn_iff ha hb hs ht).2 h1)).2
  · by_cases hi : a.sameIn b s t
    · exact Or.inl (hout (hin hi).2)
    obtain ⟨⟨e, d, hd⟩, h2, -⟩ := hrule hi
    obtain ⟨h3, ⟨j, hj⟩, h4, h5, h6⟩ := h2 e d hd
    rcases lt_trichotomy (e.sign * d) 0 with h7 | h7 | h7
    · exfalso
      have hχ : 0 < chi k := by
        have hs := (N28_3.sqrt_facts hk.1).1
        show 0 < 2 / Real.sqrt k - Real.sqrt k / 2
        rw [div_sub_div _ _ hs.ne' two_ne_zero, (N28_3.sqrt_facts hk.1).2]
        exact div_pos (by linarith [hk.2]) (by positivity)
      have hπ := mul_pos Real.pi_pos hχ
      have hP : period k = 2 * (π * chi k) := by unfold period; ring
      have hd' : d = ((n + j : ℤ) : ℝ) * period k := by
        rw [hj, hn]; push_cast; ring
      have hlow := h3.1
      have hz : ∃ m : ℤ, e.sign * d = m * period k := by
        cases e
        · refine ⟨-(n + j), ?_⟩
          rw [hd']; simp only [Side.sign]; push_cast; ring
        · refine ⟨n + j, ?_⟩
          rw [hd']; simp only [Side.sign, one_mul]
      obtain ⟨m, hm⟩ := hz
      rw [hm, hP] at h7 hlow
      have hm0 : m < 0 := by
        have : (m : ℝ) < 0 := by
          by_contra hc
          exact h7.not_ge (mul_nonneg (not_lt.1 hc) (by linarith))
        exact_mod_cast this
      have hm1 : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
      have := mul_le_mul_of_nonneg_right hm1 (show 0 ≤ 2 * (π * chi k) by linarith)
      linarith
    · exact Or.inl (hout (h5.1 h7))
    · obtain ⟨-, f, hf, hf'⟩ := (h6.1 h7).1
      exact Or.inr ⟨e, f, hf, hf'⟩
  · -- a common outgoing arc would make the heights congruent
    obtain ⟨u, hu, σ, σ0, hσ⟩ := h1
    have hσc : Tendsto σ (𝓝[>] s) (𝓝 t) := by
      have h1 := hσ.cont s ⟨le_rfl, hu.le⟩
      rw [ContinuousWithinAt, σ0] at h1
      exact h1.mono_left (nhdsWithin_le_iff.2
        (mem_of_superset (Ioc_mem_nhdsGT hu) Ioc_subset_Icc_self))
    have hpair : Tendsto (fun r => (r, σ r)) (𝓝[>] s) (𝓝 (s, t)) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds hσc
    have haI : ∀ᶠ r in 𝓝 s, r ∈ a.I := by
      obtain ⟨d, hd, hI, -⟩ := la
      exact mem_of_superset (Icc_mem_nhds (by linarith) (by linarith)) hI
    have hbI : ∀ᶠ q in 𝓝 t, q ∈ b.I := by
      obtain ⟨d, hd, hI, -⟩ := lb
      exact mem_of_superset (Icc_mem_nhds (by linarith) (by linarith)) hI
    have ev : ∀ᶠ r in 𝓝[>] s, r ∈ Ioo s u ∧ r ∈ a.I ∧ σ r ∈ b.I ∧
        (a.pos r = b.pos (σ r) →
          (a.sameIn b r (σ r) → a.matchedIn b k r (σ r) ∧ a.matchedOut b k r (σ r)) ∧
          (¬ a.sameIn b r (σ r) → a.rule b k r (σ r))) := by
      refine (show ∀ᶠ r in 𝓝[>] s, r ∈ Ioo s u from Ioo_mem_nhdsGT hu).and ((show ∀ᶠ r in 𝓝[>] s, r ∈ a.I from nhdsWithin_le_nhds haI).and ?_)
      exact (hσc.eventually hbI).and (hpair.eventually hR)
    obtain ⟨r, hr, hra, hrb, hrR⟩ := ev.exists
    have hpr : a.pos r = b.pos (σ r) := (hσ.pos r ⟨hr.1.le, hr.2.le⟩).symm
    have hi : a.sameIn b r (σ r) := by
      refine (sameIn_iff ha hb hra hrb).2 ⟨-s, by linarith [hr.1], _, by simp only [neg_neg],
        fol_neg (hσ.mono' le_rfl hr.2.le)⟩
    have hm := ((hrR hpr).1 hi).2
    obtain ⟨j, hj⟩ := raises_of_out (ha.arc r hra) (hb.arc _ hrb)
      ((matchedOut_iff ha hb hra hrb).1 hm)
    refine hD ⟨-j, ?_⟩
    push_cast
    linear_combination -hj
  · intro e f hf hsw
    have hcr : a.crossesAt b s t e := ⟨hp, f, hf, hsw⟩
    have hmo : ¬ a.matchedOut b k s t := fun h => by
      obtain ⟨j, hj⟩ := raises_of_out la lb ((matchedOut_iff ha hb hs ht).1 h)
      refine hD ⟨-j, ?_⟩
      push_cast
      linear_combination -hj
    have hi : ¬ a.sameIn b s t := fun h => hmo (hin h).2
    obtain ⟨-, h2, h3⟩ := hrule hi
    obtain ⟨d, hd, hI⟩ := h3 e hcr
    obtain ⟨-, ⟨j, hj⟩, -⟩ := h2 e d hd
    exact ⟨j, by rw [← hj]; exact hI⟩

end IGBlueprint.PrintedIV.P8d
