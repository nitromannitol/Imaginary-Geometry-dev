import IGBlueprint.Lib.N37_1FinDefs

/-!
# Node 37.1: crossings and sides, in an open set without common arcs

`swapStep`: if the wall crosses the source, the source crosses the wall (`N30_1Fin.goalSwap` in an open set).
`lineStep`: a path which crosses no lift of a wall stays on one side of it. The switching time is found in the interval itself
(`exists_switch`, from `N29_1.exists_switch`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N37_1Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet SidePair Switches)
open IGBlueprint.Lib.N30_1Fin (goalRun side_of_noSwitch noSwitch_of_not_xp flat_arc flat_real no_switch_of_side NoSwitch)

variable {x y : ℝ → ℂ} {N : Set ℂ}

/-- A path is in a simple arc of the other one on no interval of time. -/
theorem no_run (hx : Continuous x) (hy : Continuous y) (hl : ∀ t, LocArc y t) (h : NoArc y x N) {a b c d : ℝ}
    (hab : a < b) (hcd : c < d) (hi : InjOn x (Icc c d)) (hN : ∀ u ∈ Icc a b, y u ∈ N)
    (hs : ∀ u ∈ Icc a b, y u ∈ x '' Icc c d) : False := by
  obtain ⟨t, ht, s, -, hg⟩ := goalRun y x hy hx hl a b c d hab hcd (by rintro _ ⟨u, hu, rfl⟩; exact hs u hu) hi
  have htN := hN t ⟨ht.1.le, ht.2.le⟩
  rcases hg with hg | hg
  · exact (h t s hg.pos.symm htN).1 hg.co
  · have h1 : x s = y t := by have := hg.pos; simpa [neg] using this
    exact (h t s h1.symm htN).2 hg.co

theorem NoArc.symm (h : NoArc x y N) (hx : Continuous x) (hy : Continuous y) (hlx : ∀ t, LocArc x t)
    (hly : ∀ t, LocArc y t) (hNo : IsOpen N) : NoArc y x N := by
  intro t s hts hN
  have h1 := h s t hts.symm (hts ▸ hN)
  refine ⟨fun hc => h1.1 hc.symm, fun hc => ?_⟩
  -- `y` follows the reversed `x` on an interval
  obtain ⟨u, hu, σ, h0, hσ⟩ := hc
  have hu : t < u := hu
  obtain ⟨d, hd, -, hi⟩ := hly t
  have hn : ∀ᶠ r in 𝓝 t, y r ∈ N := hy.continuousAt.preimage_mem_nhds (hNo.mem_nhds hN)
  obtain ⟨ε, hε, hεN⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hn
  rw [Real.closedBall_eq_Icc] at hεN
  set w := min u (min (t + d) (t + ε)) with hw
  have htw : t < w := lt_min hu (lt_min (by linarith) (by linarith))
  have hwu : w ≤ u := min_le_left _ _
  have hwd : w ≤ t + d := (min_le_right _ _).trans (min_le_left _ _)
  have hwe : w ≤ t + ε := (min_le_right _ _).trans (min_le_right _ _)
  have hσw := hσ.mono' le_rfl hwu
  have hlt : σ t < σ w := hσw.mono ⟨le_rfl, htw.le⟩ ⟨htw.le, le_rfl⟩ htw
  have him : ∀ r ∈ Icc (-σ w) (-σ t), x r ∈ y '' Icc t w := fun r hr => by
    obtain ⟨q, hq, hqr⟩ := intermediate_value_Icc htw.le hσw.cont
      (show -r ∈ Icc (σ t) (σ w) from ⟨by linarith [hr.2], by linarith [hr.1]⟩)
    refine ⟨q, hq, ?_⟩
    rw [← hσw.pos q hq, hqr]; simp [neg]
  refine no_run hy hx hlx h (a := -σ w) (b := -σ t) (c := t) (d := w) (by linarith) htw
    (hi.mono (Icc_subset_Icc (by linarith) hwd)) (fun r hr => ?_) him
  obtain ⟨q, hq, hqr⟩ := him r hr
  rw [← hqr]; exact hεN ⟨by linarith [hq.1], hq.2.trans hwe⟩

/-- **Step `SwapStep`.** -/
theorem swapStep : SwapStep := by
  intro x y N hx hy hlx hly hNo hA s t hsN ⟨hyx, e, F, hF, hsw⟩
  by_contra hX
  have hB := hA.symm hx hy hlx hly hNo
  have h0 : x s = y t := hyx.symm
  obtain ⟨f, hf⟩ := exists_flat (hlx s)
  obtain ⟨d, hd, -, hi⟩ := hlx s
  have hno := noSwitch_of_not_xp hyx hf hX
  have harc : ∀ᶠ u in 𝓝 t, y u ∈ N ∧ ((f.F (y u)).im = 0 → y u ∈ x '' Icc (s - d) (s + d)) := by
    have h3 := flat_arc hx hd hf
    rw [h0] at h3
    have h4 : ∀ᶠ u in 𝓝 t, y u ∈ N := hy.continuousAt.preimage_mem_nhds (hNo.mem_nhds (h0 ▸ hsN))
    exact h4.and (hy.continuousAt.eventually h3)
  have hzero : f.F (y t) = 0 := by rw [← h0]; exact hf.2.1
  have run : ∀ l r, l < r → (∀ u ∈ Ioo l r, (f.F (y u)).im = 0 ∧ y u ∈ N ∧
      ((f.F (y u)).im = 0 → y u ∈ x '' Icc (s - d) (s + d))) → False := fun l r hlr h => by
    have hsub : ∀ u ∈ Icc (l + (r - l) / 3) (r - (r - l) / 3), u ∈ Ioo l r := fun u hu =>
      ⟨by linarith [hu.1], by linarith [hu.2]⟩
    exact no_run hx hy hly hB (by linarith) (by linarith) hi (fun u hu => (h u (hsub u hu)).2.1) fun u hu =>
      (h u (hsub u hu)).2.2 (h u (hsub u hu)).1
  have hside := side_of_noSwitch hno (by rw [hzero]; rfl) (fun h => by
      obtain ⟨l, hl, hl'⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 (h.and (harc.filter_mono nhdsWithin_le_nhds))
      exact run l t hl fun u hu => hl' hu) fun h => by
      obtain ⟨l, hl, hl'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (h.and (harc.filter_mono nhdsWithin_le_nhds))
      exact run t l hl fun u hu => hl' hu
  have hBd : ∀ p : ℂ → Prop, (∀ᶠ u in 𝓝 t, p (y u)) → ∃ δ > 0, ∀ v ∈ y '' Icc (t - δ) (t + δ), p v := fun p hp => by
    obtain ⟨δ, hδ, h3⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hp
    rw [Real.closedBall_eq_Icc] at h3
    exact ⟨δ, hδ, by rintro _ ⟨u, hu, rfl⟩; exact h3 hu⟩
  have hnx : NoSwitch (fun u => (F.F (x u)).im) s := by
    have h3 : ∀ δ > 0, ∀ᶠ v in 𝓝 (x s), (F.F v).im = 0 → v ∈ y '' Icc (t - δ) (t + δ) := fun δ hδ => by
      rw [h0]; exact flat_arc hy hδ hF
    rcases hside with h | h
    · obtain ⟨δ, hδ, h4⟩ := hBd (fun v => 0 ≤ (f.F v).im) h
      exact no_switch_of_side hx.continuousAt f.F F.F hf.2.1 (flat_real hf) (h3 δ hδ)
        (Or.inl (Eventually.of_forall h4))
    · obtain ⟨δ, hδ, h4⟩ := hBd (fun v => (f.F v).im ≤ 0) h
      exact no_switch_of_side hx.continuousAt f.F F.F hf.2.1 (flat_real hf) (h3 δ hδ)
        (Or.inr (Eventually.of_forall h4))
  obtain ⟨g1, g2⟩ := hsw
  cases e <;> simp only [Flattening.height, Side.sign, Side.opp, N28_4Fin.pass, neg_neg, one_mul, neg_mul,
    Left.neg_pos_iff] at g1 g2
  all_goals first
    | exact hnx.1 ⟨g1, g2⟩
    | exact hnx.2 ⟨g1, g2⟩

/-- Opposite-side visits force a directed switch at a contact, provided the path has no
interval on the line. The switch occurs at the last exit from the first open side. -/
theorem exists_switch {f : ℝ → ℂ} (hf : ProperLine f) {b : ℝ → ℂ} (hb : Continuous b) {u v : ℝ}
    (harc : ∀ u' v', u ≤ u' → u' < v' → v' ≤ v → ¬ b '' Icc u' v' ⊆ range f)
    {S T : Set ℂ} (hST : SidePair f S T) (huv : u < v)
    (hu : b u ∈ S) (hv : b v ∈ T) :
    ∃ t ∈ Ioo u v, b t ∈ range f ∧ Switches b S T t := by
  obtain ⟨hS, hT, hdisj, hcov⟩ := hST.props hf
  let A : Set ℝ := {r | r ∈ Icc u v ∧ b r ∈ S}
  have huA : u ∈ A := ⟨⟨le_rfl, huv.le⟩, hu⟩
  have hAne : A.Nonempty := ⟨u, huA⟩
  have hAbdd : BddAbove A := ⟨v, fun r hr => hr.1.2⟩
  let t := sSup A
  have hut : u ≤ t := le_csSup hAbdd huA
  have htv : t ≤ v := csSup_le hAne fun r hr => hr.1.2
  have hbefore : ∀ ε > 0, ∃ a, t - ε < a ∧ a ≤ t ∧ b a ∈ S := by
    intro ε hε
    obtain ⟨a, ha, hlt⟩ := exists_lt_of_lt_csSup hAne (show t - ε < t by linarith)
    exact ⟨a, hlt, le_csSup hAbdd ha, ha.2⟩
  have hafter : ∀ a, t < a → a ≤ v → b a ∉ S := fun a ha hav haS =>
    (not_le_of_gt ha) (le_csSup hAbdd ⟨⟨hut.trans ha.le, hav⟩, haS⟩)
  have hnotT : b t ∉ T := by
    intro htT
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hT.preimage hb) t htT
    obtain ⟨a, ha, hat, haS⟩ := hbefore ε hε
    have haT : b a ∈ T := hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith)
    exact Set.disjoint_left.1 hdisj haS haT
  have htv' : t < v := lt_of_le_of_ne htv (fun h => hnotT (h.symm ▸ hv))
  have hnotS : b t ∉ S := by
    intro htS
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hS.preimage hb) t htS
    let a := min (t + ε / 2) v
    have hta : t < a := lt_min (by linarith) htv'
    have hav : a ≤ v := min_le_right _ _
    apply hafter a hta hav
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have ha := min_le_left (t + ε / 2) v
    change a ≤ t + ε / 2 at ha
    constructor <;> linarith
  have hut' : u < t := lt_of_le_of_ne hut (fun h => hnotS (h ▸ hu))
  have htline : b t ∈ range f := by
    by_contra h
    exact hnotT (hST.mem hf h hnotS)
  refine ⟨t, ⟨hut', htv'⟩, htline, ?_, ?_⟩
  · intro he
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 he)
    obtain ⟨a, ha, hat, haS⟩ := hbefore ε hε
    have hat' : a < t := lt_of_le_of_ne hat (fun h => hnotS (h ▸ haS))
    exact hball (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith) hat' haS
  · intro he
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 he)
    let δ := min (ε / 2) (v - t)
    have hδ : 0 < δ := lt_min (by linarith) (sub_pos.2 htv')
    have hδε : δ ≤ ε / 2 := min_le_left _ _
    have hδv : δ ≤ v - t := min_le_right _ _
    apply harc (t + δ / 2) (t + δ) (by linarith) (by linarith) (by linarith)
    rintro _ ⟨a, ha, rfl⟩
    have hta : t < a := by linarith [ha.1]
    have hav : a ≤ v := by linarith [ha.2]
    have haT : b a ∉ T := hball (by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [ha.2]) hta
    by_contra h
    exact haT (hST.mem hf h (hafter a hta hav))

/-- The path is in a lift of the wall on no interval of time. -/
theorem no_arc_line {e : PlaneRay} {v : ℂ} {b : ℝ → ℂ} (he : Nice e) (hb : Continuous b) (hp : prj v b = y)
    (hl : ∀ t, LocArc y t) (h : NoArc y (pos e v) N) (i : ℤ) {u w : ℝ} (huw : u < w) (hN : y '' Icc u w ⊆ N) :
    ¬ b '' Icc u w ⊆ range (line e i) := by
  intro hsub
  have hf := properLine he i
  have hW := he.ridge v
  have hy : Continuous y := hp ▸ (Complex.continuous_exp.comp hb).add continuous_const
  let R := Function.invFun (line e i) ∘ b
  have hR : ∀ r ∈ Icc u w, line e i (R r) = b r := fun r hr => Function.invFun_eq (hsub (mem_image_of_mem _ hr))
  have hRc : ContinuousOn R (Icc u w) := (N29_1.continuousOn_time hf).comp hb.continuousOn
    fun r hr => hsub (mem_image_of_mem _ hr)
  have hpos : ∀ r ∈ Icc u w, pos e v (R r) = y r := fun r hr => by
    rw [← prj_line he i v, ← hp]
    show Complex.exp (line e i (R r)) + v = Complex.exp (b r) + v
    rw [hR r hr]
  obtain ⟨d, hd, -, hi⟩ := hW.arc (R u)
  have h1 : ∀ᶠ r in 𝓝[Icc u w] u, R r ∈ Icc (R u - d) (R u + d) :=
    (hRc u ⟨le_rfl, huw.le⟩).eventually (Icc_mem_nhds (by linarith) (by linarith))
  obtain ⟨ε, hε, h2⟩ := Metric.mem_nhdsWithin_iff.1 h1
  set w' := min w (u + ε / 2) with hw'
  have huw' : u < w' := lt_min huw (by linarith)
  have hsub' : ∀ r ∈ Icc u w', r ∈ Icc u w := fun r hr => ⟨hr.1, hr.2.trans (min_le_left _ _)⟩
  refine no_run hW.cont hy hl h huw' (by linarith : R u - d < R u + d) hi
    (fun r hr => hN (mem_image_of_mem _ (hsub' r hr))) fun r hr => ⟨R r, h2 ⟨?_, hsub' r hr⟩, hpos r (hsub' r hr)⟩
  rw [mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [hr.1])]
  linarith [hr.2.trans (min_le_right _ _)]

/-- **Step `LineStep`.** -/
theorem lineStep : LineStep := by
  intro e v y b N he hb hp hl hNo hA u w huw hN hX i
  have hf := properLine he i
  have hW := he.ridge v
  have hy : Continuous y := hp ▸ (Complex.continuous_exp.comp hb).add continuous_const
  have harc : ∀ u' w', u ≤ u' → u' < w' → w' ≤ w → ¬ b '' Icc u' w' ⊆ range (line e i) := fun u' w' h1 h2 h3 =>
    no_arc_line he hb hp hl hA i h2 ((image_mono (Icc_subset_Icc h1 h3)).trans hN)
  refine ⟨?_, ?_⟩
  · refine eq_empty_of_forall_notMem fun t ht => ?_
    obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 ht)
    have h1 : ∀ r ∈ Icc t (t + ε / 2), r ∈ {t | b t ∈ range (line e i)} ∩ Icc u w := fun r hr => hεs (by
      rw [mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [hr.1])]; linarith [hr.2])
    refine harc t (t + ε / 2) (h1 t ⟨le_rfl, by linarith⟩).2.1 (by linarith) (h1 _ ⟨by linarith, le_rfl⟩).2.2 ?_
    rintro _ ⟨r, hr, rfl⟩; exact (h1 r hr).1
  · by_contra hcon
    push Not at hcon
    obtain ⟨⟨t₁, ht₁, h1⟩, t₂, ht₂, h2⟩ := hcon
    have key : ∀ (d : Side) (p q : ℝ), p ∈ Icc u w → q ∈ Icc u w → p < q → b p ∈ sd1 (line e i) d →
        b q ∈ sd1 (line e i) d.opp → False := fun d p q hp' hq' hpq h3 h4 => by
      obtain ⟨t, ht, ⟨s, hs⟩, hsw⟩ := exists_switch hf hb
        (fun u' w' g1 g2 g3 => harc u' w' (hp'.1.trans g1) g2 (g3.trans hq'.2)) (pair_sd _ d) hpq h3 h4
      obtain ⟨G, hG⟩ := exists_flat (locArc_line hf v s)
      have h5 := (switched_iff hf hb hs hG d).2 hsw
      have h6 : XP (prj v (line e i)) (prj v b) s t := ⟨prj_eq hs, d, G, hG, h5⟩
      rw [prj_line he i v, hp] at h6
      have htI : t ∈ Icc u w := ⟨hp'.1.trans ht.1.le, ht.2.le.trans hq'.2⟩
      exact hX t htI s (swapStep y (pos e v) N hy hW.cont hl hW.arc hNo hA t s (hN (mem_image_of_mem _ htI)) h6)
    rcases lt_trichotomy t₁ t₂ with h | h | h
    · exact key .left t₁ t₂ ht₁ ht₂ h h1 h2
    · subst h
      exact disjoint_left.1 hf.sides.2.2.1 h1 h2
    · exact key .right t₂ t₁ ht₂ ht₁ h h2 h1

end IGBlueprint.Lib.N37_1Fin
