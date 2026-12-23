import IGBlueprint.Lib.N29_10FinDefs
import IGBlueprint.Lib.N36_2FinCrv
import IGBlueprint.Lib.N36_2FinSyn

/-!
# Node 29.10, step 4: the first and the last hit of the boundary by the whole path

The clock of the whole path of a ray is a change of the capacity clock (`run_iso`). A closed set of hits has a first
element, and this first hit is not later than any known hit.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped NNReal Real unitInterval

namespace IGBlueprint.Lib.N29_10Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N28_4Fin
  IGBlueprint.Lib.N29_15Fin IGBlueprint.Lib.N36_2Fin

/-- The packed exponential in the disk coordinate (as `N34_5FinPrj.expPacked_pk`, whose module imports the frozen file). -/
theorem expPacked_pk (w : ℂ) : expPacked (pt (pk w)) = pt (Complex.exp w) := by
  have h1 : pt (pk w) ≠ pt (-1) := fun h => neg_one_notMem_Diam (OnePoint.coe_injective h ▸ pk_mem w)
  have h2 : pt (pk w) ≠ pt 1 := fun h => one_notMem_Diam (OnePoint.coe_injective h ▸ pk_mem w)
  unfold expPacked
  rw [ite_eq_right h1, ite_eq_right h2, unpack_pk]

/-- A curve with different ends is constant on no interval (as `N36_2Fin.rep_nc`, same reason). -/
theorem curve_nc {A : Curve} (h : A.start ≠ A.finish) : NC A.run := by
  intro a ha b hb hab
  obtain ⟨t, h1, h2, h3⟩ := N1_1.rep_ne_on_interval A (N1_1.Lc_pos_of_ne h) (a := ⟨a, ha⟩) (b := ⟨b, hb⟩) hab
  refine ⟨t, ⟨h1, h2⟩, ?_⟩
  rw [N1_2.run_eq_rep, show a = ((⟨a, ha⟩ : I) : ℝ) from rfl, N1_2.run_eq_rep]
  exact h3

/-- **The first hit**, read in another clock. -/
theorem first_hit {F : ℝ → Sph} {y : Curve} {A : Set Sph} (e : I ≃o I) (he : ∀ t : I, y.run (e t) = F t) {t₁ : I}
    (h1 : F t₁ ∈ A) (hc : IsClosed {t : I | t ≤ t₁ ∧ F t ∈ A}) :
    ∃ t : I, t ≤ t₁ ∧ F t ∈ A ∧ y.run (y.firstTime A) = F t := by
  obtain ⟨t, ht, hmin⟩ := hc.isCompact.exists_isLeast ⟨t₁, le_rfl, h1⟩
  refine ⟨t, ht.1, ht.2, ?_⟩
  have hl : IsLeast (insert 1 {r ∈ unitInterval | y.run r ∈ A}) ((e t : I) : ℝ) := by
    refine ⟨Or.inr ⟨(e t).2, by rw [he]; exact ht.2⟩, ?_⟩
    rintro r (rfl | ⟨hr, hrA⟩)
    · exact (e t).2.2
    · obtain ⟨x, hx⟩ := e.surjective ⟨r, hr⟩
      have h2 : y.run r = F x := by rw [← he x, hx]
      have h3 : t ≤ x := by
        rcases le_total x t₁ with h4 | h4
        · exact hmin ⟨h4, h2 ▸ hrA⟩
        · exact ht.1.trans h4
      have h5 : e t ≤ e x := e.monotone h3
      rw [hx] at h5
      exact h5
  unfold Curve.firstTime
  rw [hl.csInf_eq, he]

variable {e : PlaneRay}

theorem X_sig (x : ℝ) : pathX (pos e 0) 0 (N24_5Ray.sig x) = pt (e.η x) := by
  rw [pathX_sig]; simp [pos]

/-- The path in its capacity clock: the seed, a point of the ray, or infinity. -/
theorem clock_cases (t : I) : (t : ℝ) = 0 ∨ (t : ℝ) = 1 ∨ ∃ x, (t : ℝ) = N24_5Ray.sig x := by
  rcases t.2.1.eq_or_lt with h | h
  · exact Or.inl h.symm
  rcases t.2.2.eq_or_lt with h' | h'
  · exact Or.inr (Or.inl h')
  exact Or.inr (Or.inr ⟨_, (N28_4Fin.sig_log' h h').symm⟩)

/-- The path is constant on no interval. -/
theorem path_nc (hf : Fine e) : NC (pathX (pos e 0) 0) := by
  intro a ha b hb hab
  by_contra hn
  push Not at hn
  obtain ⟨c, hc1, hc2⟩ := exists_between hab
  obtain ⟨d, hd1, hd2⟩ := exists_between hc2
  have hc0 : 0 < c := ha.1.trans_lt hc1
  have hd0 : d < 1 := hd2.trans_le hb.2
  obtain ⟨l, hl, hli, hle⟩ := hf.good.lift
  set x := Real.log (c/(1-c))
  set y := Real.log (d/(1-d))
  have hx : N24_5Ray.sig x = c := N28_4Fin.sig_log' hc0 (hd1.trans hd0)
  have hy : N24_5Ray.sig y = d := N28_4Fin.sig_log' (hc0.trans hd1) hd0
  have hxy : x < y := N24_5Ray.sig_strictMono.lt_iff_lt.1 (by rw [hx, hy]; exact hd1)
  obtain ⟨δ, hδ, hs⟩ := N28_1Fin.repeat_sep (m := x) (t := y) hl.continuousOn hli.injOn fun s _ => hle s
  have hval : ∀ z ∈ Icc x y, pt (e.η z) = pathX (pos e 0) 0 a := fun z hz => by
    rw [← X_sig]
    refine hn _ ⟨?_, ?_⟩
    · exact hc1.le.trans (hx ▸ N24_5Ray.sig_strictMono.monotone hz.1)
    · exact (hy ▸ N24_5Ray.sig_strictMono.monotone hz.2 : N24_5Ray.sig z ≤ d).trans hd2.le
  set w := min y (x+δ/2)
  have hw : x < w := lt_min hxy (by linarith)
  have h1 := hs x w le_rfl hw (min_le_left _ _)
    (OnePoint.coe_injective ((hval x ⟨le_rfl, hxy.le⟩).trans (hval w ⟨hw.le, min_le_left _ _⟩).symm))
  linarith [min_le_right y (x+δ/2)]

theorem whole_iso (h : Nice e) (hf : Fine e) :
    ∃ i : I ≃o I, ∀ t : I, (N29_15Fin.whole e).run (i t) = pathX (pos e 0) 0 t :=
  run_iso (path_cont h) (path_nc hf)

/-- **An early boundary point is a physical error of the first kind.** -/
theorem early_error (h : Nice e) (hf : Fine e) {l : Lens} (hl : Early l e.η) :
    physicalError l (N29_15Fin.whole e) .left := by
  obtain ⟨u, z, hen, hu, hw⟩ := hl
  obtain ⟨i, hi⟩ := whole_iso h hf
  set K := frontier l.physical with hK
  have hcA : IsClosed (pt '' K ∪ {pole}) := by
    have h1 : (pt '' K ∪ {pole})ᶜ = pt '' Kᶜ := by
      ext p
      induction p using OnePoint.rec with
      | infty => simp [pole, pt]
      | coe p => simp [pole, pt]
    rw [← isOpen_compl_iff, h1]
    exact OnePoint.isOpen_image_coe.2 isClosed_frontier.isOpen_compl
  let t₁ : I := ⟨N24_5Ray.sig u, N24_5Ray.sig_mem u⟩
  have h1 : pathX (pos e 0) 0 t₁ ∈ pt '' K := by
    change pathX (pos e 0) 0 (N24_5Ray.sig u) ∈ _
    rw [X_sig]; exact ⟨_, hu, rfl⟩
  have hnp : ∀ t : I, t ≤ t₁ → pathX (pos e 0) 0 t ≠ pole := by
    intro t ht
    have ht' : (t : ℝ) ≤ N24_5Ray.sig u := ht
    rcases clock_cases t with h2 | h2 | ⟨x, h2⟩
    · rw [h2, pathX_zero]; exact OnePoint.coe_ne_infty _
    · linarith [N24_5Ray.sig_lt_one u]
    · rw [h2, X_sig]; exact OnePoint.coe_ne_infty _
  have hc : IsClosed {t : I | t ≤ t₁ ∧ pathX (pos e 0) 0 t ∈ pt '' K} := by
    have h2 : {t : I | t ≤ t₁ ∧ pathX (pos e 0) 0 t ∈ pt '' K} =
        Iic t₁ ∩ (fun t : I => pathX (pos e 0) 0 t) ⁻¹' (pt '' K ∪ {pole}) := by
      ext t
      constructor
      · exact fun ht => ⟨ht.1, Or.inl ht.2⟩
      · exact fun ht => ⟨ht.1, ht.2.resolve_right fun h3 => hnp t ht.1 h3⟩
    rw [h2]
    exact isClosed_Iic.inter (hcA.preimage ((path_cont h).comp_continuous continuous_subtype_val fun t => t.2))
  obtain ⟨t, ht, htA, hrun⟩ := first_hit i hi h1 hc
  have ht' : (t : ℝ) ≤ N24_5Ray.sig u := ht
  refine ⟨?_, ?_⟩
  · change (N29_15Fin.whole e).run ((N29_15Fin.whole e).firstTime (pt '' K)) ∈ _
    rw [hrun]; exact htA
  · change (N29_15Fin.whole e).run ((N29_15Fin.whole e).firstTime (pt '' K)) ≠ expPacked l.entry
    rw [hrun, hen, expPacked_pk]
    rcases clock_cases t with h2 | h2 | ⟨x, h2⟩
    · rw [h2, pathX_zero]
      exact fun h3 => Complex.exp_ne_zero z (OnePoint.coe_injective h3).symm
    · linarith [N24_5Ray.sig_lt_one u]
    · rw [h2, X_sig]
      rw [h2] at ht'
      exact fun h3 => hw x (N24_5Ray.sig_strictMono.le_iff_le.1 ht') (OnePoint.coe_injective h3)

/-- **A late boundary point is a physical error of the last kind.** -/
theorem late_error (h : Nice e) (hf : Fine e) {l : Lens} (hl : Late l e.η) :
    physicalError l (N29_15Fin.whole e) .right := by
  obtain ⟨t₀, z, hex, ht0, hb, hw⟩ := hl
  obtain ⟨i, hi⟩ := whole_iso h hf
  set K := frontier l.physical with hK
  set c := N29_15Fin.whole e with hcdef
  have hcA : IsClosed (pt '' K) := OnePoint.isClosed_image_coe.2 ⟨isClosed_frontier,
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier (hb.closure.subset frontier_subset_closure)⟩
  have hne : c.start ≠ c.finish := by
    have h0 := hi 0
    have h1 := hi 1
    rw [show i 0 = 0 from i.map_bot, Set.Icc.coe_zero, pathX_zero] at h0
    rw [show i 1 = 1 from i.map_top, Set.Icc.coe_one, pathX_one] at h1
    exact fun h2 => OnePoint.coe_ne_infty _ (h0.symm.trans (h2.trans h1))
  have nc := curve_nc hne
  have n2 : NC fun s => c.run (1 + (0-1)*s) := fun a ha b hb hab => by
    by_contra hn
    push Not at hn
    obtain ⟨t, h2, h3⟩ := nc (1-b) ⟨by linarith [hb.2], by linarith [hb.1]⟩ (1-a) ⟨by linarith [ha.2], by linarith [ha.1]⟩
      (by linarith)
    have h4 := hn (1-t) ⟨by linarith [h2.2], by linarith [h2.1]⟩
    have h5 := hn b ⟨hab.le, le_rfl⟩
    refine h3 ?_
    rw [show 1 + (0-1)*(1-t) = t by ring] at h4
    rw [show 1 + (0-1)*b = 1-b by ring] at h5
    rw [h4, h5]
  have hcont : Continuous fun s : ℝ => c.run (1 + (0-1)*s) := (N36_2Fin.cont c).comp (by fun_prop)
  obtain ⟨i₂, hi2⟩ := run_iso hcont.continuousOn n2
  let r₁ : I := i ⟨N24_5Ray.sig t₀, N24_5Ray.sig_mem t₀⟩
  have hsy : ∀ r : I, 1 + (0-1)*((unitInterval.symm r : I) : ℝ) = r := fun r => by
    rw [unitInterval.coe_symm_eq]; ring
  have h1 : c.run (1 + (0-1)*((unitInterval.symm r₁ : I) : ℝ)) ∈ pt '' K := by
    rw [hsy, hi]
    change pathX (pos e 0) 0 (N24_5Ray.sig t₀) ∈ _
    rw [X_sig]; exact ⟨_, ht0, rfl⟩
  have hc : IsClosed {t : I | t ≤ unitInterval.symm r₁ ∧ c.run (1 + (0-1)*(t : ℝ)) ∈ pt '' K} :=
    isClosed_Iic.inter (hcA.preimage (hcont.comp continuous_subtype_val))
  obtain ⟨s, hs, hsA, hrun⟩ := first_hit (F := fun s => c.run (1 + (0-1)*s)) i₂ hi2 h1 hc
  obtain ⟨r, hr⟩ := i.surjective (unitInterval.symm s)
  have hsr : c.run (1 + (0-1)*(s : ℝ)) = pathX (pos e 0) 0 r := by
    rw [← hi, hr]; congr 1; rw [unitInterval.coe_symm_eq]; ring
  have hle : N24_5Ray.sig t₀ ≤ r := by
    have h2 : r₁ ≤ i r := by rw [hr]; exact unitInterval.le_symm_comm.1 hs
    exact i.le_iff_le.1 h2
  have hrun' : c.rev.run (c.rev.firstTime (pt '' K)) = pathX (pos e 0) 0 r := hrun.trans hsr
  have hsA' : pathX (pos e 0) 0 r ∈ pt '' K := hsr ▸ hsA
  refine ⟨?_, ?_⟩
  · change c.rev.run (c.rev.firstTime (pt '' K)) ∈ _
    rw [hrun']; exact hsA'
  · change c.rev.run (c.rev.firstTime (pt '' K)) ≠ expPacked l.exit
    rw [hrun', hex, expPacked_pk]
    rcases clock_cases r with h2 | h2 | ⟨x, h2⟩
    · linarith [N24_5Ray.sig_pos t₀]
    · rw [h2, pathX_one]; exact fun h3 => OnePoint.coe_ne_infty _ h3.symm
    · rw [h2, X_sig]
      rw [h2] at hle
      exact fun h3 => hw x (N24_5Ray.sig_strictMono.le_iff_le.1 hle) (OnePoint.coe_injective h3)

/-- **Step 4.** -/
theorem step_path : StepPath := fun _ _ h hf => ⟨early_error h hf, late_error h hf⟩

end IGBlueprint.Lib.N29_10Fin
