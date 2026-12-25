import IGBlueprint.Lib.NoCrossLocalGrid

/-!
# Local facts at one meeting: the form of a lift
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.NoCross

variable {P g : ℝ} {a b : ℝ → ℂ} {Sa Sb : ℝ → ℝ → ℝ} {s t : ℝ} {e e' : Side} {D D' : ℤ}

/-- For times of `b` up to `t`: the form of a lift at an arrival. -/
theorem arrF_of_arr (ha : Sec a Sa s) (hb : Sec b Sb t) (h : a s = b t) (hg : ∃ w : ℝ, 0 < w ∧ Grid a b s t w (Iic t))
    (hA : Arr a b Sa Sb s t e D) : ArrF a b Sa Sb s t e D := by
  obtain ⟨f, hstr, hge, -, m, n, hD, hm, hn⟩ := hA
  obtain ⟨hpl, hz, N, hN, hmono, him⟩ := hstr
  obtain ⟨wa, hwa, hac, hai, hSac, hSaA⟩ := ha
  obtain ⟨wb, hwb, hbc, hbi, -, -⟩ := hb
  obtain ⟨wg, hwg, hgrid⟩ := hg
  obtain ⟨εN, hεN, hball⟩ := Metric.mem_nhds_iff.1 hN
  obtain ⟨u1, hu1, hm'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hm
  obtain ⟨l1, hl1, hn'⟩ := mem_nhdsLT_iff_exists_Ico_subset.1 hn
  obtain ⟨l2, hl2, hge'⟩ := mem_nhdsLT_iff_exists_Ico_subset.1 hge
  have hca : ContinuousAt a s := hac.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  have hcb : ContinuousAt b t := hbc.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  obtain ⟨da, hda, hca'⟩ := Metric.continuousAt_iff.1 hca 1 one_pos
  obtain ⟨db, hdb, hcb'⟩ := Metric.continuousAt_iff.1 hcb 1 one_pos
  obtain ⟨δ, hδ, hδg, hδa, hδb, hδN, hδm, hδn, hδe, hδda, hδdb⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ wg ∧ δ ≤ wa ∧ δ ≤ wb ∧
      δ < εN ∧ δ ≤ u1 - s ∧ δ ≤ t - l1 ∧ δ ≤ t - l2 ∧ δ < da ∧ δ < db := by
    have hu1' : 0 < u1 - s := sub_pos.2 hu1
    have hl1' : 0 < t - l1 := sub_pos.2 hl1
    have hl2' : 0 < t - l2 := sub_pos.2 hl2
    have key : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ≤ wg ∧ δ ≤ wa ∧ δ ≤ wb ∧ δ < εN ∧ δ ≤ u1 - s ∧ δ ≤ t - l1 ∧
        δ ≤ t - l2 ∧ δ < da ∧ δ < db := by
      have le : ∀ c : ℝ, 0 < c → ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ≤ c := fun c hc =>
        mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hc)
      have lt : ∀ c : ℝ, 0 < c → ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < c := fun c hc =>
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hc)
      exact (le _ hwg).and ((le _ hwa).and ((le _ hwb).and ((lt _ hεN).and ((le _ hu1').and ((le _ hl1').and
        ((le _ hl2').and ((lt _ hda).and (lt _ hdb))))))))
    obtain ⟨δ, h1, h2⟩ := (key.and self_mem_nhdsWithin).exists
    exact ⟨δ, h2, h1⟩
  set φ : ℂ → ℂ := fun z => f.F (Complex.exp z) with hφ
  set F : ℝ → ℝ → ℝ := fun u v =>
    Flattening.halfArg e (φ (a u) - φ (b v)) - Lam f (b v) (a u) + fullTurn * m with hF
  -- the two arcs near the point
  have hmemA : ∀ u ∈ Icc (s - δ) (s + δ), u ∈ Icc (s - wa) (s + wa) := fun u hu =>
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hmemB : ∀ v ∈ Icc (t - δ) (t + δ), v ∈ Icc (t - wb) (t + wb) := fun v hv =>
    ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have habs : ∀ (c u : ℝ), u ∈ Icc (c - δ) (c + δ) → |u - c| ≤ δ := fun c u hu =>
    abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hreal : ∀ u ∈ Icc (s - δ) (s + δ), u ∈ N := fun u hu =>
    hball (by rw [Metric.mem_ball, Real.dist_eq]; exact lt_of_le_of_lt (habs s u hu) hδN)
  have hnearA : ∀ u ∈ Icc (s - δ) (s + δ), ‖a u - a s‖ < 1 := fun u hu => by
    rw [← dist_eq_norm]
    exact hca' (by rw [Real.dist_eq]; exact lt_of_le_of_lt (habs s u hu) hδda)
  have hnearB : ∀ v ∈ Icc (t - δ) (t + δ), ‖b v - a s‖ < 1 := fun v hv => by
    rw [h, ← dist_eq_norm]
    exact hcb' (by rw [Real.dist_eq]; exact lt_of_le_of_lt (habs t v hv) hδdb)
  have himlt : ∀ z w : ℂ, ‖z - a s‖ < 1 → ‖w - a s‖ < 1 → ‖w - z‖ < 2 ∧ |(w - z).im| < π := by
    intro z w hz' hw'
    have h2 : ‖w - z‖ < 2 := by
      have := norm_sub_le (w - a s) (z - a s)
      rw [show w - a s - (z - a s) = w - z by ring] at this
      linarith
    exact ⟨h2, lt_of_le_of_lt (Complex.abs_im_le_norm _) (lt_trans h2 (by linarith [Real.pi_gt_three]))⟩
  have hexp : ∀ z w : ℂ, ‖z - a s‖ < 1 → ‖w - a s‖ < 1 → z ≠ w → Complex.exp z ≠ Complex.exp w := by
    intro z w hz' hw' hne heq
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 heq.symm
    have h2 := (himlt z w hz' hw').1
    have hk' : w - z = k * (2 * π * Complex.I) := by rw [hk]; ring
    by_cases hk0 : k = 0
    · rw [hk0] at hk'; simp at hk'
      exact hne (sub_eq_zero.1 hk').symm
    have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
    have h3 : ‖w - z‖ = |(k : ℝ)| * (2 * π) := by
      rw [hk']; simp [abs_of_pos Real.pi_pos]
    have : 2 * π ≤ ‖w - z‖ := by
      rw [h3]; exact le_mul_of_one_le_left (by positivity) h1
    linarith [Real.pi_gt_three]
  -- the continuity of the turning
  have hLam : ∀ {X : Type} [TopologicalSpace X] {S : Set X} {c d : X → ℂ}, ContinuousOn c S → ContinuousOn d S →
      (∀ x ∈ S, ‖c x - a s‖ < 1) → (∀ x ∈ S, ‖d x - a s‖ < 1) → (∀ x ∈ S, c x ≠ d x) →
      ContinuousOn (fun x => Lam f (c x) (d x)) S := by
    intro X _ S c d hc hd hcn hdn hne
    refine ContinuousOn.add ?_ ?_
    · refine hpl.1.comp (f := fun x => (Complex.exp (c x), Complex.exp (d x))) ?_ ?_
      · exact (Complex.continuous_exp.comp_continuousOn hc).prodMk (Complex.continuous_exp.comp_continuousOn hd)
      · intro x hx
        exact ⟨mem_univ _, mem_univ _, hexp _ _ (hcn x hx) (hdn x hx) (hne x hx)⟩
    · exact IGBlueprint.Lib.N27_1Q5.expTurn_cont hc hd fun x hx => (himlt _ _ (hcn x hx) (hdn x hx)).2
  have hLamArg : ∀ z w : ℂ, ‖z - a s‖ < 1 → ‖w - a s‖ < 1 → z ≠ w → ArgOf (Lam f z w) ((φ w - φ z) / (w - z)) := by
    intro z w hz' hw' hne
    have hx := hexp z w hz' hw' hne
    have h1 := (hpl.2 _ (mem_univ (Complex.exp z)) _ (mem_univ (Complex.exp w)) hx).1
    have h2 := IGBlueprint.Lib.N27_1Q5.argOf_expTurn (himlt z w hz' hw').2
    have h3 : IGBlueprint.Lib.N4_2.dd Complex.exp z w = (Complex.exp w - Complex.exp z) / (w - z) := by
      rw [IGBlueprint.Lib.N4_2.dd, ite_eq_right hne, ← neg_div_neg_eq, neg_sub, neg_sub]
    rw [h3] at h2
    have hsub : Complex.exp w - Complex.exp z ≠ 0 := sub_ne_zero.2 (Ne.symm hx)
    have hwz : w - z ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
    have h5 : ArgOf (f.L (Complex.exp z) (Complex.exp w) + expTurn z w)
        ((f.F (Complex.exp w) - f.F (Complex.exp z)) / (Complex.exp w - Complex.exp z) *
          ((Complex.exp w - Complex.exp z) / (w - z))) := by
      have h6 := argOf_sub_arg h1 (argOf_sub_arg (show ArgOf 0 (1 : ℂ) from ⟨one_ne_zero, by simp [cis]⟩) h2)
      rw [zero_sub, sub_neg_eq_add, one_div, div_inv_eq_mul] at h6
      exact h6
    rw [div_mul_div_cancel₀ hsub] at h5
    exact h5
  have hLamComm : ∀ z w : ℂ, ‖z - a s‖ < 1 → ‖w - a s‖ < 1 → z ≠ w → Lam f z w = Lam f w z := by
    intro z w hz' hw' hne
    unfold Lam
    rw [(hpl.2 _ (mem_univ (Complex.exp z)) _ (mem_univ (Complex.exp w)) (hexp z w hz' hw' hne)).2,
      IGBlueprint.Lib.N27_1.Q025.expTurn_comm]
    have := (himlt z w hz' hw').2
    rwa [Complex.sub_im] at this
  -- heights
  have hφa : φ (a s) = 0 := hz
  have hsign : ∀ u ∈ Icc (s - δ) (s + δ), ∀ v ∈ Icc (t - δ) t, 0 ≤ e.sign * (φ (a u) - φ (b v)).im := by
    intro u hu v hv
    have h1 : (φ (a u)).im = 0 := him u (hreal u hu)
    have h2 : 0 ≤ NoCross.ht f e b v := by
      rcases lt_or_eq_of_le hv.2 with hlt | heq
      · exact hge' ⟨by linarith [hv.1], hlt⟩
      · have : φ (b v) = 0 := by rw [heq, ← h]; exact hφa
        change 0 ≤ -e.sign * (φ (b v)).im
        rw [this]; simp
    change 0 ≤ -e.sign * (φ (b v)).im at h2
    rw [Complex.sub_im, h1]
    linarith
  have hne' : ∀ u ∈ Icc (s - δ) (s + δ), ∀ v ∈ Icc (t - δ) (t + δ), a u ≠ b v → φ (a u) - φ (b v) ≠ 0 := by
    intro u hu v hv hne
    exact sub_ne_zero.2 fun heq => hexp _ _ (hnearA u hu) (hnearB v hv) hne (f.F.injective heq)
  -- the lift
  have hlift : LiftOn (Icc (s - δ) (s + δ) ×ˢ (Icc (t - δ) (t + δ) ∩ Iic t)) a b F := by
    set S : Set (ℝ × ℝ) := {p | p ∈ Icc (s - δ) (s + δ) ×ˢ (Icc (t - δ) (t + δ) ∩ Iic t) ∧ a p.1 ≠ b p.2} with hS
    refine ⟨?_, ?_⟩
    · have hcA : ContinuousOn (fun p : ℝ × ℝ => a p.1) S :=
        hac.comp continuous_fst.continuousOn fun p hp => hmemA _ hp.1.1
      have hcB : ContinuousOn (fun p : ℝ × ℝ => b p.2) S :=
        hbc.comp continuous_snd.continuousOn fun p hp => hmemB _ hp.1.2.1
      have hcφ : Continuous φ := f.F.continuous.comp Complex.continuous_exp
      refine ContinuousOn.add (ContinuousOn.sub ?_ ?_) continuousOn_const
      · refine (IGBlueprint.Lib.N27_1Q13.halfArg_cont e).comp
          (f := fun p : ℝ × ℝ => φ (a p.1) - φ (b p.2))
          ((hcφ.comp_continuousOn hcA).sub (hcφ.comp_continuousOn hcB)) fun p hp => ?_
        exact ⟨hsign _ hp.1.1 _ ⟨hp.1.2.1.1, hp.1.2.2⟩, hne' _ hp.1.1 _ hp.1.2.1 hp.2⟩
      · exact hLam hcB hcA (fun p hp => hnearB _ hp.1.2.1) (fun p hp => hnearA _ hp.1.1) fun p hp => Ne.symm hp.2
    · intro u v huv hne
      obtain ⟨hu, hv, hvt⟩ := huv
      have h1 := IGBlueprint.Lib.N27_1Q13.argOf_halfArg e (hne' u hu v hv hne)
      have h2 := hLamArg (b v) (a u) (hnearB v hv) (hnearA u hu) (Ne.symm hne)
      have h3 := argOf_turns (argOf_sub_arg h1 h2) m
      rwa [div_div_cancel₀ (hne' u hu v hv hne)] at h3
  -- the secants of `a` along its own arc
  have hH : ∀ u ∈ Ico (s - δ) s, Sa u s + Lam f (a u) (a s) = fullTurn * m := by
    intro u hu
    set T : Set (ℝ × ℝ) := {p | s - δ ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ s + δ} with hT
    set H : ℝ × ℝ → ℝ := fun p => Sa p.1 p.2 + Lam f (a p.1) (a p.2) with hHdef
    have hTc : Convex ℝ T := by
      have c1 : Convex ℝ {p : ℝ × ℝ | s - δ ≤ p.1} :=
        convex_halfSpace_ge (LinearMap.fst ℝ ℝ ℝ).isLinear (s - δ)
      have c2 : Convex ℝ {p : ℝ × ℝ | p.1 - p.2 < 0} :=
        convex_halfSpace_lt (LinearMap.fst ℝ ℝ ℝ - LinearMap.snd ℝ ℝ ℝ).isLinear 0
      have c3 : Convex ℝ {p : ℝ × ℝ | p.2 ≤ s + δ} :=
        convex_halfSpace_le (LinearMap.snd ℝ ℝ ℝ).isLinear (s + δ)
      have hT' : T = {p : ℝ × ℝ | s - δ ≤ p.1} ∩ ({p : ℝ × ℝ | p.1 - p.2 < 0} ∩ {p : ℝ × ℝ | p.2 ≤ s + δ}) := by
        ext p
        simp only [hT, mem_ofPred_eq, mem_inter_iff, sub_neg]
      rw [hT']
      exact c1.inter (c2.inter c3)
    have h1m : ∀ p ∈ T, p.1 ∈ Icc (s - δ) (s + δ) := fun p hp => ⟨hp.1, by linarith [hp.2.1, hp.2.2]⟩
    have h2m : ∀ p ∈ T, p.2 ∈ Icc (s - δ) (s + δ) := fun p hp => ⟨by linarith [hp.1, hp.2.1], hp.2.2⟩
    have hneT : ∀ p ∈ T, a p.1 ≠ a p.2 := fun p hp heq =>
      hp.2.1.ne (hai (hmemA _ (h1m p hp)) (hmemA _ (h2m p hp)) heq)
    have hHc : ContinuousOn H T := by
      refine ContinuousOn.add (hSac.mono fun p hp => ?_) ?_
      · exact ⟨by linarith [hp.1], hp.2.1, by linarith [hp.2.2]⟩
      · exact hLam (hac.comp continuous_fst.continuousOn fun p hp => hmemA _ (h1m p hp))
          (hac.comp continuous_snd.continuousOn fun p hp => hmemA _ (h2m p hp))
          (fun p hp => hnearA _ (h1m p hp)) (fun p hp => hnearA _ (h2m p hp)) hneT
    have hHZ : ∀ p ∈ T, ∃ k : ℤ, H p = fullTurn * k := by
      intro p hp
      have h1 := hSaA p.1 p.2 (by linarith [hp.1]) hp.2.1 (by linarith [hp.2.2])
      have h2 := hLamArg _ _ (hnearA _ (h1m p hp)) (hnearA _ (h2m p hp)) (hneT p hp)
      have h3 := argOf_sub_arg h1 (argOf_sub_arg (show ArgOf 0 (1 : ℂ) from ⟨one_ne_zero, by simp [cis]⟩) h2)
      rw [zero_sub, sub_neg_eq_add, one_div, div_inv_eq_mul,
        mul_div_cancel₀ _ (sub_ne_zero.2 (Ne.symm (hneT p hp)))] at h3
      have hr1 := him _ (hreal _ (h1m p hp))
      have hr2 := him _ (hreal _ (h2m p hp))
      have hlt := hmono (hreal _ (h1m p hp)) (hreal _ (h2m p hp)) hp.2.1
      have h4 : φ (a p.2) - φ (a p.1) = (((φ (a p.2)).re - (φ (a p.1)).re : ℝ) : ℂ) := by
        apply Complex.ext
        · simp
        · simp only [Complex.sub_im, Complex.ofReal_im]
          change (f.F (Complex.exp (a p.2))).im - (f.F (Complex.exp (a p.1))).im = 0
          rw [hr1, hr2, sub_zero]
      rw [h4] at h3
      exact argOf_ofReal_pos (sub_pos.2 hlt) h3
    have hx : ((u, s) : ℝ × ℝ) ∈ T := ⟨hu.1, hu.2, by linarith⟩
    have hy : ((s, s + δ) : ℝ × ℝ) ∈ T := ⟨by linarith, show s < s + δ by linarith, le_refl _⟩
    have h5 := const_turns hTc.isPreconnected hHc hHZ hx hy
    exact h5.trans (hm' ⟨by linarith, by linarith⟩)
  refine ⟨δ, hδ, grid_mono hgrid hδg, F, ⟨hlift, ?_, ?_, ?_, ?_⟩⟩
  · intro u hu
    have huI : u ∈ Icc (s - δ) (s + δ) := ⟨by linarith [hu.1], hu.2⟩
    have hsI : s ∈ Icc (s - δ) (s + δ) := ⟨by linarith, by linarith⟩
    have hne : a u ≠ a s := fun heq => hu.1.ne' (hai (hmemA _ huI) (hmemA _ hsI) heq)
    refine ⟨h ▸ hne, ?_⟩
    have hlt : (φ (a s)).re < (φ (a u)).re := hmono (hreal _ hsI) (hreal _ huI) hu.1
    have h1 : φ (a u) - φ (b t) = (((φ (a u)).re : ℝ) : ℂ) := by
      rw [← h, hφa, sub_zero]
      exact Complex.ext (by simp) (by simpa using him _ (hreal _ huI))
    rw [hφa, Complex.zero_re] at hlt
    have h2 : Sa s u + Lam f (a s) (a u) = fullTurn * m := hm' ⟨hu.1, by linarith [hu.2]⟩
    change Flattening.halfArg e (φ (a u) - φ (b t)) - Lam f (b t) (a u) + fullTurn * m = Sa s u
    rw [h1, halfArg_pos e hlt, ← h]
    linarith
  · intro u hu
    have huI : u ∈ Icc (s - δ) (s + δ) := ⟨hu.1, by linarith [hu.2]⟩
    have hsI : s ∈ Icc (s - δ) (s + δ) := ⟨by linarith, by linarith⟩
    have hne : a u ≠ a s := fun heq => hu.2.ne (hai (hmemA _ huI) (hmemA _ hsI) heq)
    refine ⟨h ▸ hne, ?_⟩
    have hlt : (φ (a u)).re < (φ (a s)).re := hmono (hreal _ huI) (hreal _ hsI) hu.2
    have h1 : φ (a u) - φ (b t) = (((φ (a u)).re : ℝ) : ℂ) := by
      rw [← h, hφa, sub_zero]
      exact Complex.ext (by simp) (by simpa using him _ (hreal _ huI))
    rw [hφa, Complex.zero_re] at hlt
    have h2 := hH u hu
    have h3 := hLamComm (a u) (a s) (hnearA _ huI) (hnearA _ hsI) hne
    change Flattening.halfArg e (φ (a u) - φ (b t)) - Lam f (b t) (a u) + fullTurn * m = Sa u s + e.sign * π
    rw [h1, halfArg_neg e hlt, ← h, ← h3]
    linarith
  · intro v hv
    have hvI : v ∈ Icc (t - δ) (t + δ) := ⟨hv.1, by linarith [hv.2]⟩
    have htI : t ∈ Icc (t - δ) (t + δ) := ⟨by linarith, by linarith⟩
    have hne : b t ≠ b v := fun heq => hv.2.ne' (hbi (hmemB _ htI) (hmemB _ hvI) heq)
    refine ⟨h ▸ hne, ?_⟩
    have h2 : Sb v t + Lam f (b v) (b t) = Flattening.halfArg e (-φ (b v)) + fullTurn * n :=
      hn' ⟨by linarith [hv.1], hv.2⟩
    change Flattening.halfArg e (φ (a s) - φ (b v)) - Lam f (b v) (a s) + fullTurn * m = Sb v t - fullTurn * D
    rw [hφa, zero_sub, h, hD]
    push_cast
    linarith
  · intro v hv hvJ
    exact absurd hvJ (not_le.2 hv.1)

/-- The side and the integer of an arrival do not depend on the chart. -/
theorem arrF_unique (h : ArrF a b Sa Sb s t e D) (h' : ArrF a b Sa Sb s t e' D') : e = e' ∧ D = D' := by
  obtain ⟨w, hw, hG, F, hF⟩ := h
  obtain ⟨w', hw', -, F', hF'⟩ := h'
  set W := min w w' with hW
  have hW0 : 0 < W := lt_min hw hw'
  have h1 : W ≤ w := min_le_left _ _
  have h2 : W ≤ w' := min_le_right _ _
  set S : Set (ℝ × ℝ) := {p | p ∈ Icc (s - W) (s + W) ×ˢ Icc (t - W) t ∧ a p.1 ≠ b p.2} with hS
  have hSc : IsPreconnected S := hG (s - W) (s + W) (t - W) t (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) le_rfl (by linarith) (by linarith) Icc_subset_Iic_self
  have hsub : ∀ {c : ℝ}, W ≤ c → S ⊆ {p | p ∈ Icc (s - c) (s + c) ×ˢ (Icc (t - c) (t + c) ∩ Iic t) ∧
      a p.1 ≠ b p.2} := by
    rintro c hc p ⟨⟨hp1, hp2⟩, hp3⟩
    exact ⟨⟨⟨by linarith [hp1.1], by linarith [hp1.2]⟩, ⟨by linarith [hp2.1], by linarith [hp2.2]⟩, hp2.2⟩, hp3⟩
  have hc : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2 - F' p.1 p.2) S :=
    (hF.lift.1.mono (hsub h1)).sub (hF'.lift.1.mono (hsub h2))
  have hZ : ∀ p ∈ S, ∃ k : ℤ, F p.1 p.2 - F' p.1 p.2 = fullTurn * k := by
    intro p hp
    exact argOf_two (hF.lift.2 _ _ (hsub h1 hp).1 hp.2) (hF'.lift.2 _ _ (hsub h2 hp).1 hp.2)
  have hr1 : s + W ∈ Ioc s (s + w) := ⟨by linarith, by linarith⟩
  have hr2 : s + W ∈ Ioc s (s + w') := ⟨by linarith, by linarith⟩
  have hR : ((s + W, t) : ℝ × ℝ) ∈ S :=
    ⟨⟨⟨by linarith, le_rfl⟩, ⟨by linarith, le_rfl⟩⟩, (hF.right _ hr1).1⟩
  have hzero : ∀ p ∈ S, F p.1 p.2 = F' p.1 p.2 := by
    intro p hp
    have := const_turns hSc hc hZ hp hR
    dsimp only at this
    rw [(hF.right _ hr1).2, (hF'.right _ hr2).2, sub_self] at this
    linarith
  have hl1 : s - W ∈ Ico (s - w) s := ⟨by linarith, by linarith⟩
  have hl2 : s - W ∈ Ico (s - w') s := ⟨by linarith, by linarith⟩
  have hL := hzero (s - W, t) ⟨⟨⟨le_rfl, by linarith⟩, ⟨by linarith, le_rfl⟩⟩, (hF.left _ hl1).1⟩
  rw [(hF.left _ hl1).2, (hF'.left _ hl2).2] at hL
  have he : e = e' := by
    have : e.sign = e'.sign := mul_right_cancel₀ Real.pi_pos.ne' (by linarith)
    cases e <;> cases e' <;> simp [Side.sign] at this ⊢ <;> norm_num at this
  have hb1 : t - W ∈ Ico (t - w) t := ⟨by linarith, by linarith⟩
  have hb2 : t - W ∈ Ico (t - w') t := ⟨by linarith, by linarith⟩
  have hB := hzero (s, t - W) ⟨⟨⟨by linarith, by linarith⟩, ⟨le_rfl, by linarith⟩⟩, (hF.before _ hb1).1⟩
  rw [(hF.before _ hb1).2, (hF'.before _ hb2).2] at hB
  have hft : fullTurn ≠ 0 := by unfold fullTurn; positivity
  have hDD : (D : ℝ) = D' := mul_left_cancel₀ hft (by linarith)
  exact ⟨he, by exact_mod_cast hDD⟩

end IGBlueprint.NoCross
