import MoT.Pf.S01_M6

/-!
# Lemmas for the separation of two small sets in a closed face

Closed connected parts of the circle as intervals; near points of a simple closed curve have near
parameters; small balls have small holes; an arc which enlarges a set until it meets the boundary of
a face.
-/

open Set Function Topology Metric MoT.Top.Moore MoT.Pf.S01_M4
open scoped unitInterval Real

namespace MoT.Pf.S01_M5

/-! ## Intervals of the circle -/

/-- A closed connected part of the circle which misses the point `exp l` is the image of a compact
interval of `(l, l + 2π)`. -/
theorem circle_interval {K : Set Circle} (hK : IsClosed K) (hKc : IsConnected K) {l : ℝ}
    (hl : Circle.exp l ∉ K) :
    ∃ a b, l < a ∧ a ≤ b ∧ b < l + 2 * π ∧ K = Circle.exp '' Icc a b := by
  have hper : Circle.exp (l + 2 * π) = Circle.exp l := Circle.periodic_exp l
  set T := Icc l (l + 2 * π) ∩ Circle.exp ⁻¹' K with hT
  have hTc : IsCompact T := isCompact_Icc.inter_right (hK.preimage Circle.exp.continuous)
  have himg : K = Circle.exp '' T := by
    refine Subset.antisymm (fun z hz => ?_) (by rintro _ ⟨t, ht, rfl⟩; exact ht.2)
    obtain ⟨t, ht, rfl⟩ : z ∈ Circle.exp '' Icc l (l + 2 * π) := by
      rw [Circle.periodic_exp.image_Icc Real.two_pi_pos]
      exact Circle.exp_surjective z
    exact ⟨t, ⟨ht, hz⟩, rfl⟩
  have hTne : T.Nonempty := by
    obtain ⟨z, hz⟩ := hKc.nonempty
    rw [himg] at hz
    obtain ⟨t, ht, -⟩ := hz
    exact ⟨t, ht⟩
  obtain ⟨a, ha⟩ := hTc.exists_isLeast hTne
  obtain ⟨b, hb⟩ := hTc.exists_isGreatest hTne
  have hla : l < a := lt_of_le_of_ne ha.1.1.1 fun e => hl (e ▸ ha.1.2)
  have hbl : b < l + 2 * π := lt_of_le_of_ne hb.1.1.2 fun e => hl (hper ▸ e ▸ hb.1.2)
  have hab : a ≤ b := ha.2 hb.1
  refine ⟨a, b, hla, hab, hbl, ?_⟩
  have hIcc : Icc a b ⊆ T := by
    intro t ht
    refine ⟨⟨hla.le.trans ht.1, ht.2.trans hbl.le⟩, by_contra fun htK => ?_⟩
    have hat : a < t := lt_of_le_of_ne ht.1 fun e => htK (e ▸ ha.1.2)
    have htb : t < b := lt_of_le_of_ne ht.2 fun e => htK (e ▸ hb.1.2)
    set C₁ := Circle.exp '' Icc l t with hC₁
    set C₂ := Circle.exp '' Icc t (l + 2 * π) with hC₂
    have h1 : IsClosed C₁ := (isCompact_Icc.image Circle.exp.continuous).isClosed
    have h2 : IsClosed C₂ := (isCompact_Icc.image Circle.exp.continuous).isClosed
    have hcov : K ⊆ C₁ ∪ C₂ := by
      intro z hz
      rw [himg] at hz
      obtain ⟨s, hs, rfl⟩ := hz
      rcases le_total s t with h | h
      · exact Or.inl ⟨s, ⟨hs.1.1, h⟩, rfl⟩
      · exact Or.inr ⟨s, ⟨h, hs.1.2⟩, rfl⟩
    have hdis : K ∩ (C₁ ∩ C₂) = ∅ := by
      refine eq_empty_of_forall_notMem ?_
      rintro z ⟨hzK, ⟨s, hs, rfl⟩, ⟨u, hu, hsu⟩⟩
      rcases hu.2.lt_or_eq with h | h
      · rcases hs.1.lt_or_eq with h' | h'
        · have := angle_eq hsu (by linarith [hs.1])
            (by linarith [hs.2, hu.1, Real.pi_pos])
          have : s = t := le_antisymm hs.2 (this ▸ hu.1)
          exact htK (this ▸ hzK)
        · exact hl (h' ▸ hzK)
      · rw [h, hper] at hsu
        exact hl (hsu ▸ hzK)
    have hA : (K ∩ C₁).Nonempty := ⟨_, ha.1.2, a, ⟨hla.le, hat.le⟩, rfl⟩
    have hB : (K ∩ C₂).Nonempty := ⟨_, hb.1.2, b, ⟨htb.le, hbl.le⟩, rfl⟩
    have := isPreconnected_closed_iff.1 hKc.isPreconnected C₁ C₂ h1 h2 hcov hA hB
    rw [hdis] at this
    exact this.ne_empty rfl
  refine himg.trans (congrArg _ (Subset.antisymm (fun t ht => ⟨ha.2 ht, hb.2 ht⟩) hIcc))

/-! ## The boundary curve -/

section Curve

variable {X : Type*} [MetricSpace X] {e : Circle → X}

/-- Short arcs of parameter have small images. -/
theorem curve_uniform (hc : Continuous e) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ s t : ℝ, |s - t| ≤ δ → dist (e (Circle.exp s)) (e (Circle.exp t)) ≤ ε := by
  have hexp : LipschitzWith 1 Circle.exp := by
    refine LipschitzWith.of_dist_le_mul fun s t => ?_
    have hm : ∀ u : ℝ, (Circle.exp u : ℂ) = circleMap 0 1 u := fun u => by
      simp [circleMap]
    change dist (Circle.exp s : ℂ) (Circle.exp t : ℂ) ≤ _
    rw [hm, hm]
    simpa using (lipschitzWith_circleMap 0 1).dist_le_mul s t
  have hu : UniformContinuous (fun t => e (Circle.exp t)) :=
    (CompactSpace.uniformContinuous_of_continuous hc).comp hexp.uniformContinuous
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.1 hu ε hε
  refine ⟨δ / 2, by positivity, fun s t hst => (h ?_).le⟩
  rw [Real.dist_eq]
  linarith

/-- Near points of the curve have near parameters. -/
theorem curve_inverse (hc : Continuous e) (hi : Injective e) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ η > 0, ∀ θ : ℝ, ∀ z ∈ range e, dist (e (Circle.exp θ)) z ≤ η →
      z ∈ (fun t => e (Circle.exp t)) '' Icc (θ - δ) (θ + δ) := by
  have hπ := Real.two_le_pi
  set e' : ℝ → X := fun t => e (Circle.exp t) with he'
  have he'c : Continuous e' := hc.comp Circle.exp.continuous
  set S := Icc (0 : ℝ) (2 * π) ×ˢ Icc δ (2 * π - δ) with hS
  have hSne : S.Nonempty :=
    ⟨(0, δ), ⟨le_rfl, by positivity⟩, ⟨le_rfl, by linarith⟩⟩
  obtain ⟨m, hm, hmin⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn hSne
    (f := fun p : ℝ × ℝ => dist (e' p.1) (e' (p.1 + p.2)))
    ((he'c.comp continuous_fst).dist
      (he'c.comp (continuous_fst.add continuous_snd))).continuousOn
  have hpos : 0 < dist (e' m.1) (e' (m.1 + m.2)) := by
    refine dist_pos.2 fun h => ?_
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (hi h)
    have h1 := hm.2.1
    have h2 := hm.2.2
    have h3 : (-1 : ℝ) < n := by nlinarith
    have h4 : (n : ℝ) < 0 := by nlinarith
    have h5 : -1 < n := by exact_mod_cast h3
    have h6 : n < 0 := by exact_mod_cast h4
    omega
  refine ⟨dist (e' m.1) (e' (m.1 + m.2)) / 2, by positivity, fun θ z hz hd => ?_⟩
  obtain ⟨w, rfl⟩ := hz
  have hper : Periodic e' (2 * π) := fun t => congrArg e (Circle.periodic_exp t)
  obtain ⟨φ, hφ, hφθ⟩ := hper.exists_mem_Ico₀ Real.two_pi_pos θ
  obtain ⟨k, hk⟩ : ∃ k : ℤ, φ = θ - k * (2 * π) := by
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (hi (show e' θ = e' φ from hφθ))
    exact ⟨n, by linarith⟩
  obtain ⟨t, ht, rfl⟩ : ∃ t ∈ Ico θ (θ + 2 * π), Circle.exp t = w := by
    obtain ⟨x, hx⟩ := Circle.exp_surjective w
    obtain ⟨t, ht, hxt⟩ := Circle.periodic_exp.exists_mem_Ico Real.two_pi_pos x θ
    exact ⟨t, ht, hxt.symm.trans hx⟩
  set s := t - θ with hs
  have hs0 : 0 ≤ s := by linarith [ht.1]
  have hs2 : s < 2 * π := by linarith [ht.2]
  have hnot : s ∉ Icc δ (2 * π - δ) := by
    intro hsI
    have h1 := isMinOn_iff.1 hmin (φ, s) ⟨⟨hφ.1, hφ.2.le⟩, hsI⟩
    have h2 : e' (φ + s) = e' t := by
      have : φ + s = t - k * (2 * π) := by rw [hk, hs]; ring
      rw [this]
      exact hper.sub_int_mul_eq k
    simp only at h1
    rw [h2, ← hφθ] at h1
    change dist (e' θ) (e' t) ≤ _ at hd
    linarith
  rcases lt_or_ge s δ with h | h
  · exact ⟨t, ⟨by linarith, by linarith⟩, rfl⟩
  · have h' : 2 * π - δ < s := not_le.1 fun h'' => hnot ⟨h, h''⟩
    refine ⟨t - 2 * π, ⟨by linarith, by linarith⟩, ?_⟩
    exact hper.sub_eq t

end Curve

/-! ## Small sets have small holes -/

theorem small_holes {X : Type*} [MetricSpace X] (h : SphereLike X) {R : ℝ} (hR : 0 < R) :
    ∃ η > 0, ∀ a x y : X, R ≤ dist a x → R ≤ dist a y → Off (closedBall a η) x y := by
  have := h.compact
  have := h.locPath
  have := h.connected
  -- one centre at a time
  have key : ∀ a : X, ∃ r > 0, ∀ x y : X, R / 2 ≤ dist a x → R / 2 ≤ dist a y →
      Off (closedBall a r) x y := by
    intro a
    set F := {x : X | R / 2 ≤ dist a x} with hF
    have hFc : IsCompact F := (isClosed_le continuous_const (continuous_const.dist
      continuous_id)).isCompact
    rcases F.eq_empty_or_nonempty with he | ⟨x₀, hx₀⟩
    · refine ⟨1, one_pos, fun x y hx _ => ?_⟩
      exact absurd (show x ∈ F from hx) (he ▸ notMem_empty x)
    have hx₀a : x₀ ≠ a := by
      intro e
      have : R / 2 ≤ dist a x₀ := hx₀
      rw [e, dist_self] at this
      linarith
    set r : ℕ → ℝ := fun n => min (dist a x₀ / 2) (1 / (n + 1)) with hr
    have hd : 0 < dist a x₀ := dist_pos.2 (Ne.symm hx₀a)
    have hr0 : ∀ n, 0 < r n := fun n => lt_min (by positivity) Nat.one_div_pos_of_nat
    set U : ℕ → Set X := fun n => connectedComponentIn (closedBall a (r n))ᶜ x₀ with hU
    have hUo : ∀ n, IsOpen (U n) := fun n => isClosed_closedBall.isOpen_compl.connectedComponentIn
    have hmono : ∀ n m, n ≤ m → U n ⊆ U m := by
      intro n m hnm
      refine connectedComponentIn_mono _ (compl_subset_compl.2 (closedBall_subset_closedBall ?_))
      exact min_le_min le_rfl (Nat.one_div_le_one_div hnm)
    have hcov : F ⊆ ⋃ n, U n := by
      intro y hy
      have hya : y ≠ a := by
        intro e
        have : R / 2 ≤ dist a y := hy
        rw [e, dist_self] at this
        linarith
      have hpc : IsPathConnected ({a}ᶜ : Set X) :=
        isOpen_compl_singleton.isConnected_iff_isPathConnected.1 ⟨⟨y, hya⟩, h.noCut a⟩
      obtain ⟨β, hβ⟩ := hpc.joinedIn x₀ hx₀a y hya
      have hβc : IsCompact (range β) := isCompact_range β.continuous
      obtain ⟨m, hm, hmin⟩ := hβc.exists_isMinOn (range_nonempty β)
        (continuous_const.dist continuous_id (f := fun _ => a)).continuousOn
      have hma : 0 < dist a m := by
        obtain ⟨u, rfl⟩ := hm
        exact dist_pos.2 (Ne.symm (hβ u))
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hma
      refine mem_iUnion.2 ⟨n, (isPreconnected_range β.continuous).subset_connectedComponentIn
        (F := (closedBall a (r n))ᶜ) (show x₀ ∈ range β from ⟨0, β.source⟩) (fun z hz hzb => ?_)
        (show y ∈ range β from ⟨1, β.target⟩)⟩
      have h1 : dist a m ≤ dist a z := isMinOn_iff.1 hmin z hz
      have h2 : dist z a ≤ r n := hzb
      rw [dist_comm] at h2
      have h3 : r n ≤ 1 / (n + 1) := min_le_right _ _
      linarith
    obtain ⟨t, ht⟩ := hFc.elim_finite_subcover U hUo hcov
    set N := t.sup id with hN
    have hFN : F ⊆ U N := by
      intro y hy
      obtain ⟨n, hn, hyn⟩ := mem_iUnion₂.1 (ht hy)
      exact hmono n N (Finset.le_sup (f := id) hn) hyn
    refine ⟨r N, hr0 N, fun x y hx hy => ?_⟩
    have hxU : x ∈ U N := hFN hx
    have hyU : y ∈ U N := hFN hy
    show y ∈ connectedComponentIn (closedBall a (r N))ᶜ x
    rw [← connectedComponentIn_eq hxU]
    exact hyU
  choose r hr hoff using key
  set ρ : X → ℝ := fun a => min (r a / 2) (R / 2) with hρ
  have hρ0 : ∀ a, 0 < ρ a := fun a => lt_min (by linarith [hr a]) (by linarith)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun a => ball a (ρ a))
    (fun _ => isOpen_ball) (fun x _ => mem_iUnion.2 ⟨x, mem_ball_self (hρ0 x)⟩)
  have htne : t.Nonempty := by
    obtain ⟨x⟩ := h.connected.toNonempty
    obtain ⟨a, ha, -⟩ := mem_iUnion₂.1 (ht (mem_univ x))
    exact ⟨a, ha⟩
  refine ⟨t.inf' htne fun a => r a / 2, ?_, fun a x y hx hy => ?_⟩
  · exact (Finset.lt_inf'_iff _).2 fun b _ => by linarith [hr b]
  obtain ⟨b, hbt, hab⟩ := mem_iUnion₂.1 (ht (mem_univ a))
  have hab' : dist a b < ρ b := hab
  have h1 : ρ b ≤ r b / 2 := min_le_left _ _
  have h2 : ρ b ≤ R / 2 := min_le_right _ _
  have h3 : (t.inf' htne fun a => r a / 2) ≤ r b / 2 := Finset.inf'_le _ hbt
  have hfar : ∀ z, R ≤ dist a z → R / 2 ≤ dist b z := by
    intro z hz
    have := dist_triangle a b z
    linarith
  have hsub : closedBall a (t.inf' htne fun a => r a / 2) ⊆ closedBall b (r b) := by
    refine closedBall_subset_closedBall' ?_
    linarith
  exact connectedComponentIn_mono _ (compl_subset_compl.2 hsub)
    (hoff b x y (hfar x hx) (hfar y hy))

/-! ## Enlarging one of the two sets until it meets the curve -/

/-- The part of an arc from the last point of `M` to the first point of `J` after it. -/
theorem trim_arc {X : Type*} [TopologicalSpace X] [T2Space X] {M J c : Set X} {a j : X}
    (hc : IsArc c a j) (hM : IsClosed M) (hJ : IsClosed J) (haM : a ∈ M) (hjJ : j ∈ J)
    (hMJ : Disjoint M J) :
    ∃ α x y, IsArc α x y ∧ α ⊆ c ∧ M ∩ α = {x} ∧ α ∩ J = {y} ∧ x ∈ M := by
  obtain ⟨γ, hγc, hγi, h0, h1, rfl⟩ := hc
  obtain ⟨s, hs⟩ := (hM.preimage hγc).isCompact.exists_isGreatest
    ⟨0, show γ 0 ∈ M by rwa [h0]⟩
  have hTc : IsCompact (Ici s ∩ γ ⁻¹' J) := (isClosed_Ici.inter (hJ.preimage hγc)).isCompact
  obtain ⟨t, ht⟩ := hTc.exists_isLeast
    ⟨1, show s ≤ 1 from unitInterval.le_one', show γ 1 ∈ J by rwa [h1]⟩
  have hst : s < t := lt_of_le_of_ne ht.1.1 fun e =>
    disjoint_left.1 hMJ (show γ s ∈ M from hs.1) (show γ s ∈ J from e ▸ ht.1.2)
  obtain ⟨φ, hφm, hφc, hφ0, hφ1, hφI⟩ := MoT.Pf.S01_M6.exists_affine hst
  have himg : range (γ ∘ φ) = γ '' Icc s t := by
    rw [range_comp]
    refine congrArg _ (Subset.antisymm (range_subset_iff.2 hφI) ?_)
    have := intermediate_value_univ (0 : I) 1 hφc
    rwa [hφ0, hφ1] at this
  refine ⟨γ '' Icc s t, γ s, γ t, ⟨γ ∘ φ, hγc.comp hφc, hγi.comp hφm.injective,
    by simp [hφ0], by simp [hφ1], himg⟩, image_subset_range _ _, ?_, ?_, hs.1⟩
  · refine Subset.antisymm ?_
      (singleton_subset_iff.2 ⟨hs.1, s, ⟨le_rfl, hst.le⟩, rfl⟩)
    rintro _ ⟨hM', u, hu, rfl⟩
    have : u = s := le_antisymm (hs.2 hM') hu.1
    rw [this]
    rfl
  · refine Subset.antisymm ?_
      (singleton_subset_iff.2 ⟨⟨t, ⟨hst.le, le_rfl⟩, rfl⟩, ht.1.2⟩)
    rintro _ ⟨⟨u, hu, rfl⟩, huJ⟩
    have : u = t := le_antisymm hu.2 (ht.2 ⟨hu.1, huJ⟩)
    rw [this]
    rfl

/-- Either `M` meets the frontier of the face already, or an arc off `N` joins it to the frontier. -/
theorem extend {X : Type*} [TopologicalSpace X] (h : SphereLike X) {W M N : Set X}
    (hW : IsFace W) (hM : IsClosed M) (hMc : IsPreconnected M) (hMW : M ⊆ closure W)
    (hMN : Disjoint M N) (hMJ : IsPreconnected (M ∩ frontier W)) {a j : X} (haM : a ∈ M)
    (hj : j ∈ frontier W) (hjoin : Disjoint M (frontier W) → JoinedIn Nᶜ a j) :
    ∃ M', IsClosed M' ∧ IsPreconnected M' ∧ M ⊆ M' ∧ M' ⊆ closure W ∧ Disjoint M' N ∧
      (M' ∩ frontier W).Nonempty ∧ IsPreconnected (M' ∩ frontier W) ∧
      (M' = M ∨ ∃ α x y, IsArc α x y ∧ M' = M ∪ α ∧ IsPreconnected (M ∩ α) ∧
        Disjoint α N ∧ α ∩ frontier W = {y}) := by
  have := h.metrizable
  by_cases hne : (M ∩ frontier W).Nonempty
  · exact ⟨M, hM, hMc, subset_rfl, hMW, hMN, hne, hMJ, Or.inl rfl⟩
  have hdis : Disjoint M (frontier W) :=
    disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 hne)
  have hp := hjoin hdis
  have haj : a ≠ j := fun e => disjoint_left.1 hdis haM (e ▸ hj)
  obtain ⟨c, hc, hcsub⟩ := MoT.Pf.S01_M3.exists_arc_of_path haj hp.somePath
  obtain ⟨α, x, y, hα, hαc, hMα, hαJ, hxM⟩ :=
    trim_arc hc hM isClosed_frontier haM hj hdis
  have hαN : Disjoint α N := by
    refine disjoint_left.2 fun z hz => ?_
    obtain ⟨u, rfl⟩ := hcsub (hαc hz)
    exact hp.somePath_mem u
  have hx : x ∈ α := (ends_mem_of_isArc hα).1
  have hyJ : α ∩ frontier W = {y} := hαJ
  have hαW : α ⊆ closure W := by
    -- the arc without its last point lies in the face
    obtain ⟨g, hgc, hgi, hg0, hg1, rfl⟩ := hα
    have hxW : x ∈ W := by
      have hxJ : x ∉ frontier W := fun e => disjoint_left.1 hdis hxM e
      have := hMW hxM
      rw [closure_eq_self_union_frontier] at this
      exact this.resolve_right hxJ
    have hsub : g '' Iio 1 ⊆ W := by
      refine subset_of_disjoint_frontier hW.1 ?_ ?_ ⟨x, ⟨0, show (0 : I) < 1 from zero_lt_one, hg0⟩, hxW⟩
      · have : (Iio (1 : I)).OrdConnected := ordConnected_Iio
        exact this.isPreconnected.image _ hgc.continuousOn
      · refine disjoint_left.2 ?_
        rintro _ ⟨u, hu, rfl⟩ huJ
        have : g u ∈ ({y} : Set X) := hyJ ▸ ⟨mem_range_self u, huJ⟩
        exact hu.ne (hgi ((mem_singleton_iff.1 this).trans hg1.symm))
    rintro _ ⟨u, rfl⟩
    rcases (show u ≤ 1 from unitInterval.le_one').lt_or_eq with hu | hu
    · exact subset_closure (hsub ⟨u, hu, rfl⟩)
    · have hy : y ∈ frontier W := (hyJ.symm ▸ mem_singleton y : y ∈ range g ∩ frontier W).2
      rw [hu, hg1]
      exact frontier_subset_closure hy
  have hinter : (M ∪ α) ∩ frontier W = {y} := by
    rw [union_inter_distrib_right, disjoint_iff_inter_eq_empty.1 hdis, empty_union, hyJ]
  have hMαc : IsPreconnected (M ∩ α) := hMα ▸ isPreconnected_singleton
  refine ⟨M ∪ α, hM.union (isClosed_of_isArc hα),
    IsPreconnected.union x hxM hx hMc (isPreconnected_of_isArc hα), subset_union_left,
    union_subset hMW hαW, hMN.union_left hαN, hinter ▸ singleton_nonempty y,
    hinter ▸ isPreconnected_singleton, Or.inr ⟨α, x, y, hα, rfl, hMαc, hαN, hyJ⟩⟩

end MoT.Pf.S01_M5
