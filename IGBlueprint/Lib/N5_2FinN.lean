import IGBlueprint.Lib.N5_2FinH
import IGBlueprint.Lib.N5_2FinI
import IGBlueprint.Lib.N5_2FinK
import IGBlueprint.Lib.N5_2FinM
import IGBlueprint.Lib.N5_2J
import IGBlueprint.Lib.N6_6Region
import IGBlueprint.Lib.N6_6Branch

/-!
# Node 5.2, final assembly, part N: a first contact with the holder of a pocket

* `arc_off`: the open holder arc of a pocket of a tame curve does not meet the closed ray of the
  pocket side, nor the pole;
* `stay`: a curve started on the base stays in the pocket, with its base, before it meets the holder;
* `hits_bank`: if it first meets the curve off the closed side ray and the pole, it does so in the
  open holder arc.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N5_2Fin

open IGBlueprint IGBlueprint.Lib

open scoped unitInterval

variable {p : Pocket} {c : Curve}

theorem closure_half_cases {q : Sph} (hq : q ∈ closure half) :
    q = pole ∨ ∃ z : ℂ, 0 ≤ z.im ∧ q = pt z := by
  have h : IsClosed (insert pole (pt '' {z : ℂ | 0 ≤ z.im})) :=
    isClosed_insert_pole (isClosed_le continuous_const Complex.continuous_im)
  have h2 : half ⊆ insert pole (pt '' {z : ℂ | 0 ≤ z.im}) := by
    rintro _ ⟨z, hz, rfl⟩
    have hz' : (0 : ℝ) < z.im := hz
    exact Or.inr ⟨z, hz'.le, rfl⟩
  rcases closure_minimal h2 h hq with h | ⟨z, hz, rfl⟩
  · exact Or.inl h
  · exact Or.inr ⟨z, hz, rfl⟩

theorem closure_half_cases' {q : Sph} (hq : q ∈ closure half) :
    q ∈ half ∨ q = pole ∨ ∃ x : ℝ, q = realPt x := by
  rcases closure_half_cases hq with h | ⟨z, hz, rfl⟩
  · exact Or.inr (Or.inl h)
  · rcases hz.lt_or_eq with h | h
    · exact Or.inl ⟨z, h, rfl⟩
    · exact Or.inr (Or.inr ⟨z.re, congrArg pt (Complex.ext (by simp) (by simp [← h]))⟩)

theorem pt_zero_closure (s : Side) : pt 0 ∈ closure s.physicalRay := by
  have h1 : Tendsto (fun n : ℕ => realPt (s.sign * (1 / ((n : ℝ) + 1)))) atTop (𝓝 (pt 0)) := by
    have h2 : Tendsto (fun n : ℕ => s.sign * (1 / ((n : ℝ) + 1))) atTop (𝓝 (s.sign * 0)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.const_mul _
    have h3 : Continuous realPt := OnePoint.continuous_coe.comp Complex.continuous_ofReal
    have h4 := (h3.tendsto (s.sign * 0)).comp h2
    have h5 : realPt (s.sign * 0) = pt 0 := by simp [realPt]
    rwa [h5] at h4
  refine mem_closure_of_tendsto h1 (Eventually.of_forall fun n => ⟨_, ?_, rfl⟩)
  show 0 < s.sign * (s.sign * (1 / ((n : ℝ) + 1)))
  rw [← mul_assoc, sign_sq', one_mul]
  positivity

theorem pole_closure (s : Side) : pole ∈ closure s.physicalRay := by
  have h1 : Tendsto (fun n : ℕ => realPt (s.sign * ((n : ℝ) + 1))) atTop (𝓝 pole) := by
    refine OnePoint.tendsto_coe_infty.comp ?_
    rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact,
      ← tendsto_norm_atTop_iff_cobounded]
    have h2 : (fun n : ℕ => ‖((s.sign * ((n : ℝ) + 1) : ℝ) : ℂ)‖) = fun n : ℕ => (n : ℝ) + 1 := by
      funext n
      have h3 : |s.sign| = 1 := by cases s <;> simp [Side.sign]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, h3, one_mul, abs_of_pos (by positivity)]
    show Tendsto (fun n : ℕ => ‖((s.sign * ((n : ℝ) + 1) : ℝ) : ℂ)‖) atTop atTop
    rw [h2]
    exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  refine mem_closure_of_tendsto h1 (Eventually.of_forall fun n => ⟨_, ?_, rfl⟩)
  show 0 < s.sign * (s.sign * ((n : ℝ) + 1))
  rw [← mul_assoc, sign_sq', one_mul]
  positivity

theorem ray_closure_half (s : Side) : closure s.physicalRay ⊆ closure half := by
  refine closure_minimal ?_ isClosed_closure
  rintro _ ⟨x, -, rfl⟩
  exact N9_8.realPt_mem_closure_half x

theorem physical_sub_flk (s : Side) : s.physicalRay ⊆ flk s 0 := by
  rintro _ ⟨x, hx, rfl⟩
  exact realPt_mem_flk.2 (le_of_lt hx)

/-- The ends of a pocket lie in the closure of its base. -/
theorem ends_closure (hp : p.ofChord c) :
    c.run p.first ∈ closure p.base ∧ c.run p.last ∈ closure p.base ∧
      c.run p.first ≠ c.run p.last := by
  obtain ⟨hcont, hinj, -, -, -⟩ := N5_2L.pocket_chart hp
  obtain ⟨-, -, -, -, ⟨⟨-, h0, h1⟩, -⟩, -⟩ := hp
  have hc := (hcont.mono (ray_closure_half p.side)).image_closure
  refine ⟨?_, ?_, ?_⟩
  · rw [← h0]
    exact hc (mem_image_of_mem _ (pt_zero_closure _))
  · rw [← h1]
    exact hc (mem_image_of_mem _ (pole_closure _))
  · rw [← h0, ← h1]
    intro he
    exact OnePoint.coe_ne_infty _ (hinj (ray_closure_half .right (pt_zero_closure _))
      (ray_closure_half .right (pole_closure _)) he)

theorem ends_flk (hp : p.ofChord c) : c.run p.first ∈ flk p.side 0 ∧ c.run p.last ∈ flk p.side 0 := by
  have h : closure p.base ⊆ flk p.side 0 :=
    closure_minimal (hp.2.2.2.2.2.1.trans (physical_sub_flk _)) (isClosed_flk _ _)
  exact ⟨h (ends_closure hp).1, h (ends_closure hp).2.1⟩

/-- **The open holder arc misses the closed ray of the pocket side and the pole.** -/
theorem arc_off (ht : Tame c) (hp : p.ofChord c) (hl : p.last < 1 ∨ c.run 1 = pole) {q : Sph}
    (hq : q ∈ bank p.chart p.side.opp) : q ∉ flk p.side 0 := by
  obtain ⟨t0, -, tpole, tzero, trec⟩ := ht
  obtain ⟨hf1, hf2, hne⟩ := ends_closure hp
  obtain ⟨he1, he2⟩ := ends_flk hp
  have h0f := hp.1
  have hfl := hp.2.1
  have hl1 := hp.2.2.1
  have hbase := hp.2.2.2.2.2.1
  have hdisj := hp.2.2.2.2.2.2.1
  rw [hp.2.2.2.2.2.2.2.1] at hq
  obtain ⟨τ, hτ, rfl⟩ := N5_2.exists_of_mem_openTrace_part c h0f hfl hl1 hne hq
  have hτ0 : 0 < τ := lt_of_le_of_lt h0f hτ.1
  have hτ1 : τ < 1 := lt_of_lt_of_le hτ.2 hl1
  have hσ := sign_sq' p.side
  rintro (h | ⟨x, hx, hxe⟩)
  · exact tpole τ ⟨hτ0.le, hτ1⟩ h
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact tzero τ ⟨hτ0, hτ1⟩ (by rw [← hxe]; simp [realPt])
  have habs : ∀ y : ℝ, 0 ≤ p.side.sign * y → |y| = p.side.sign * y := fun y hy => by
    rw [← abs_of_nonneg hy, abs_mul]
    have : |p.side.sign| = 1 := by cases p.side <;> simp [Side.sign]
    rw [this, one_mul]
  have hx' : 0 ≤ p.side.sign * x := hx
  have hxpos : 0 < p.side.sign * x := by
    refine lt_of_le_of_ne hx' fun h => hx0 ?_
    have : p.side.sign * (p.side.sign * x) = 0 := by rw [← h, mul_zero]
    rwa [← mul_assoc, hσ, one_mul] at this
  have hprod : ∀ y : ℝ, 0 < p.side.sign * y → 0 < y * x ∧ 0 < x * y := fun y hy => by
    have : y * x = (p.side.sign * y) * (p.side.sign * x) := by
      linear_combination (-(y * x)) * hσ
    have h1 : 0 < y * x := by rw [this]; exact mul_pos hy hxpos
    exact ⟨h1, by rwa [mul_comm]⟩
  -- the entry is nearer
  have hentry : ∃ e : ℝ, 0 ≤ p.side.sign * e ∧ realPt e = c.run p.first ∧
      p.side.sign * e < p.side.sign * x := by
    rcases he1 with h | ⟨e, he, hee⟩
    · exact absurd h (tpole _ ⟨h0f, hfl.trans_le hl1⟩)
    · refine ⟨e, he, hee, ?_⟩
      rcases (show 0 ≤ p.side.sign * e from he).eq_or_lt with h | h
      · rw [← h]; exact hxpos
      · have hf0 : 0 < p.first := by
          refine lt_of_le_of_ne h0f fun h' => ?_
          rw [← h', t0] at hee
          have : (e : ℂ) = 0 := OnePoint.coe_injective hee
          have h2 : e = 0 := by exact_mod_cast this
          rw [h2, mul_zero] at h
          exact lt_irrefl _ h
        have := trec _ _ e x hf0 hτ.1 hτ1 hee.symm hxe.symm (hprod e h).1
        rwa [habs e he, habs x hx'] at this
  -- the exit is farther, or the pole
  have hexit : ∀ e : ℝ, realPt e = c.run p.last → p.side.sign * x < p.side.sign * e := by
    intro e hee
    have hlt : p.last < 1 := by
      refine lt_of_le_of_ne hl1 fun h => ?_
      rcases hl with h' | h'
      · exact h'.ne h
      · rw [h, h'] at hee
        exact OnePoint.coe_ne_infty _ hee
    have he : 0 ≤ p.side.sign * e := by
      rw [← hee] at he2
      exact realPt_mem_flk.1 he2
    have hepos : 0 < p.side.sign * e := by
      refine lt_of_le_of_ne he fun h => ?_
      have h2 : p.side.sign * (p.side.sign * e) = 0 := by rw [← h, mul_zero]
      rw [← mul_assoc, hσ, one_mul] at h2
      exact tzero p.last ⟨hτ0.trans hτ.2, hlt⟩ (by rw [← hee, h2]; simp [realPt])
    have := trec _ _ x e hτ0 hτ.2 hlt hxe.symm hee.symm (hprod e hepos).2
    rwa [habs e he, habs x hx'] at this
  -- the base is on one side of `x`
  have hconn : IsPreconnected p.base := by
    obtain ⟨hcont, -, -, -, -⟩ := N5_2L.pocket_chart hp
    have h1 : IsPreconnected p.side.physicalRay :=
      (ray_convex p.side).isPreconnected.image _
        (OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousOn
    exact h1.image _ (hcont.mono (subset_closure.trans (ray_closure_half _)))
  have hxb : realPt x ∉ p.base := fun h =>
    disjoint_left.1 hdisj h ⟨τ, ⟨hτ0.le, hτ1.le⟩, hxe.symm⟩
  set U₁ : Set Sph := pt '' {z : ℂ | p.side.sign * z.re < p.side.sign * x}
  set U₂ : Set Sph := pt '' {z : ℂ | p.side.sign * x < p.side.sign * z.re}
  have hU₁ : IsOpen U₁ := OnePoint.isOpenEmbedding_coe.isOpenMap _
    (isOpen_lt (continuous_const.mul Complex.continuous_re) continuous_const)
  have hU₂ : IsOpen U₂ := OnePoint.isOpenEmbedding_coe.isOpenMap _
    (isOpen_lt continuous_const (continuous_const.mul Complex.continuous_re))
  have hd : Disjoint U₁ U₂ := by
    rw [disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', he⟩
    have : z' = z := OnePoint.coe_injective he
    subst this
    simp only [mem_ofPred_eq] at hz hz'
    exact lt_asymm hz hz'
  have hcov : p.base ⊆ U₁ ∪ U₂ := by
    intro r hr
    obtain ⟨y, -, rfl⟩ := hbase hr
    rcases lt_trichotomy (p.side.sign * y) (p.side.sign * x) with h | h | h
    · exact Or.inl ⟨(y : ℂ), by simpa using h, rfl⟩
    · refine absurd ?_ hxb
      have h2 : p.side.sign * (p.side.sign * y) = p.side.sign * (p.side.sign * x) := by rw [h]
      rw [← mul_assoc, ← mul_assoc, hσ, one_mul, one_mul] at h2
      rwa [← h2]
    · exact Or.inr ⟨(y : ℂ), by simpa using h, rfl⟩
  rcases hconn.subset_or_subset hU₁ hU₂ hd hcov with hs | hs
  · -- the exit would not be farther
    have hsub : p.base ⊆ realPt '' closedBall (0 : ℝ) |x| := by
      intro r hr
      obtain ⟨y, hy, rfl⟩ := hbase hr
      obtain ⟨z, hz, he⟩ := hs hr
      have : z = (y : ℂ) := OnePoint.coe_injective he
      subst this
      refine ⟨y, ?_, rfl⟩
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs, habs y (le_of_lt hy), habs x hx']
      exact le_of_lt (by simpa using hz)
    have hcl : IsClosed (realPt '' closedBall (0 : ℝ) |x|) :=
      ((isCompact_closedBall (0 : ℝ) |x|).image
        (OnePoint.continuous_coe.comp Complex.continuous_ofReal)).isClosed
    obtain ⟨e, he, hee⟩ := closure_minimal hsub hcl hf2
    have h1 := hexit e hee
    have h2 : 0 ≤ p.side.sign * e := hx'.trans h1.le
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs, habs e h2, habs x hx'] at he
    exact absurd h1 (not_lt.2 he)
  · -- the entry would not be nearer
    have hsub : p.base ⊆ flk p.side (p.side.sign * x) := by
      intro r hr
      obtain ⟨y, hy, rfl⟩ := hbase hr
      obtain ⟨z, hz, he⟩ := hs hr
      have : z = (y : ℂ) := OnePoint.coe_injective he
      subst this
      exact realPt_mem_flk.2 (le_of_lt (by simpa using hz))
    have h1 := closure_minimal hsub (isClosed_flk _ _) hf1
    obtain ⟨e, -, hee, hlt⟩ := hentry
    rw [← hee] at h1
    exact absurd hlt (not_lt.2 (realPt_mem_flk.1 h1))

/-! ### Staying in the pocket -/

/-- **A curve started on the base stays in the pocket** until it meets the first curve. -/
theorem stay (hp : p.ofChord c) {D : ℝ → Sph} (hD : ContinuousOn D I) (h0 : D 0 ∈ p.base)
    (hin : ∀ t ∈ I, D t ∈ closure half) {s : ℝ} (hs : s ∈ I)
    (hav : ∀ r ∈ Ico 0 s, D r ∉ c.trace) : D s ∈ closure (onSphere p.dom) := by
  rcases hs.1.eq_or_lt with h | hpos
  · rw [← h]
    exact N6_6Region.base_closure hp h0
  set V₁ : Set Sph := {q | ∃ U : Region, IsOpen U ∧ q ∈ U ∧ U ∩ half ⊆ onSphere p.dom} with hV₁
  have hoV₁ : IsOpen V₁ := by
    rw [isOpen_iff_forall_mem_open]
    rintro q ⟨U, hU, hq, hsub⟩
    exact ⟨U, fun q' hq' => ⟨U, hU, hq', hsub⟩, hU, hq⟩
  have hoV₂ : IsOpen (closure (onSphere p.dom))ᶜ := isClosed_closure.isOpen_compl
  -- near the closed half plane, `V₁` is in the closed pocket
  have h1 : ∀ q ∈ V₁, q ∈ closure half → q ∈ closure (onSphere p.dom) := by
    rintro q ⟨U, hU, hqU, hsub⟩ hq
    refine mem_closure_iff.2 fun O hO hqO => ?_
    obtain ⟨q', ⟨h1, h2⟩, h3⟩ := mem_closure_iff.1 hq (O ∩ U) (hO.inter hU) ⟨hqO, hqU⟩
    exact ⟨q', h1, hsub ⟨h2, h3⟩⟩
  have h2 : ∀ q ∈ closure (onSphere p.dom), q ∉ c.trace → q ∈ V₁ := by
    intro q hq hqc
    rcases N6_6Region.closed_cases hp hq with h | h | ⟨t, ht, rfl⟩
    · exact ⟨_, (N6_6Region.dom_region hp).1, h, inter_subset_left⟩
    · obtain ⟨x, -, rfl⟩ := hp.2.2.2.2.2.1 h
      exact N6_6Region.half_near (N6_6Region.dom_region hp).1 (N6_6Region.dom_closed hp) hqc hq
        ((N6_6Region.dom_in hp).trans sdiff_subset)
    · exact absurd ⟨t, ⟨hp.1.trans ht.1, ht.2.trans hp.2.2.1⟩, rfl⟩ hqc
  have hIco : Ico 0 s ⊆ I := fun r hr => ⟨hr.1, hr.2.le.trans hs.2⟩
  have hconn : IsPreconnected (D '' Ico 0 s) := isPreconnected_Ico.image _ (hD.mono hIco)
  have hsub : D '' Ico 0 s ⊆ V₁ := by
    refine (isPreconnected_iff_subset_of_disjoint.1 hconn V₁ _ hoV₁ hoV₂ ?_ ?_).resolve_right ?_
    · rintro _ ⟨r, hr, rfl⟩
      by_cases h : D r ∈ closure (onSphere p.dom)
      · exact Or.inl (h2 _ h (hav r hr))
      · exact Or.inr h
    · refine eq_empty_iff_forall_notMem.2 ?_
      rintro _ ⟨⟨r, hr, rfl⟩, h3, h4⟩
      exact h4 (h1 _ h3 (hin r (hIco hr)))
    · intro h
      exact h ⟨0, ⟨le_rfl, hpos⟩, rfl⟩ (N6_6Region.base_closure hp h0)
  -- pass to the limit
  have hlim : Tendsto D (𝓝[Ico 0 s] s) (𝓝 (D s)) := ((hD s hs).mono hIco)
  have : (𝓝[Ico 0 s] s).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico hpos.ne]
    exact ⟨hpos.le, le_rfl⟩
  refine isClosed_closure.mem_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact h1 _ (hsub ⟨r, hr, rfl⟩) (hin r (hIco hr))

/-- **A first contact off the closed side ray is in the open holder arc.** -/
theorem hits_bank (hp : p.ofChord c) {D : ℝ → Sph} (hD : ContinuousOn D I) (h0 : D 0 ∈ p.base)
    (hin : ∀ t ∈ I, D t ∈ closure half) {s : ℝ} (hs : s ∈ I)
    (hav : ∀ r ∈ Ico 0 s, D r ∉ c.trace) (hsc : D s ∈ c.trace) (hsF : D s ∉ flk p.side 0) :
    D s ∈ bank p.chart p.side.opp := by
  have h := stay hp hD h0 hin hs hav
  rw [← N6_6Branch.closed_image hp] at h
  obtain ⟨w, hw, hwe⟩ := h
  obtain ⟨he1, he2⟩ := ends_flk hp
  have hstrip := hp.2.2.2.2.1
  rcases closure_half_cases' hw with h | rfl | ⟨x, rfl⟩
  · have h1 : D s ∈ onSphere p.dom := by
      rw [← hwe, ← N9_8.image_half hp]
      exact mem_image_of_mem _ h
    exact absurd hsc (N6_6Region.dom_in hp h1).2
  · refine absurd ?_ hsF
    have h1 : p.chart pole = c.run p.last := hstrip.1.2.2
    rw [← hwe, h1]
    exact he2
  · rcases lt_trichotomy (p.side.sign * x) 0 with h | h | h
    · rw [← hwe]
      refine ⟨realPt x, ⟨x, ?_, rfl⟩, rfl⟩
      show 0 < p.side.opp.sign * x
      rw [opp_sign]
      linarith
    · refine absurd ?_ hsF
      have h2 : x = 0 := by
        have h3 : p.side.sign * (p.side.sign * x) = 0 := by rw [h, mul_zero]
        rwa [← mul_assoc, sign_sq', one_mul] at h3
      have h1 : p.chart (pt 0) = c.run p.first := hstrip.1.2.1
      have h4 : realPt x = pt 0 := by rw [h2]; simp [realPt]
      rw [← hwe, h4, h1]
      exact he1
    · exact absurd hsc (disjoint_left.1 hp.2.2.2.2.2.2.1 (by rw [← hwe]; exact ⟨_, ⟨x, h, rfl⟩, rfl⟩))

end IGBlueprint.Lib.N5_2Fin
