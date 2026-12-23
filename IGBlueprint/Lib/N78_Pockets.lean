import IGBlueprint.Lib.N25_6JordanEnds
import IGBlueprint.Lib.N77_2FinCuts

/-!
The pocket between two consecutive contacts of two proper lines, one below the other.
It is a Jordan domain, and every proper line between the two stays in its closure between
the two contacts.
-/

set_option autoImplicit false

open Set Topology Metric Filter Function Bornology
open InteractingSLE.WangWu (jordanIn jordanOut JordanSides)
open SupercriticalConformalCovariance (IsConformalBijection)
open LQGMetric.JordanMap (IsJordanCurve)

namespace IGBlueprint.Lib.N78_Pockets

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin

/-! ### A Jordan domain is locally joined at its boundary, from both sides -/

theorem jordan_in_joined {J : Set ℂ} (hJ : IsJordanCurve J) {w : ℂ} (hw : w ∈ J) {r : ℝ}
    (hr : 0 < r) : ∃ δ > 0, ∀ y ∈ jordanIn J ∩ ball w δ, ∀ y' ∈ jordanIn J ∩ ball w δ,
      JoinedIn (jordanIn J ∩ ball w r) y y' := by
  obtain ⟨w', hw', ne⟩ : ∃ w' ∈ J, w ≠ w' := by
    obtain ⟨γ, -, inj, e⟩ := hJ
    have one : (1 : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
    have neg : (-1 : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
    have d : γ 1 ≠ γ (-1) := fun h => by
      have := inj one neg h
      norm_num at this
    by_cases h : w = γ 1
    · exact ⟨γ (-1), e ▸ mem_image_of_mem γ neg, fun h' => d (h.symm.trans h')⟩
    · exact ⟨γ 1, e ▸ mem_image_of_mem γ one, h⟩
  obtain ⟨F, Fc, Fi, Fim, F0, -, Fd, Fb⟩ := N25_6.exists_two_ended_jordan_chart hJ hw hw' ne
  have openpt : ∀ s : Set ℂ, IsOpen s → IsOpen (pt '' s) :=
    fun s hs => OnePoint.isOpenEmbedding_coe.isOpenMap s hs
  have ptc : Continuous pt := OnePoint.continuous_coe
  have mem0 : pt 0 ∈ closure half := by
    refine image_closure_subset_closure_image ptc ⟨0, ?_, rfl⟩
    change (0 : ℂ) ∈ closure {z : ℂ | 0 < z.im}
    rw [Complex.closure_setOf_lt_im]
    simp
  obtain ⟨N, No, N0, Nsub⟩ : ∃ N : Set Sph, IsOpen N ∧ pt 0 ∈ N ∧
      N ∩ closure half ⊆ F ⁻¹' (pt '' ball w r) := by
    have c := Fc (pt 0) mem0
    have mem : pt '' ball w r ∈ 𝓝 (F (pt 0)) := by
      rw [F0]
      exact (openpt _ isOpen_ball).mem_nhds ⟨w, mem_ball_self hr, rfl⟩
    exact mem_nhdsWithin.1 (c mem)
  obtain ⟨ρ, ρ0, ρsub⟩ := Metric.isOpen_iff.1 (No.preimage ptc) 0 N0
  set M : Set Sph := closure half \ pt '' ball 0 ρ with hM
  have Mc : IsCompact M := (isClosed_closure.sdiff (openpt _ isOpen_ball)).isCompact
  have FM : IsClosed (F '' M) := (Mc.image_of_continuousOn (Fc.mono sdiff_subset)).isClosed
  have wM : pt w ∉ F '' M := by
    rintro ⟨x, hx, e⟩
    have : x = pt 0 := Fi hx.1 mem0 (e.trans F0.symm)
    exact hx.2 ⟨0, mem_ball_self ρ0, this.symm⟩
  obtain ⟨δ, δ0, δsub⟩ := Metric.isOpen_iff.1 (FM.isOpen_compl.preimage ptc) w wM
  refine ⟨δ, δ0, fun y hy y' hy' => ?_⟩
  have back : ∀ y ∈ jordanIn J ∩ ball w δ,
      ∃ z ∈ {z : ℂ | 0 < z.im} ∩ ball 0 ρ, localCoord F z = y := by
    rintro y ⟨yU, yb⟩
    obtain ⟨z, zH, e⟩ := Fb.surjOn yU
    have zh : pt z ∈ closure half := subset_closure ⟨z, zH, rfl⟩
    have val : F (pt z) = pt y := by
      obtain ⟨u, -, hu⟩ : F (pt z) ∈ pt '' closure (jordanIn J) := Fim ▸ mem_image_of_mem F zh
      have : localCoord F z = u := by
        change (F (pt z)).elim 0 id = u
        rw [← hu]
        rfl
      rw [← hu, ← this, e]
    refine ⟨z, ⟨zH, ?_⟩, e⟩
    by_contra far
    have : pt z ∈ M := by
      refine ⟨zh, ?_⟩
      rintro ⟨v, hv, ev⟩
      exact far (OnePoint.coe_injective ev ▸ hv)
    exact δsub yb ⟨pt z, this, val⟩
  obtain ⟨z, hz, ez⟩ := back y hy
  obtain ⟨z', hz', ez'⟩ := back y' hy'
  have conv : Convex ℝ ({z : ℂ | 0 < z.im} ∩ ball 0 ρ) :=
    (convex_halfSpace_im_gt 0).inter (convex_ball _ _)
  have j := (conv.isPathConnected ⟨z, hz⟩).joinedIn z hz z' hz'
  have j' := j.map (f := localCoord F)
    (Fd.continuousOn.mono (inter_subset_left : _ ⊆ {z : ℂ | 0 < z.im}))
  rw [ez, ez'] at j'
  refine j'.mono ?_
  rintro _ ⟨v, hv, rfl⟩
  refine ⟨Fb.mapsTo hv.1, ?_⟩
  have vh : pt v ∈ closure half := subset_closure ⟨v, hv.1, rfl⟩
  obtain ⟨u, hu, e⟩ := Nsub ⟨ρsub hv.2, vh⟩
  have : localCoord F v = u := by
    change (F (pt v)).elim 0 id = u
    rw [← e]
    rfl
  rw [this]
  exact hu

theorem preconnected_punctured {V : Set ℂ} (hV : IsOpen V) (hc : IsPreconnected V) (v : ℂ) :
    IsPreconnected (V \ {v}) := by
  by_cases hv : v ∈ V
  swap
  · rwa [sdiff_singleton_eq_self hv]
  obtain ⟨ε, ε0, sub⟩ := Metric.isOpen_iff.1 hV v hv
  set P : Set ℂ := ball v ε \ {v} with hP
  have Pc : IsPreconnected P := by
    have e : P = (fun p : ℝ × ℝ => v + p.1 * Complex.exp (p.2 * Complex.I)) '' (Ioo 0 ε ×ˢ univ) := by
      ext z
      constructor
      · rintro ⟨zb, zv⟩
        refine ⟨(‖z - v‖, (z - v).arg), ⟨⟨?_, ?_⟩, trivial⟩, ?_⟩
        · exact norm_pos_iff.2 (sub_ne_zero.2 zv)
        · simpa [dist_eq_norm] using zb
        · simp only [Complex.norm_mul_exp_arg_mul_I]
          ring
      · rintro ⟨⟨a, b⟩, ⟨ha, -⟩, rfl⟩
        have n : ‖(a : ℂ) * Complex.exp (b * Complex.I)‖ = a := by
          rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
            Real.norm_of_nonneg ha.1.le]
        refine ⟨?_, ?_⟩
        · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, n]
          exact ha.2
        · intro h
          have : (a : ℂ) * Complex.exp (b * Complex.I) = 0 := by
            simpa using h
          rw [this, norm_zero] at n
          exact ha.1.ne n
    rw [e]
    exact (isPreconnected_Ioo.prod isPreconnected_univ).image _ (by fun_prop)
  have PV : P ⊆ V \ {v} := sdiff_subset_sdiff_left sub
  intro U1 U2 o1 o2 cov n1 n2
  by_contra dis
  rw [not_nonempty_iff_eq_empty] at dis
  have key : ∀ U1 U2 : Set ℂ, IsOpen U1 → IsOpen U2 → V \ {v} ⊆ U1 ∪ U2 → (V \ {v}) ∩ (U1 ∩ U2) = ∅ →
      P ⊆ U1 → ((V \ {v}) ∩ U2).Nonempty → False := by
    intro U1 U2 o1 o2 cov dis PU n2
    obtain ⟨x, hx, x2⟩ := n2
    obtain ⟨y, yP⟩ : P.Nonempty := by
      refine ⟨v + (ε / 2 : ℝ), ?_, ?_⟩
      · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
          Real.norm_of_nonneg (by linarith)]
        linarith
      · simp [ε0.ne']
    have W := hc ((U1 \ {v}) ∪ ball v ε) (U2 \ {v})
      ((o1.sdiff isClosed_singleton).union isOpen_ball) (o2.sdiff isClosed_singleton)
    have h := W (fun z hz => ?_) ⟨y, (PV yP).1, Or.inr yP.1⟩ ⟨x, hx.1, x2, hx.2⟩
    · obtain ⟨z, zV, z1, z2⟩ := h
      have z12 : z ∈ U1 := by
        rcases z1 with z1 | z1
        · exact z1.1
        · exact PU ⟨z1, z2.2⟩
      exact eq_empty_iff_forall_notMem.1 dis z ⟨⟨zV, z2.2⟩, z12, z2.1⟩
    · by_cases zv : z = v
      · exact Or.inl (Or.inr (zv ▸ mem_ball_self ε0))
      · rcases cov ⟨hz, zv⟩ with h | h
        · exact Or.inl (Or.inl ⟨h, zv⟩)
        · exact Or.inr ⟨h, zv⟩
  have dP : P ∩ (U1 ∩ U2) = ∅ :=
    subset_empty_iff.1 (dis ▸ inter_subset_inter_left _ PV)
  by_cases h1 : (P ∩ U1).Nonempty
  · by_cases h2 : (P ∩ U2).Nonempty
    · have := Pc U1 U2 o1 o2 (PV.trans cov) h1 h2
      rw [dP] at this
      exact not_nonempty_empty this
    · exact key U1 U2 o1 o2 cov dis (fun z zP => (cov (PV zP)).resolve_right
        fun h => h2 ⟨z, zP, h⟩) n2
  · exact key U2 U1 o2 o1 (union_comm U1 U2 ▸ cov) (inter_comm U1 U2 ▸ dis)
      (fun z zP => (cov (PV zP)).resolve_left fun h => h1 ⟨z, zP, h⟩) n1

/-- A preconnected unbounded set off the curve misses the inside. -/
theorem unbounded_disjoint {J S : Set ℂ} (hc : IsPreconnected S) (sub : S ⊆ Jᶜ)
    (ub : ¬ IsBounded S) : Disjoint S (jordanIn J) :=
  disjoint_left.2 fun z zS zI => ub (zI.2.subset (hc.subset_connectedComponentIn zS sub))

/-- A preconnected set off the curve that meets the inside is inside. -/
theorem subset_inside {J S : Set ℂ} (hc : IsPreconnected S) (sub : S ⊆ Jᶜ)
    (meet : (S ∩ jordanIn J).Nonempty) : S ⊆ jordanIn J := by
  obtain ⟨z, zS, zI⟩ := meet
  intro y yS
  refine ⟨sub yS, ?_⟩
  have h := hc.subset_connectedComponentIn zS sub
  rw [← connectedComponentIn_eq (h yS)]
  exact zI.2

theorem unbounded_subset_outside {J S : Set ℂ} (hc : IsPreconnected S) (sub : S ⊆ Jᶜ)
    (meet : (S ∩ jordanOut J).Nonempty) : S ⊆ jordanOut J := by
  obtain ⟨z, zS, zI⟩ := meet
  intro y yS
  refine ⟨sub yS, ?_⟩
  have h := hc.subset_connectedComponentIn zS sub
  rw [← connectedComponentIn_eq (h yS)]
  exact zI.2

theorem jordan_out_joined {J : Set ℂ} (hJ : IsJordanCurve J) {w : ℂ} (hw : w ∈ J) {r : ℝ}
    (hr : 0 < r) : ∃ δ > 0, ∀ y ∈ jordanOut J ∩ ball w δ, ∀ y' ∈ jordanOut J ∩ ball w δ,
      JoinedIn (jordanOut J ∩ ball w r) y y' := by
  obtain ⟨Vo, Vc, Vb, ⟨v, hv⟩, Wo, Wc, Wu, -, -⟩ := JordanSides hJ
  have vJ : v ∉ J := hv.1
  set ι : ℂ → ℂ := fun z => v + (z - v)⁻¹ with hι
  have inv : ∀ z, ι (ι z) = z := fun z => by simp [hι]
  have ii : Injective ι := LeftInverse.injective inv
  have ιv : ι v = v := by simp [hι]
  have ιc : ContinuousOn ι {v}ᶜ := fun z hz =>
    (continuousAt_const.add ((continuousAt_id.sub continuousAt_const).inv₀
      (sub_ne_zero.2 hz))).continuousWithinAt
  set J' := ι '' J with hJ'
  have Jv : J ⊆ {v}ᶜ := fun z hz h => vJ (h ▸ hz)
  have J'j : IsJordanCurve J' := by
    obtain ⟨γ, γc, γi, e⟩ := hJ
    refine ⟨ι ∘ γ, ιc.comp γc fun z hz => Jv (e ▸ mem_image_of_mem γ hz),
      ii.comp_injOn γi, ?_⟩
    rw [image_comp, e]
  have compl : ∀ z, ι z ∈ J'ᶜ ↔ z ∈ Jᶜ := fun z => by
    rw [mem_compl_iff, mem_compl_iff, hJ', ii.mem_set_image]
  obtain ⟨Vo', Vc', -, Vne', -, -, Wu', -, -⟩ := JordanSides J'j
  have vJ' : v ∉ J' := by
    have h := (compl v).2 vJ
    rwa [ιv] at h
  have A : ∀ z ∈ jordanIn J \ {v}, ι z ∈ jordanOut J' := by
    obtain ⟨ε, ε0, sub⟩ := Metric.isOpen_iff.1 Vo v hv
    obtain ⟨ζ, ζo, far⟩ : ∃ ζ ∈ jordanOut J', ζ ∉ closedBall v (1 / ε) := by
      by_contra h
      push Not at h
      exact Wu' (isBounded_closedBall.subset h)
    rw [mem_closedBall, not_le, dist_eq_norm] at far
    have pos : 0 < ‖ζ - v‖ := lt_trans (one_div_pos.2 ε0) far
    have zb : ι ζ ∈ ball v ε := by
      rw [mem_ball, dist_eq_norm]
      simp only [hι, add_sub_cancel_left, norm_inv]
      rw [inv_lt_comm₀ pos ε0, inv_eq_one_div]
      exact far
    have zv : ι ζ ≠ v := by
      intro h
      have : ζ = v := by
        rw [← inv ζ, h, ιv]
      rw [this, sub_self, norm_zero] at pos
      exact lt_irrefl _ pos
    have pc := (preconnected_punctured Vo Vc v).image ι (ιc.mono fun z hz => hz.2)
    have off : ι '' (jordanIn J \ {v}) ⊆ J'ᶜ := by
      rintro _ ⟨z, hz, rfl⟩
      exact (compl z).2 hz.1.1
    have h := unbounded_subset_outside pc off ⟨ζ, ⟨ι ζ, ⟨sub zb, zv⟩, inv ζ⟩, ζo⟩
    exact fun z hz => h (mem_image_of_mem ι hz)
  have B : jordanIn J' ⊆ ι '' jordanOut J ∪ {v} := by
    intro y hy
    by_cases yv : y = v
    · exact Or.inr yv
    refine Or.inl ⟨ι y, ?_, inv y⟩
    have yJ : ι y ∈ Jᶜ := (compl (ι y)).1 (by rw [inv]; exact hy.1)
    refine ⟨yJ, fun bdd => ?_⟩
    have yI : ι y ∈ jordanIn J \ {v} := ⟨⟨yJ, bdd⟩, fun h => yv (by
      rw [← inv y, show ι y = v from h, ιv])⟩
    have out := A _ yI
    rw [inv] at out
    exact out.2 hy.2
  have C : ι '' jordanOut J ⊆ jordanIn J' := by
    have pc := Wc.image ι (ιc.mono fun z hz (h : z = v) => by
      subst h
      exact Wu (by exfalso; exact hz.2 hv.2))
    have off : ι '' jordanOut J ⊆ J'ᶜ := by
      rintro _ ⟨z, hz, rfl⟩
      exact (compl z).2 hz.1
    refine subset_inside pc off ?_
    obtain ⟨y, hy⟩ := Vne'
    obtain ⟨ε, ε0, sub⟩ := Metric.isOpen_iff.1 Vo' y hy
    obtain ⟨y', y'b, y'v⟩ : ∃ y' ∈ ball y ε, y' ≠ v := by
      by_cases yv : y = v
      · refine ⟨y + (ε / 2 : ℝ), ?_, ?_⟩
        · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
            Real.norm_of_nonneg (by linarith)]
          linarith
        · rw [yv]
          simp [ε0.ne']
      · exact ⟨y, mem_ball_self ε0, yv⟩
    exact ⟨y', (B (sub y'b)).resolve_right y'v, sub y'b⟩
  have vW : ∀ z ∈ jordanOut J, z ≠ v := fun z hz h => hz.2 (h ▸ hv.2)
  have wv : w ≠ v := fun h => vJ (h ▸ hw)
  have ιw : ι w ∈ J' := mem_image_of_mem ι hw
  have cw : ContinuousAt ι w :=
    ιc.continuousAt (isOpen_compl_singleton.mem_nhds wv)
  have ιwv : ι w ≠ v := fun h => wv (by rw [← inv w, h, ιv])
  have cιw : ContinuousAt ι (ι w) :=
    ιc.continuousAt (isOpen_compl_singleton.mem_nhds ιwv)
  obtain ⟨r1, r10, h1⟩ := Metric.continuousAt_iff.1 cιw r hr
  set r' := min r1 (dist (ι w) v) with hr'
  have r'0 : 0 < r' := lt_min r10 (dist_pos.2 ιwv)
  obtain ⟨δ', δ'0, join⟩ := jordan_in_joined J'j ιw r'0
  obtain ⟨δ, δ0, h2⟩ := Metric.continuousAt_iff.1 cw δ' δ'0
  refine ⟨δ, δ0, fun y hy y' hy' => ?_⟩
  have into : ∀ y ∈ jordanOut J ∩ ball w δ, ι y ∈ jordanIn J' ∩ ball (ι w) δ' :=
    fun y hy => ⟨C (mem_image_of_mem ι hy.1), h2 hy.2⟩
  have j := join _ (into y hy) _ (into y' hy')
  have off : jordanIn J' ∩ ball (ι w) r' ⊆ {v}ᶜ := by
    rintro z ⟨-, zb⟩ (h : z = v)
    rw [mem_ball, h, dist_comm] at zb
    exact absurd zb (not_lt.2 (min_le_right _ _))
  have j' := j.map (f := ι) (ιc.mono off)
  rw [inv, inv] at j'
  refine j'.mono ?_
  rintro _ ⟨z, hz, rfl⟩
  refine ⟨?_, ?_⟩
  · rcases B hz.1 with ⟨u, hu, rfl⟩ | h
    · rwa [inv]
    · exact absurd h (off hz)
  · have := h1 (lt_of_lt_of_le hz.2 (min_le_left _ _))
    rwa [inv] at this

/-- Near a point where the curve runs along the line `L`, the side `A` of the line is inside. -/
theorem side_in {J A B L : Set ℂ} (hJ : IsJordanCurve J) (Ao : IsOpen A) (Bo : IsOpen B)
    (dis : Disjoint A B) (cov : A ∪ B = Lᶜ) (hV : jordanIn J ⊆ A) {w : ℂ} (hw : w ∈ J)
    (hwB : w ∈ closure B) {r : ℝ} (hr : 0 < r) (hl : ∀ z ∈ ball w r, z ∈ J ↔ z ∈ L) :
    ∃ δ > 0, ball w δ ∩ A ⊆ jordanIn J := by
  obtain ⟨δ, δ0, join⟩ := jordan_out_joined hJ hw hr
  refine ⟨min δ r, lt_min δ0 hr, fun y hy => ?_⟩
  by_contra out
  have nL : ∀ z, z ∈ A ∨ z ∈ B → z ∉ L := fun z h => by
    have : z ∈ A ∪ B := h
    rwa [cov] at this
  have yb : y ∈ ball w r := ball_subset_ball (min_le_right _ _) hy.1
  have yJ : y ∉ J := fun h => nL y (Or.inl hy.2) ((hl y yb).1 h)
  have yW : y ∈ jordanOut J := ⟨yJ, fun b => out ⟨yJ, b⟩⟩
  obtain ⟨y', y'b, y'B⟩ := mem_closure_iff_nhds.1 hwB (ball w (min δ r))
    (ball_mem_nhds _ (lt_min δ0 hr))
    |>.imp fun z h => (h : z ∈ ball w (min δ r) ∩ B)
  have y'r : y' ∈ ball w r := ball_subset_ball (min_le_right _ _) y'b
  have y'J : y' ∉ J := fun h => nL y' (Or.inr y'B) ((hl y' y'r).1 h)
  have y'W : y' ∈ jordanOut J :=
    ⟨y'J, fun b => disjoint_left.1 dis (hV ⟨y'J, b⟩) y'B⟩
  obtain ⟨p, hp⟩ := join y ⟨yW, ball_subset_ball (min_le_left _ _) hy.1⟩ y'
    ⟨y'W, ball_subset_ball (min_le_left _ _) y'b⟩
  have sub : range p ⊆ A ∪ B := by
    rintro _ ⟨t, rfl⟩
    rw [cov]
    exact fun h => (hp t).1.1 ((hl _ (hp t).2).2 h)
  have := (isPreconnected_range p.continuous).subset_left_of_subset_union Ao Bo dis sub
    ⟨y, ⟨0, p.source⟩, hy.2⟩
  exact disjoint_left.1 dis (this ⟨1, p.target⟩) y'B

/-! ### Proper lines -/

variable {f g β γ χ : ℝ → ℂ}

theorem isClosedMap_of (hf : ProperLine f) : IsClosedMap f := by
  refine (isProperMap_iff_tendsto_cocompact.2 ⟨hf.cont, ?_⟩).isClosedMap
  refine tendsto_cocompact_of_tendsto_dist_comp_atTop (0 : ℂ) ?_
  rw [cocompact_eq_atBot_atTop]
  have le : ∀ t, |(f t).re| ≤ dist (f t) 0 := fun t => by
    rw [dist_zero_right]
    exact Complex.abs_re_le_norm _
  refine tendsto_sup.2 ⟨?_, ?_⟩
  · exact tendsto_atTop_mono le (tendsto_abs_atBot_atTop.comp hf.lo)
  · exact tendsto_atTop_mono le (tendsto_abs_atTop_atTop.comp hf.hi)

theorem unbounded_below (hf : ProperLine f) (a : ℝ) : ¬ IsBounded (f '' Iio a) := by
  intro h
  obtain ⟨R, hR⟩ := h.subset_closedBall 0
  obtain ⟨t, t1, t2⟩ := ((hf.lo.eventually_lt_atBot (-R)).and (eventually_lt_atBot a)).exists
  have := hR (mem_image_of_mem f t2)
  rw [mem_closedBall, dist_zero_right] at this
  have h2 := (abs_le.1 ((Complex.abs_re_le_norm (f t)).trans this)).1
  exact absurd t1 (not_lt.2 h2)

theorem unbounded_above (hf : ProperLine f) (a : ℝ) : ¬ IsBounded (f '' Ioi a) := by
  intro h
  obtain ⟨R, hR⟩ := h.subset_closedBall 0
  obtain ⟨t, t1, t2⟩ := ((hf.hi.eventually_gt_atTop R).and (eventually_gt_atTop a)).exists
  have := hR (mem_image_of_mem f t2)
  rw [mem_closedBall, dist_zero_right] at this
  have h2 := (abs_le.1 ((Complex.abs_re_le_norm (f t)).trans this)).2
  exact absurd t1 (not_lt.2 h2)

theorem mem_up_of_closure (hf : ProperLine f) {z : ℂ} (h : z ∈ closure (upSet f))
    (n : z ∉ range f) : z ∈ upSet f := by
  obtain ⟨-, Do, dis, cov, -, -, -, -⟩ := hf.sides
  rcases (show z ∈ upSet f ∪ downSet f by rw [cov]; exact n) with h' | h'
  · exact h'
  · obtain ⟨y, yD, yU⟩ := mem_closure_iff.1 h _ Do h'
    exact absurd yD (disjoint_left.1 dis yU)

theorem mem_range_of_closures (hf : ProperLine f) {z : ℂ} (u : z ∈ closure (upSet f))
    (d : z ∈ closure (downSet f)) : z ∈ range f := by
  by_contra n
  obtain ⟨Uo, -, dis, -, -, -, -, -⟩ := hf.sides
  obtain ⟨y, yU, yD⟩ := mem_closure_iff.1 d _ Uo (mem_up_of_closure hf u n)
  exact disjoint_left.1 dis yU yD

theorem order_iff (hf : ProperLine f) (hg : ProperLine g) (h : Below f g) {x y x' y' : ℝ}
    (h1 : f x = g x') (h2 : f y = g y') : x < y ↔ x' < y' := by
  refine ⟨N77_2Fin.contact_order hf hg h h1 h2, fun lt => ?_⟩
  rcases lt_trichotomy x y with c | c | c
  · exact c
  · subst c
    exact absurd (hg.inj (h1.symm.trans h2)) lt.ne
  · exact absurd (N77_2Fin.contact_order hf hg h h2 h1 c) lt.asymm

/-! ### The pocket between two consecutive contacts -/

/-- Two consecutive contacts of a line `β` with a line `γ` above it. -/
structure Lens (β γ : ℝ → ℂ) (s1 s2 r1 r2 : ℝ) : Prop where
  low : ProperLine β
  high : ProperLine γ
  below : Below β γ
  fst : β s1 = γ r1
  snd : β s2 = γ r2
  lt : s1 < s2
  none : ∀ s ∈ Ioo s1 s2, β s ∉ range γ

def rim (β γ : ℝ → ℂ) (s1 s2 r1 r2 : ℝ) : Set ℂ := β '' Icc s1 s2 ∪ γ '' Icc r1 r2

namespace Lens

variable {s1 s2 r1 r2 : ℝ}

theorem lt' (L : Lens β γ s1 s2 r1 r2) : r1 < r2 :=
  (order_iff L.low L.high L.below L.fst L.snd).1 L.lt

/-- A contact inside one of the two arcs is one of the two ends. -/
theorem ends (L : Lens β γ s1 s2 r1 r2) {s r : ℝ} (e : β s = γ r)
    (h : s ∈ Icc s1 s2 ∨ r ∈ Icc r1 r2) : (s = s1 ∧ r = r1) ∨ (s = s2 ∧ r = r2) := by
  have a := order_iff L.low L.high L.below e L.fst
  have b := order_iff L.low L.high L.below L.snd e
  have hs : s ∈ Icc s1 s2 := by
    rcases h with h | h
    · exact h
    · exact ⟨not_lt.1 fun c => absurd (a.1 c) (not_lt.2 h.1),
        not_lt.1 fun c => absurd (b.1 c) (not_lt.2 h.2)⟩
  rcases eq_or_lt_of_le hs.1 with c | c
  · left
    refine ⟨c.symm, L.high.inj ?_⟩
    rw [← e, ← c, L.fst]
  rcases eq_or_lt_of_le hs.2 with d | d
  · right
    refine ⟨d, L.high.inj ?_⟩
    rw [← e, d, L.snd]
  exact absurd ⟨r, e.symm⟩ (L.none s ⟨c, d⟩)

theorem jordan (L : Lens β γ s1 s2 r1 r2) : IsJordanCurve (rim β γ s1 s2 r1 r2) := by
  have hs := L.lt
  have hr := L.lt'
  set F : ℝ → ℂ := fun t => if t ≤ 1 then β (s1 + t * (s2 - s1)) else γ (r2 - (t - 1) * (r2 - r1))
    with hF
  have Fc : Continuous F := by
    have := L.low.cont
    have := L.high.cont
    refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const ?_
    intro t ht
    have : t = 1 := ht
    subst this
    simpa using L.snd
  have ends : F 0 = F (0 + 2) := by
    have a : F 0 = β s1 := by simp [hF]
    have b : F (0 + 2) = γ r1 := by
      rw [zero_add]
      simp only [hF, if_neg (show ¬ (2 : ℝ) ≤ 1 by norm_num)]
      congr 1
      ring
    rw [a, b, L.fst]
  have m1 : ∀ t ∈ Icc (0 : ℝ) 1, s1 + t * (s2 - s1) ∈ Icc s1 s2 := fun t ht =>
    ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  have m2 : ∀ t ∈ Ioo (1 : ℝ) 2, r2 - (t - 1) * (r2 - r1) ∈ Ioo r1 r2 := fun t ht =>
    ⟨by nlinarith [ht.2], by nlinarith [ht.1]⟩
  have cross : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Ioo (1 : ℝ) 2,
      β (s1 + a * (s2 - s1)) ≠ γ (r2 - (b - 1) * (r2 - r1)) := by
    intro a ha b hb e
    have m := m2 b hb
    rcases L.ends e (Or.inl (m1 a ha)) with ⟨-, h⟩ | ⟨-, h⟩
    · exact m.1.ne' h
    · exact m.2.ne h
  have inj : InjOn F (Ico 0 2) := by
    intro a ha b hb e
    simp only [hF] at e
    split_ifs at e with h1 h2 h2
    · have := L.low.inj e
      exact mul_right_cancel₀ (sub_pos.2 hs).ne' (by linarith)
    · exact absurd e (cross a ⟨ha.1, h1⟩ b ⟨not_le.1 h2, hb.2⟩)
    · exact absurd e.symm (cross b ⟨hb.1, h2⟩ a ⟨not_le.1 h1, ha.2⟩)
    · have := L.high.inj e
      have : (a - 1) * (r2 - r1) = (b - 1) * (r2 - r1) := by linarith
      have := mul_right_cancel₀ (sub_pos.2 hr).ne' this
      linarith
  have img : F '' Ico 0 2 = rim β γ s1 s2 r1 r2 := by
    apply Subset.antisymm
    · rintro _ ⟨t, ht, rfl⟩
      simp only [hF]
      split_ifs with h
      · exact Or.inl (mem_image_of_mem β (m1 t ⟨ht.1, h⟩))
      · exact Or.inr (mem_image_of_mem γ (Ioo_subset_Icc_self (m2 t ⟨not_le.1 h, ht.2⟩)))
    · have left : β '' Icc s1 s2 ⊆ F '' Ico 0 2 := by
        rintro _ ⟨s, ⟨a, b⟩, rfl⟩
        have d : 0 < s2 - s1 := sub_pos.2 hs
        have h1 : (s - s1) / (s2 - s1) ≤ 1 := by
          rw [div_le_one d]
          linarith
        refine ⟨(s - s1) / (s2 - s1), ⟨div_nonneg (by linarith) d.le, by linarith⟩, ?_⟩
        simp only [hF, if_pos h1]
        rw [div_mul_cancel₀ _ d.ne']
        congr 1
        ring
      rintro z (h | ⟨r, ⟨a, b⟩, rfl⟩)
      · exact left h
      rcases eq_or_lt_of_le a with c | c
      · rw [← c, ← L.fst]
        exact left (mem_image_of_mem β (left_mem_Icc.2 hs.le))
      rcases eq_or_lt_of_le b with c' | c'
      · rw [c', ← L.snd]
        exact left (mem_image_of_mem β (right_mem_Icc.2 hs.le))
      have d : 0 < r2 - r1 := sub_pos.2 hr
      have h0 : 0 < (r2 - r) / (r2 - r1) := div_pos (by linarith) d
      have h1 : (r2 - r) / (r2 - r1) < 1 := by
        rw [div_lt_one d]
        linarith
      refine ⟨1 + (r2 - r) / (r2 - r1), ⟨by linarith, by linarith⟩, ?_⟩
      simp only [hF, if_neg (show ¬ 1 + (r2 - r) / (r2 - r1) ≤ 1 by linarith)]
      rw [add_sub_cancel_left, div_mul_cancel₀ _ d.ne']
      congr 1
      ring
  haveI : Fact (0 < (2 : ℝ)) := ⟨two_pos⟩
  set e := AddCircle.homeomorphCircle (T := (2 : ℝ)) two_ne_zero with he
  set G : AddCircle (2 : ℝ) → ℂ := AddCircle.liftIco 2 0 F with hG
  have Gc : Continuous G := AddCircle.liftIco_continuous ends Fc.continuousOn
  have Gv : ∀ x, G x = F (AddCircle.equivIco 2 0 x) := fun x => rfl
  have mem2 : ∀ x : AddCircle (2 : ℝ), (AddCircle.equivIco 2 0 x : ℝ) ∈ Ico (0 : ℝ) 2 := fun x => by
    have := (AddCircle.equivIco 2 0 x).2
    exact ⟨this.1, this.2.trans_eq (zero_add _)⟩
  have Gi : Injective G := by
    intro x y h
    rw [Gv, Gv] at h
    exact (AddCircle.equivIco 2 0).injective (Subtype.ext (inj (mem2 x) (mem2 y) h))
  have Gr : range G = rim β γ s1 s2 r1 r2 := by
    rw [← img]
    apply Subset.antisymm
    · rintro _ ⟨x, rfl⟩
      exact ⟨_, mem2 x, (Gv x).symm⟩
    · rintro _ ⟨t, ht, rfl⟩
      have ht' : t ∈ Ico (0 : ℝ) (0 + 2) := by rwa [zero_add]
      exact ⟨(AddCircle.equivIco 2 0).symm ⟨t, ht'⟩, by rw [Gv, Equiv.apply_symm_apply]⟩
  classical
  set H : ℂ → ℂ := fun z => if h : z ∈ sphere (0 : ℂ) 1 then G (e.symm ⟨z, h⟩) else 0 with hH
  have Hv : ∀ z : Circle, H z = G (e.symm z) := fun z => by
    have h : (z : ℂ) ∈ sphere (0 : ℂ) 1 := z.2
    simp only [hH, dite_eq_left h]
    rfl
  refine ⟨H, ?_, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have : (sphere (0 : ℂ) 1).domRestrict H = fun z => G (e.symm ⟨z.1, z.2⟩) := by
      funext z
      exact Hv ⟨z.1, z.2⟩
    rw [this]
    exact Gc.comp (e.symm.continuous.comp (continuous_subtype_val.subtype_mk _))
  · intro a ha b hb h
    have va : H a = G (e.symm ⟨a, ha⟩) := Hv ⟨a, ha⟩
    have vb : H b = G (e.symm ⟨b, hb⟩) := Hv ⟨b, hb⟩
    exact congrArg Subtype.val (e.symm.injective (Gi (va.symm.trans (h.trans vb))))
  · rw [← Gr]
    apply Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨_, (Hv ⟨z, hz⟩).symm⟩
    · rintro _ ⟨x, rfl⟩
      refine ⟨(e x : ℂ), (e x).2, ?_⟩
      rw [Hv, e.symm_apply_apply]

/-- The inside of the lens. -/
def body (β γ : ℝ → ℂ) (s1 s2 r1 r2 : ℝ) : Set ℂ := jordanIn (rim β γ s1 s2 r1 r2)

theorem off_low (L : Lens β γ s1 s2 r1 r2) : Disjoint (range β) (body β γ s1 s2 r1 r2) := by
  have A : β '' Iio s1 ⊆ (rim β γ s1 s2 r1 r2)ᶜ := by
    rintro _ ⟨s, hs, rfl⟩ (⟨s', hs', e⟩ | ⟨r, hr, e⟩)
    · exact absurd (L.low.inj e ▸ hs'.1) (not_le.2 hs)
    · rcases L.ends e.symm (Or.inr hr) with ⟨h, -⟩ | ⟨h, -⟩
      · exact absurd h (ne_of_lt hs)
      · exact absurd h (ne_of_lt (lt_trans hs L.lt))
  have B : β '' Ioi s2 ⊆ (rim β γ s1 s2 r1 r2)ᶜ := by
    rintro _ ⟨s, hs, rfl⟩ (⟨s', hs', e⟩ | ⟨r, hr, e⟩)
    · exact absurd (L.low.inj e ▸ hs'.2) (not_le.2 hs)
    · rcases L.ends e.symm (Or.inr hr) with ⟨h, -⟩ | ⟨h, -⟩
      · exact absurd h (ne_of_gt (lt_trans L.lt hs))
      · exact absurd h (ne_of_gt hs)
  have dA := unbounded_disjoint (isPreconnected_Iio.image _ L.low.cont.continuousOn) A
    (unbounded_below L.low s1)
  have dB := unbounded_disjoint (isPreconnected_Ioi.image _ L.low.cont.continuousOn) B
    (unbounded_above L.low s2)
  rw [disjoint_left]
  rintro _ ⟨s, rfl⟩ h
  by_cases a : s < s1
  · exact disjoint_left.1 dA (mem_image_of_mem β a) h
  by_cases b : s2 < s
  · exact disjoint_left.1 dB (mem_image_of_mem β b) h
  exact h.1 (Or.inl (mem_image_of_mem β ⟨not_lt.1 a, not_lt.1 b⟩))

theorem off_high (L : Lens β γ s1 s2 r1 r2) : Disjoint (range γ) (body β γ s1 s2 r1 r2) := by
  have A : γ '' Iio r1 ⊆ (rim β γ s1 s2 r1 r2)ᶜ := by
    rintro _ ⟨r, hr, rfl⟩ (⟨s, hs, e⟩ | ⟨r', hr', e⟩)
    · rcases L.ends e (Or.inl hs) with ⟨-, h⟩ | ⟨-, h⟩
      · exact absurd h (ne_of_lt hr)
      · exact absurd h (ne_of_lt (lt_trans hr L.lt'))
    · exact absurd (L.high.inj e ▸ hr'.1) (not_le.2 hr)
  have B : γ '' Ioi r2 ⊆ (rim β γ s1 s2 r1 r2)ᶜ := by
    rintro _ ⟨r, hr, rfl⟩ (⟨s, hs, e⟩ | ⟨r', hr', e⟩)
    · rcases L.ends e (Or.inl hs) with ⟨-, h⟩ | ⟨-, h⟩
      · exact absurd h (ne_of_gt (lt_trans L.lt' hr))
      · exact absurd h (ne_of_gt hr)
    · exact absurd (L.high.inj e ▸ hr'.2) (not_le.2 hr)
  have dA := unbounded_disjoint (isPreconnected_Iio.image _ L.high.cont.continuousOn) A
    (unbounded_below L.high r1)
  have dB := unbounded_disjoint (isPreconnected_Ioi.image _ L.high.cont.continuousOn) B
    (unbounded_above L.high r2)
  rw [disjoint_left]
  rintro _ ⟨r, rfl⟩ h
  by_cases a : r < r1
  · exact disjoint_left.1 dA (mem_image_of_mem γ a) h
  by_cases b : r2 < r
  · exact disjoint_left.1 dB (mem_image_of_mem γ b) h
  exact h.1 (Or.inr (mem_image_of_mem γ ⟨not_lt.1 a, not_lt.1 b⟩))

theorem isOpen (L : Lens β γ s1 s2 r1 r2) : IsOpen (body β γ s1 s2 r1 r2) :=
  (JordanSides L.jordan).1

theorem preconnected (L : Lens β γ s1 s2 r1 r2) : IsPreconnected (body β γ s1 s2 r1 r2) :=
  (JordanSides L.jordan).2.1

theorem nonempty (L : Lens β γ s1 s2 r1 r2) : (body β γ s1 s2 r1 r2).Nonempty :=
  (JordanSides L.jordan).2.2.2.1

theorem frontier_eq (L : Lens β γ s1 s2 r1 r2) :
    frontier (body β γ s1 s2 r1 r2) = rim β γ s1 s2 r1 r2 := by
  obtain ⟨-, -, -, -, -, -, -, h, -⟩ := JordanSides L.jordan
  exact h

theorem rim_closure (L : Lens β γ s1 s2 r1 r2) :
    rim β γ s1 s2 r1 r2 ⊆ closure (body β γ s1 s2 r1 r2) := by
  rw [← L.frontier_eq]
  exact frontier_subset_closure

theorem mid_low (L : Lens β γ s1 s2 r1 r2) {s : ℝ} (hs : s ∈ Ioo s1 s2) :
    β s ∈ downSet γ ∧ β s ∈ closure (body β γ s1 s2 r1 r2) := by
  refine ⟨?_, L.rim_closure (Or.inl (mem_image_of_mem β (Ioo_subset_Icc_self hs)))⟩
  have c : β s ∈ closure (downSet γ) :=
    closure_mono L.below.1 ((ProperLine.subset_closure_sides L.low (mem_range_self s)).2)
  obtain ⟨Uo, Do, dis, cov, -, -, -, -⟩ := L.high.sides
  rcases (show β s ∈ upSet γ ∪ downSet γ by rw [cov]; exact L.none s hs) with h | h
  · obtain ⟨y, yU, yD⟩ := mem_closure_iff.1 c _ Uo h
    exact absurd yD (disjoint_left.1 dis yU)
  · exact h

theorem mid_high (L : Lens β γ s1 s2 r1 r2) {r : ℝ} (hr : r ∈ Ioo r1 r2) :
    γ r ∈ upSet β ∧ γ r ∈ closure (body β γ s1 s2 r1 r2) := by
  refine ⟨?_, L.rim_closure (Or.inr (mem_image_of_mem γ (Ioo_subset_Icc_self hr)))⟩
  refine mem_up_of_closure L.low
    (closure_mono L.below.2 ((ProperLine.subset_closure_sides L.high (mem_range_self r)).1)) ?_
  rintro ⟨s, e⟩
  rcases L.ends e (Or.inr (Ioo_subset_Icc_self hr)) with ⟨-, h⟩ | ⟨-, h⟩
  · exact hr.1.ne' h
  · exact hr.2.ne h

theorem above_low (L : Lens β γ s1 s2 r1 r2) : body β γ s1 s2 r1 r2 ⊆ upSet β := by
  obtain ⟨Uo, Do, dis, cov, -, -, -, -⟩ := L.low.sides
  have mid : (r1 + r2) / 2 ∈ Ioo r1 r2 := ⟨by linarith [L.lt'], by linarith [L.lt']⟩
  refine L.preconnected.subset_left_of_subset_union Uo Do dis ?_ ?_
  · intro z hz
    rw [cov]
    exact fun h => disjoint_left.1 L.off_low h hz
  · obtain ⟨y, yU, yV⟩ := mem_closure_iff.1 (L.mid_high mid).2 _ Uo (L.mid_high mid).1
    exact ⟨y, yV, yU⟩

theorem below_high (L : Lens β γ s1 s2 r1 r2) : body β γ s1 s2 r1 r2 ⊆ downSet γ := by
  obtain ⟨Uo, Do, dis, cov, -, -, -, -⟩ := L.high.sides
  have mid : (s1 + s2) / 2 ∈ Ioo s1 s2 := ⟨by linarith [L.lt], by linarith [L.lt]⟩
  refine L.preconnected.subset_left_of_subset_union Do Uo dis.symm ?_ ?_
  · intro z hz
    rw [union_comm, cov]
    exact fun h => disjoint_left.1 L.off_high h hz
  · obtain ⟨y, yD, yV⟩ := mem_closure_iff.1 (L.mid_low mid).2 _ Do (L.mid_low mid).1
    exact ⟨y, yV, yD⟩

theorem re_le (L : Lens β γ s1 s2 r1 r2) {M : ℝ} (h : ∀ z ∈ rim β γ s1 s2 r1 r2, z.re ≤ M) :
    ∀ z ∈ closure (body β γ s1 s2 r1 r2), z.re ≤ M := by
  refine closure_minimal (fun z hz => ?_) (isClosed_le Complex.continuous_re continuous_const)
  by_contra c
  have d : Disjoint {z : ℂ | M < z.re} (jordanIn (rim β γ s1 s2 r1 r2)) := by
    refine unbounded_disjoint (convex_halfSpace_re_gt M).isPreconnected
      (fun z (hz : M < z.re) r => absurd (h z r) (not_le.2 hz)) fun b => ?_
    obtain ⟨R, hR⟩ := b.subset_closedBall 0
    have m : ((max M R + 1 : ℝ) : ℂ) ∈ {z : ℂ | M < z.re} := by
      change M < max M R + 1
      linarith [le_max_left M R]
    have := hR m
    rw [mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] at this
    linarith [le_abs_self (max M R + 1), le_max_right M R]
  exact disjoint_left.1 d (show M < z.re from not_le.1 c) hz

theorem le_re (L : Lens β γ s1 s2 r1 r2) {M : ℝ} (h : ∀ z ∈ rim β γ s1 s2 r1 r2, M ≤ z.re) :
    ∀ z ∈ closure (body β γ s1 s2 r1 r2), M ≤ z.re := by
  refine closure_minimal (fun z hz => ?_) (isClosed_le continuous_const Complex.continuous_re)
  by_contra c
  have d : Disjoint {z : ℂ | z.re < M} (jordanIn (rim β γ s1 s2 r1 r2)) := by
    refine unbounded_disjoint (convex_halfSpace_re_lt M).isPreconnected
      (fun z (hz : z.re < M) r => absurd (h z r) (not_le.2 hz)) fun b => ?_
    obtain ⟨R, hR⟩ := b.subset_closedBall 0
    have m : ((min M (-R) - 1 : ℝ) : ℂ) ∈ {z : ℂ | z.re < M} := by
      change min M (-R) - 1 < M
      linarith [min_le_left M (-R)]
    have := hR m
    rw [mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] at this
    linarith [neg_le_abs (min M (-R) - 1), min_le_right M (-R)]
  exact disjoint_left.1 d (show z.re < M from not_le.1 c) hz

/-- A line between the two lines runs through both contacts. -/
theorem on_between (L : Lens β γ s1 s2 r1 r2) (hχ : ProperLine χ) (a : Below β χ) (b : Below χ γ)
    {s r : ℝ} (e : β s = γ r) : β s ∈ range χ := by
  refine mem_range_of_closures hχ ?_ ?_
  · rw [e]
    exact closure_mono b.2 ((ProperLine.subset_closure_sides L.high (mem_range_self r)).1)
  · exact closure_mono a.1 ((ProperLine.subset_closure_sides L.low (mem_range_self s)).2)

/-- Between the two contacts every line between `β` and `γ` stays in the closure of the lens. -/
theorem stays (L : Lens β γ s1 s2 r1 r2) (hχ : ProperLine χ) (a : Below β χ) (b : Below χ γ)
    {t1 t2 : ℝ} (e1 : β s1 = χ t1) (e2 : β s2 = χ t2) :
    χ '' Icc t1 t2 ⊆ closure (body β γ s1 s2 r1 r2) := by
  have tl : t1 < t2 := (order_iff L.low hχ a e1 e2).1 L.lt
  have g1 : χ t1 = γ r1 := e1.symm.trans L.fst
  have g2 : χ t2 = γ r2 := e2.symm.trans L.snd
  have onl : ∀ t s, χ t = β s → (t1 < t ↔ s1 < s) ∧ (t < t2 ↔ s < s2) := fun t s e =>
    ⟨(order_iff L.low hχ a e1 e.symm).symm, (order_iff L.low hχ a e.symm e2).symm⟩
  have onh : ∀ t r, χ t = γ r → (t1 < t ↔ r1 < r) ∧ (t < t2 ↔ r < r2) := fun t r e =>
    ⟨order_iff hχ L.high b g1 e, order_iff hχ L.high b e g2⟩
  have Vo := L.isOpen
  set V := body β γ s1 s2 r1 r2 with hV
  have Uχ : ∀ t, χ t ∈ closure (upSet β) := fun t =>
    closure_mono a.2 ((ProperLine.subset_closure_sides hχ (mem_range_self t)).1)
  have Dχ : ∀ t, χ t ∈ closure (downSet γ) := fun t =>
    closure_mono b.1 ((ProperLine.subset_closure_sides hχ (mem_range_self t)).2)
  have step : ∀ t ∈ Ioo t1 t2, χ t ∈ closure V → ∀ᶠ u in 𝓝 t, χ u ∈ closure V := by
    intro t ht tc
    by_cases tv : χ t ∈ V
    · exact (hχ.cont.continuousAt.eventually (Vo.mem_nhds tv)).mono fun u h => subset_closure h
    have onrim : χ t ∈ rim β γ s1 s2 r1 r2 := by
      rw [← L.frontier_eq, ← hV, Vo.frontier_eq]
      exact ⟨tc, tv⟩
    have near : ∀ (A : Set ℂ), (∀ u, χ u ∈ closure A) → ∀ δ > 0, ball (χ t) δ ∩ A ⊆ V →
        ∀ᶠ u in 𝓝 t, χ u ∈ closure V := by
      intro A hA δ δ0 sub
      refine (hχ.cont.continuousAt.eventually (ball_mem_nhds _ δ0)).mono fun u h => ?_
      exact closure_mono sub (isOpen_ball.inter_closure ⟨h, hA u⟩)
    rcases onrim with ⟨s, hs, e⟩ | ⟨r, hr, e⟩
    · have o := onl t s e.symm
      have s' : s ∈ Ioo s1 s2 := ⟨o.1.1 ht.1, o.2.1 ht.2⟩
      set C : Set ℂ := β '' Iic s1 ∪ β '' Ici s2 ∪ γ '' Icc r1 r2 with hC
      have Cc : IsClosed C := ((isClosedMap_of L.low _ isClosed_Iic).union
        (isClosedMap_of L.low _ isClosed_Ici)).union
        (isCompact_Icc.image L.high.cont).isClosed
      have nC : β s ∉ C := by
        rintro ((⟨u, hu, h⟩ | ⟨u, hu, h⟩) | ⟨u, -, h⟩)
        · exact absurd (L.low.inj h ▸ hu : s ≤ s1) (not_le.2 s'.1)
        · exact absurd (L.low.inj h ▸ hu : s2 ≤ s) (not_le.2 s'.2)
        · exact L.none s s' ⟨u, h⟩
      obtain ⟨ρ, ρ0, sub⟩ := Metric.isOpen_iff.1 Cc.isOpen_compl _ nC
      obtain ⟨Uo, Do, dis, cov, -, -, -, -⟩ := L.low.sides
      have hl : ∀ z ∈ ball (β s) ρ, z ∈ rim β γ s1 s2 r1 r2 ↔ z ∈ range β := by
        intro z zb
        constructor
        · rintro (⟨u, -, rfl⟩ | h)
          · exact mem_range_self u
          · exact absurd (Or.inr h) (sub zb)
        · rintro ⟨u, rfl⟩
          refine Or.inl (mem_image_of_mem β ⟨not_lt.1 fun c => ?_, not_lt.1 fun c => ?_⟩)
          · exact sub zb (Or.inl (Or.inl (mem_image_of_mem β (show u ≤ s1 from c.le))))
          · exact sub zb (Or.inl (Or.inr (mem_image_of_mem β (show s2 ≤ u from c.le))))
      obtain ⟨δ, δ0, h⟩ := side_in L.jordan Uo Do dis cov L.above_low
        (Or.inl (mem_image_of_mem β hs)) (ProperLine.subset_closure_sides L.low (mem_range_self s)).2 ρ0 hl
      exact near _ Uχ δ δ0 (e ▸ h)
    · have o := onh t r e.symm
      have r' : r ∈ Ioo r1 r2 := ⟨o.1.1 ht.1, o.2.1 ht.2⟩
      set C : Set ℂ := γ '' Iic r1 ∪ γ '' Ici r2 ∪ β '' Icc s1 s2 with hC
      have Cc : IsClosed C := ((isClosedMap_of L.high _ isClosed_Iic).union
        (isClosedMap_of L.high _ isClosed_Ici)).union
        (isCompact_Icc.image L.low.cont).isClosed
      have nC : γ r ∉ C := by
        rintro ((⟨u, hu, h⟩ | ⟨u, hu, h⟩) | ⟨u, hu, h⟩)
        · exact absurd (L.high.inj h ▸ hu : r ≤ r1) (not_le.2 r'.1)
        · exact absurd (L.high.inj h ▸ hu : r2 ≤ r) (not_le.2 r'.2)
        · rcases L.ends h (Or.inl hu) with ⟨-, h⟩ | ⟨-, h⟩
          · exact r'.1.ne' h
          · exact r'.2.ne h
      obtain ⟨ρ, ρ0, sub⟩ := Metric.isOpen_iff.1 Cc.isOpen_compl _ nC
      obtain ⟨Uo, Do, dis, cov, -, -, -, -⟩ := L.high.sides
      have hl : ∀ z ∈ ball (γ r) ρ, z ∈ rim β γ s1 s2 r1 r2 ↔ z ∈ range γ := by
        intro z zb
        constructor
        · rintro (h | ⟨u, -, rfl⟩)
          · exact absurd (Or.inr h) (sub zb)
          · exact mem_range_self u
        · rintro ⟨u, rfl⟩
          refine Or.inr (mem_image_of_mem γ ⟨not_lt.1 fun c => ?_, not_lt.1 fun c => ?_⟩)
          · exact sub zb (Or.inl (Or.inl (mem_image_of_mem γ (show u ≤ r1 from c.le))))
          · exact sub zb (Or.inl (Or.inr (mem_image_of_mem γ (show r2 ≤ u from c.le))))
      obtain ⟨δ, δ0, h⟩ := side_in L.jordan Do Uo dis.symm (union_comm _ _ ▸ cov) L.below_high
        (Or.inr (mem_image_of_mem γ hr)) (ProperLine.subset_closure_sides L.high (mem_range_self r)).1 ρ0 hl
      exact near _ Dχ δ δ0 (e ▸ h)
  have some : ∃ t ∈ Ioo t1 t2, χ t ∈ closure V := by
    by_contra none
    push Not at none
    have off : Disjoint (range χ) V := by
      have A : χ '' Iio t1 ⊆ (rim β γ s1 s2 r1 r2)ᶜ := by
        rintro _ ⟨t, ht, rfl⟩ (⟨s, hs, e⟩ | ⟨r, hr, e⟩)
        · exact absurd ((onl t s e.symm).1.2 (lt_of_le_of_ne hs.1 fun h => by
            subst h
            exact (ne_of_lt ht) (hχ.inj (e.symm.trans e1)))) (not_lt.2 (le_of_lt ht))
        · exact absurd ((onh t r e.symm).1.2 (lt_of_le_of_ne hr.1 fun h => by
            subst h
            exact (ne_of_lt ht) (hχ.inj (e.symm.trans g1.symm)))) (not_lt.2 (le_of_lt ht))
      have B : χ '' Ioi t2 ⊆ (rim β γ s1 s2 r1 r2)ᶜ := by
        rintro _ ⟨t, ht, rfl⟩ (⟨s, hs, e⟩ | ⟨r, hr, e⟩)
        · exact absurd ((onl t s e.symm).2.2 (lt_of_le_of_ne hs.2 fun h => by
            subst h
            exact (ne_of_gt ht) (hχ.inj (e.symm.trans e2)))) (not_lt.2 (le_of_lt ht))
        · exact absurd ((onh t r e.symm).2.2 (lt_of_le_of_ne hr.2 fun h => by
            subst h
            exact (ne_of_gt ht) (hχ.inj (e.symm.trans g2.symm)))) (not_lt.2 (le_of_lt ht))
      have dA := unbounded_disjoint (isPreconnected_Iio.image _ hχ.cont.continuousOn) A
        (unbounded_below hχ t1)
      have dB := unbounded_disjoint (isPreconnected_Ioi.image _ hχ.cont.continuousOn) B
        (unbounded_above hχ t2)
      rw [disjoint_left]
      rintro _ ⟨t, rfl⟩ h
      rcases lt_trichotomy t t1 with c | c | c
      · exact disjoint_left.1 dA (mem_image_of_mem χ c) h
      · refine h.1 (Or.inl ⟨s1, left_mem_Icc.2 L.lt.le, ?_⟩)
        rw [c, e1]
      rcases lt_trichotomy t t2 with d | d | d
      · exact none t ⟨c, d⟩ (subset_closure h)
      · refine h.1 (Or.inl ⟨s2, right_mem_Icc.2 L.lt.le, ?_⟩)
        rw [d, e2]
      · exact disjoint_left.1 dB (mem_image_of_mem χ d) h
    obtain ⟨Uo, Do, dis, cov, -, -, -, -⟩ := hχ.sides
    have sub : V ⊆ upSet χ ∪ downSet χ := fun z hz => by
      rw [cov]
      exact fun h => disjoint_left.1 off h hz
    have either : V ⊆ upSet χ ∨ V ⊆ downSet χ := by
      obtain ⟨z, hz⟩ := L.nonempty
      rcases sub hz with h | h
      · exact Or.inl (L.preconnected.subset_left_of_subset_union Uo Do dis sub ⟨z, hz, h⟩)
      · exact Or.inr (L.preconnected.subset_left_of_subset_union Do Uo dis.symm
          (union_comm (upSet χ) _ ▸ sub) ⟨z, hz, h⟩)
    rcases either with h | h
    · have mid : (s1 + s2) / 2 ∈ Ioo s1 s2 := ⟨by linarith [L.lt], by linarith [L.lt]⟩
      have c := (L.mid_low mid).2
      obtain ⟨t, et⟩ := mem_range_of_closures hχ (closure_minimal (h.trans subset_closure)
        isClosed_closure c)
        (closure_mono a.1 ((ProperLine.subset_closure_sides L.low (mem_range_self _)).2))
      have o := onl t _ et
      exact none t ⟨o.1.2 mid.1, o.2.2 mid.2⟩ (et ▸ c)
    · have mid : (r1 + r2) / 2 ∈ Ioo r1 r2 := ⟨by linarith [L.lt'], by linarith [L.lt']⟩
      have c := (L.mid_high mid).2
      obtain ⟨t, et⟩ := mem_range_of_closures hχ
        (closure_mono b.2 ((ProperLine.subset_closure_sides L.high (mem_range_self _)).1))
        (closure_minimal (h.trans subset_closure) isClosed_closure c)
      have o := onh t _ et
      exact none t ⟨o.1.2 mid.1, o.2.2 mid.2⟩ (et ▸ c)
  have all : Ioo t1 t2 ⊆ interior (χ ⁻¹' closure V) := by
    have cl : IsClosed (χ ⁻¹' closure V) := isClosed_closure.preimage hχ.cont
    refine isPreconnected_Ioo.subset_left_of_subset_union isOpen_interior cl.isOpen_compl
      (disjoint_compl_right.mono_left interior_subset) (fun t ht => ?_) ?_
    · by_cases h : χ t ∈ closure V
      · exact Or.inl (mem_interior_iff_mem_nhds.2 (step t ht h))
      · exact Or.inr h
    · obtain ⟨t, ht, h⟩ := some
      exact ⟨t, ht, mem_interior_iff_mem_nhds.2 (step t ht h)⟩
  have : Icc t1 t2 ⊆ χ ⁻¹' closure V := by
    rw [← closure_Ioo tl.ne]
    exact closure_minimal (all.trans interior_subset) (isClosed_closure.preimage hχ.cont)
  exact image_subset_iff.2 this

end Lens

end IGBlueprint.Lib.N78_Pockets
