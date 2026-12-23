import IGBlueprint.Lib.N36_2FinGap

/-!
# Node 36.2, step `GapStep`: proof

`earlier`: a mark before the target is visited at the first level at which it is separated. `outer`: if the gap is open at a level,
then the component of the target at this level contains a neighbourhood of the end of the disk of a mark shortly before.
`gapStep : GapStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N36_2Fin

open IGBlueprint IGBlueprint.Lib.N34_5Fin

local notation "I" => unitInterval

variable {k : ℝ} {u z : ℂ} {q : ℕ → ℂ} {L R : ℕ → Ray} {c : Contour} {e : Inward} {X : PlaneRay} {i m n : ℕ} {t s σ : ℝ}

/-- A point is in the interior of the visits of its component. -/
theorem visits_near (hA : c.atArea) {U : Set ℂ} (hU : IsOpen U) (h : c.η t ∈ U) : ∃ ε > 0, ∀ r, |r - t| < ε → c.η r ∈ U := by
  obtain ⟨ε, hε, h1⟩ := Metric.eventually_nhds_iff.1 (hA.1.1.continuousAt.eventually_mem (hU.mem_nhds h))
  exact ⟨ε, hε, fun r hr => h1 hr⟩

/-- **A visit between two visits of another component** is impossible. -/
theorem no_between (hS : Sites q u) (G : Geo k q L R c) {a b r : ℝ} (ha : c.η a ∈ rm c u t) (hb : c.η b ∈ rm c u t)
    (h1 : a < r) (h2 : r < b) (h4 : c.η r ∉ rm c u t) (h5 : ∀ s ≤ t, c.η s ≠ c.η r) : False := by
  have hA := contour_area G
  have h6 : c.η r ∈ (c.η '' Iic t)ᶜ := fun ⟨s, hs, e⟩ => h5 s hs e
  obtain ⟨ε, hε, h7⟩ := visits_near hA (rm_open hA (c.η r) t) (mem_connectedComponentIn h6)
  have h8 : max a (r - ε/2) < min b (r + ε/2) :=
    (max_lt h1 (by linarith)).trans (lt_min h2 (by linarith))
  have ha' := rm_self ha
  obtain ⟨x, hx1, hx2⟩ := exists_between (max_lt h1 (show r - ε/2 < r by linarith))
  obtain ⟨y, hy1, hy2⟩ := exists_between (lt_min h2 (show r < r + ε/2 by linarith))
  obtain ⟨p, p1, p2, p3⟩ := uni hS G (t := t) ⟨u, rm_sub u t ha', rfl⟩ ha hb ((le_max_left _ _).trans_lt hx1) (hx2.trans hy1)
    (hy2.trans_le (min_le_left _ _))
  have h9 : c.η p ∈ rm c (c.η r) t := h7 p (by
    have := (le_max_right a (r - ε/2)).trans_lt hx1
    have := hy2.trans_le (min_le_right _ _)
    rw [abs_lt]; constructor <;> linarith)
  have h10 : rm c u t = rm c (c.η r) t := (rm_eq p3).trans (rm_eq h9).symm
  exact h4 (h10 ▸ mem_connectedComponentIn h6)

/-- **A mark before the target is visited at the first level at which it is separated.** -/
theorem earlier (hS : Sites q u) (G : Geo k q L R c) (H : Lev c u e) (hm : c.through (q m) < c.through u) :
    (Sep e u (q m)).Nonempty ∧ sInf (Sep e u (q m)) = e.A (c.through (q m)) := by
  have h1 : e.A (c.through (q m)) ∈ Sep e u (q m) :=
    (H.sep_iff hm).2 fun h => rm_sub u _ h ⟨_, mem_Iic.2 le_rfl, (eta_iff G m _).2 rfl⟩
  obtain ⟨h2, h3⟩ := H.sep ⟨_, h1⟩
  refine ⟨⟨_, h1⟩, ?_⟩
  by_contra hne
  have h4 : sInf (Sep e u (q m)) < e.A (c.through (q m)) := lt_of_le_of_ne (not_lt.1 fun h => h3 _ h h1) hne
  obtain ⟨t, t1, t2, t3⟩ := H.top (sInf (Sep e u (q m)))
  have h5 : t < c.through (q m) := by
    by_contra hn
    have := H.mono hm t1 (not_lt.1 hn)
    linarith
  have h6 : q m ∉ rm c u t := (H.sep_iff t1).1 (t2 ▸ h2)
  set s := (t + c.through (q m))/2 with hs
  have s1 : t < s := by linarith
  have s2 : s < c.through (q m) := by linarith
  have h7 : u ∉ c.η '' Iic s := fun ⟨r, hr, h⟩ => by
    have h8 := (H.mark r).1 h
    have h9 : r ≤ s := hr
    linarith
  obtain ⟨r, r1, r2, r3⟩ := rm_enter s1 h7 (H.lvl_ne (s2.trans hm) t1 (t2 ▸ (t3 s s1 (s2.trans hm))).ne')
  refine no_between hS G r3 (b := c.through u) ?_ (r2.trans_lt s2) hm ?_ fun p hp h => ?_
  · rw [(H.mark _).2 rfl]; exact H.self t1
  · rw [(eta_iff G m _).2 rfl]; exact h6
  · rw [(eta_iff G m _).2 rfl] at h
    have := (eta_iff G m _).1 h
    linarith

/-- The flow of the mark while the gap is open. -/
theorem mark_flow (hO : separatorODE univ e.w e.v) {s : ℝ} {T : ℝ≥0} (hg : ∀ r ∈ Icc s (s+T), e.w r - e.v r ∈ Ioo 0 fullTurn) :
    ∃ δ > 0, ∀ ζ ∈ D, dist ζ (cis (e.v s)) < δ → ζ ∈ radialDomain (e.future s 0).W T := by
  set W : Angle := (e.future s 0).W with hW
  have hWe : ∀ r : ℝ, 0 ≤ r → W r.toNNReal = e.w (s+r) := fun r hr => by
    show e.w (s + (r.toNNReal : ℝ)) + ((0:ℤ):ℝ)*fullTurn = _
    rw [Real.coe_toNNReal _ hr]; simp
  have hWc : Continuous W := by
    have h1 : Continuous e.w := continuousOn_univ.1 hO.1
    show Continuous fun t : ℝ≥0 => e.w (s + (t : ℝ)) + ((0:ℤ):ℝ)*fullTurn
    fun_prop
  have hsin : ∀ r ∈ Icc (0:ℝ) T, Real.sin ((e.v (s+r) - W r.toNNReal)/2) ≠ 0 := fun r hr => by
    have h1 := hg (s+r) ⟨by linarith [hr.1], by linarith [hr.2]⟩
    rw [hWe r hr.1, show (e.v (s+r) - e.w (s+r))/2 = -((e.w (s+r) - e.v (s+r))/2) by ring, Real.sin_neg]
    have h2 : (0:ℝ) < e.w (s+r) - e.v (s+r) := h1.1
    have h3 : e.w (s+r) - e.v (s+r) < 2*π := h1.2
    exact (neg_ne_zero.2 (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne')
  have hd : ∀ r ∈ Icc (0:ℝ) T, HasDerivWithinAt (fun r => cis (e.v (s+r))) (radField W r (cis (e.v (s+r)))) (Icc 0 T) r := fun r hr => by
    refine cis_flow_hasDerivWithinAt ?_ (hsin r hr)
    have h1 := (hO.2.2 (s+r) (mem_univ _)).2 (hg (s+r) ⟨by linarith [hr.1], by linarith [hr.2]⟩)
    rw [hWe r hr.1]
    have h2 : HasDerivWithinAt (fun r : ℝ => s + r) 1 (Icc 0 T) r := ((hasDerivAt_id r).const_add s).hasDerivWithinAt
    have h3 := h1.scomp r h2 (fun _ _ => mem_univ _)
    exact h3.congr_deriv (one_smul ℝ _)
  obtain ⟨δ, hδ, h1⟩ := survive hWc hd fun r hr h => by
    rw [cis_mul_cis, ← sub_eq_add_neg] at h
    exact one_sub_cis_ne (hsin r hr) (by rw [h, sub_self])
  refine ⟨δ, hδ, fun ζ hζ h => h1 ζ hζ ?_⟩
  show dist ζ (cis (e.v (s + 0))) < δ
  rwa [add_zero]

/-- **A later level contains a neighbourhood of the end of the disk.** -/
theorem outer (H : Lev c u e) {l : Lens} (hid : e.identifies s z u l) (hσ : s < σ)
    (hg : ∀ r ∈ Icc s σ, e.w r - e.v r ∈ Ioo 0 fullTurn) :
    ∀ᶠ x in 𝓝 pole, x ∈ half → ∃ w, l.chartAt z x = pt w ∧ w - u ∈ points (e.U σ) := by
  obtain ⟨-, T, ⟨⟨hT, -, hTp⟩, -⟩, he⟩ := hid
  have h0 : ((σ - s).toNNReal : ℝ) = σ - s := Real.coe_toNNReal _ (by linarith)
  obtain ⟨δ, hδ, h1⟩ := mark_flow H.ode (s := s) (T := (σ-s).toNNReal) (by rw [h0, add_sub_cancel]; exact hg)
  have h2 : ContinuousWithinAt T (closure half) pole := hT.2 _ N1_1.pole_mem_closure_half
  have h3 : pt '' Metric.ball (cis (e.v s)) δ ∈ 𝓝 (T pole) := by
    rw [hTp]
    exact (OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball).mem_nhds ⟨_, Metric.mem_ball_self hδ, rfl⟩
  filter_upwards [eventually_nhdsWithin_iff.1 (h2 h3)] with x hx hxh
  obtain ⟨ζ, hζ, e1⟩ := hx (subset_closure hxh)
  obtain ⟨ζ', hζ', e2⟩ := hT.1.2.2.1.mapsTo hxh
  have e3 : ζ' = ζ := OnePoint.coe_injective (e2.trans e1.symm)
  subst e3
  have hdom := h1 ζ' hζ' hζ
  have h4 := radialMap_mem hdom
  have h5 := H.flow s σ hσ _ h4
  have h6 : (e.future s 0).inv (σ - s).toNNReal (radialMap (e.future s 0).W (σ - s).toNNReal ζ') = ζ' := radialInv_radialMap hdom
  rw [h6] at h5
  refine ⟨localCoord (e.f s) ζ' + u, ?_, ?_⟩
  · rw [← he hxh]
    show translate u (e.f s (T x)) = _
    rw [← e1, (chart_val (H.disk s) hζ').2]; rfl
  · rw [add_sub_cancel_right, ← h5]
    exact (chart_val (H.disk σ) h4).1

/-- **The order of two marks from the chain of one of them.** -/
theorem gapStep : GapStep := by
  intro k u q L R c e X _ hS G C m hmu
  have H := C.lev hS G
  have hA := H.area
  show c.through (q m) < c.through u ↔ (Sep e u (q m)).Nonempty ∧
    e.w (sInf (Sep e u (q m))) - e.v (sInf (Sep e u (q m))) ∈ Ioo 0 fullTurn
  constructor
  · intro hm
    obtain ⟨h1, h2⟩ := earlier hS G H hm
    refine ⟨h1, ?_⟩
    obtain ⟨l, hl, hw⟩ := lens_at hS G hm
    rw [h2]
    exact (C.ident m hm l hl (hw ▸ H.self hm)).1
  · rintro ⟨hn, hg⟩
    by_contra hlt
    have hlt : c.through u < c.through (q m) := by
      refine lt_of_le_of_ne (not_lt.1 hlt) fun h => hmu ?_
      exact ((eta_iff G m _).2 rfl).symm.trans ((H.mark _).2 h.symm)
    obtain ⟨h1, h2⟩ := H.sep hn
    set σ := sInf (Sep e u (q m)) with hσ
    obtain ⟨t, t1, t2, -⟩ := H.top σ
    have h3 : q m ∉ rm c u t := (H.sep_iff t1).1 (t2 ▸ h1)
    -- the gap is open shortly before
    have hgc : Continuous fun s => e.w s - e.v s := (continuousOn_univ.1 H.ode.1).sub (continuousOn_univ.1 H.ode.2.1)
    obtain ⟨ε, hε, h4⟩ := Metric.eventually_nhds_iff.1 (hgc.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds hg))
    obtain ⟨t', t3, t4⟩ := H.onto (σ - ε/2)
    have h5 : ∀ᶠ r in 𝓝 t', e.A r ∈ Ioo (σ - ε) σ :=
      (H.cont.continuousAt (Iio_mem_nhds t3)).eventually_mem (Ioo_mem_nhds (by rw [t4]; linarith) (by rw [t4]; linarith))
    obtain ⟨ε', hε', h6⟩ := Metric.eventually_nhds_iff.1 (h5.and (Iio_mem_nhds t3))
    obtain ⟨i, i1, i2⟩ := time_dense G (show t' - ε' < t' by linarith)
    obtain ⟨⟨i3, i4⟩, i5⟩ := h6 (y := c.through (q i)) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    have i5 : c.through (q i) < c.through u := i5
    obtain ⟨l, hl, hw⟩ := lens_at hS G i5
    have hu : u ∈ points (l.window (q i)) := hw ▸ H.self i5
    have hqm : q m ∈ points (l.window (q i)) := by
      rw [hw]
      by_contra hn
      exact h2 _ i4 ((H.sep_iff i5).2 hn)
    obtain ⟨g, K⟩ := link G hl.1
    obtain ⟨_, ⟨y, hy, rfl⟩, hyq⟩ := K.bij.surjOn (show pt (q m) ∈ vis l (q i) from ⟨_, hqm, rfl⟩)
    have hAt : At l (q i) (q m) y := ⟨hy, hyq⟩
    obtain ⟨τ, hτ, hgτ⟩ := at_time hS G hl.1 K hAt
    have hi := later hS G hl.1 hqm
    have hrun : (tvl c q i l).run τ = pt y := by
      have : (τ : ℝ) ∈ (tvl c q i l).times (pt y) := by rw [hτ]; rfl
      exact this.2
    have hrun1 : (tvl c q i l).run 1 = pole := K.finish
    have hτ1 : τ < 1 := lt_of_le_of_ne τ.2.2 fun h => by
      rw [h] at hrun
      exact OnePoint.coe_ne_infty _ (hrun.symm.trans hrun1)
    -- a late time in the component of the target
    have ho := outer H (C.ident i i5 l hl hu) i4 fun r hr => h4 (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2])
    rw [← hrun1] at ho
    obtain ⟨ε₁, hε₁, h7⟩ := Metric.eventually_nhds_iff.1 ((N36_2Fin.cont (tvl c q i l)).continuousAt.eventually ho)
    have h8 : max (τ : ℝ) (1 - ε₁) < 1 := max_lt hτ1 (by linarith)
    obtain ⟨p, p1, p2, p3⟩ := K.dns (s₁ := ⟨max τ (1 - ε₁), τ.2.1.trans (le_max_left _ _), h8.le⟩) (s₂ := 1) h8
    have p1 : max (τ : ℝ) (1 - ε₁) < p := p1
    have p2 : (p : ℝ) < 1 := p2
    obtain ⟨w, w1, w2⟩ := h7 (y := (p : ℝ)) (by
      have := (le_max_right (τ:ℝ) (1 - ε₁)).trans_lt p1
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith) p3
    rw [K.eq] at w1
    have hgp : (g p : ℝ) < 1 := lt_of_lt_of_le (K.mono (show p < 1 from p2)) (g 1).2.2
    rw [fw_lt hgp] at w1
    have w3 := OnePoint.coe_injective w1
    have w4 : w ∈ rm c u t := (H.dom t t1 w).1 (t2 ▸ w2)
    have h9 : um c (q i) (q m) < g p := by
      rw [← hgτ]; exact K.mono (show (τ:ℝ) < p from (le_max_left _ _).trans_lt p1)
    have h10 := inv_nonneg (g p).2.1 hgp
    unfold um at h9
    rw [← inv_usr hgp, usr_lt_iff (by linarith) h10] at h9
    refine no_between hS G (t := t) (a := c.through u) (b := c.through (q i) + (g p : ℝ)/(1 - g p)) (r := c.through (q m)) ?_ ?_ hlt
      (by linarith) ?_ fun p hp h => ?_
    · rw [(H.mark _).2 rfl]; exact H.self t1
    · rw [w3]; exact w4
    · rw [(eta_iff G m _).2 rfl]; exact h3
    · rw [(eta_iff G m _).2 rfl] at h
      have := (eta_iff G m _).1 h
      linarith

end IGBlueprint.Lib.N36_2Fin
