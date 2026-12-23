import IGBlueprint.Lib.N63_6FinJmp

/-!
# Node 63.6: the step of the stems

`stemStep : StemStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N63_6Fin

open IGBlueprint IGBlueprint.Lib

variable {a a' : Arrival} {E E' : SharedEnd} {O : Region}

theorem Comp.symm (h : Comp E E' O a a') : Comp E' E O a' a := by
  obtain ⟨h1, h2, h3, h4, h5, ⟨z, h6, h7, h8⟩, h9⟩ := h
  exact ⟨h2, h1, h3.symm, h4, h5, ⟨z, h6, h8, h7⟩, fun x hx h h' => (h9 x hx h' h).symm⟩

theorem real_of_fin (A : Rdy a) (hr : ∃ x : ℝ, a.stem.finish = realPt x) : a.landed := by
  obtain ⟨q, w⟩ := A.wlk
  obtain ⟨x, hx⟩ := hr
  refine ⟨w.clo, A.opn, ?_⟩
  unfold Arrival.x; rw [hx]; rfl

/-- **The end of two stems which stay inside.** -/
theorem before_of (hC : Comp E E' O a a') (hk : a'.k = a.k) (hz : a.z ∈ H) (hz' : a'.z ∈ H) (hb : a.b.valid) (A : Rdy a)
    (A' : Rdy a') (J' : Jmp a') (h : E.beforeEnd O a) :
    E'.beforeEnd O a' ∧ ∃ t : ℝ, |t| < 2 ∧ realPt t ∈ O ∧ a.stem.finish = E.place (realPt t) ∧ a'.stem.finish = E'.place (realPt t) := by
  obtain ⟨⟨hl, hx⟩, hin⟩ := h
  obtain ⟨s1, s2⟩ := stem_half hC hk hz hz' A A'
  have hin' := s2 hin
  obtain ⟨r, r'⟩ := Comp_rm hC
  obtain ⟨hE, hE', -, -, hO, -, hg⟩ := hC
  obtain ⟨G, w⟩ := exists_win hE
  obtain ⟨G', w'⟩ := exists_win hE'
  have h1 : ∀ c : Curve, c.finish ∈ c.trace := fun c => ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  obtain ⟨y, ⟨hyO, u, hu, rfl⟩, hy⟩ := hin (h1 _)
  obtain ⟨y', ⟨hyO', hyb'⟩, hy'⟩ := hin' (h1 _)
  have hub : u ∈ ball (0:ℂ) 2 := by
    obtain ⟨u', hu', e⟩ := hO ⟨subset_closure hyO, base_sub ⟨u, hu, rfl⟩⟩
    rwa [← OnePoint.coe_injective e]
  have hu0 : 0 ≤ u.im := (N27_6Fin.clHalf_sub hu).1
  -- the common point
  have e1 : y' = pt u := by
    rw [r.stop_in hin, r'.stop_in hin'] at s1
    have h2 := congrArg Curve.finish s1
    rw [finish_mapK' (r.inv_cont.mono (hin.trans Rm.sub_img)), finish_mapK' (r'.inv_cont.mono (hin'.trans Rm.sub_img)), ← hy, ← hy',
      r'.inv_place hyb'] at h2
    exact h2.symm.trans (r.inv_place ⟨u, hu, rfl⟩)
  subst e1
  have hui : u.im = 0 := by
    by_contra hn
    exact A.fin (hy ▸ (place_half w hu0 hub).2 (lt_of_le_of_ne hu0 (Ne.symm hn)))
  obtain ⟨t, rfl⟩ : ∃ t : ℝ, u = t := ⟨u.re, Complex.ext rfl (by simp [hui])⟩
  have ht : |t| < 2 := by rwa [mem_ball_zero_iff, Complex.norm_real] at hub
  have p1 := place_real w ht
  have p2 := place_real w' ht
  have hxt : a.x = plc E t := by unfold Arrival.x; rw [← hy]; rfl
  have hxt' : a'.x = plc E' t := by unfold Arrival.x; rw [← hy']; rfl
  have hl' : a'.landed := real_of_fin A' ⟨_, hy'.symm.trans p2.1⟩
  refine ⟨⟨⟨hl', fun hx' => ?_⟩, hin'⟩, t, ht, hyO, hy.symm, hy'.symm⟩
  -- the heights next to the end
  obtain ⟨m1, n1⟩ := plc_nhds w ht
  obtain ⟨m2, n2⟩ := plc_nhds w' ht
  have c1 : Tendsto (plc E) (𝓝[≠] t) (𝓝[≠] (plc E t)) :=
    tendsto_nhdsWithin_iff.2 ⟨(le_of_eq m1).trans' (map_mono nhdsWithin_le_nhds), n1⟩
  have c2 : Tendsto (plc E') (𝓝[≠] t) (𝓝[≠] (plc E' t)) :=
    tendsto_nhdsWithin_iff.2 ⟨(le_of_eq m2).trans' (map_mono nhdsWithin_le_nhds), n2⟩
  have hev : ∀ᶠ y : ℝ in 𝓝[≠] t, y ∈ Ioo (-2:ℝ) 2 := nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds (abs_lt.1 ht))
  rw [hxt] at hx
  have hs : E'.ori.sign * E'.ori.sign = 1 := by cases E'.ori <;> simp [Side.sign]
  set c : ℝ := E'.ori.sign * (E.ori.sign * (a.b.value (plc E t) + a.θ * chi a.k)) - a'.θ * chi a'.k with hc
  have h5 : ∀ᶠ y in 𝓝[≠] t, a'.b.value (plc E' y) = c := by
    filter_upwards [hev, c1.eventually (lvl_of hb hx), c1.eventually (ev_ne a.b.changes _), c2.eventually (ev_ne a'.b.changes _)]
      with y g1 g2 g3 g4
    have g5 : E.ori.sign * (a.b.value (plc E y) + a.θ * chi a.k) = E'.ori.sign * (a'.b.value (plc E' y) + a'.θ * chi a'.k) :=
      hg y g1 g3 g4
    rw [hc, ← g2, g5, ← mul_assoc, hs]; ring
  refine J' a'.x hx' hl'.2.2 c ?_
  unfold Lvl
  rw [hxt', eventually_nhdsWithin_iff, ← m2, eventually_map]
  rw [eventually_nhdsWithin_iff] at h5
  filter_upwards [h5] with y g1 g2
  exact g1 fun h => g2 (by rw [show y = t from h]; rfl)

theorem rays_of (hC : Comp E E' O a a') (hk : a'.k = a.k) (hz : a.z ∈ H) (hz' : a'.z ∈ H) (A : Rdy a) (A' : Rdy a') :
    raysAgree E E' O a a' := by
  intro i j X Y hX hY
  obtain ⟨s1, -⟩ := stem_half hC hk hz hz' A A'
  obtain ⟨r, r'⟩ := Comp_rm hC
  have e : ∀ {a : Arrival} {E : SharedEnd} {X : Curve}, Rdy a → a.z ∈ H → Rm E O → X.Prefix a.stem → ¬ X.trace ⊆ E.room O →
      E.stop O X = E.stop O a.stem := by
    intro a E X A hz r hp hX
    have h1 := A.cl hz
    have h2 := (N49_3Fin.trace_prefix hp).trans h1
    rw [Rm.stop_eq h2, Rm.stop_eq h1, thr_prefix hp r.closed fun h => hX ((Rm.disj_iff h2).1 h)]
  exact (e A hz r (A.geo i) hX).trans (s1.trans (e A' hz' r' (A'.geo j) hY).symm)

/-- **The step of the stems.** -/
theorem stemStep : StemStep := by
  intro Ω _ P k b b' z z' θ θ' g h hk hb hb' hz hz' hg hh
  have g1 := (ae_rdy (θ := θ) hk hb hz).and (ae_jmp (θ := θ) hk hb hz)
  have g2 := (ae_rdy (θ := θ') hk hb' hz').and (ae_jmp (θ := θ') hk hb' hz')
  rw [← hg.2] at g1
  rw [← hh.2] at g2
  filter_upwards [ae_of_ae_map hg.1 g1, ae_of_ae_map hh.1 g2] with x ⟨A, J⟩ ⟨A', J'⟩ E E' O
  intro a a' hC
  have hC' := Comp.symm hC
  have s1 := stem_half hC rfl hz hz' A A'
  have s2 := stem_half hC' rfl hz' hz A' A
  exact ⟨rays_of hC rfl hz hz' A A', ⟨fun h => (before_of hC rfl hz hz' hb A A' J' h).1, fun h => (before_of hC' rfl hz' hz hb' A' A J h).1⟩,
    fun _ _ => ⟨s1.1, s1.2, s2.2⟩⟩

end IGBlueprint.Lib.N63_6Fin
