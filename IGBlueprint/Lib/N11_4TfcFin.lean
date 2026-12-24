import IGBlueprint.Lib.N11_4TfcTrn

/-! # Node 11.4, the third gate: `ChartStep`

The chart of the plane domain (`exists_cp`), followed by `turn`, with the parameters of `line_data`. The far part `Fr` of the plane lies over `off` (`Fl.fr_off`). -/

set_option autoImplicit false
open Set Filter Topology
open scoped Real

noncomputable section

namespace IGBlueprint.Lib.N11_4Tfc
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Tfa
open IGBlueprint.Lib.N11_4F (turnHomeo turn_mem_half)
open IGBlueprint.Lib.N11_4FrC (line_cl line_off pole_off on_line)

namespace Fl
variable {J : Junction} {N : Set Sph} {Q : Side → Set Sph} {ε : ℝ} {g : Side → Curve} {t8 t11 : Side → ℝ} (X : Fl J N Q ε g t8 t11)
include X

omit X in
theorem on_all (J : Junction) (g : Side → Curve) (t : Side) : ∃ s, on J g s = g t := by
  unfold on
  cases J.e
  · exact ⟨t, rfl⟩
  · exact ⟨t.opp, by cases t <;> rfl⟩

theorem k_run (s : Side) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : J.e.turn (pt (kk (cv J g) (Real.exp (20 * J.L)) s u)) = (on J g s).run u := by
  rw [Two.kk_low s hu.2, X.cv_run s hu]

theorem mem8' (s : Side) : t8 s ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self (X.mem8 s)
theorem mem11' (s : Side) : t11 s ∈ Icc (0 : ℝ) 1 := ⟨(X.mem8 s).1.le.trans (X.mem11 s).1.le, (X.mem11 s).2.le⟩

theorem first_mem (s : Side) {u : ℝ} (hu : u ∈ Icc 0 (t8 s)) : (on J g s).run u ∈ first J (on J g s) :=
  ⟨u, ⟨hu.1, hu.2.trans (X.mem8' s).2⟩, rfl, fun v hv => X.in8 s v ⟨hv.1, hv.2.trans_le hu.2⟩⟩

theorem front_mem (s : Side) {u : ℝ} (hu : u ∈ Icc (t8 s) (t11 s)) : (on J g s).run u ∈ front J (on J g s) :=
  ⟨u, ⟨(X.mem8' s).1.trans hu.1, hu.2.trans (X.mem11' s).2⟩, rfl, fun v hv => X.in11 s v ⟨hv.1, hv.2.trans_le hu.2⟩,
    t8 s, ⟨(X.mem8' s).1, hu.1⟩, X.out8 s⟩

theorem front_time (s : Side) {p : Sph} (hp : p ∈ front J (on J g s)) : ∃ u ∈ Icc (t8 s) 1, (on J g s).run u = p := by
  obtain ⟨u, hu, e, -, v, hv, h⟩ := hp
  refine ⟨u, ⟨?_, hu.2⟩, e⟩
  by_contra k
  exact h (X.in8 s v ⟨hv.1, hv.2.trans_lt (not_le.1 k)⟩)

omit X in
theorem core_first (s : Side) {p : Sph} (hp : p ∈ first J (on J g s)) : p ∈ core J N g := Or.inr (mem_iUnion.2 ⟨departSide J.e s, hp⟩)

omit X in
theorem off_far {p : Sph} (h : p ∉ closure (lev J 11)) : p ∈ off J N ε g := Or.inl h

theorem last_off (hε : 0 < ε) (s : Side) {u : ℝ} (hu : u ∈ Icc (t11 s) 1) : (on J g s).run u ∈ off J N ε g :=
  Or.inr ⟨2 * ε, by linarith, fun q hq => X.flk.apart (departSide J.e s) _
    ⟨u, ⟨(X.mem11' s).1.trans hu.1, hu.2⟩, rfl, t11 s, ⟨(X.mem11' s).1, hu.1⟩, X.out11 s⟩ q hq⟩

/-- **The far part lies over `off`.** -/
theorem fr_off (hε : 0 < ε) {p : Sph} (hp : Fr (kk (cv J g) (Real.exp (20 * J.L))) t11 (Real.exp (11 * J.L)) p) : J.e.turn p ∈ off J N ε g := by
  have key : ∀ z : ℂ, Real.exp (11 * J.L) < ‖z‖ → J.e.turn (pt z) ∈ off J N ε g := fun z hz => off_far fun h => by
    obtain ⟨w, e, h⟩ := mem_clev.1 h
    rw [tt] at e
    exact absurd h (not_le.2 (OnePoint.coe_injective e ▸ hz))
  rcases hp with rfl | ⟨z, rfl, hz⟩ | ⟨s, _, ⟨u, hu, rfl⟩, rfl⟩
  · refine off_far fun h => ?_
    obtain ⟨w, e, -⟩ := mem_clev.1 h
    rw [tt] at e
    exact not_pole e.symm
  · exact key z hz
  · rcases le_total u 1 with h | h
    · rw [X.k_run s ⟨(X.mem11' s).1.trans hu.1, h⟩]; exact X.last_off hε s ⟨hu.1, h⟩
    · exact key _ (by rw [X.two.kk_norm s ⟨h, hu.2⟩]; exact X.exp_lt (by norm_num))

/-- **The chart of the flanks.** -/
theorem chart (hε : 0 < ε) : ∃ (f : SphereMap) (p q : Side → ℝ), Cht J N ε g f p q := by
  set k := kk (cv J g) (Real.exp (20 * J.L)) with hk
  set R := Real.exp (20 * J.L) with hR
  set ρ := Real.exp (11 * J.L) with hρ
  have P := X.pla
  have T := X.two
  obtain ⟨φ, C⟩ := exists_cp P
  have k8 : ∀ s, k s (t8 s) = cv J g s (t8 s) := fun s => Two.kk_low s (X.mem8' s).2
  have k11 : ∀ s, k s (t11 s) = cv J g s (t11 s) := fun s => Two.kk_low s (X.mem11' s).2
  obtain ⟨p, q, L⟩ := line_data P C X.mem11 fun s e => by
    exact (X.mem11 s).1.ne' (T.inj s (X.mem11' s) (X.mem8' s) ((k11 s).symm.trans (e.trans (k8 s))))
  have hρR : ρ < R := X.exp_lt (by norm_num)
  have hN : ∀ z ∈ pn J N, ‖z‖ ≤ ρ := fun z hz => ((X.pn_norm hz).trans (X.exp_lt (by norm_num))).le
  have hkn : ∀ s, ∀ u ∈ Icc 0 (t11 s), ‖k s u‖ ≤ ρ := fun s u hu => by
    have hu1 : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1, hu.2.trans (X.mem11' s).2⟩
    rw [show k s u = cv J g s u from Two.kk_low s hu1.2]
    rcases hu.2.eq_or_lt with h | h
    · exact (X.cv_clev s hu1).1 (h ▸ X.cl11 s)
    · exact ((X.cv_lev s hu1).1 (X.in11 s u ⟨hu.1, h⟩)).le
  have hdom : dom J N g = turnHomeo J.e '' Do (pn J N) k ((Real.exp (21 * J.L) : ℂ) * Complex.I) := by
    rw [hk, hR, ← X.dom_eq, ← image_comp]
    have : (turnHomeo J.e ∘ turnHomeo J.e : Sph → Sph) = id := funext fun p => tt J.e p
    rw [this, image_id]
  have hext : Extended (J.e.turn ∘ φ) half (dom J N g) := by
    rw [hdom]; exact N77_3Fin.Sup.ext_post C.ext (turnHomeo J.e) (N11_4FrC.turn_holo J.e)
  have hval : ∀ s : Side, J.e.turn (φ (realPt (co s))) = corner J s := fun s => by rw [C.at_co]; rfl
  have honce : ∀ u ∈ closure half, ∀ v ∈ closure half, φ u ∉ pt '' pn J N → J.e.turn (φ v) = J.e.turn (φ u) → v = u := fun u hu v hv h e =>
    once P C.ext hu hv h (tinj _ e)
  -- from the plane to the component of the far point
  have toW : ∀ u : Sph, Jn φ (fun p => J.e.turn p ∈ off J N ε g) u → u ∈ Wc J N ε g (J.e.turn ∘ φ) := by
    rintro u ⟨E, e1, e2, e3, e4, e5⟩
    exact e1.subset_connectedComponentIn (F := closure half ∩ (J.e.turn ∘ φ) ⁻¹' off J N ε g) e4 (fun v hv => ⟨e2 hv, e5 v hv⟩) e3
  have far : ∀ u : Sph, Jn φ (Fr k t11 ρ) u → Jn φ (fun p => J.e.turn p ∈ off J N ε g) u := by
    rintro u ⟨E, e1, e2, e3, e4, e5⟩
    exact ⟨E, e1, e2, e3, e4, fun v hv => X.fr_off hε (e5 v hv)⟩
  have hfront : ∀ s y, s.sign * q s ≤ s.sign * y → s.sign * y ≤ s.sign * p s → J.e.turn (φ (realPt y)) ∈ front J (on J g s) := fun s y h1 h2 => by
    obtain ⟨_, ⟨u, hu, rfl⟩, e⟩ := L.front s y h1 h2
    rw [← e, X.k_run s ⟨(X.mem8' s).1.trans hu.1, hu.2.trans (X.mem11' s).2⟩]
    exact X.front_mem s hu
  have hout : ∀ s y, s.sign * p s ≤ s.sign * y → J.e.turn (φ (realPt y)) ∈ off J N ε g := fun s y h => by
    refine X.fr_off hε ?_
    rcases L.outer s y h with ⟨x, hx, e⟩ | h
    · exact Or.inr (Or.inl ⟨x, e, by rw [norm_real]; exact hρR.trans_le (sgn_abs hx)⟩)
    · exact Or.inr (Or.inr ⟨s, h⟩)
  refine ⟨J.e.turn ∘ φ, p, q, ⟨⟨And.intro hext (And.intro ?_ (And.intro ?_ ?_)), ?_⟩, ⟨(L.mem _).1, ?_, L.qq, ?_, (L.mem _).2⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · have := hval .left
    rwa [show realPt (co .left) = pt 0 by simp [realPt, co]] at this
  · have := hval .right
    rwa [show realPt (co .right) = pt 1 by simp [realPt, co]] at this
  · show J.e.turn (φ pole) = _
    rw [C.at_far]; rfl
  · intro u hu v hv h e
    refine honce u hu v hv ?_ e
    have h : J.e.turn (φ u) ∈ ({corner J .left, corner J .right, farPt J} : Set Sph) := h
    have hc : ∀ s : Side, J.e.turn (φ u) = corner J s → φ u ∉ pt '' pn J N := fun s h => by
      rw [tinj J.e (h : J.e.turn (φ u) = J.e.turn (realPt (s.sign * R)))]
      exact disjoint_left.1 (P.ray_sub s).2 (Or.inr ⟨_, by show R ≤ _; rw [sgn_mul], rfl⟩)
    rcases h with h | h | h
    · exact hc _ h
    · exact hc _ h
    · rw [tinj J.e (h : J.e.turn (φ u) = J.e.turn pole)]
      exact fun ⟨z, _, e⟩ => not_pole e
  · have := L.pq .left
    simp only [Side.sign] at this; linarith
  · have := L.pq .right
    simp only [Side.sign] at this; linarith
  · rintro y (h | h)
    · exact hout .left y (by simp only [Side.sign]; linarith)
    · exact hout .right y (by simp only [Side.sign]; linarith)
  · exact fun y hy => hfront .left y (by simp only [Side.sign]; linarith [hy.2]) (by simp only [Side.sign]; linarith [hy.1])
  · exact fun y hy => hfront .right y (by simp only [Side.sign]; linarith [hy.1]) (by simp only [Side.sign]; linarith [hy.2])
  · intro y hy
    obtain ⟨z, hz, e⟩ := L.inner y hy
    show J.e.turn (φ (realPt y)) ∈ _
    rw [← e]
    rcases hz with hz | hz
    · exact Or.inl hz
    · obtain ⟨s, u, hu, rfl⟩ := mem_iUnion.1 hz
      rw [X.k_run s ⟨hu.1, hu.2.trans (X.mem8' s).2⟩]
      exact core_first s (X.first_mem s hu)
  · intro u hu h
    refine toW u (far u (low P C L X.mem11 hρR hN hkn hu ?_))
    have h : J.e.turn (φ u) ∉ closure (lev J 11) := h
    induction hz : φ u using OnePoint.rec with
    | infty => exact Or.inl rfl
    | coe z =>
      refine Or.inr ⟨z, rfl, not_le.1 fun h' => h (mem_clev.2 ⟨z, by rw [tt]; exact hz, h'⟩)⟩
  · rintro u hu ⟨γ, h1, h2, h3, h4⟩
    have hcore : ∀ r ∈ Icc (0 : ℝ) 1, γ r ∉ N := fun r hr hN => by
      have := (h4 r hr).2.2.2 _ (Or.inl hN)
      rw [rdist, sub_self, norm_zero] at this
      linarith
    have h := stray P C L X.mem11 hρR hN hkn hu (γ := fun r => J.e.turn (γ r)) ((tcont _).comp_continuousOn h1)
      (by show J.e.turn (γ 0) = _; rw [h2]; exact tt _ _) (fun r hr => ⟨N11_4FrC.turn_cl _ (h4 r hr).1, fun h => ?_, fun s h => ?_⟩) (fun h => ?_)
    · obtain ⟨E, e1, e2, e3, e4, e5⟩ := h
      refine toW u ⟨E, e1, e2, e3, e4, fun v hv => (e5 v hv).elim (X.fr_off hε) ?_⟩
      rintro ⟨r, hr, e⟩
      show J.e.turn (φ v) ∈ _
      rw [← e, tt]
      exact Or.inr ⟨2 * ε, by linarith, (h4 r hr).2.2.2⟩
    · obtain ⟨z, hz, e⟩ := h
      have hz : J.e.turn (pt z) ∈ N := hz
      rw [e, tt] at hz
      exact hcore r hr hz
    · obtain ⟨_, ⟨w, hw, rfl⟩, e⟩ := h
      have e' := congrArg J.e.turn e
      rw [X.k_run s hw, tt] at e'
      exact (h4 r hr).2.2.1 (departSide J.e s) ⟨w, hw, e'⟩
    · obtain ⟨z, hz, e⟩ := h
      exact h3 (mem_lev.2 ⟨z, e.symm, mem_ball_zero_iff.1 hz⟩)
  · intro t u hu v hv h e
    obtain ⟨s, hs⟩ := on_all J g t
    rw [← hs] at h
    obtain ⟨w, hw, e'⟩ := X.front_time s h
    refine honce u hu v hv ?_ e
    rintro ⟨z, hz, ez⟩
    have hz : J.e.turn (pt z) ∈ N := hz
    rw [ez] at hz
    exact X.late_off s hw (e' ▸ hz)
end Fl

/-- **P3, the chart.** -/
theorem chartStep : ChartStep := fun J hL N Q ε hF hε g hg hm => by
  obtain ⟨t8, t11, X⟩ := exists_fl hL hF hg hm
  exact X.chart hε

end IGBlueprint.Lib.N11_4Tfc
