import IGBlueprint.Lib.N11_4TfcPla

/-! # Node 11.4, the third gate: the chart of the plane domain and its line

`Cp`: a chart with the values `-R`, `R`, `∞` at `0`, `1`, `∞`; it exists (`exists_cp`). It sees a point off `N` once (`Cp.once`), a connected set of such points has
a connected preimage (`Cp.lift`). The line outside `[0, 1]` lies over the line outside the circle (`Cp.ray`), the interval lies over `N` and the
paths (`Cp.mid`). -/

set_option autoImplicit false
open Set Filter Topology
open scoped Real

noncomputable section

namespace IGBlueprint.Lib.N11_4Tfc
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4
open IGBlueprint.Lib.N11_4FrC (line_cl line_off pole_off pull on_line)
open IGBlueprint.Lib.N11_4F (turnHomeo turn_mem_half)

/-! ### Connected sets of the line -/

/-- A connected part of the line with `∞` and a point `m` holds one of two points on both sides of `m`. -/
theorem line_sep {E : Set Sph} (hE : IsPreconnected E) (hl : ∀ p ∈ E, p = pole ∨ ∃ x : ℝ, p = realPt x) (hinf : pole ∈ E) {y₁ m y₂ : ℝ}
    (h1 : y₁ < m) (h2 : m < y₂) (hm : realPt m ∈ E) : realPt y₁ ∈ E ∨ realPt y₂ ∈ E := by
  by_contra hc
  push Not at hc
  set c : ℂ := (((y₁ + y₂) / 2 : ℝ) : ℂ) with hcd
  set r : ℝ := (y₂ - y₁) / 2 with hr
  have hd : ∀ x : ℝ, dist (x : ℂ) c = |x - (y₁ + y₂) / 2| := fun x => by
    rw [hcd, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have o1 : IsOpen (pt '' Metric.ball c r) := OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball
  have o2 : IsOpen (pt '' Metric.closedBall c r)ᶜ := ((isCompact_closedBall c r).image pt_cont).isClosed.isOpen_compl
  obtain ⟨p, -, ⟨z, hz, rfl⟩, hp⟩ := hE _ _ o1 o2 (fun p hp => by
    rcases hl p hp with rfl | ⟨x, rfl⟩
    · exact Or.inr fun ⟨z, _, e⟩ => OnePoint.coe_ne_infty z e
    · by_cases h : dist (x : ℂ) c < r
      · exact Or.inl ⟨x, h, rfl⟩
      · refine Or.inr fun ⟨z, hz, e⟩ => ?_
        obtain rfl := OnePoint.coe_injective e
        have h3 : |x - (y₁ + y₂) / 2| = r := by rw [← hd]; exact le_antisymm hz (not_lt.1 h)
        rcases abs_choice (x - (y₁ + y₂) / 2) with h4 | h4
        · have : x = y₂ := by rw [h4] at h3; linarith
          exact hc.2 (this ▸ hp)
        · have : x = y₁ := by rw [h4] at h3; linarith
          exact hc.1 (this ▸ hp))
    ⟨_, hm, m, by rw [Metric.mem_ball, hd, abs_lt]; constructor <;> linarith, rfl⟩
    ⟨_, hinf, fun ⟨z, _, e⟩ => OnePoint.coe_ne_infty z e⟩
  exact hp ⟨z, Metric.ball_subset_closedBall hz, rfl⟩

/-- A connected part of the line without `∞` is an interval. -/
theorem line_ivl {E : Set Sph} (hE : IsPreconnected E) (hl : ∀ p ∈ E, ∃ x : ℝ, p = realPt x) {a c y : ℝ} (ha : realPt a ∈ E) (hc : realPt c ∈ E)
    (hy : y ∈ Icc a c) : realPt y ∈ E := by
  have hv : ContinuousOn (fun p => (value p).re) E := fun p hp => by
    obtain ⟨x, rfl⟩ := hl p hp
    exact (Complex.continuous_re.continuousAt.comp (N4_5.continuousAt_value (OnePoint.coe_ne_infty _))).continuousWithinAt
  obtain ⟨p, hp, e⟩ := (hE.image _ hv).ordConnected.out ⟨_, ha, rfl⟩ ⟨_, hc, rfl⟩ hy
  obtain ⟨x, rfl⟩ := hl p hp
  have : x = y := e
  exact this ▸ hp

/-! ### The rays -/

/-- The line beyond the circle on the side `s`, with `∞`. -/
def rayO (R : ℝ) (s : Side) : Set Sph := insert pole (realPt '' {x : ℝ | R < s.sign * x})
def rayC (R : ℝ) (s : Side) : Set Sph := insert pole (realPt '' {x : ℝ | R ≤ s.sign * x})

theorem exch_real {t : ℝ} (ht : t ≠ 0) : exchange (realPt t) = realPt (-t⁻¹) := by
  show exchange (pt (t : ℂ)) = pt ((-t⁻¹ : ℝ) : ℂ)
  rw [N33_1Fin.exchange_pt (by exact_mod_cast ht)]
  push_cast
  congr 1

theorem line_cont : Continuous realPt := pt_cont.comp Complex.continuous_ofReal

theorem sgn_mul (s : Side) (x : ℝ) : s.sign * (s.sign * x) = x := by cases s <;> simp [Side.sign]

theorem ray_conn {S : Set ℝ} (hS : IsPreconnected S) (h : ∀ r, ∃ x ∈ S, r < |x|) : IsPreconnected (insert pole (realPt '' S)) := by
  refine (hS.image _ line_cont.continuousOn).subset_closure (subset_insert _ _) (insert_subset ?_ subset_closure)
  have : realPt '' S = pt '' ((fun x : ℝ => (x : ℂ)) '' S) := by rw [← image_comp]; rfl
  rw [this]
  refine N15_3Acc.pole_mem_closure fun r => ?_
  obtain ⟨x, hx, h⟩ := h r
  exact ⟨x, ⟨x, hx, rfl⟩, by rw [Complex.norm_real]; exact h⟩

theorem sgn_big (R r : ℝ) (s : Side) : ∃ x : ℝ, R < s.sign * x ∧ r < |x| := by
  refine ⟨s.sign * (|R| + |r| + 1), ?_, ?_⟩
  · rw [sgn_mul]; linarith [le_abs_self R, abs_nonneg r]
  · have : |s.sign * (|R| + |r| + 1)| = |R| + |r| + 1 := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ |R| + |r| + 1)]; cases s <;> simp [Side.sign]
    rw [this]; linarith [le_abs_self r, abs_nonneg R]

theorem sgn_cvx (s : Side) (T : Set ℝ) (hT : T.OrdConnected) : IsPreconnected {x : ℝ | s.sign * x ∈ T} := by
  have : {x : ℝ | s.sign * x ∈ T} = (fun x => s.sign * x) '' T := by
    ext x; exact ⟨fun h => ⟨_, h, sgn_mul s x⟩, by rintro ⟨y, hy, rfl⟩; show s.sign * (s.sign * y) ∈ T; rwa [sgn_mul]⟩
  rw [this]
  exact hT.isPreconnected.image _ (by fun_prop)

theorem rayO_conn (R : ℝ) (s : Side) : IsPreconnected (rayO R s) :=
  ray_conn (sgn_cvx s (Ioi R) ordConnected_Ioi) fun r => sgn_big R r s

theorem rayC_conn (R : ℝ) (s : Side) : IsPreconnected (rayC R s) :=
  ray_conn (sgn_cvx s (Ici R) ordConnected_Ici) fun r => (sgn_big R r s).imp fun _ h => ⟨h.1.le, h.2⟩

theorem sgn_abs {R x : ℝ} {s : Side} (h : R ≤ s.sign * x) : R ≤ |x| := by
  refine h.trans ?_
  cases s
  · simpa [Side.sign] using neg_le_abs x
  · simpa [Side.sign] using le_abs_self x

/-! ### Charts -/

variable {N : Set ℂ} {k : Side → ℝ → ℂ} {τ : Side → ℝ} {R : ℝ} {b : ℂ} {f : SphereMap}

section
variable (P : Pla N k τ R b) (hf : Extended f half (Do N k b))
include hf

theorem im_cl {u : Sph} (hu : u ∈ closure half) : f u ∈ closure (Do N k b) := N77_3Fin.closure_eq hf ▸ mem_image_of_mem _ hu

theorem im_ex {p : Sph} (hp : p ∈ closure (Do N k b)) : ∃ u ∈ closure half, f u = p := by rwa [N77_3Fin.closure_eq hf] at hp

theorem im_out {u : Sph} (hu : u ∈ closure half) (h : u ∉ half) : f u ∉ Do N k b := N77_3Fin.Sup.ext_out hf hu h

theorem im_in {u : Sph} (hu : u ∈ half) : f u ∈ Do N k b := hf.1.2.2.1.mapsTo hu

include P

/-- **A point off `N` is seen once.** -/
theorem once {u v : Sph} (hu : u ∈ closure half) (hv : v ∈ closure half) (hN : f u ∉ pt '' N) (e : f v = f u) : v = u := by
  by_cases h : f u ∈ Kc N k
  · exact preimage_unique P.Kc_closed P.Do_comp hf h (P.Kc_punct (closure_mono Pla.Do_half (im_cl hf hu)) hN) hv hu e rfl
  · have h1 : ∀ w ∈ closure half, f w = f u → w ∈ half := fun w hw e => by_contra fun k => im_out hf hw k (P.Do_cl (im_cl hf hw) (e ▸ h))
    exact hf.1.2.2.1.injOn (h1 v hv e) (h1 u hu rfl) e

theorem lift {C : Set Sph} (hC : IsPreconnected C) (h : C ⊆ closure (Do N k b)) (hN : Disjoint C (pt '' N)) : IsPreconnected (closure half ∩ f ⁻¹' C) :=
  N11_4Rga.conn_pre isClosed_closure.isCompact hf.2 hC (N77_3Fin.closure_eq hf ▸ h) fun _ hu _ hv hx e => once P hf hu hv (disjoint_left.1 hN hx) e
end

/-- The points of the line beyond the circle are in the closure, off `N`. -/
theorem Pla.ray_sub (P : Pla N k τ R b) (s : Side) : rayC R s ⊆ closure (Do N k b) ∧ Disjoint (rayC R s) (pt '' N) := by
  refine ⟨insert_subset P.pole_cl ?_, disjoint_left.2 ?_⟩
  · rintro _ ⟨x, hx, rfl⟩; exact P.ray_cl (sgn_abs hx)
  · rintro _ (rfl | ⟨x, hx, rfl⟩) ⟨z, hz, e⟩
    · exact OnePoint.coe_ne_infty z e
    · obtain rfl := OnePoint.coe_injective e
      have := P.near _ hz
      rw [Complex.norm_real, Real.norm_eq_abs] at this
      exact absurd (sgn_abs hx) (not_le.2 this)

theorem rayO_C (R : ℝ) (s : Side) : rayO R s ⊆ rayC R s := insert_subset_insert (image_mono fun _ h => (show R < _ from h).le)

/-- What lies over the line is a preimage in the line. -/
theorem over_line (hf : Extended f half (Do N k b)) {C : Set Sph} (hC : Disjoint C half) {p : Sph} (hp : p ∈ closure half ∩ f ⁻¹' C) :
    p = pole ∨ ∃ x : ℝ, p = realPt x := on_line hp.1 fun h => disjoint_left.1 hC hp.2 (Pla.Do_half (im_in hf h))

theorem ray_off (R : ℝ) (s : Side) : Disjoint (rayC R s) half := disjoint_left.2 (by
  rintro _ (rfl | ⟨x, -, rfl⟩)
  · exact pole_off
  · exact line_off x)

/-- The corner of the side `s` in the chart. -/
def co : Side → ℝ
  | .left => 0
  | .right => 1

/-- The chart with the corners at `0`, `1` and the far point at `∞`. -/
structure Cp (N : Set ℂ) (k : Side → ℝ → ℂ) (R : ℝ) (b : ℂ) (f : SphereMap) : Prop where
  ext : Extended f half (Do N k b)
  at_co : ∀ s, f (realPt (co s)) = realPt (s.sign * R)
  at_far : f pole = pole

/-- **The direction.** A chart with `0` over the left corner and `∞` over `∞` has the right corner on the right. -/
theorem right_pos (P : Pla N k τ R b) (hf : Extended f half (Do N k b)) (h0 : f (pt 0) = realPt (-R)) (hinf : f pole = pole) {x : ℝ}
    (hx : f (realPt x) = realPt R) : 0 < x := by
  have hR := P.pos
  have hr : 0 < R⁻¹ := inv_pos.2 hR
  -- the far part of the line
  have hγ : ∀ t ∈ Ioo (-R⁻¹) R⁻¹, exchange (realPt t) = pole ∧ t = 0 ∨ t ≠ 0 ∧ exchange (realPt t) = realPt (-t⁻¹) ∧ R < |-t⁻¹| := fun t ht => by
    by_cases h : t = 0
    · refine Or.inl ⟨?_, h⟩
      rw [h, show realPt 0 = pt 0 by simp [realPt]]; exact N33_1Fin.exchange_zero
    · refine Or.inr ⟨h, by rw [exch_real h], ?_⟩
      rw [abs_neg, abs_inv]
      exact (lt_inv_comm₀ hR (abs_pos.2 h)).2 (abs_lt.2 ht)
  have hcl : ∀ t ∈ Ioo (-R⁻¹) R⁻¹, exchange (realPt t) ∈ closure (Do N k b) ∧ exchange (realPt t) ∉ pt '' N ∧ exchange (realPt t) ∉ half ∧
      exchange (realPt t) ≠ realPt (-R) := fun t ht => by
    rcases hγ t ht with ⟨e, -⟩ | ⟨-, e, h⟩
    · rw [e]
      exact ⟨P.pole_cl, fun ⟨z, _, e⟩ => OnePoint.coe_ne_infty z e, pole_off, fun e => OnePoint.coe_ne_infty _ e.symm⟩
    · rw [e]
      refine ⟨P.ray_cl h.le, fun ⟨z, hz, e⟩ => ?_, line_off _, fun e => ?_⟩
      · obtain rfl := OnePoint.coe_injective e
        have := P.near _ hz
        rw [Complex.norm_real, Real.norm_eq_abs] at this
        exact lt_asymm h this
      · have : (-t⁻¹) = -R := Complex.ofReal_injective (OnePoint.coe_injective e)
        rw [this, abs_neg, abs_of_pos hR] at h; exact lt_irrefl _ h
  have hpre : Extended (f ∘ exchange) half (Do N k b) := N16_1Fin.mob_exchange.pre hf
  obtain ⟨g, g1, g2, g3⟩ := pull (f := f ∘ exchange) (I := Ioo (-R⁻¹) R⁻¹) (γ := fun t => exchange (realPt t)) hpre.2
    (N17_2Rev.continuous_exchange.comp line_cont).continuousOn
    (fun s _ t _ e => by
      have h := congrArg exchange e
      simp only [N3_2.exchange_exchange] at h
      exact Complex.ofReal_injective (OnePoint.coe_injective h))
    (fun t ht => by
      obtain ⟨h1, h2, h3, h4⟩ := hcl t ht
      obtain ⟨u, hu, e⟩ := im_ex hf h1
      have hu' : u ∉ half := fun h => h3 (e ▸ Pla.Do_half (im_in hf h))
      refine ⟨exchange u, N3_2.mapsTo_exchange hu, fun h => hu' (N11_4FrC.exch_half.1 h), fun h => ?_, ?_⟩
      · have h5 : u = pt 0 := by rw [← N3_2.exchange_exchange u, h, N33_1Fin.exchange_pole]
        rw [h5, h0] at e
        exact h4 e.symm
      · show f (exchange (exchange u)) = _
        rw [N3_2.exchange_exchange, e])
    fun t ht u hu v hv e1 e2 => by
      have e1 : f (exchange u) = exchange (realPt t) := e1
      have e2 : f (exchange v) = exchange (realPt t) := e2
      have := once P hf (N3_2.mapsTo_exchange hu) (N3_2.mapsTo_exchange hv) (e1 ▸ (hcl t ht).2.1) (e2.trans e1.symm)
      rw [← N3_2.exchange_exchange v, this, N3_2.exchange_exchange]
  have hz : (0 : ℝ) ∈ Ioo (-R⁻¹) R⁻¹ := ⟨by linarith, hr⟩
  have ez : (pt 0 : Sph) = realPt 0 := by simp [realPt]
  have g0 : g 0 = 0 := by
    have h1 : f (exchange (realPt (g 0))) = f pole := by rw [hinf, show f (exchange (realPt (g 0))) = _ from g3 0 hz, ← ez, N33_1Fin.exchange_zero]
    have h2 := once P hf N4_5.pole_mem_closure_half (N3_2.mapsTo_exchange (line_cl (g 0)))
      (by rw [hinf]; exact fun ⟨z, _, e⟩ => OnePoint.coe_ne_infty z e) h1
    have h3 : realPt (g 0) = pt 0 := by rw [← N3_2.exchange_exchange (realPt (g 0)), h2, N33_1Fin.exchange_pole]
    exact_mod_cast OnePoint.coe_injective h3
  have hψ := N77_3Fin.Sup.ext_post hpre (turnHomeo .top) (N11_4FrC.turn_holo .top)
  have hm := N11_4Avc.orient hψ (by
      rintro _ ⟨p, hp, rfl⟩
      exact (turn_mem_half .top p).2 (Pla.Do_half hp)) (by
      show exchange (f (exchange (pt 0))) = _
      rw [N33_1Fin.exchange_zero, hinf, N33_1Fin.exchange_pole]) hr g0 g2 g1 fun t ht => by
      show exchange (f (exchange (realPt (g t)))) = _
      rw [show f (exchange (realPt (g t))) = _ from g3 t ht, N3_2.exchange_exchange]
  -- a point far on the right
  have ht : -(R⁻¹ / 2) ∈ Ioo (-R⁻¹) R⁻¹ := ⟨by linarith, by linarith⟩
  have gt : g (-(R⁻¹ / 2)) < 0 := by have := hm ht hz (by linarith); rwa [g0] at this
  have hy : f (realPt (-(g (-(R⁻¹ / 2)))⁻¹)) = realPt (2 * R) := by
    have h1 := g3 _ ht
    have h1 : f (exchange (realPt (g (-(R⁻¹ / 2))))) = exchange (realPt (-(R⁻¹ / 2))) := h1
    rw [exch_real gt.ne, exch_real (by linarith [half_pos hr] : -(R⁻¹ / 2) < 0).ne] at h1
    rw [h1]
    congr 1
    field_simp
  set y := -(g (-(R⁻¹ / 2)))⁻¹ with hyd
  have hy0 : 0 < y := by rw [hyd]; exact neg_pos.2 (inv_lt_zero.2 gt)
  by_contra hx0
  have hC : IsPreconnected (realPt '' Icc R (2 * R)) := isPreconnected_Icc.image _ line_cont.continuousOn
  have hs : realPt '' Icc R (2 * R) ⊆ rayC R .right := by
    rintro _ ⟨x, hx, rfl⟩; exact Or.inr ⟨x, by simpa [Side.sign] using hx.1, rfl⟩
  have hE := lift P hf hC (hs.trans (P.ray_sub .right).1) ((P.ray_sub .right).2.mono_left hs)
  have h1 := line_ivl hE (fun p hp => by
      rcases over_line hf ((ray_off R .right).mono_left hs) hp with rfl | h
      · obtain ⟨x, -, e⟩ := hp.2
        rw [hinf] at e
        exact absurd e (OnePoint.coe_ne_infty _)
      · exact h) (a := x) (c := y) (y := 0) ⟨line_cl _, by rw [mem_preimage, hx]; exact ⟨R, ⟨le_rfl, by linarith⟩, rfl⟩⟩
    ⟨line_cl _, by rw [mem_preimage, hy]; exact ⟨2 * R, ⟨by linarith, le_rfl⟩, rfl⟩⟩ ⟨not_lt.1 hx0, hy0.le⟩
  obtain ⟨z, hz, e⟩ := h1.2
  rw [← ez, h0] at e
  have : z = -R := Complex.ofReal_injective (OnePoint.coe_injective e)
  linarith [hz.1]

/-- **The chart exists.** -/
theorem exists_cp (P : Pla N k τ R b) : ∃ f, Cp N k R b f := by
  have hR := P.pos
  have hray : ∀ s : Side, realPt (s.sign * R) ∈ closure (Do N k b) \ Do N k b := fun s =>
    ⟨P.ray_cl (sgn_abs (s := s) (by rw [sgn_mul])), fun h => line_off _ (Pla.Do_half h)⟩
  obtain ⟨f, hf, h0, hinf⟩ := N77_3Fin.exists_chordChart P.Kc_closed.isCompact P.Kc_conn
    ⟨pole, Or.inl pole_off, realPt 0, Or.inl (line_off _), OnePoint.infty_ne_coe _⟩ P.Kc_loc P.Do_comp (hray .left)
    ⟨P.pole_cl, fun h => pole_off (Pla.Do_half h)⟩ (OnePoint.coe_ne_infty _)
  have h0 : f (pt 0) = realPt (-R) := by rw [h0]; simp [Side.sign]
  obtain ⟨u, hu, e⟩ := im_ex hf (hray .right).1
  have hu' : u ∉ half := fun h => (hray .right).2 (e ▸ im_in hf h)
  rcases on_line hu hu' with rfl | ⟨x, rfl⟩
  · rw [hinf] at e; exact absurd e.symm (OnePoint.coe_ne_infty _)
  have e : f (realPt x) = realPt R := by rw [e]; simp [Side.sign]
  have hx := right_pos P hf h0 hinf e
  refine ⟨f ∘ dilation x, (N16_1Fin.mob_dilation hx).pre hf, fun s => ?_, hinf⟩
  cases s
  · show f (pt ((x : ℂ) * ((0 : ℝ) : ℂ))) = _
    rw [Complex.ofReal_zero, mul_zero, h0]; simp [Side.sign]
  · show f (pt ((x : ℂ) * ((1 : ℝ) : ℂ))) = _
    rw [Complex.ofReal_one, mul_one, show f (pt (x : ℂ)) = _ from e]; simp [Side.sign]

namespace Cp
variable (P : Pla N k τ R b) (C : Cp N k R b f)
include P C

theorem co_ne : ∀ s : Side, f (realPt (co s)) ∉ rayC R s.opp := fun s h => by
  rw [C.at_co] at h
  rcases h with h | ⟨x, hx, e⟩
  · exact OnePoint.coe_ne_infty _ h
  · obtain rfl : x = s.sign * R := Complex.ofReal_injective (OnePoint.coe_injective e)
    have hx : R ≤ s.opp.sign * (s.sign * R) := hx
    have := P.pos
    cases s <;> simp only [Side.sign, Side.opp] at hx <;> linarith

/-- **The line outside the interval.** -/
theorem ray (s : Side) {y : ℝ} (hy : 0 ≤ s.sign * (y - co s)) : ∃ x : ℝ, R ≤ s.sign * x ∧ f (realPt y) = realPt x := by
  have hE := lift P C.ext (rayC_conn R s) (P.ray_sub s).1 (P.ray_sub s).2
  have hin : realPt (co s) ∈ closure half ∩ f ⁻¹' rayC R s :=
    ⟨line_cl _, by rw [mem_preimage, C.at_co]; exact Or.inr ⟨_, by show R ≤ _; rw [sgn_mul], rfl⟩⟩
  have hfar : pole ∈ closure half ∩ f ⁻¹' rayC R s := ⟨N4_5.pole_mem_closure_half, by rw [mem_preimage, C.at_far]; exact Or.inl rfl⟩
  have hl := fun p (hp : p ∈ closure half ∩ f ⁻¹' rayC R s) => over_line C.ext (ray_off R s) hp
  have hmem : realPt y ∈ closure half ∩ f ⁻¹' rayC R s := by
    by_cases e : y = co s
    · rw [e]; exact hin
    have hn : realPt (co s.opp) ∉ closure half ∩ f ⁻¹' rayC R s := fun h => by
      have := co_ne P C s.opp
      rw [show s.opp.opp = s by cases s <;> rfl] at this
      exact this h.2
    cases s
    · have h1 : y < 0 := lt_of_le_of_ne (by simpa [Side.sign, co] using hy) e
      exact (line_sep hE hl hfar h1 (zero_lt_one) hin).resolve_right hn
    · have h1 : 1 < y := lt_of_le_of_ne (by simpa [Side.sign, co] using hy) (Ne.symm e)
      exact (line_sep hE hl hfar zero_lt_one h1 hin).resolve_left hn
  rcases hmem.2 with h | ⟨x, hx, e⟩
  · have := once P C.ext N4_5.pole_mem_closure_half (line_cl y) (by rw [C.at_far]; exact fun ⟨z, _, e⟩ => OnePoint.coe_ne_infty z e) (h.trans C.at_far.symm)
    exact absurd this (OnePoint.coe_ne_infty _)
  · exact ⟨x, hx, e.symm⟩

/-- **The interval lies over `N` and the paths.** -/
theorem mid {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) : f (realPt y) ∈ pt '' Al N k := by
  have hco : ∀ s, f (realPt (co s)) ∈ pt '' Al N k := fun s => by
    rw [C.at_co]; exact ⟨_, Al_k s (u := 2) ⟨by norm_num, le_rfl⟩, by rw [P.k2]; rfl⟩
  rcases hy.1.eq_or_lt with h | h0
  · rw [← h]; exact hco .left
  rcases hy.2.eq_or_lt with h | h1
  · rw [h]; exact hco .right
  have hc := im_cl C.ext (line_cl y)
  have hK : f (realPt y) ∈ Kc N k := by_contra fun h => im_out C.ext (line_cl y) (line_off y) (P.Do_cl hc h)
  rcases hK with hK | hK
  swap
  · exact hK
  -- not over the rays
  have key : ∀ s : Side, f (realPt y) ∉ rayO R s := fun s hs => by
    have hE := lift P C.ext (rayO_conn R s) ((rayO_C R s).trans (P.ray_sub s).1) ((P.ray_sub s).2.mono_left (rayO_C R s))
    have hn : ∀ t, realPt (co t) ∉ closure half ∩ f ⁻¹' rayO R s := fun t h => by
      have h := h.2
      rw [mem_preimage, C.at_co] at h
      rcases h with h | ⟨x, hx, e⟩
      · exact OnePoint.coe_ne_infty _ h
      · obtain rfl : x = t.sign * R := Complex.ofReal_injective (OnePoint.coe_injective e)
        have hx : R < s.sign * (t.sign * R) := hx
        have := P.pos
        cases s <;> cases t <;> simp only [Side.sign] at hx <;> linarith
    have := line_sep hE (fun p hp => over_line C.ext ((ray_off R s).mono_left (rayO_C R s)) hp)
      ⟨N4_5.pole_mem_closure_half, by rw [mem_preimage, C.at_far]; exact Or.inl rfl⟩ h0 h1 ⟨line_cl _, hs⟩
    exact this.elim (hn .left) (hn .right)
  rcases on_line (closure_mono Pla.Do_half hc) hK with h | ⟨x, h⟩
  · exact absurd (h ▸ Or.inl rfl) (key .left)
  · rw [h] at hc ⊢
    by_cases hx : |x| < R
    · exact ⟨x, P.real_shut hx hc, rfl⟩
    · exfalso
      have hx := not_lt.1 hx
      obtain ⟨s, hs⟩ : ∃ s : Side, |x| = s.sign * x := by
        rcases abs_choice x with h | h
        · exact ⟨.right, by simpa [Side.sign] using h⟩
        · exact ⟨.left, by simpa [Side.sign] using h⟩
      rcases hx.eq_or_lt with e | hx
      · have e1 : x = s.sign * R := by rw [e, hs, sgn_mul]
        have := once P C.ext (line_cl (co s)) (line_cl y) (by
          rw [C.at_co]; exact disjoint_left.1 (P.ray_sub s).2 (Or.inr ⟨_, by show R ≤ _; rw [sgn_mul], rfl⟩)) (by rw [h, e1, C.at_co])
        have : y = co s := Complex.ofReal_injective (OnePoint.coe_injective this)
        cases s
        · exact h0.ne' this
        · exact h1.ne this
      · exact key s (h ▸ Or.inr ⟨x, by show R < _; rw [← hs]; exact hx, rfl⟩)

end Cp
end IGBlueprint.Lib.N11_4Tfc
