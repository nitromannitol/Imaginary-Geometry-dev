import IGBlueprint.Lib.N14_1FinTrcTrfLow
import IGBlueprint.Lib.N14_1FinTrcTrf
import IGBlueprint.Lib.N14_1FinTrcCorSli
import IGBlueprint.Lib.N14_1FinTrcLfiCst

/-!
# The transfer: the lower parts for two words

`lowS : ordinary k → LowS s k`. All good lower parts, and the curve `X` up to its first visit of the line `w`, are below the level `9 a / 8` (`Below`). After this
visit `X` is in the region of its record, which has a positive distance from the wall between the levels `9 a / 8` and `5 a / 4` (`Apart`).
So the cut at the level `5 a / 4` (`low_cut`) and the gate lemma `cutLU` give the comparison.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real ENNReal

namespace IGBlueprint.Lib.N14_1FinTrc
open IGBlueprint IGBlueprint.Lib.N14_1FinTst IGBlueprint.Lib.N11_3Fin
open IGBlueprint.Lib.N14_1FinTrcFwd (Tfn)
open IGBlueprint.Lib.N9_3Fin (ext)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

local notation "I" => unitInterval

variable {k a B θ σ : ℝ} {L : ℕ} {s : Side} {P Q : Tst} {Γ : Curve} {G : EndBox}

/-- The lower parts which pass the test `T` are below the level `9 a / 8`. -/
def Below (a : ℝ) (T : Tst) : Prop :=
  ∀ p, p ∈ T.U ∨ p ∈ T.E.F '' {z ∈ EndBox.frame | |z.im| ≤ 1 / 2 ∧ z.re ∈ Icc 0 2} → ¬ high (9 * a / 8) p

/-- The records of the test `T` have a positive distance from the wall of the side `s` between the levels `9 a / 8` and `5 a / 4`. -/
def Apart (s : Side) (a : ℝ) (T : Tst) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ q ∈ T.R, ∀ y ∈ Icc (9 * a / 8) (5 * a / 4), δ ≤ sdist q (logPoint ⟨y, bankCoord s⟩)

theorem low_trace (hQ : Q.ok) {ℓ : Curve} (h : LowG Q ℓ) {p : Sph} (hp : p ∈ ℓ.trace) :
    p ∈ Q.U ∨ p ∈ Q.E.F '' {z ∈ EndBox.frame | |z.im| ≤ 1 / 2 ∧ z.re ∈ Icc 0 2} := by
  have h1 := h.out
  have h2 := h.mid
  rw [pre_eq hQ, N14_1.trace_rev_eq] at h1
  unfold crs at h2
  rw [N14_1.trace_rev_eq] at h2
  obtain ⟨x, hx, -, -, e, e'⟩ := through_seg ℓ.rev (v_closed hQ.box)
  rw [e', seg_trace (run_cont _) hx I1, uIcc_of_le hx.2] at h1
  rw [e, seg_trace (run_cont _) I0 hx, uIcc_of_le hx.1] at h2
  rw [← N14_1.trace_rev_eq] at hp
  obtain ⟨t, ht, rfl⟩ := hp
  rcases le_total t x with h3 | h3
  · exact .inr (h2 ⟨t, ⟨ht.1, h3⟩, rfl⟩)
  · exact .inl (h1 ⟨t, ⟨h3, ht.2⟩, rfl⟩)

/-- The two parts of a curve which passes the test. -/
theorem good_split (hP : P.ok) {X : Curve} (h : P.good X) : ∃ T ∈ I,
    (∀ t ∈ Icc 0 T, X.run t ∈ P.U ∨ X.run t ∈ P.E.F '' {z ∈ EndBox.frame | |z.im| ≤ 1 / 2 ∧ z.re ∈ Icc 0 2}) ∧ ∀ t ∈ Icc T 1, X.run t ∈ P.R := by
  obtain ⟨h1, h2⟩ := (good_iff hP).1 h
  obtain ⟨S, T, hc⟩ := cross_of_ext hP.box h1.stop h1.ext.1
  have hz := run_cont X
  have hT : T ∈ I := ⟨hc.S0.trans hc.ST, hc.T1⟩
  obtain ⟨a1, -, -, a4, -⟩ := hc.pieces hP.box hz le_rfl hc.S0 hc.T1 le_rfl
  rw [← seg_run] at a1 a4
  refine ⟨T, hT, fun t ht => low_trace hP h1 ?_, fun t ht => h2.rcd ?_⟩
  · rw [a1, seg_trace hz I0 hT, uIcc_of_le hT.1]; exact ⟨t, ht, rfl⟩
  · rw [a4, seg_trace hz hT I1, uIcc_of_le hT.2]; exact ⟨t, ht, rfl⟩

theorem Tfn.mono {u : ℂ → ℝ} {E E' : ℝ} (h : Tfn u E) (hE : E ≤ E') : Tfn u E' := ⟨h.smooth, h.supp, h.cost.trans hE⟩

theorem Tfn.bounds {u : ℂ → ℝ} {E : ℝ} (h : Tfn u E) : ∃ B ρ : ℝ, (∀ z, ‖fderiv ℝ u z‖ ≤ B) ∧ ∀ z ∈ tsupport u, ‖z‖ ≤ ρ := by
  obtain ⟨B, hB⟩ := (h.supp.fderiv (𝕜 := ℝ)).exists_bound_of_continuous (h.smooth.continuous_fderiv (by simp))
  obtain ⟨ρ, hρ⟩ := h.supp.isCompact.isBounded.exists_norm_le
  exact ⟨B, ρ, hB, hρ⟩

theorem box_compact (b₁ b₂ c₁ c₂ : ℝ) : IsCompact (Complex.exp '' (Icc b₁ b₂ ×ℂ Icc c₁ c₂)) :=
  (isCompact_Icc.reProdIm isCompact_Icc).image Complex.continuous_exp

/-- **The lower parts for two words**, for two tests with their distances. -/
theorem lowP_of (hk : ordinary k) (hP : P.ok) (hQ : Q.ok) (ha : 0 < a) (h1 : Below a P) (h2 : Below a Q) (h3 : Apart s a P) (hB : 0 < B) :
    ∃ M : ℝ≥0∞, M ≠ ∞ ∧ LowP s k L B a P Q M := by
  -- the function `u`
  have cK : IsCompact (pt '' (Complex.exp '' (Icc (5 * a / 4) (5 * a / 4) ×ℂ Icc 0 π))) := (box_compact _ _ _ _).image OnePoint.continuous_coe
  obtain ⟨σ₁, hσ₁, g1⟩ := N14_1FinTrcLfi.gap cK (N10_9Fin.isClosed_not_high (9 * a / 8)) (disjoint_left.2 (by
    rintro _ ⟨_, ⟨ζ, hζ, rfl⟩, rfl⟩ h
    have h4 : 5 * a / 4 ≤ ζ.re := (Complex.mem_reProdIm.1 hζ).1.1
    exact h (N10_9Fin.high_log.2 (by linarith))))
  obtain ⟨u, E₁, tu, u1, u0, -⟩ := N14_1FinTrcCor.cutFn _ σ₁ (box_compact (5 * a / 4) (5 * a / 4) 0 π) hσ₁
  -- the function `v`
  obtain ⟨δ, hδ, h3⟩ := h3
  obtain ⟨v, E₂, tv, v1, v0, -⟩ := N14_1FinTrcCor.cutFn _ δ (box_compact (9 * a / 8) (5 * a / 4) (bankCoord s) (bankCoord s)) hδ
  obtain ⟨B₁, ρ, b1, b2⟩ := Tfn.bounds tv
  obtain ⟨M, hM, hC⟩ := N14_1FinTrcFwd.cutLU hk L B (max E₁ E₂) B₁ ρ hB
  have hu0 : ∀ p, ¬ high (9 * a / 8) p → ext u p = 0 := fun p hp => u0 p fun z hz => by
    by_contra h
    exact g1 (pt z) ⟨z, hz, rfl⟩ p (by rw [CurveBorel.sdist_comm]; exact not_le.1 h) hp
  refine ⟨M, hM, fun X d b hd hb hf hc A hA => ?_⟩
  obtain ⟨T, hT, t1, t2⟩ := good_split hP hd.pic
  -- the wall
  have k1 : ∀ r ∈ s.ray, high (9 * a / 8) (realPt r) → ¬ high (5 * a / 4) (realPt r) → ext v (realPt r) = 1 := fun r hr i1 i2 => by
    have hr0 := N14_1FinTrcFwd.ray_ne hr
    rw [N14_1FinTrcFwd.high_real hr0] at i1 i2
    have e1 : Complex.exp ⟨Real.log |r|, bankCoord s⟩ = (r : ℂ) := by
      have h4 : (⟨Real.log |r|, bankCoord s⟩ : ℂ) = ((Real.log |r| : ℝ) : ℂ) + (bankCoord s : ℂ) * Complex.I := by apply Complex.ext <;> simp
      rw [h4, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (abs_pos.2 hr0)]
      cases s
      · have h5 : r < 0 := by have : 0 < (-1 : ℝ) * r := hr; linarith
        rw [show bankCoord Side.left = π from rfl, Complex.exp_pi_mul_I, abs_of_neg h5]; push_cast; ring
      · have h5 : 0 < r := by have : 0 < (1 : ℝ) * r := hr; linarith
        rw [show bankCoord Side.right = 0 from rfl, abs_of_pos h5]; simp
    exact v1 _ ⟨_, Complex.mem_reProdIm.2 ⟨⟨i1.le, not_lt.1 i2⟩, ⟨le_rfl, le_rfl⟩⟩, e1⟩
  have k2 : ∀ t ∈ Icc T 1, ext v (X.run t) = 0 := fun t ht => by
    refine v0 _ ?_
    rintro _ ⟨ζ, hζ, rfl⟩
    obtain ⟨i1, i2⟩ := Complex.mem_reProdIm.1 hζ
    have := h3 _ (t2 t ht) ζ.re i1
    rwa [show (⟨ζ.re, bankCoord s⟩ : ℂ) = ζ from Complex.ext rfl (le_antisymm i2.1 i2.2)] at this
  obtain ⟨h, e, U, i, hCut⟩ := N14_1FinTrcFwd.low_cut (τ₀ := 9 * a / 8) (τ := 5 * a / 4) hd.cur hd.ch hb.ch hf hc hd.far hb.far (by linarith) hd.bdd hb.bdd
    (Tfn.mono tu (le_max_left E₁ E₂)) (fun y hy => u1 _ ⟨⟨5 * a / 4, y⟩, Complex.mem_reProdIm.2 ⟨⟨le_rfl, le_rfl⟩, hy⟩, rfl⟩) hu0
    (Tfn.mono tv (le_max_right E₁ E₂)) b1 b2 k1 hT (fun t ht => h1 _ (t1 t ht)) k2
  exact hC d b h e e u U v i hCut Q.E.w (w_closed hQ.box) ({ℓ | LowG Q ℓ} ∩ A) ((meas_low hQ).inter hA)
    fun ℓ hℓ => ⟨hℓ.1.stop, fun p hp => hu0 p (h2 p (low_trace hQ hℓ.1 hp))⟩

/-! ### The two tests -/

theorem high_low_false {h h' : ℝ} (hh : h' ≤ h) {p : Sph} (h1 : high h p) (h2 : low h' p) : False := by
  rcases h1 with rfl | h1
  · rcases h2 with h2 | h2
    · exact OnePoint.coe_ne_infty _ h2.symm
    · exact h2.1 rfl
  · rcases h2 with h2 | h2
    · exact h1.1 h2
    · linarith [h1.2, h2.2]

theorem below_ray (ha : 1 ≤ a) (h0 : 0 < θ) (h1 : θ < π / 8) : Below a (rayT a θ) := by
  have hπ := Real.pi_lt_four
  rintro p (hp | ⟨z, hz, rfl⟩) hh
  · rcases hp with h2 | ⟨ζ, hζ, rfl⟩
    · exact high_low_false (by linarith) hh h2
    · have h3 := N10_9Fin.high_log.1 hh
      have h4 : ζ.re < θ / 64 := hζ.1
      linarith
  · have h3 := N10_9Fin.high_log.1 hh
    have h4 : z.re ≤ 2 := hz.2.2.2
    have h5 : (((θ / 32 : ℝ) : ℂ) * z + ((θ : ℝ) : ℂ) * Complex.I).re = θ / 32 * z.re := by simp
    rw [h5] at h3
    nlinarith

theorem below_lft {e : End} {γ : Curve} (ha : 1 ≤ a) (h0 : 0 < θ) (h1 : θ < π / 8) (hγ : ModelIn a θ γ) (hG : Fits a θ G (turn e γ)) :
    ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ, 0 < σ → σ ≤ σ₀ → Below a (lftT a σ (turn e γ) G) := by
  obtain ⟨σ₀, hσ, hS⟩ := N14_1FinTrcCor.slices a θ ha h0 h1 e γ hγ G hG
  have area : ∀ p ∈ G.area, ¬ high (9 * a / 8) p := fun p hp h2 => (hG.low hp).1 (N10_8Fin.high_mono (by linarith) h2)
  refine ⟨σ₀, hσ, fun σ i0 i1 p hp hh => ?_⟩
  rcases hp with ((h2 | h2) | h2) | ⟨z, hz, rfl⟩
  · exact high_low_false (by linarith) hh h2
  · obtain ⟨z, hz, hz'⟩ : ∃ z : ℂ, pt z ∈ nbr σ (G.toV (turn e γ)) ∧ high (9 * a / 8) (pt z) := by
      obtain ⟨_, hq, ⟨z, rfl⟩⟩ := mem_closure_iff.1 (OnePoint.denseRange_coe p) _ ((isOpen_nbr σ (G.toV (turn e γ))).inter (N14_1.isOpen_high (9 * a / 8))) ⟨h2, hh⟩
      exact ⟨z, hq⟩
    have hz0 : z ≠ 0 := by
      rintro rfl
      exact N14_1FinTrcFwd.not_high_zero _ hz'
    have e1 : pt z = logPoint (Complex.log z) := by show pt z = pt _; rw [Complex.exp_log hz0]
    rw [e1] at hz hz'
    obtain ⟨q, hq, hd⟩ := hz
    exact (hS _).1 (by linarith [N10_9Fin.high_log.1 hz']) ⟨q, hq, hd.trans_le i1⟩
  · exact area p (tipZone_area G h2) hh
  · exact area _ ⟨z, hz.1, rfl⟩ hh

theorem apart_of (s : Side) {C : Set Sph} (hC : IsClosed C) (h : ∀ y ∈ Icc (9 * a / 8) (5 * a / 4), logPoint ⟨y, bankCoord s⟩ ∉ C) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q ∈ C, ∀ y ∈ Icc (9 * a / 8) (5 * a / 4), δ ≤ sdist q (logPoint ⟨y, bankCoord s⟩) := by
  have cK : IsCompact (pt '' (Complex.exp '' (Icc (9 * a / 8) (5 * a / 4) ×ℂ Icc (bankCoord s) (bankCoord s)))) :=
    (box_compact _ _ _ _).image OnePoint.continuous_coe
  obtain ⟨δ, hδ, h1⟩ := N14_1FinTrcLfi.gap cK hC (disjoint_left.2 (by
    rintro _ ⟨_, ⟨ζ, hζ, rfl⟩, rfl⟩ h2
    obtain ⟨i1, i2⟩ := Complex.mem_reProdIm.1 hζ
    have := h _ i1
    rw [show (⟨ζ.re, bankCoord s⟩ : ℂ) = ζ from Complex.ext rfl (le_antisymm i2.1 i2.2)] at this
    exact this h2))
  refine ⟨δ, hδ, fun q hq y hy => ?_⟩
  by_contra h2
  exact h1 _ ⟨_, ⟨⟨y, bankCoord s⟩, Complex.mem_reProdIm.2 ⟨hy, ⟨le_rfl, le_rfl⟩⟩, rfl⟩, rfl⟩ q
    (by rw [CurveBorel.sdist_comm]; exact not_le.1 h2) hq

theorem apart_ray (ha : 1 ≤ a) (h0 : 0 < θ) (h1 : θ < π / 8) : Apart .left a (rayT a θ) := by
  have hπ := Real.pi_pos
  obtain ⟨δ, hδ, h⟩ := apart_of (a := a) .left (C := {p | ¬ low (3 * a / 2) p} ∪ pt '' (Complex.exp '' (Icc 0 (2 * a) ×ℂ Icc 0 (2 * θ))))
    ((N10_9Fin.isClosed_not_low _).union ((box_compact _ _ _ _).image OnePoint.continuous_coe).isClosed) (by
      rintro y hy (h2 | ⟨_, ⟨ζ, hζ, rfl⟩, e⟩)
      · exact h2 (N10_9Fin.low_log.2 (by show y < _; linarith [hy.2]))
      · obtain ⟨-, i2⟩ := Complex.mem_reProdIm.1 hζ
        have h3 := N14_1FinTrcCor.exp_inj i2.1 (by linarith [i2.2]) (show (0 : ℝ) ≤ π from hπ.le) (show π ≤ π from le_rfl) (OnePoint.coe_injective e)
        have h4 : ζ.im = π := congrArg Complex.im h3
        linarith [i2.2])
  refine ⟨δ, hδ, fun q hq => h q ?_⟩
  rcases hq with h2 | ⟨ζ, hζ, rfl⟩
  · exact .inl fun h3 => high_low_false le_rfl h2 h3
  · have h3 : θ / 32 < ζ.re := hζ.1
    have h4 := abs_lt.1 (show |ζ.im - θ| < θ / 8 from hζ.2)
    rcases le_or_gt ζ.re (2 * a) with h5 | h5
    · exact .inr ⟨_, ⟨ζ, Complex.mem_reProdIm.2 ⟨⟨by linarith, h5⟩, ⟨by linarith, by linarith⟩⟩, rfl⟩, rfl⟩
    · exact .inl fun h6 => by linarith [N10_9Fin.low_log.1 h6]

theorem apart_lft {e : End} {γ : Curve} (ha : 1 ≤ a) (h0 : 0 < θ) (hγ : ModelIn a θ γ) (hG : Fits a θ G (turn e γ)) :
    ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ, 0 < σ → σ ≤ σ₀ → Apart .right a (lftT a σ (turn e γ) G) := by
  have hA := arm_turn hγ.toModel e
  set Γ := turn e γ
  have cΓ : IsClosed Γ.trace := (isCompact_Icc.image_of_continuousOn (run_cont Γ)).isClosed
  obtain ⟨δ₁, d1, h1⟩ := apart_of (a := a) .right cΓ fun y _ => hA.clear _ le_rfl (by show (0 : ℝ) ≤ _; linarith)
  obtain ⟨δ₂, d2, h2⟩ := apart_of (a := a) .right (C := {p | ¬ low (3 * a) p} ∪ band 0 (a / 4))
    ((N10_9Fin.isClosed_not_low _).union (N10_9Fin.isClosed_band _ _)) (by
      rintro y hy (h3 | h3)
      · exact h3 (N10_9Fin.low_log.2 (by show y < _; linarith [hy.2]))
      · exact h3.1 (N10_9Fin.high_log.2 (by show _ < y; linarith [hy.1])))
  refine ⟨δ₁ / 2, by linarith, fun σ i0 i1 => ⟨min (δ₁ / 2) δ₂, lt_min (by linarith) d2, fun q hq y hy => ?_⟩⟩
  rcases hq with h3 | ⟨p, hp, hd⟩ | h3
  · exact (min_le_right _ _).trans (h2 q (.inl fun h4 => high_low_false le_rfl h3 h4) y hy)
  · have h4 := h1 p (after_sub Γ (w_closed hG.valid) hp) y hy
    have h5 := CurveBorel.sdist_triangle p q (logPoint ⟨y, bankCoord .right⟩)
    exact (min_le_left _ _).trans (by linarith)
  · exact (min_le_right _ _).trans (h2 q (.inr (hG.low (topZone_area G h3))) y hy)

/-- **The lower parts for two words, both sides.** -/
theorem lowS (hk : ordinary k) (s : Side) : LowS s k := by
  intro L B hB
  refine ⟨1, le_rfl, fun a ha θ h0 h1 e γ hγ G hG => ?_⟩
  obtain ⟨σ₁, s1, b1⟩ := below_lft ha h0 h1 hγ hG
  obtain ⟨σ₂, s2, b2⟩ := apart_lft ha h0 hγ hG
  refine ⟨min σ₁ σ₂, lt_min s1 s2, fun σ i0 i1 => ?_⟩
  have a1 := b1 σ i0 (i1.trans (min_le_left _ _))
  have a2 := b2 σ i0 (i1.trans (min_le_right _ _))
  have o1 : (lftT a σ (turn e γ) G).ok := lftT_ok hG
  have o2 := rayT_ok a h0 h1
  cases s
  · exact lowP_of hk o2 o1 (by linarith) (below_ray ha h0 h1) a1 (apart_ray ha h0 h1) hB
  · exact lowP_of hk o1 o2 (by linarith) a1 (below_ray ha h0 h1) a2 hB

end IGBlueprint.Lib.N14_1FinTrc
