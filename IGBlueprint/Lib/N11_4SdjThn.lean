import IGBlueprint.Lib.N11_4SdjRoot
import IGBlueprint.Lib.N12_2FinSet
import IGBlueprint.Lib.N7_3

/-!
# Node 11.4: the walks and the wall near a boxed end

* `pull`: an interval of the wall on a bank of a chart comes from an interval of the axis;
* `up_wall`: where the first path of a pass runs along the wall, the wall value is not positive;
* `down_wall`: where the second path runs along the wall, the wall value is not negative.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory

namespace IGBlueprint.Lib.N11_4Sdj

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N7_3Fin
open IGBlueprint.Lib.N9_3Fin (Cht Rim rim_cases rim_real rim_sub cht_exchange)
open IGBlueprint.Lib.N10_7Fin (sgn abs_sgn side_image)
open IGBlueprint.Lib.N12_2Fin (bp bp_cont bp_inj)

/-- **An interval of the wall on a bank.** -/
theorem pull {F : SphereMap} (hF : Cht F) {s s' : Side} {x y : ℝ} (hxy : x < y)
    (h : ∀ t ∈ Icc x y, bp s t ∈ F '' Rim s') (hp : ∀ t ∈ Icc x y, F pole ≠ bp s t) :
    ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ ∀ z ∈ Icc a b, ∃ t ∈ Icc x y, F (bp s' z) = bp s t := by
  set γ : ℝ → Sph := fun t => InverseOn F (closure half) (bp s t) with hγ
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have h0 : ∀ t ∈ Icc x y, γ t ∈ Rim s' ∧ F (γ t) = bp s t := fun t ht => by
    obtain ⟨q, hq, e⟩ := h t ht
    obtain ⟨h1, h2⟩ := N14_1.inverseOn_spec (f := F) (K := closure half) ⟨q, rim_sub s' hq, e⟩
    have h3 : γ t = q := hF.inj h1 (rim_sub s' hq) (h2.trans e.symm)
    exact ⟨h3 ▸ hq, h2⟩
  have hr : ∀ t ∈ Icc x y, ∃ v : ℝ, 0 ≤ s'.sign * v ∧ γ t = realPt v := fun t ht => by
    rcases rim_cases (h0 t ht).1 with h1 | h1
    · exact absurd (h1 ▸ (h0 t ht).2) (hp t ht)
    · exact h1
  obtain ⟨u, v, huv, h1⟩ := N12_1Fin.interval (γ := γ) hxy
    ((N14_1.continuousOn_inverseOn hK hF.cont hF.inj).comp (bp_cont s).continuousOn
      fun t ht => ⟨γ t, rim_sub s' (h0 t ht).1, (h0 t ht).2⟩)
    (fun a ha b hb e => bp_inj s (by rw [← (h0 a ha).2, ← (h0 b hb).2, e]))
    fun t ht => (hr t ht).imp fun _ h => h.2
  have key : ∀ z ∈ Icc u v, 0 ≤ s'.sign * z ∧ ∃ t ∈ Icc x y, F (realPt z) = bp s t := fun z hz => by
    obtain ⟨t, ht, e⟩ := h1 z hz
    obtain ⟨w, hw, e'⟩ := hr t ht
    exact ⟨by rwa [← N7_3Fin.realPt_inj (e'.symm.trans e)], t, ht, by rw [← e]; exact (h0 t ht).2⟩
  have hu := key u ⟨le_rfl, huv.le⟩
  have hv := key v ⟨huv.le, le_rfl⟩
  cases s'
  · refine ⟨-v, -u, by simpa [Side.sign] using hv.1, by linarith, fun z hz => ?_⟩
    obtain ⟨t, ht, e⟩ := (key (-z) ⟨by linarith [hz.2], by linarith [hz.1]⟩).2
    exact ⟨t, ht, by rw [← e]; simp [bp, Side.sign]⟩
  · refine ⟨u, v, by simpa [Side.sign] using hu.1, huv, fun z hz => ?_⟩
    obtain ⟨t, ht, e⟩ := (key z hz).2
    exact ⟨t, ht, by rw [← e]; simp [bp, Side.sign]⟩

variable {p : Pass}

theorem side1_of (hg : p.good) : Side1 p.side p.arc p.retained := (N10_7Fin.data_of_remaining hg).2.2

theorem bp_ray {s : Side} {t : ℝ} (ht : 0 < t) : bp s t ∈ s.physicalRay := ⟨_, by show 0 < s.sign * _; rwa [sgn], rfl⟩

/-- On an interval of the bank over the wall the value of the new wall is the old one. -/
theorem exposed_wall (hg : p.good) {a b x y : ℝ} (ha : 0 ≤ a) (hab : a < b) (hx : 0 < x)
    (h : ∀ z ∈ Icc a b, ∃ t ∈ Icc x y, p.retained.chart (bp p.side z) = bp p.side t) {q : ℝ → Prop}
    (hq : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), q r) :
    ∃ z ∈ Ioo a b, q z ∧ ∃ t ∈ Icc x y, p.remaining.val z = p.data.val t := by
  obtain ⟨z, hz, h1, h2⟩ := N12_1Fin.ae_pick (hg.2.2.2.2.2.2.1.2.2.and hq) ha hab
  obtain ⟨t, ht, e⟩ := h z ⟨hz.1.le, hz.2.le⟩
  have hO : p.original z := by
    show ∀ᶠ c in 𝓝 z, p.retained.chart (realPt (p.side.sign * c)) ∈ p.side.physicalRay
    filter_upwards [Icc_mem_nhds hz.1 hz.2] with c hc
    obtain ⟨t', ht', e'⟩ := h c hc
    rw [show p.retained.chart (realPt (p.side.sign * c)) = bp p.side t' from e']
    exact bp_ray (hx.trans_le ht'.1)
  refine ⟨z, hz, h2, t, ht, h1.trans ?_⟩
  unfold Pass.exposed
  rw [ite_eq_left hO]
  congr 1
  unfold Pocket.atReal
  rw [show p.retained.chart (realPt (p.side.sign * z)) = bp p.side t from e]
  show |((p.side.sign * t : ℝ) : ℂ).re| = t
  rw [Complex.ofReal_re, abs_sgn, abs_of_pos (hx.trans_le ht.1)]

/-- **The first path runs along the wall only where the value is not positive.** -/
theorem up_wall (hg : p.good) {x y : ℝ} (hx : 0 < x) (hxy : x < y) (h : ∀ t ∈ Icc x y, bp p.side t ∈ p.arc.trace) :
    ∃ t ∈ Icc x y, p.data.val t ≤ 0 := by
  have hS := side1_of hg
  obtain ⟨a, b, ha, hab, h1⟩ := pull hS.emb.cht (s := p.side) (s' := p.side) hxy (fun t ht => by rw [side_image hS]; exact h t ht)
    fun t _ => by rw [hS.ends.2]; exact (OnePoint.coe_ne_infty _).symm
  obtain ⟨z, hz, -, t, ht, e⟩ := exposed_wall hg ha hab hx h1 (q := fun _ => True) (.of_forall fun _ => trivial)
  exact ⟨t, ht, e ▸ hg.2.2.2.2.2.2.2 z (ha.trans hz.1.le)⟩

/-- The chart of the second path. -/
def dch (p : Pass) : SphereMap := p.retained.chart ∘ exchange

theorem dch_cht (hg : p.good) : Cht (dch p) := (side1_of hg).emb.cht.comp cht_exchange

theorem down_trace (hg : p.good) (hd : p.down.good) : p.downArc.trace = dch p '' p.down.arc.trace :=
  N19_2.trace_map_eq (side1_of hd).walk.sub (dch_cht hg).cont

theorem dch_pole (hg : p.good) : dch p pole = pt 0 := by
  show p.retained.chart (exchange pole) = _
  rw [N6_3.exchange_pole, (side1_of hg).ends.1]

/-- Points of the wall on the second path come from the bank. -/
theorem down_rim (hg : p.good) (hd : p.down.good) {z : ℝ} (h : realPt z ∈ p.downArc.trace) :
    ∃ q ∈ Rim p.side.opp, q ∈ p.down.arc.trace ∧ dch p q = realPt z := by
  rw [down_trace hg hd] at h
  obtain ⟨q, hq, e⟩ := h
  have hS := side1_of hd
  refine ⟨q, ?_, hq, e⟩
  rcases _root_.IGBlueprint.Lib.N11_1FinSta.closed_cases (hS.walk.sub hq) with h1 | h1 | ⟨v, h1⟩
  · exact absurd (e ▸ (dch_cht hg).up h1) (realPt_not_half z)
  · exact Or.inr (Or.inl h1)
  · rw [h1]
    refine rim_real (not_lt.1 fun h2 => ?_)
    exact disjoint_left.1 hS.walk.off (h1 ▸ hq) (mem_opp.2 h2)

/-- **The second path runs along the wall only where the value is not negative.** -/
theorem down_wall (hg : p.good) (hd : p.down.good) {x y : ℝ} (hx : 0 < x) (hxy : x < y)
    (h : ∀ t ∈ Icc x y, bp p.side t ∈ p.downArc.trace) : ∃ t ∈ Icc x y, 0 ≤ p.data.val t := by
  have hF := dch_cht hg
  obtain ⟨a, b, ha, hab, h1⟩ := pull hF (s := p.side) (s' := p.side.opp) hxy
    (fun t ht => by obtain ⟨q, q1, -, q2⟩ := down_rim hg hd (h t ht); exact ⟨q, q1, q2⟩)
    fun t ht e => by
      rw [dch_pole hg, ← realPt_zero] at e
      have := (mul_eq_zero.1 (N7_3Fin.realPt_inj e).symm).resolve_left (sign_ne _)
      linarith [ht.1]
  have h2 : ∀ z ∈ Icc a b, bp p.side.opp z ∈ p.down.arc.trace := fun z hz => by
    obtain ⟨t, ht, e⟩ := h1 z hz
    obtain ⟨q, q1, q3, q2⟩ := down_rim hg hd (h t ht)
    have e' : q = bp p.side.opp z := hF.inj (rim_sub _ q1) (realPt_mem _) (q2.trans e.symm)
    exact e' ▸ q3
  -- a part with constant value
  set a' := (a + b) / 2 with ha'
  have a0 : 0 < a' := by rw [ha']; linarith
  obtain ⟨c, hc, hv⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 (val_right p.down.data a')
  have hc : a' < c := hc
  set c' := min c b with hc'
  have c1 : a' < c' := lt_min hc (by rw [ha']; linarith)
  set u := (2 * a' + c') / 3 with hu
  set v := (a' + 2 * c') / 3 with hvd
  have u1 : a' < u := by rw [hu]; linarith
  have u2 : u < v := by rw [hu, hvd]; linarith
  have u3 : v < c' := by rw [hvd]; linarith
  have hsub : ∀ z ∈ Icc u v, z ∈ Icc a b ∧ p.down.data.val z = p.down.data.val a' := fun z hz =>
    ⟨⟨by linarith [hz.1], (hz.2.trans u3.le).trans (min_le_right _ _)⟩,
      hv ⟨u1.trans_le hz.1, (hz.2.trans_lt u3).trans_le (min_le_left _ _)⟩⟩
  have u0 := a0.trans u1
  obtain ⟨z₀, hz₀, h3⟩ := up_wall hd u0 u2 fun t ht => h2 t (hsub t ht).1
  rw [(hsub z₀ hz₀).2] at h3
  -- the same part from the first bank
  have v0 := u0.trans u2
  have h4 : ∀ z ∈ Icc v⁻¹ u⁻¹, z⁻¹ ∈ Icc u v := fun z hz => by
    have z0 : 0 < z := (inv_pos.2 v0).trans_le hz.1
    exact ⟨(le_inv_comm₀ u0 z0).2 hz.2, (inv_le_comm₀ z0 v0).2 hz.1⟩
  have hfin : ((fun m : ℝ × ℝ => m.1) '' {m | m ∈ p.remaining.steps}).Finite := Set.Finite.image _ (List.finite_toSet _)
  have h5 : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ (fun m : ℝ × ℝ => m.1) '' {m | m ∈ p.remaining.steps} :=
    compl_mem_ae_iff.2 (hfin.measure_zero _)
  obtain ⟨z, hz, h6, t, ht, e⟩ := exposed_wall hg (inv_nonneg.2 v0.le) ((inv_lt_inv₀ v0 u0).2 u2) hx (y := y) (fun z hz => by
    obtain ⟨t, ht, e⟩ := h1 _ (hsub _ (h4 z hz)).1
    have z0 : 0 < z := (inv_pos.2 v0).trans_le hz.1
    refine ⟨t, ht, ?_⟩
    rw [← e]
    show _ = p.retained.chart (exchange (realPt (p.side.opp.sign * z⁻¹)))
    rw [N13_1Fin.exch_sign (inv_ne_zero z0.ne'), N9_3Fin.opp_opp, inv_inv]; rfl) (ae_restrict_of_ae h5)
  have hz' : z ∈ Icc v⁻¹ u⁻¹ := ⟨hz.1.le, hz.2.le⟩
  have z0 : 0 < z := (inv_pos.2 v0).trans hz.1
  have h7 : p.down.data.val z⁻¹ = -p.remaining.val z := by
    have := flip_val' (N10_7Fin.data_of_remaining hg).1 (inv_pos.2 z0) fun m hm he => h6 ⟨m, hm, he.trans (inv_inv z)⟩
    rwa [inv_inv] at this
  rw [(hsub _ (h4 z hz')).2] at h7
  exact ⟨t, ht, by rw [← e]; linarith⟩

end IGBlueprint.Lib.N11_4Sdj

end
