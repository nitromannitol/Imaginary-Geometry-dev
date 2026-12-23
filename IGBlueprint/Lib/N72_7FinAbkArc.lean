import IGBlueprint.Lib.N72_7FinAbkPic
import IGBlueprint.Lib.N72_7FinAbtShe
import IGBlueprint.Lib.N72_7FinCwaTip

/-!
# Node 72.7, `AbkNew`: the free arc beyond the collision point

`Fr W τ α g`: the path of the driver `W` comes for the first time to the point `α` of the circle at the time `τ`, and the arc from `α` to `g` is not visited.
`fr_of`: this holds at a late time before the collision. `Fr.real`: the chart `em W τ` maps a real interval `(0, δ]` into this arc.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Abk

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit T Good all_offset)
open IGBlueprint.Lib.N72_3Fin.Lap (em em_cont em_int)
open IGBlueprint.Lib.N72_3Fin.Roo (back_real back_order acc_inj acc_near arc_alive first_out)
open IGBlueprint.Lib.N23_1 (radialCoverInv radialCoverInv_spec radialCoverTip radialCoverTip_exp)
open IGBlueprint.Lib.N23_1Fin (AllGen coverStep coverStep_self continuousOn_backre cis_eq_exp)
open IGBlueprint.Lib.RadSew (shiftW)

/-- **The free arc** from `α` to `g`. -/
structure Fr (W : Angle) (τ : ℝ≥0) (α g : ℝ) : Prop where
  gen : AllGen W
  pos : 0 < τ
  lo : W 0 < α
  lt : α < g
  hi : g < W 0 + 2 * π
  tip : radialCoverTip W τ = α
  first : ∀ u < τ, radialTip W u ≠ cis α
  clear : ∀ ξ ∈ Ioc α g, ∀ u ≤ τ, radialTip W u ≠ cis ξ
  alive : ∀ ξ ∈ Ioc α g, cis ξ ∈ closure (radialDomain W τ)

theorem fr_of {p : ConeProfile} {x : DiskPair} (hG : Good p x.1) : ∃ v₁ < T p x.1, ∀ (v : ℝ≥0) (α : ℝ) (P : Sph), v₁ < v → Ang p x P v α →
    ∃ g, Fr (x.1.rest v).W (T p x.1 - v) α g := by
  obtain ⟨s, hs, hs1, -⟩ := N61_2Fin.tendStep _ _ hG.run
  obtain ⟨v₂, hv₂, h2⟩ := Abt.sheet_near hG
  rw [hG.first] at hs
  refine ⟨max s v₂, max_lt hs hv₂, fun v α P hv hA => ?_⟩
  have hvT := hA.lt
  have hpi := Real.pi_pos
  have hgap : ∀ i, x.1.gap (markedWord p) i v = x.1.V i v - x.1.W v := fun i => by unfold Radial.gap; rw [all_offset, add_zero]
  have hN := hs1 v ((le_max_left _ _).trans_lt hv) (by rw [hG.first]; exact hvT) fun i => by
    have := hA.mark i
    rw [hgap]; unfold fullTurn
    exact ⟨by linarith, by linarith [hA.mem.2]⟩
  obtain ⟨e, g', m, ψ, hg, hfree, hfar, hland, -, -⟩ := N72_5Fin.near_land (by unfold markedWord; simp) all_offset hG.mono hG.run hN
  rw [hG.first] at hfree hland
  have hW0 : shiftW x.1.W v 0 = x.1.W v := by unfold shiftW; rw [add_zero]
  -- the angle of the landing
  have hψ : x.1.W v + ψ = α := by
    have h3 : cis (x.1.W v + ψ) = cis α := hland.tip.symm.trans hA.tip
    rw [cis_eq_exp, cis_eq_exp] at h3
    obtain ⟨n, hn⟩ := N23_1.deck_eq_of_cover_exp_eq h3
    have h4 : x.1.W v + ψ = α + 2 * π * n := by exact_mod_cast hn
    have h5 := hland.mem
    have h6 := hA.mem
    have h7 : (n : ℝ) < 1 := by by_contra h; nlinarith [h5.2, h6.1, not_lt.1 h]
    have h8 : (-1 : ℝ) < n := by by_contra h; nlinarith [h5.1, h6.2, not_lt.1 h]
    have h9 : n = 0 := by
      have : n < 1 := by exact_mod_cast h7
      have : -1 < n := by exact_mod_cast h8
      omega
    rw [h4, h9]; simp
  obtain ⟨i, hi⟩ := hfar.1
  obtain ⟨k, rfl⟩ := (N21_1Pair.cutLabel x.1 (markedWord p) v).surjective i
  rw [N21_1Pair.cutLabel_gap, hgap] at hi
  have hmψ : m < ψ := by have := (hA.mark k).2; linarith
  have he : e = .right := by
    cases e
    · have := hland.ge; simp only [Side.sign] at this; linarith
    · rfl
  subst he
  have hlt : ψ < g' := by have := hland.lt; simpa [Side.sign] using this
  have hgen : AllGen (shiftW x.1.W v) := N28_1Fin.allGen_shift hG.sound.gen v
  have hτ : 0 < T p x.1 - v := tsub_pos_of_lt hvT
  have htip : radialCoverTip (shiftW x.1.W v) (T p x.1 - v) = α := by
    obtain ⟨θ, a1, a2, a3⟩ := h2 v ((le_max_right _ _).trans_lt hv) hvT
    have h3 := radialCoverTip_exp hgen.cont (hgen.gen0 (T p x.1 - v))
    rw [a1, show radialTip (shiftW x.1.W v) (T p x.1 - v) = cis α from hA.tip, cis_eq_exp] at h3
    obtain ⟨n, hn⟩ := N23_1.deck_eq_of_cover_exp_eq h3
    have h4 : θ = α + 2 * π * n := by exact_mod_cast hn
    have h5 := a2 k
    have h6 := hA.mark k
    have h7 : (n : ℝ) < 1 := by by_contra h; nlinarith [hA.mem.1, not_lt.1 h]
    have h8 : (-1 : ℝ) < n := by by_contra h; nlinarith [hA.mem.2, not_lt.1 h]
    have h9 : n = 0 := by
      have : n < 1 := by exact_mod_cast h7
      have : -1 < n := by exact_mod_cast h8
      omega
    rw [a1, h4, h9]; simp
  have hfirst : ∀ u < T p x.1 - v, radialTip (shiftW x.1.W v) u ≠ cis α := fun u hu h => by
    obtain ⟨η, h3, h4⟩ := hland.fresh hmψ.ne
    have h5 := h4 u hu ψ hland.mem hland.lt (by rw [h, hψ])
    exact absurd h3 (not_lt.2 h5)
  have hclear : ∀ ξ ∈ Ioc α (x.1.W v + g'), ∀ u ≤ T p x.1 - v, radialTip (shiftW x.1.W v) u ≠ cis ξ := fun ξ hξ u hu h => by
    -- the lifted value
    have h3 := radialCoverTip_exp hgen.cont (hgen.gen0 u)
    rw [h, cis_eq_exp] at h3
    obtain ⟨n, hn⟩ := N23_1.deck_eq_of_cover_exp_eq h3
    have hn' : radialCoverTip (shiftW x.1.W v) u = ((ξ + 2 * π * n : ℝ) : ℂ) := by rw [hn]; push_cast; ring
    have h4 := (first_out hgen htip (fun w hw => by rw [show radialTip (shiftW x.1.W v) (T p x.1 - v) = cis α from hA.tip]; exact hfirst w hw) hu hn').2
      (by rw [hW0]; exact hA.mem.1)
    -- the free point below
    have hal : cis (x.1.W v + g') ∈ closure (radialDomain (shiftW x.1.W v) u) :=
      closure_mono (N23_1.radialDomain_mono_of_generated (hgen.gen0 _) (hgen.gen0 _) hu) hfree.2
    obtain ⟨y, hy⟩ := N28_2P10.exists_access hgen hal
    have hsp := (radialCoverInv_spec hgen.cont (hgen.gen0 u)).2.2.2.2.2.2
    have key : ∀ k : ℤ, radialCoverInv (shiftW x.1.W v) u ((y + 2 * π * k : ℝ) : ℂ) = ((x.1.W v + g' + 2 * π * k : ℝ) : ℂ) := fun k => by
      have := hsp (y : ℂ) k
      push_cast; rw [this, hy]; push_cast; ring
    have hWv : radialCoverInv (shiftW x.1.W v) u (shiftW x.1.W v u : ℂ) = ((ξ + 2 * π * n : ℝ) : ℂ) := hn'
    have hn1 : (n : ℝ) < 0 := by
      by_contra h5
      have : (0 : ℝ) ≤ 2 * π * n := by have := not_lt.1 h5; positivity
      linarith [hξ.1]
    have hn2 : (n : ℝ) ≤ -1 := by
      have : n < 0 := by exact_mod_cast hn1
      exact_mod_cast (by omega : n ≤ -1)
    rcases (show ξ + 2 * π * n ≤ x.1.W v + g' + 2 * π * ((-1 : ℤ) : ℝ) by push_cast; nlinarith [hξ.2]).eq_or_lt with h5 | h5
    · refine hfree.1 u hu ?_
      rw [h, cis_eq_exp, cis_eq_exp]
      have h6 : (ξ : ℂ) = ((x.1.W v + g' : ℝ) : ℂ) + 2 * π * ((-1 - n : ℤ) : ℂ) := by
        have : ξ = x.1.W v + g' + 2 * π * ((-1 - n : ℤ) : ℝ) := by push_cast at h5 ⊢; linarith
        rw [this]; push_cast; ring
      rw [h6]
      exact Complex.exp_eq_exp_iff_exists_int.2 ⟨-1 - n, by push_cast; ring⟩
    · -- order of the marks: a point below the free point is a copy which is alive
      have h6 := back_order hgen hWv (key (-1)) h5
      obtain ⟨θ, b1, b2, b3, b4⟩ := N72_3Fin.Roo.acc_flow hgen (s := u) (a := x.1.W v + g') (fun w hw => hfree.1 w (hw.trans hu)) hy
      have hc : ContinuousOn (fun r => θ r - shiftW x.1.W v r.toNNReal) (Icc (0 : ℝ) u) :=
        ContinuousOn.sub (fun r hr => (b3 r hr).continuousWithinAt) (hgen.cont.comp continuous_real_toNNReal).continuousOn
      obtain ⟨k, h7⟩ := N72_3Fin.Roo.sheet hc b4
      have h8 := h7 0 ⟨le_rfl, u.2⟩
      have h9 := h7 u ⟨u.2, le_rfl⟩
      simp only [b1, b2, Real.toNNReal_zero, Real.toNNReal_coe, hW0] at h8 h9
      have k1 : (k : ℝ) < 1 := by by_contra h; nlinarith [h8.1, hg.2, not_lt.1 h]
      have k3 : (k : ℝ) ≤ 0 := by
        have : k < 1 := by exact_mod_cast k1
        exact_mod_cast (by omega : k ≤ 0)
      push_cast at h6
      nlinarith [h9.2]
  exact ⟨x.1.W v + g', hgen, hτ, by show shiftW x.1.W v 0 < α; rw [hW0]; exact hA.mem.1, by linarith, by show _ < shiftW x.1.W v 0 + 2 * π; rw [hW0]; linarith [hg.2], htip, hfirst, hclear,
    fun ξ hξ => arc_alive hgen isPreconnected_Ioc hclear ⟨by linarith, le_rfl⟩ hfree.2 ξ hξ⟩

namespace Fr

variable {W : Angle} {τ : ℝ≥0} {α g : ℝ} (h : Fr W τ α g)
include h

theorem zero : em W τ 0 = α := by
  unfold N72_3Fin.Lap.em; rw [mul_zero, add_zero]; exact h.tip

omit h in
theorem em_ofReal (x : ℝ) : em W τ x = radialCoverInv W τ ((W τ + 2 * π * x : ℝ) : ℂ) := by unfold N72_3Fin.Lap.em; push_cast; rfl

omit h in
theorem em_of (y : ℝ) : radialCoverInv W τ y = em W τ (((y - W τ) / (2 * π) : ℝ) : ℂ) := by
  rw [em_ofReal]; congr 2; field_simp; ring

/-- A value on the line comes from the line. -/
theorem of_real {z : ℂ} (hz : 0 ≤ z.im) {c : ℝ} (e : em W τ z = c) : z = (z.re : ℂ) := by
  have h1 := N28_2P10.real_of_value h.gen (N72_3Fin.Lap.em_nonneg (θ := W) (T := τ) hz) e
  rw [N72_3Fin.Lap.em_arg] at h1
  exact Complex.ext (by simp) (by simpa using (mul_eq_zero.1 h1).resolve_left Real.two_pi_pos.ne')

theorem order {x y b c : ℝ} (e : em W τ x = b) (e' : em W τ y = c) (hb : b < c) : x < y := by
  rw [em_ofReal] at e e'
  have := back_order h.gen e e' hb
  nlinarith [Real.two_pi_pos]

/-- **The arc is reached from one place only.** -/
theorem uniq {ξ : ℝ} (hξ : ξ ∈ Ioc α g) {z w : ℂ} (hz : 0 ≤ z.im) (hw : 0 ≤ w.im) (e : em W τ z = ξ) (e' : em W τ w = ξ) : z = w := by
  have h1 := h.of_real hz e
  have h2 := h.of_real hw e'
  rw [h1, em_ofReal] at e
  rw [h2, em_ofReal] at e'
  have h3 := acc_inj h.gen (h.clear ξ hξ) e e'
  rw [h1, h2]; congr 1
  exact mul_left_cancel₀ Real.two_pi_pos.ne' (add_left_cancel h3)

/-- **The collision point is reached from one place only.** -/
theorem uniq0 {z : ℂ} (hz : 0 ≤ z.im) (e : em W τ z = α) : z = 0 := by
  have h1 := h.of_real hz e
  set y : ℝ := W τ + 2 * π * z.re with hy
  have e1 : radialCoverInv W τ y = α := by rw [h1, em_ofReal] at e; exact e
  have e2 : radialCoverInv W τ (W τ) = α := h.tip
  have hτ : (0 : ℝ) < τ := h.pos
  have h2 : ∀ u ∈ Ico (0 : ℝ) τ, (coverStep W u.toNNReal τ y).re = (coverStep W u.toNNReal τ (W τ)).re := fun u hu => by
    have hu' : u.toNNReal < τ := (Real.toNNReal_lt_iff_lt_coe hu.1).2 hu.2
    exact acc_inj h.gen (fun w hw => h.first w (hw.trans_lt hu')) (back_real h.gen e1 hu'.le).2 (back_real h.gen e2 hu'.le).2
  have hc := (continuousOn_backre h.gen τ y (a := 0) le_rfl).sub (continuousOn_backre h.gen τ (W τ) (a := 0) le_rfl)
  have h3 := (hc τ ⟨hτ.le, le_rfl⟩).mono Ico_subset_Icc_self
  have h4 : (𝓝[Ico (0 : ℝ) τ] (τ : ℝ)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico hτ.ne]; exact ⟨hτ.le, le_rfl⟩
  have h5 := tendsto_nhds_unique h3.tendsto (tendsto_const_nhds.congr' (by
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact (sub_eq_zero.2 (h2 u hu)).symm))
  simp only [Real.toNNReal_coe, Pi.sub_apply] at h5
  rw [coverStep_self h.gen τ (by simp), coverStep_self h.gen τ (by simp), Complex.ofReal_re, Complex.ofReal_re, hy] at h5
  have h6 : z.re = 0 := by
    have : 2 * π * z.re = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left Real.two_pi_pos.ne'
  rw [h1, h6]; simp

theorem acc {ξ : ℝ} (hξ : ξ ∈ Ioc α g) : ∃ x : ℝ, 0 < x ∧ em W τ x = ξ := by
  obtain ⟨y, hy⟩ := N28_2P10.exists_access h.gen (h.alive ξ hξ)
  rw [em_of] at hy
  exact ⟨_, h.order (by rw [Complex.ofReal_zero]; exact h.zero) hy hξ.1, hy⟩

/-- **The arc in the chart.** -/
theorem real : ∃ δ > 0, δ < 1 ∧ ∀ x ∈ Ioc (0 : ℝ) δ, ∃ ξ ∈ Ioc α g, em W τ x = ξ := by
  choose! X hX0 hX using fun ξ (hξ : ξ ∈ Ioc α g) => h.acc hξ
  have hg : g ∈ Ioc α g := ⟨h.lt, le_rfl⟩
  have hc : ContinuousOn X (Ioc α g) := fun ξ hξ => by
    refine Metric.continuousWithinAt_iff.2 fun η hη => ?_
    obtain ⟨δ, hδ, h1⟩ := acc_near h.gen (h.clear ξ hξ) (p := W τ + 2 * π * X ξ) (by rw [← em_ofReal]; exact hX ξ hξ) (h.alive ξ hξ) (η := 2 * π * η) (by positivity)
    refine ⟨δ, hδ, fun {b} hb hd => ?_⟩
    obtain ⟨-, y, hy, hy'⟩ := h1 b (by rwa [Real.dist_eq] at hd)
    rw [em_of] at hy
    have h2 := h.uniq hb (by rw [Complex.ofReal_im]) (by rw [Complex.ofReal_im]) hy (hX b hb)
    have h3 : (y - W τ) / (2 * π) = X b := by exact_mod_cast h2
    have h4 : y - (W τ + 2 * π * X ξ) = 2 * π * (X b - X ξ) := by rw [← h3]; field_simp; ring
    rw [h4, abs_mul, abs_of_pos Real.two_pi_pos] at hy'
    rw [Real.dist_eq]; exact lt_of_mul_lt_mul_left hy' Real.two_pi_pos.le
  -- the places come down to `0`
  have hinf : ∀ κ > 0, ∃ ξ ∈ Ioc α g, X ξ < κ := fun κ hκ => by
    by_contra! hcon
    have hs : ∀ n : ℕ, α + (g - α) / (n + 1) ∈ Ioc α g := fun n => by
      have h0 : 0 < g - α := by linarith [h.lt]
      have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      refine ⟨by have := div_pos h0 h1; linarith, ?_⟩
      have := div_le_self h0.le (show (1 : ℝ) ≤ n + 1 by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
      linarith
    have hm : ∀ n : ℕ, X (α + (g - α) / (n + 1)) ∈ Icc κ (X g) := fun n => ⟨hcon _ (hs n), by
      rcases (hs n).2.eq_or_lt with e | e
      · rw [e]
      · exact (h.order (hX _ (hs n)) (hX g hg) e).le⟩
    obtain ⟨x₀, hx₀, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq hm
    have h1 : Tendsto (fun n => em W τ (X (α + (g - α) / ((φ n : ℕ) + 1)) : ℝ)) atTop (𝓝 (em W τ x₀)) := by
      have h2 : Continuous fun x : ℝ => em W τ x := (em_cont h.gen).comp_continuous Complex.continuous_ofReal fun x => by simp
      exact (h2.tendsto x₀).comp hlim
    have h2 : Tendsto (fun n : ℕ => ((α + (g - α) / ((φ n : ℕ) + 1) : ℝ) : ℂ)) atTop (𝓝 (α : ℂ)) := by
      have h3 : Tendsto (fun n : ℕ => α + (g - α) / ((n : ℝ) + 1)) atTop (𝓝 (α + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      rw [add_zero] at h3
      exact (Complex.continuous_ofReal.tendsto α).comp (h3.comp hφ.tendsto_atTop)
    have h3 := tendsto_nhds_unique h1 (h2.congr fun n => (hX _ (hs _)).symm)
    have h4 := h.uniq0 (by simp) h3
    have h5 : x₀ = 0 := by exact_mod_cast h4
    linarith [hx₀.1]
  refine ⟨min (X g) (1 / 2), lt_min (hX0 g hg) (by norm_num), (min_le_right _ _).trans_lt (by norm_num), fun x hx => ?_⟩
  obtain ⟨ξ, hξ, h1⟩ := hinf x hx.1
  obtain ⟨ζ, hζ, e⟩ := isPreconnected_Ioc.intermediate_value hξ hg hc ⟨h1.le, hx.2.trans (min_le_left _ _)⟩
  exact ⟨ζ, hζ, by rw [← e]; exact hX ζ hζ⟩

/-- Points of the arc near `α` come from small places. -/
theorem small {κ : ℝ} (hκ : 0 < κ) : ∃ y₁ > α, ∀ y ∈ Ioo α y₁, y ∈ Ioc α g ∧ ∃ x ∈ Ioo 0 κ, em W τ (x : ℝ) = y := by
  obtain ⟨δ, hδ, -, h1⟩ := h.real
  obtain ⟨y₁, hy, e⟩ := h1 (min δ κ) ⟨lt_min hδ hκ, min_le_left _ _⟩
  refine ⟨y₁, hy.1, fun y hy' => ?_⟩
  have h2 : y ∈ Ioc α g := ⟨hy'.1, hy'.2.le.trans hy.2⟩
  obtain ⟨x, hx, e'⟩ := h.acc h2
  exact ⟨h2, x, ⟨hx, (h.order e' e hy'.2).trans_le (min_le_right _ _)⟩, e'⟩

end Fr

end IGBlueprint.Lib.N72_7Fin.Abk
