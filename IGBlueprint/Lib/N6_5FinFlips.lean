import IGBlueprint.Lib.N6_5FinFlip

/-!
# Node 6.5: reversal of the resampling law beside a holder

* `H32`: the frozen statement of node 3.2; `flat_rev`: its consequence for words without marks;
* `reads_flat`, `reads_pin`: the words read by the incident pockets;
* `flip_none`, `flip_one`: beside a typical holder the reversed resampling law is the resampling
  law of the reversed word, weighted by the factor of the mark, with a normalizer which does not
  depend on the holder.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N6_5Fin

open IGBlueprint IGBlueprint.Lib.N5_3Fin
open N9_8 (ispec)

/-- The frozen statement of node 3.2. -/
def H32 : Prop := ∀ (k a b : ℝ), flowing k → -2 < a → -2 < b → AdjacentReversal k a b

theorem H32.rev (h : H32) {k a b : ℝ} (hk : flowing k) (ha : -2 < a) (hb : -2 < b) :
    reverseLaw (adjLaw k a b) = adjLaw k b a := by
  have h1 : (adjLaw k a b).map Curve.rev = inChart exchange (adjLaw k b a) := (h k a b hk ha hb).1
  have hm : Measurable fun c : Curve => c.map exchange :=
    (N17_2Chart.continuous_mapCurve N17_2Rev.continuous_exchange).measurable
  rw [N7_1.reverseLaw_eq, h1]
  refine map_invol hm fun z => ?_
  rw [N1_1.map_eq_cmap N6_3.iso_exchange, N1_1.map_eq_cmap N6_3.iso_exchange]
  exact N1_1.cmap_invol N6_3.iso_exchange N3_2.exchange_exchange z

variable {k b m ρ a : ℝ} {c : Curve} {σ : Side} {v : Word} {p : Pocket}

theorem flat_check (hk : 0 < k) (hb : -2 < b) (hm : -2 < m) :
    chordal k (flat σ b m).check = chordal k (flat σ.opp b m) := by
  refine N14_1.chordal_eq_of_cum hk (N7_1K.legal_check (flat_legal hb hm)).1 (flat_ordered _ _ _)
    fun s r hr => ?_
  have h1 := check_const (s := σ) (fun r hr => (flat_cum σ b m hr).1) hr
  have h2 := check_const (s := σ.opp) (fun r hr => (flat_cum σ b m hr).2) hr
  rw [opp_opp] at h2
  have h3 := flat_cum σ.opp b m hr
  rw [opp_opp] at h3
  rcases side_or s σ with rfl | rfl
  · rw [h2, h3.2]
  · rw [h1, h3.1]

theorem flat_rev (h : H32) (hk : flowing k) (hb : -2 < b) (hm : -2 < m) :
    reverseLaw (chordal k (flat σ b m)) = chordal k (flat σ b m).check := by
  rw [flat_check hk.1 hb hm]
  cases σ
  · exact h.rev hk hm hb
  · exact h.rev hk hb hm

/-- A pocket on whose base the cumulative is constant reads a word without marks. -/
theorem reads_flat (hs : p.side = σ) (hv : v.legal)
    (h : ∀ r r', 0 < r → 0 < r' → v.cum σ (reach p r) = v.cum σ (reach p r')) :
    -2 < v.cum σ (reach p 1) ∧ p.readsWord v (flat σ b (v.cum σ (reach p 1))) b := by
  refine ⟨hv.2 _ _ (abs_nonneg _), flat_ordered _ _ _, fun r hr => ?_, fun x hx => ?_⟩
  · rw [hs]; exact (flat_cum _ _ _ hr).2
  · obtain ⟨h1, h2⟩ := ray_eq p.side hx
    show _ = v.cum p.side |p.atReal x|
    rw [hs, (flat_cum _ _ _ (abs_nonneg x)).1, h 1 |x| one_pos h2, reach, ← h1]

/-- The mass at the origin and off the origin. -/
def low (l : Marks) : ℝ := (l.map fun m => if m.1 = 0 then m.2 else 0).sum
def high (l : Marks) : ℝ := (l.map fun m => if m.1 = 0 then 0 else m.2).sum

theorem cum_site (ha : a ≠ 0) (h : ∀ m ∈ v.atSide σ, m.1 = 0 ∨ m.1 = a) {r : ℝ} (hr : 0 ≤ r) :
    v.cum σ r = low (v.atSide σ) + if |a| ≤ r then high (v.atSide σ) else 0 := by
  rw [N5_3Fin.cum_list]
  exact one_site ha h hr

theorem low_high (hv : v.legal) (ha : a ≠ 0) (h : ∀ m ∈ v.atSide σ, m.1 = 0 ∨ m.1 = a) :
    -2 < low (v.atSide σ) ∧ -2 < low (v.atSide σ) + high (v.atSide σ) := by
  have h1 := hv.2 σ 0 le_rfl
  have h2 := hv.2 σ |a| (abs_nonneg a)
  rw [cum_site ha h le_rfl, ite_eq_right (not_le.2 (abs_pos.2 ha)), add_zero] at h1
  rw [cum_site ha h (abs_nonneg a), ite_eq_left le_rfl] at h2
  exact ⟨h1, h2⟩

/-- The incident pocket at the mark reads the word with the mark at unit distance. -/
theorem reads_pin (ha : a ≠ 0) (h : ∀ m ∈ v.atSide σ, m.1 = 0 ∨ m.1 = a) (hp : ispec c a p)
    (hs : p.side = σ) :
    p.readsWord v (pin σ b (low (v.atSide σ)) (high (v.atSide σ))) b := by
  refine ⟨pin_ordered _ _ _ _, fun r hr => ?_, fun x hx => ?_⟩
  · rw [hs]; exact (pin_cum _ _ _ _ hr).2
  · obtain ⟨h1, h2⟩ := ray_eq p.side hx
    show _ = v.cum p.side |p.atReal x|
    have e : |p.atReal x| = reach p |x| := by rw [reach, ← h1]
    have e1 : reach p 1 = |a| := by
      have h3 : p.atReal p.side.sign = a := by
        show (value (p.chart (realPt p.side.sign))).re = a
        rw [hp.2.2.1]
        show ((a : ℂ)).re = a
        simp
      rw [reach, mul_one, h3]
    rw [hs, (pin_cum _ _ _ _ (abs_nonneg x)).1, e, cum_site (r := reach p |x|) ha h (abs_nonneg _), ← e1]
    congr 1
    exact if_congr ((reach_mono hp.1).le_iff_le (mem_Ioi.2 one_pos) (mem_Ioi.2 h2)).symm rfl rfl

/-- Off the mark the cumulative is constant along the base. -/
theorem reach_const (ha : a ∈ σ.ray) (h : ∀ m ∈ v.atSide σ, m.1 = 0 ∨ m.1 = a)
    (hp : p.ofChord c) (hs : p.side = σ) (hn : realPt a ∉ p.base) (r r' : ℝ) (hr : 0 < r)
    (hr' : 0 < r') : v.cum σ (reach p r) = v.cum σ (reach p r') := by
  have ha0 : a ≠ 0 := abs_pos.1 (ray_eq σ ha).2
  have key : ∀ r r', 0 < r → 0 < r' → |a| ≤ reach p r → |a| ≤ reach p r' := by
    intro r r' hr hr' h1
    by_contra h2
    push Not at h2
    have hc : IsPreconnected (Ioi (0 : ℝ)) := isPreconnected_Ioi
    obtain ⟨t, ht, e⟩ := hc.intermediate_value (mem_Ioi.2 hr') (mem_Ioi.2 hr) (reach_cont hp)
      ⟨h2.le, h1⟩
    have hray := sign_ray p.side ht
    have hm := N14_1.pocket_atReal_mem_ray hp hray
    have e1 : p.atReal (p.side.sign * t) = a := by
      have h3 := (ray_eq p.side hm).1
      rw [h3, show |p.atReal (p.side.sign * t)| = |a| from e, hs]
      exact (ray_eq σ ha).1.symm
    exact hn (e1 ▸ N5_2Fin.base_atReal hp hray)
  rw [cum_site (r := reach p r) ha0 h (abs_nonneg _), cum_site (r := reach p r') ha0 h (abs_nonneg _)]
  congr 1
  exact if_congr ⟨key r r' hr hr', key r' r hr' hr⟩ rfl rfl

/-! ### The factors -/

theorem exponent_add (k x y : ℝ) :
    reversalExponent k (x + y) = reversalExponent k x + reversalExponent k y := by
  unfold reversalExponent; ring

theorem tilt_site (ha : a ≠ 0) {l : Marks} (h : ∀ m ∈ l, m.1 = 0 ∨ m.1 = a)
    (hD : 0 < sideD c (-a⁻¹)) :
    sideTilt k l c = sideD c (-a⁻¹) ^ reversalExponent k (-high l) := by
  rw [sideTilt_prod]
  unfold high
  induction l with
  | nil => simp [reversalExponent]
  | cons m l ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons,
      ih fun m hm => h m (List.mem_cons_of_mem _ hm)]
    rcases h m List.mem_cons_self with h1 | h1
    · simp [markD, h1]
    · have h2 : m.1 ≠ 0 := h1 ▸ ha
      rw [markD, ite_eq_right h2, ite_eq_right h2, h1, ← Real.rpow_add hD, ← exponent_add]
      congr 2; ring

theorem pin_factor {z : Curve} (hz : Good z) (h1 : realPt 1 ∉ z.trace) (h2 : realPt (-1) ∉ z.trace) :
    Gv k (pin σ b m ρ) z = sideD z σ.opp.sign ^ reversalExponent k (-ρ) := by
  have hs : -(σ.sign)⁻¹ = σ.opp.sign := by cases σ <;> norm_num [Side.sign, Side.opp]
  have hcl : Clear (pin σ b m ρ) z := by
    refine ⟨hz, fun s p hp h0 => ?_⟩
    have : p.1 = 1 ∨ p.1 = -1 := by
      cases σ <;> cases s <;> simp [pin, Side.select, Word.atSide] at hp <;>
        rcases hp with rfl | rfl <;> simp_all
    rcases this with h | h <;> rw [h]
    · exact ⟨h1, by simpa using h2⟩
    · exact ⟨h2, by simpa using h1⟩
  rw [hcl.powers]
  cases σ
  · show sideTilt k [(0, b)] z * sideTilt k [(0, m), (-1, ρ)] z = _
    rw [sideTilt_prod, sideTilt_prod]
    simp [markD, Side.sign, Side.opp]
  · show sideTilt k [(0, m), (1, ρ)] z * sideTilt k [(0, b)] z = _
    rw [sideTilt_prod, sideTilt_prod]
    simp [markD, Side.sign, Side.opp]

end IGBlueprint.Lib.N6_5Fin
