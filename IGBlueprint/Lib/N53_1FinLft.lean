import IGBlueprint.Lib.N53_1FinMea

/-!
# Node 53.1: the logarithms of a label

A fixed label is almost surely off both walls (`off_walls`: each wall has the ray law). So it is in the closed sector exactly if one of its
logarithms is in the open band, and the exponential is injective on the band (`one_lift`). `liftStep'`: the step `LiftStep`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real Classical

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N48_4Fin
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin (pk mem_closure_upSet mem_closure_downSet)
open IGBlueprint.Lib.N42_4Fin (Lq exists_vals aem_walls aem_sector r_pos prob_wp)
open IGBlueprint.Lib.N40_4Fin (walls sector_shift secIdx secIdx_shift measurable_secIdx exists_walls_smp)
open IGBlueprint.Lib.N40_3Fin (of_plaw)
open IGBlueprint.Lib.N40_2Rep (sector_q_lt)
open IGBlueprint.Lib.N29_8Fin (nu)
open IGBlueprint.Lib.N29_7Fin (Fine sheet_zero)

variable {K : ℝ} {p : Seed} {d : Walls} {v : ℂ} {g : PlaneField}

theorem deck_deck (m n : ℤ) (z : ℂ) : deck m (deck n z) = deck (m + n) z := by simp only [deck]; push_cast; ring

theorem exp_deck' (m : ℤ) (z : ℂ) : Complex.exp (deck m z) = Complex.exp z := N29_1.exp_deck m z

theorem deck_inj' {m n : ℤ} {z : ℂ} (h : deck m z = deck n z) : m = n := by
  unfold deck fullTurn at h
  have h1 := congrArg Complex.im (add_left_cancel h)
  simp only [Complex.mul_im, Complex.mul_re, Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, sub_zero, Complex.intCast_re,
    Complex.intCast_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul] at h1
  have h2 : (m : ℝ) = n := mul_left_cancel₀ (by positivity) h1
  exact_mod_cast h2

/-- **A fixed label is not on the walls.** -/
theorem off_walls (hp : p.sector K) (hv : v ≠ 0) : ∀ᵐ x ∂wpField p.r, ∀ s : ℝ,
    Complex.exp ((wallLines p (walls p x)).1.pos s) ≠ v ∧ Complex.exp ((wallLines p (walls p x)).2.pos s) ≠ v := by
  have hg := hp.2.2.1
  have hq := sector_q_lt hp
  obtain ⟨γ, e, j, S, hw⟩ := exists_walls_smp hp (3 * π / 2)
  have h0 : ∀ k, ∀ᵐ x ∂N28_4Fin.plaw p, v ∉ range (e x k).η := fun k => by
    have h1 := N28_4Fin.ae_notMem_range hg hq hv
    rw [← S.map_e k] at h1
    exact ae_of_ae_map (S.meas_e k) h1
  filter_upwards [hw, of_plaw hg S.nice, of_plaw hg (h0 0), of_plaw hg (h0 1)] with x a1 a2 a3 a4 s
  have e1 : (walls p x).1 = (e x.rep 0).sequence := a1.2.1
  have e2 : (walls p x).2 = (nu e j x.rep).sequence := a1.2.2
  have f1 : Fine (e x.rep 0) := (a2 0).2
  have f2 : Fine (nu e j x.rep) := (a2 1).2.addIndex _
  constructor
  · show Complex.exp ((sheets p (π / 2) (walls p x).1 0).pos s) ≠ v
    rw [e1, sheet_zero f1 p, f1.exp]; exact fun h => a3 ⟨s, h⟩
  · show Complex.exp ((sheets p (3 * π / 2) (walls p x).2 0).pos s) ≠ v
    rw [e2, sheet_zero f2 p, f2.exp]; exact fun h => a4 ⟨s, h⟩

/-- The logarithms of a label in the band, when it is off the walls. -/
structure Off (p : Seed) (v : ℂ) (d : Walls) : Prop where
  la : ProperLine (wallLines p d).1.pos
  lc : ProperLine (wallLines p d).2.pos
  inj : InjOn Complex.exp (sectorInterior p d)
  off : ∀ s : ℝ, Complex.exp ((wallLines p d).1.pos s) ≠ v ∧ Complex.exp ((wallLines p d).2.pos s) ≠ v

theorem Off.uniq (h : Off p v d) {i j : ℤ} (hi : deck i v.log ∈ sectorInterior p d) (hj : deck j v.log ∈ sectorInterior p d) : i = j :=
  deck_inj' (h.inj hi hj (by rw [exp_deck', exp_deck']))

/-- A logarithm in the closed sector is in the band. -/
theorem Off.band (h : Off p v d) {w : ℂ} (hw : w ∈ sectorClosed p d) (e : Complex.exp w = v) : w ∈ sectorInterior p d := by
  have h1 : w ∈ upSet (wallLines p d).1.pos := by
    have h2 := (mem_closure_upSet h.la).1 hw.1
    by_contra h3
    obtain ⟨t, ht⟩ := N29_5Fin.mem_range_of_notMem h.la h3 h2
    exact (h.off t).1 (ht ▸ e)
  have h2 : w ∈ downSet (wallLines p d).2.pos := by
    have h2 := (mem_closure_downSet h.lc).1 hw.2
    by_contra h3
    obtain ⟨t, ht⟩ := N29_5Fin.mem_range_of_notMem h.lc h2 h3
    exact (h.off t).2 (ht ▸ e)
  exact ⟨h1, h2⟩

/-- **The label is in the closed sector exactly if a logarithm is in the band.** -/
theorem Off.exists_lift (h : Off p v d) (hv : v ≠ 0) (hm : pt v ∈ expPacked '' packedSector p d) : ∃ j : ℤ, deck j v.log ∈ sectorInterior p d := by
  obtain ⟨y, hy, e⟩ := hm
  rcases hy with rfl | rfl | ⟨w, hw, rfl⟩
  · rw [N42_4Fin.expPacked_neg] at e; exact absurd (OnePoint.coe_injective e).symm hv
  · rw [N42_4Fin.expPacked_one] at e; exact absurd e.symm (OnePoint.coe_ne_infty v)
  have e : Complex.exp w = v := by
    rw [show packed w = pt (pk w) from rfl, N34_5FinPrj.expPacked_pk] at e; exact OnePoint.coe_injective e
  have h1 := h.band hw e
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (e.trans (Complex.exp_log hv).symm)
  refine ⟨n, ?_⟩
  have h3 : deck n v.log = w := by rw [hn]; unfold deck fullTurn; push_cast; ring
  rw [h3]; exact h1

/-- The band moves with the section. -/
theorem band_shf {d' : Walls} {m : ℤ} (la : ProperLine (wallLines p d).1.pos) (lc : ProperLine (wallLines p d).2.pos)
    (h1 : Shf m (wallLines p d).1 (wallLines p d').1) (h2 : Shf m (wallLines p d).2 (wallLines p d').2) (z : ℂ) :
    deck m z ∈ sectorInterior p d' ↔ z ∈ sectorInterior p d :=
  and_congr (h1.sides la z).1 (h2.sides lc z).2

theorem Off.shf {d' : Walls} {m : ℤ} (h : Off p v d)
    (h1 : Shf m (wallLines p d).1 (wallLines p d').1) (h2 : Shf m (wallLines p d).2 (wallLines p d').2) : Off p v d' := by
  refine ⟨h1.line h.la, h2.line h.lc, fun z hz w hw e => ?_, fun s => ?_⟩
  · have a := (band_shf h.la h.lc h1 h2 (deck (-m) z)).1 (by rwa [N48_4Fin.deck_neg'])
    have b := (band_shf h.la h.lc h1 h2 (deck (-m) w)).1 (by rwa [N48_4Fin.deck_neg'])
    have := congrArg (deck m) (h.inj a b (by rw [exp_deck', exp_deck', e]))
    rwa [N48_4Fin.deck_neg', N48_4Fin.deck_neg'] at this
  · rw [h1.pos, h2.pos]
    exact ⟨by rw [Function.comp_apply, exp_deck']; exact (h.off s).1, by rw [Function.comp_apply, exp_deck']; exact (h.off s).2⟩

/-- **Almost every field**: the label in the section of `rep`, and the way to the section of the lower wall. -/
theorem off_ae (hK : narrow K) (hp : p.sector K) (hv : v ≠ 0) : ∀ᵐ x ∂wpField p.r, Off p v (sectorWalls p x.rep) ∧ Off p v (walls p x) ∧
    ∀ j : ℤ, deck (j + secIdx p (sectorField p x)) v.log ∈ sectorInterior p (walls p x) ↔ deck j v.log ∈ sectorInterior p (sectorWalls p x.rep) := by
  filter_upwards [N48_6Fin.realStep K p hK hp, off_walls hp hv] with x a1 a2
  obtain ⟨m, hm⟩ := sector_shift p x
  obtain ⟨h1, h2⟩ := a1.shf m
  have hd : walls p x = sectorWalls p (shift x.rep (m * p.r)) := congrArg (sectorWalls p) hm
  have hs := shape_shf a1.shape h1 h2
  have o1 : Off p v (walls p x) := by
    rw [hd] at a2 ⊢
    exact ⟨h1.line a1.str.la, h2.line a1.str.lc, hs.2.2.2.1, a2⟩
  refine ⟨(hd ▸ o1).shf h1.symm h2.symm, o1, fun j => ?_⟩
  rw [hd, hm, secIdx_shift (r_pos hp), add_comm, ← deck_deck]
  exact band_shf a1.str.la a1.str.lc h1 h2 _

/-- **Step `LiftStep`.** -/
theorem liftStep' : LiftStep := by
  intro K p v hK hp hv
  refine ⟨?_, ?_⟩
  · have hW := aem_walls hp
    have hF := aem_sector hp
    obtain ⟨ℓ, hℓ, hl⟩ := exists_vals hp
    have m1 : ∀ q : ℚ, Measurable fun x => (ℓ (hW.mk _ x)).1 q := fun q =>
      (measurable_pi_apply q).comp (measurable_fst.comp (hℓ.comp hW.measurable_mk))
    have m2 : ∀ q : ℚ, Measurable fun x => (ℓ (hW.mk _ x)).2 q := fun q =>
      (measurable_pi_apply q).comp (measurable_snd.comp (hℓ.comp hW.measurable_mk))
    -- on a measurable set of full measure the values at rational times are those of the walls
    obtain ⟨N, hN, hNm, hNe⟩ := ((ae_of_ae_map hW hl).and hW.ae_eq_mk).exists_measurable_mem
    have hN : ∀ᵐ x ∂wpField p.r, x ∈ N := hN
    let f₁ : WPField p.r → ℝ → ℂ := fun x => if x ∈ N then (wallLines p (walls p x)).1.pos else fun _ => 0
    let f₂ : WPField p.r → ℝ → ℂ := fun x => if x ∈ N then (wallLines p (walls p x)).2.pos else fun _ => 0
    have n1 : ∀ q : ℚ, Measurable fun x => f₁ x q := fun q => by
      have e : (fun x => f₁ x q) = fun x => if x ∈ N then (ℓ (hW.mk _ x)).1 q else 0 := funext fun x => by
        by_cases h : x ∈ N
        · show (if x ∈ N then _ else _ : ℝ → ℂ) q = _
          rw [ite_eq_left h, ite_eq_left h, ← (hNe x h).2]; exact (hNe x h).1.1 q
        · show (if x ∈ N then _ else _ : ℝ → ℂ) q = _
          rw [ite_eq_right h, ite_eq_right h]
      rw [e]; exact Measurable.ite hNm (m1 q) measurable_const
    have n2 : ∀ q : ℚ, Measurable fun x => f₂ x q := fun q => by
      have e : (fun x => f₂ x q) = fun x => if x ∈ N then (ℓ (hW.mk _ x)).2 q else 0 := funext fun x => by
        by_cases h : x ∈ N
        · show (if x ∈ N then _ else _ : ℝ → ℂ) q = _
          rw [ite_eq_left h, ite_eq_left h, ← (hNe x h).2]; exact (hNe x h).1.2 q
        · show (if x ∈ N then _ else _ : ℝ → ℂ) q = _
          rw [ite_eq_right h, ite_eq_right h]
      rw [e]; exact Measurable.ite hNm (m2 q) measurable_const
    have key : ∀ j : ℤ, NullMeasurableSet {x | deck j v.log ∈ sectorInterior p (walls p x)} (wpField p.r) := fun j => by
      obtain ⟨E₁, k1, e1⟩ := N29_1.exists_measurableSet_mem_upSet' (f := f₁) n1 (measurable_const (a := deck j v.log))
      obtain ⟨E₂, k2, e2⟩ := N29_1.exists_measurableSet_mem_downSet (f := f₂) n2 (measurable_const (a := deck j v.log))
      refine (k1.inter k2).nullMeasurableSet.congr ?_
      filter_upwards [hN, off_ae hK hp hv] with x a1 ⟨_, a2, _⟩
      have b1 : f₁ x = (wallLines p (walls p x)).1.pos := ite_eq_left a1
      have b2 : f₂ x = (wallLines p (walls p x)).2.pos := ite_eq_left a1
      have c1 := e1 x (b1 ▸ a2.la)
      have c2 := e2 x (b2 ▸ a2.lc)
      rw [b1] at c1; rw [b2] at c2
      exact propext (and_congr c1 c2)
    have hI : AEMeasurable (fun x => secIdx p (sectorField p x)) (wpField p.r) := (measurable_secIdx p).comp_aemeasurable hF
    let c : ℤ := Classical.epsilon fun _ : ℤ => False
    have h1 : ∀ i : ℤ, NullMeasurableSet {x | cellLift p x.rep v = i} (wpField p.r) := fun i => by
      have h2 : NullMeasurableSet (⋃ m : ℤ, (fun x => secIdx p (sectorField p x)) ⁻¹' {m} ∩ ({x | deck (i + m) v.log ∈ sectorInterior p (walls p x)} ∪
          ((⋂ j : ℤ, {x | deck j v.log ∈ sectorInterior p (walls p x)}ᶜ) ∩ {_x | c = i}))) (wpField p.r) :=
        .iUnion fun m => (hI.nullMeasurableSet_preimage (measurableSet_singleton m)).inter
          ((key _).union ((NullMeasurableSet.iInter fun j => (key j).compl).inter (MeasurableSet.const _).nullMeasurableSet))
      refine h2.congr ?_
      filter_upwards [off_ae hK hp hv] with x ⟨a1, a2, a3⟩
      refine propext ⟨fun h => ?_, fun h => ?_⟩
      · obtain ⟨m, hm, h⟩ := mem_iUnion.1 h
        have hm : secIdx p (sectorField p x) = m := hm
        rcases h with h | ⟨h, h'⟩
        · have h3 := (a3 i).1 (hm ▸ h)
          exact a1.uniq (Classical.epsilon_spec (p := fun j : ℤ => deck j v.log ∈ sectorInterior p (sectorWalls p x.rep)) ⟨i, h3⟩) h3
        · have h4 : (fun j : ℤ => deck j v.log ∈ sectorInterior p (sectorWalls p x.rep)) = fun _ => False :=
            funext fun j => eq_false fun h5 => mem_iInter.1 h _ ((a3 j).2 h5)
          have h5 : c = i := h'
          show Classical.epsilon _ = i
          rw [h4]; exact h5
      · have h : cellLift p x.rep v = i := h
        refine mem_iUnion.2 ⟨_, rfl, ?_⟩
        by_cases h3 : ∃ j : ℤ, deck j v.log ∈ sectorInterior p (sectorWalls p x.rep)
        · left
          have h4 := Classical.epsilon_spec h3
          exact (a3 i).2 (h ▸ h4)
        · right
          refine ⟨mem_iInter.2 fun j h4 => h3 ⟨j - secIdx p (sectorField p x), (a3 _).1 (by rwa [sub_add_cancel])⟩, ?_⟩
          have h4 : (fun j : ℤ => deck j v.log ∈ sectorInterior p (sectorWalls p x.rep)) = fun _ => False :=
            funext fun j => eq_false fun h5 => h3 ⟨j, h5⟩
          have h5 : Classical.epsilon (fun j : ℤ => deck j v.log ∈ sectorInterior p (sectorWalls p x.rep)) = i := h
          rw [h4] at h5; exact h5
    have h2 : NullMeasurable (fun x : WPField p.r => cellLift p x.rep v) (wpField p.r) := fun s _ => by
      rw [← biUnion_of_singleton s, preimage_iUnion₂]
      exact .biUnion (to_countable s) fun i _ => h1 i
    exact h2.aemeasurable
  · filter_upwards [off_ae hK hp hv, N48_6Fin.realStep K p hK hp] with x ⟨a1, _, _⟩ a2 hm n j
    obtain ⟨h1, h2⟩ := a2.shf n
    have h3 := Classical.epsilon_spec (a1.exists_lift hv hm)
    have h4 : deck j v.log = deck n (deck (j - n) v.log) := by rw [deck_deck]; congr 1; ring
    rw [h4, band_shf a1.la a1.lc h1 h2]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := a1.uniq h h3; change j - n = cellLift p x.rep v at this; omega
    · have : j - n = cellLift p x.rep v := by omega
      rw [this]; exact h3

end IGBlueprint.Lib.N53_1Fin
