import IGBlueprint.Lib.N11_4RdgDefs
import IGBlueprint.Lib.S2_N11_4FrVPair
import IGBlueprint.Lib.S2_N11_4FrGRoot
import IGBlueprint.Lib.S2_N11_4FrWCut

/-!
# Node 11.4, the redrawn chord: the reverse comparison, uniformly (`ReverseStepU`)

The proof of `N11_4FrV.reverseStep` read once more: its gate is made in the chart of a third chord, which depends on the
box only, so its constants do not depend on the domain.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex

namespace IGBlueprint
namespace Lib.N11_4Rdg

open IGBlueprint.Lib.N14_1FinTrcInn IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre
open IGBlueprint.Lib.N11_4FrV

/-- Over a point of the domain the chart is one to one. -/
theorem one_over {J : Junction} {r : Side → ℝ} {r₀ : ℝ} {U : Set Sph} {a : ChordData} {b : Side → ℝ}
    (C : BoxChart J r r₀ U a b) {u v : Sph} (hu : u ∈ closure half) (hv : v ∈ closure half) (h : a.f u ∈ U)
    (e : a.f v = a.f u) : v = u := by
  have h1 : a.f u ∈ a.region := C.region.symm ▸ h
  have hu' : u ∈ half := by_contra fun k => N11_4FrW.bd_off C.good hu k h1
  have hv' : v ∈ half := by_contra fun k => N11_4FrW.bd_off C.good hv k (e ▸ h1)
  exact C.good.2.1.1.2.2.1.injOn hv' hu' e

section Rev


variable {J : Junction} {r : Side → ℝ} {r₀ : ℝ} {K₁ U₀ U S : Set Sph} {a : ChordData} {b : Side → ℝ}

theorem check_word (C : BoxChart J r r₀ U a b) (s : Side) :
    a.reverse.w.atSide s = [(0, 0), (s.sign * (b s.opp)⁻¹, r s.opp)] := by
  have hb : ∀ t, b t ≠ 0 := fun t => (C.pos t).ne'
  have hl := C.word .left
  have hr := C.word .right
  cases s
  · show a.w.checkSide .right = _
    unfold Word.checkSide
    rw [word_total_eq, hr]
    simp [Side.sign, Side.opp, hb]
  · show a.w.checkSide .left = _
    unfold Word.checkSide
    rw [word_total_eq, hl]
    simp [Side.sign, Side.opp, hb, inv_neg]

theorem rev_ready (C : BoxChart J r r₀ U a b) : a.reverse.w.ready := by
  have hb : ∀ t, 0 < (b t)⁻¹ := fun t => inv_pos.2 (C.pos t)
  refine ready_of_cum0 ((N7_1K.ordered_iff _).2 ⟨?_, ?_⟩) fun s => ?_
  · have e : a.reverse.w.left = _ := check_word C .left
    rw [e]
    simp [Side.sign, Side.opp, (hb _).le]
  · have e : a.reverse.w.right = _ := check_word C .right
    rw [e]
    simp [Side.sign, Side.opp, (hb _).le]
  · have h1 : ¬ |s.sign * (b s.opp)⁻¹| ≤ 0 := by
      rw [abs_nonpos_iff]
      refine mul_ne_zero ?_ (hb _).ne'
      cases s <;> norm_num [Side.sign]
    rw [cum_eq, check_word C s]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ite_eq_right h1]
    simp

theorem rev_good (C : BoxChart J r r₀ U a b) : a.reverse.good := by
  refine ⟨rev_ready C, ?_, ?_⟩
  · rw [rev_region]
    exact N16_1Fin.mob_exchange.pre C.good.2.1
  · rw [rev_region]
    exact C.good.2.2

/-- **The reversed alternative chord.** -/
theorem meet_rev (hE : (J.box .free).F.box.valid) (hpt : (J.box .free).F.point ∉ half)
    (D : FreeDomain J r₀ K₁ U₀ S) (hU : U ⊆ U₀)
    (hUi : (J.box .free).F.box.F '' {z : ℂ | z.re ∈ Ioo (-1) r₀ ∧ |z.im| < 8 / 5} ⊆ U) (C : BoxChart J r r₀ U a b) :
    Meet (J.box .free).F.box r₀ a.reverse := by
  set E := (J.box .free).F.box with hEd
  have hr := D.range
  have hUK : ∀ p ∈ U, p ∉ K₁ := fun p hp k => region_sub D (hU hp) (Or.inr k)
  have hreg : a.reverse.region = U := (rev_region a).trans C.region
  have hb8 : bx (-1) r₀ (5 / 4) ⊆ {z : ℂ | z.re ∈ Ioo (-1) r₀ ∧ |z.im| < 8 / 5} := fun z hz =>
    ⟨hz.1, by linarith [show |z.im| < 5 / 4 from hz.2]⟩
  have hin : E.F '' bx (-1) r₀ (5 / 4) ⊆ U := (image_mono hb8).trans hUi
  have hK : ∀ z : ℂ, z.re ∈ Icc r₀ (9 / 2) → |z.im| ≤ 8 / 5 → E.F z ∈ K₁ := fun z h1 h2 =>
    D.block (mem_image_of_mem _ ⟨h1, h2⟩)
  have hwK : ∀ z ∈ wl r₀ (5 / 4), E.F z ∈ K₁ := fun z hz =>
    hK z ⟨hz.1.ge, by rw [hz.1]; linarith [hr.2]⟩ (by linarith [show |z.im| < 5 / 4 from hz.2])
  have hwall : ∀ z ∈ wl r₀ (5 / 4), E.F z ∉ a.reverse.region := fun z hz k =>
    hUK _ (hreg ▸ k) (hwK z hz)
  refine ⟨rev_good C, ?_, hreg ▸ hin, hwall, fun z hz u hu e v hv e' => ?_, fun u hu hu' => ?_, ?_,
    fun u hu z hz hz1 hz2 e => ?_⟩
  · show a.f (exchange (pt 0)) = _
    rw [N7_4.exchange_pt_zero]
    exact C.goal.trans D.launch
  · -- one point over each point
    have key : exchange v = exchange u := by
      rcases vb_cases hz with k | k
      · refine one_over C (exchange_cl hu) (exchange_cl hv) ?_ (e'.trans e.symm)
        show a.reverse.f u ∈ U
        rw [e]
        exact hin (mem_image_of_mem _ k)
      · refine C.wall_inj _ (exchange_cl hu) _ (exchange_cl hv) ?_ (e'.trans e.symm)
        show a.reverse.f u ∈ _
        rw [e]
        exact mem_image_of_mem _ ⟨k.1, by linarith [show |z.im| < 5 / 4 from k.2]⟩
    rw [← N3_2.exchange_exchange v, key, N3_2.exchange_exchange]
  · -- the readings
    have huh : exchange u ∉ half := fun k => by
      obtain ⟨z, hz, e⟩ := hu'
      exact hwall z hz (e ▸ mem_image_of_mem _ ((exchange_half u).1 k))
    rcases (C.wall _ (exchange_cl hu) huh).1 hu' with k | ⟨t, x, hx, k, hbx⟩
    · left
      rw [← N3_2.exchange_exchange u, k, N7_4.exchange_pole]
    · have hx0 := ray_ne hx
      have hu1 : u = realPt (-x⁻¹) := by
        rw [← N3_2.exchange_exchange u, k]
        exact N9_4Fin.exch_real hx0
      have hb : 0 < b t := C.pos t
      have hy : -x⁻¹ ∈ t.opp.ray := by
        have hx' : 0 < t.sign * x := hx
        cases t
        · have h1 : x < 0 := by simp only [Side.sign] at hx'; linarith
          show 0 < (1 : ℝ) * (-x⁻¹)
          linarith [inv_lt_zero.2 h1]
        · have h1 : 0 < x := by simp only [Side.sign] at hx'; linarith
          show 0 < (-1 : ℝ) * (-x⁻¹)
          linarith [inv_pos.2 h1]
      have hlt : |(-x⁻¹)| < (b t)⁻¹ := by
        rw [abs_neg, abs_inv]
        exact (inv_lt_inv₀ (abs_pos.2 hx0) hb).2 hbx
      have hoo : ∀ t : Side, t.opp.opp = t := fun t => by cases t <;> rfl
      have hab : ∀ s : Side, |s.sign * (b t)⁻¹| = (b t)⁻¹ := fun s => by
        rw [abs_mul, abs_of_pos (inv_pos.2 hb)]
        cases s <;> norm_num [Side.sign]
      refine Or.inr ⟨t.opp, -x⁻¹, hy, hu1, ?_, ?_⟩
      · rw [cum_eq, check_word C t.opp, hoo]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hab, ite_eq_right (not_le.2 hlt)]
        simp
      · refine notMem_marks (ray_ne hy) fun s p hp e => ?_
        rw [check_word C s] at hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact ray_ne hy e.symm
        · have e1 : s.sign * (b s.opp)⁻¹ = -x⁻¹ := e
          have hbs : 0 < (b s.opp)⁻¹ := inv_pos.2 (C.pos _)
          have hs : -x⁻¹ ∈ s.ray := by
            show 0 < s.sign * (-x⁻¹)
            rw [← e1]
            cases s <;> simp only [Side.sign] <;> linarith
          obtain rfl := ray_side hs hy
          rw [hoo] at e1
          rw [← e1, hab] at hlt
          exact lt_irrefl _ hlt
  · -- the end is on the line
    show a.f (exchange pole) ∉ _
    rw [N7_4.exchange_pole, show a.f (pt 0) = _ from C.launch]
    exact fun k => hpt (hE.2.2 (image_mono (vb_frame hr) k))
  · -- nothing lies over the block
    set O : Set ℂ := {z : ℂ | (r₀ < z.re ∧ z.re < 9 / 2) ∧ |z.im| < 1} with hO
    have hOo : IsOpen O := ((isOpen_lt continuous_const continuous_re).inter
      (isOpen_lt continuous_re continuous_const)).inter (isOpen_lt continuous_im.abs continuous_const)
    have hOi : O ⊆ ins := fun w hw => by
      have := abs_lt.1 hw.2
      exact ⟨⟨by linarith [hw.1.1, hr.1], by linarith [hw.1.2]⟩, by linarith [this.1], by linarith [this.2]⟩
    have h1 : a.reverse.f ⁻¹' (E.F '' O) ∈ 𝓝[half] u :=
      (((rev_good C).2.1.2 u hu).mono subset_closure).preimage_mem_nhdsWithin
        ((box_open_sub hE hOo hOi).mem_nhds (e ▸ mem_image_of_mem _ ⟨hz1, hz2⟩))
    have : (𝓝[half] u).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hu
    obtain ⟨v, ⟨w, hw, e1⟩, hv⟩ := Filter.nonempty_of_mem (inter_mem h1 self_mem_nhdsWithin)
    have h2 : a.reverse.f v ∈ U := hreg ▸ mem_image_of_mem _ hv
    exact hUK _ h2 (e1 ▸ hK w ⟨hw.1.1.le, hw.1.2.le⟩ (by linarith [hw.2]))

end Rev

/-- The reversed words are bounded, all at once. -/
theorem bounded_rev (J : Junction) (r : Side → ℝ) (r₀ : ℝ) : ∃ (N : ℕ) (B : ℝ), ∀ (U : Set Sph) (a : ChordData)
    (b : Side → ℝ), BoxChart J r r₀ U a b → a.reverse.bounded N B := by
  refine ⟨2, |r .left| + |r .right|, fun U a b C s => ⟨by rw [check_word C s]; simp, fun y _ => ?_⟩⟩
  have h1 : |r s.opp| ≤ |r .left| + |r .right| := by
    cases s
    · exact le_add_of_nonneg_left (abs_nonneg _)
    · exact le_add_of_nonneg_right (abs_nonneg _)
  rw [cum_eq, check_word C s]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  split_ifs <;> simp <;> first | exact h1 | positivity

/-- **R7**: the comparison of the reversed chord with the fixed one, with constants chosen before the domain. -/
theorem reverseStepU : ReverseStepU := by
  have h : GateStep := N11_4FrG.gateStep
  intro J hJ r₀ K₁ U₀ S D r
  have hbox := hJ.models.midBox J.i
  have hin : Inner (J.box .free).F := hJ.models.midInner J.i
  have hv : N11_4R.boxValid (J.box .free).F J.N J.H := hbox.valid
  have hE : (J.box .free).F.box.valid := hv.1
  have hr := D.range
  have R := rc hr
  have hz0 : (pt 0 : Sph) ∉ half := by
    have := realPt_notMem 0
    simpa [realPt] using this
  have hpt : (J.box .free).F.point ∉ half := fun k => hz0 ((turn_mem_half _ _).1 k)
  have D₂ : Meet (J.box .free).F.box r₀ (J.box .free).F.fixed :=
    meet_fixed hE hr hv.2.2.2.2.2.2.2.2.1 hv.2.2.2.2.2.2.2.2.2.1 D.launch D.goal D.region
  obtain ⟨m, m1, m2, m3, m4, m5⟩ := exists_mid hE R
  have M : Mid (J.box .free).F.box r₀ m := ⟨m1, m2, m3, m4, m5⟩
  obtain ⟨ℓ, hℓ, hseg, hend⟩ := exists_len hE R m1 m3 m4 m5
  obtain ⟨core, gate, δ, hδ, hQ, hT1, hT2, hfit, hpo, hcap, Z, hZh, hZc, hZg, hZd, hZe⟩ := h m m1 ℓ hℓ
    (fun s x hx hs => by
      refine absurd hx (notMem_marks (ray_ne hs) fun t p hp => ?_)
      rw [m2] at hp
      cases t <;> simp [Word.bare, Word.atSide, Side.select] at hp)
    _ (low_compact hE hr m1) (low_seg hE hr M hseg)
  obtain ⟨N₀, B₀, -, n0⟩ := exists_bounded m
  obtain ⟨N₁, B₁, n1⟩ := bounded_rev J r r₀
  obtain ⟨N₂, B₂, -, n2⟩ := exists_bounded (J.box .free).F.fixed
  set N := max N₀ (max N₁ N₂) with hN
  set B := max B₀ (max B₁ B₂) with hB
  have hQv := hQ N B (bounded_mono n0 (le_max_left _ _) (le_max_left _ _))
  set Q : Partition 1 := ⟨m, core, gate⟩ with hQd
  have hG : IsCompact (gate 0 '' transverse) :=
    isCompact_transverse.image_of_continuousOn ((hQv.2.2.1 0).1.mono transverse_subset_withRails)
  have hGs : gate 0 '' transverse ⊆ half ∪ seg ℓ := by
    rintro _ ⟨z, hz, rfl⟩
    exact hfit (gate_mem_fitDom Q 0 (transverse_subset_withRails hz))
  -- one chord near the launch point
  have key : ∀ d : ChordData, Meet (J.box .free).F.box r₀ d → d.bounded N B → ∃ φ : SphereMap,
      Comparison.validW (pair d Q φ) N B δ ∧ InjOn φ (fitDom Q) ∧ (pull d Q φ).inCap 0 pole ∧
        (pair d Q φ).shieldsAll (J.box .free).F.rear := by
    intro d Dd hb
    obtain ⟨φ, hφ⟩ := exists_chg hE hr Dd M hℓ hseg
    have hc := cap_of hE hr Dd M hseg hend hφ hG hGs hZh hZc hZd hZe hZg
    obtain ⟨f1, f2, f3⟩ := fit_of m2 hQv hfit hpo hcap hφ hc
    exact ⟨φ, pair_validW hQv f2 hδ Dd.good hb, f1.inj, f3,
      shields_of hE hr Dd M hQv hT1 hT2 f1 fun c hc => rear_trace hv hin hc⟩
  refine ⟨N, B, δ, |level (m.f (gate 0 rCenter))|, hδ, fun U a b hUs hUi C => ?_⟩
  obtain ⟨φ₁, v1, -, c1, s1⟩ := key _ (meet_rev hE hpt D hUs hUi C)
    (bounded_mono (n1 U a b C) ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_left _ _).trans (le_max_right _ _)))
  obtain ⟨φ₂, v2, i2, c2, s2⟩ := key _ D₂
    (bounded_mono n2 ((le_max_right _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _)))
  refine ⟨both a.reverse (J.box .free).F.fixed Q φ₁ φ₂, both_validW hQv v1 v2 i2 c1 c2, fun i => ?_, rfl, rfl, fun t => ?_⟩
  · rw [Subsingleton.elim i 0]
    have e : (pull a.reverse Q φ₁).place 0 rCenter = m.f (gate 0 rCenter) :=
      v1.2.2.2.2.1 0 (show rCenter ∈ withRails by refine ⟨?_, ?_, ?_⟩ <;> norm_num [rCenter])
    show |level ((pull a.reverse Q φ₁).place 0 rCenter)| ≤ _
    rw [e]
  · cases t
    · exact s1 false
    · exact s2 false

#print axioms reverseStepU

end Lib.N11_4Rdg
end IGBlueprint
