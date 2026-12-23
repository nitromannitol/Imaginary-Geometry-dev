import IGBlueprint.Lib.S2_N11_4FrVMeet
import IGBlueprint.Lib.S2_N11_4FreWin
import IGBlueprint.Lib.N9_4FinCnjF
import IGBlueprint.Lib.N7_1Check

/-!
# Node 11.4, the comparison of the reversed chord: the two chords near the launch point

`meet_fixed`: the fixed chord of the box. `meet_rev`: the reversed alternative chord.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex

namespace IGBlueprint
namespace Lib.N11_4FrV

open IGBlueprint.Lib.N14_1FinTrcInn IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre

variable {E : EndBox} {r₀ : ℝ}

theorem ray_ne {s : Side} {x : ℝ} (h : x ∈ s.ray) : x ≠ 0 := by
  rintro rfl
  have k : 0 < s.sign * (0 : ℝ) := h
  rw [mul_zero] at k
  exact lt_irrefl _ k

theorem rc2 (hr : r₀ ∈ Ioo (5 / 2 : ℝ) 4) : Rc (-1) r₀ 2 :=
  ⟨by norm_num, by linarith [hr.1], by linarith [hr.2], by norm_num, by norm_num⟩

theorem vb_frame (hr : r₀ ∈ Ioo (5 / 2 : ℝ) 4) : vb r₀ ⊆ EndBox.frame := (vb_sub r₀).trans (cb_frame (rc hr))

/-- **The fixed chord.** -/
theorem meet_fixed (hE : E.valid) (hr : r₀ ∈ Ioo (5 / 2 : ℝ) 4) {d : ChordData} (hg : d.good) (hw : d.w = Word.bare)
    (hla : d.launch = E.F ⟨r₀, 0⟩) (hgo : d.goal = E.F ⟨-1, 0⟩) (hreg : d.region = E.F '' bx (-1) r₀ 2) :
    Meet E r₀ d := by
  have R := rc2 hr
  obtain ⟨hinj, him, -⟩ := rect_chart hE R (hreg ▸ hg.2.1)
  have hv2 : vb r₀ ⊆ cb (-1) r₀ 2 := fun z hz => ⟨Ioc_subset_Icc_self hz.1, by linarith [hz.2]⟩
  have hlast : d.f pole ∉ E.F '' vb r₀ := by
    rw [show d.f pole = E.F ⟨-1, 0⟩ from hgo]
    exact im_notMem hE R (vb_frame hr) (left_mem R (z0 R)) fun k => lt_irrefl _ k.1.1
  have hwall : ∀ z ∈ wl r₀ (5 / 4), E.F z ∉ d.region := fun z hz => by
    rw [hreg]
    exact im_notMem hE R (bx_frame R) (hv2 (wl_vb hr hz)) fun k => k.1.2.ne hz.1
  refine ⟨hg, hla, ?_, hwall, fun z hz u hu e v hv e' => hinj hv hu (e'.trans e.symm), fun u hu hu' => ?_, hlast,
    fun u hu z hz hz1 hz2 e => ?_⟩
  · rw [hreg]
    exact image_mono fun z hz => ⟨hz.1, by linarith [hz.2]⟩
  · have huh : u ∉ half := fun k => by
      obtain ⟨z, hz, e⟩ := hu'
      exact hwall z hz (e ▸ mem_image_of_mem _ k)
    rcases boundary_cases hu huh with k | k | ⟨s, x, hx, k⟩
    · exact Or.inl k
    · exact absurd (image_mono (wl_vb hr) (k ▸ hu')) hlast
    · refine Or.inr ⟨s, x, hx, k, ?_, ?_⟩
      · rw [hw, cum_eq]
        cases s <;> simp [Word.bare, Word.atSide, Side.select]
      · rw [hw]
        refine notMem_marks (ray_ne hx) fun t p hp => ?_
        cases t <;> simp [Word.bare, Word.atSide, Side.select] at hp
  · obtain ⟨w, hw', e'⟩ : d.f u ∈ E.F '' cb (-1) r₀ 2 := him ▸ mem_image_of_mem _ hu
    have := hE.2.1 (cb_frame R hw') hz (e'.trans e)
    exact absurd (this ▸ hw'.1.2) (not_le.2 hz1.1)

/-! ### The reversed alternative chord -/

section Rev

variable {J : Junction} {r : Side → ℝ} {K₁ U S : Set Sph} {a : ChordData} {b ℓ : Side → ℝ}

theorem check_word (C : FreeChart J r r₀ K₁ U a b ℓ) (s : Side) :
    a.reverse.w.atSide s = [(0, 0), (s.sign * (b s.opp)⁻¹, r s.opp)] := by
  have hb : ∀ t, b t ≠ 0 := fun t => ((C.short t).1.trans (C.short t).2).ne'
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

theorem rev_ready (C : FreeChart J r r₀ K₁ U a b ℓ) : a.reverse.w.ready := by
  have hb : ∀ t, 0 < (b t)⁻¹ := fun t => inv_pos.2 ((C.short t).1.trans (C.short t).2)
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

theorem exchange_cl {u : Sph} (hu : u ∈ closure half) : exchange u ∈ closure half :=
  N16_1Fin.mob_exchange.closed hu

theorem exchange_half (u : Sph) : exchange u ∈ half ↔ u ∈ half := by
  have h := N16_1Fin.mob_exchange.half.mapsTo
  refine ⟨fun k => ?_, fun k => h k⟩
  have := h k
  rwa [N3_2.exchange_exchange] at this

theorem rev_region (a : ChordData) : a.reverse.region = a.region := by
  show (a.f ∘ exchange) '' half = a.f '' half
  rw [image_comp, N16_1Fin.mob_exchange.half.image_eq]

theorem rev_good (C : FreeChart J r r₀ K₁ U a b ℓ) : a.reverse.good := by
  refine ⟨rev_ready C, ?_, ?_⟩
  · rw [rev_region]
    exact N16_1Fin.mob_exchange.pre C.good.2.1
  · rw [rev_region]
    exact C.good.2.2

/-- **The reversed alternative chord.** -/
theorem meet_rev (hE : (J.box .free).F.box.valid) (hpt : (J.box .free).F.point ∉ half)
    (D : FreeDomain J r₀ K₁ U S) (C : FreeChart J r r₀ K₁ U a b ℓ) :
    Meet (J.box .free).F.box r₀ a.reverse := by
  set E := (J.box .free).F.box with hEd
  have hr := D.range
  have hUK : ∀ p ∈ U, p ∉ K₁ := fun p hp k => region_sub D hp (Or.inr k)
  have hreg : a.reverse.region = U := (rev_region a).trans C.region
  have hb8 : bx (-1) r₀ (5 / 4) ⊆ {z : ℂ | z.re ∈ Ioo (-1) r₀ ∧ |z.im| < 8 / 5} := fun z hz =>
    ⟨hz.1, by linarith [show |z.im| < 5 / 4 from hz.2]⟩
  have hin : E.F '' bx (-1) r₀ (5 / 4) ⊆ U := (image_mono hb8).trans D.inner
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
      · refine C.inj _ (exchange_cl hu) _ (exchange_cl hv) ?_ (e'.trans e.symm)
        show a.reverse.f u ∉ K₁
        rw [e]
        exact hUK _ (hin (mem_image_of_mem _ k))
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
      have hb : 0 < b t := (C.short t).1.trans (C.short t).2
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
          have hbs : 0 < (b s.opp)⁻¹ := inv_pos.2 ((C.short _).1.trans (C.short _).2)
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

end Lib.N11_4FrV
end IGBlueprint
