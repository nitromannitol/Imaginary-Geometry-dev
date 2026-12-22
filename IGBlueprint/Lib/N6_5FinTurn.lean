import IGBlueprint.Lib.N6_5FinFlips
import IGBlueprint.Lib.N6_5FinCore

/-!
# Node 6.5: the kernels of the two conditional orders reverse

`flips_none`, `flips_one`: the relation `Flips` of the comparison step, for a side without marks
off the origin and for a side with one such site.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N6_5Fin

open IGBlueprint IGBlueprint.Lib.N5_3Fin
open N9_8 (ispec)

variable {k b a : ℝ} {c : Curve} {σ : Side} {v : Word} {p q : Pocket}

/-- Beside a holder without marks on the resampled side. -/
theorem flip_none (h32 : H32) (hk : flowing k) (hb : -2 < b) (hv : v.legal)
    (hno : ∀ m ∈ v.atSide σ, m.1 = 0) (hc : Good c) (ht : Thin σ ∅ c)
    (ht' : Thin σ.opp ∅ (changeEnds c)) :
    (sample k v b σ c).map changeEnds = sample k v.check b σ.opp (changeEnds c) := by
  obtain ⟨x, p, q, hF⟩ := exists_family hc σ
  have hcon : ∀ r, 0 ≤ r → v.cum σ r = v.cum σ 0 := fun r hr => by
    have h1 : ∀ m ∈ v.atSide σ, m.1 = 0 ∨ m.1 = 1 := fun m hm => Or.inl (hno m hm)
    have h2 : high (v.atSide σ) = 0 := by
      unfold high
      refine List.sum_eq_zero fun y hy => ?_
      obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hy
      rw [ite_eq_left (hno m hm)]
    rw [cum_site one_ne_zero h1 hr, cum_site one_ne_zero h1 le_rfl, h2]
    simp
  have hu : ∀ i, (flat σ b (v.cum σ (reach (p i) 1))).legal ∧
      (p i).readsWord v (flat σ b (v.cum σ (reach (p i) 1))) b := fun i => by
    obtain ⟨h1, h2⟩ := reads_flat (b := b) (hF i).2.1 hv fun r r' _ _ => by
      rw [hcon (reach (p i) r) (abs_nonneg _), hcon (reach (p i) r') (abs_nonneg _)]
    exact ⟨flat_legal hb h1, h2⟩
  have hrv := fun i => flat_rev (σ := σ) h32 hk hb (hv.2 σ (reach (p i) 1) (abs_nonneg _))
  obtain ⟨h1, h2, -, G, hG, m1, m2, i1, i2, g1, g2, l1, l2⟩ :=
    flip_laws (flow_ordinary hk) hc hv hb ht ht' hF hu fun i => by
      rw [hrv i]
  have := countable_disks (σ := σ.opp) (good_changeEnds hc)
  exact arms_eq hG m1 m2 i1 i2 g1 g2 fun i => by rw [l1 i, l2 i, hrv i]

/-- A pasted curve misses the mark as soon as its branch misses the unit point. -/
theorem miss_mark {y : Curve} {x : ℝ} (hc : Good c) (hq : ispec c x q) (hs : q.side = σ)
    (hy : Pasted c y σ) (h : realPt q.side.sign ∉ (q.branch y).trace) : realPt x ∉ y.trace := by
  intro hx
  obtain ⟨-, -, -, hin, he⟩ := N6_6Branch.branch_geometry hq.1 hy.2.1 (hy.2.2.2.1 q hq.1 hs)
  have h1 := N6_6Region.pasted_local hq.1 hc.1 hy ⟨hx, Or.inr hq.2.1⟩
  rw [← he] at h1
  obtain ⟨z, hz, hzx⟩ := h1
  rw [← hq.2.2.1] at hzx
  exact h (hq.1.2.2.2.2.1.2 (hin hz) (N9_8.realPt_mem_closure_half _) hzx ▸ hz)

/-- **The factor of the mark on a pasted curve**: that of the holder times that of the branch. -/
theorem mark_factor (ha0 : a ≠ 0) (hone : ∀ m ∈ v.atSide σ, m.1 = 0 ∨ m.1 = a) (hc : Good c)
    (hM : Mate c a p q) (hq0 : q.side = σ.opp) {y : Curve} (hy : Pasted (changeEnds c) y σ.opp)
    {m : ℝ} {w : Word} (hf : Fine w (q.branch y)) :
    Tv k (v.atSide σ) y = Tv k (v.atSide σ) (changeEnds c) *
      Gv k (pin σ b m (high (v.atSide σ))) (q.branch y) := by
  have hc' := good_changeEnds hc
  have n1 : realPt 1 ∉ (q.branch y).trace := by simpa using hf.rat 1 one_ne_zero
  have n2 : realPt (-1) ∉ (q.branch y).trace := by
    simpa using hf.rat (-1) (neg_ne_zero.2 one_ne_zero)
  have hmiss : realPt (-a⁻¹) ∉ y.trace := by
    refine miss_mark hc' hM.snd hq0 hy ?_
    cases h : q.side <;> simpa [Side.sign] using by assumption
  obtain ⟨d1, d2⟩ := branch_chain hc' hM.snd hy hq0 hmiss
  have hmc : realPt (-a⁻¹) ∉ (changeEnds c).trace := N6_6.not_mem_trace hM.snd
  have hyg := good_pasted hy
  have hDy := sideD_pos hyg hmiss
  have hsite : ∀ m ∈ v.atSide σ, m.1 ≠ 0 → m.1 = a := fun m hm h0 => (hone m hm).resolve_left h0
  rw [pin_factor hf.good n1 n2, Tv_eq hyg fun m hm h0 => by rw [hsite m hm h0]; exact hmiss,
    Tv_eq hc' fun m hm h0 => by rw [hsite m hm h0]; exact hmc,
    tilt_site ha0 hone hDy, tilt_site ha0 hone d1, ← hq0, d2,
    Real.mul_rpow d1.le (N6_6.sideD_nonneg _ _)]

/-- Beside a holder missing the only mark of the resampled side. -/
theorem flip_one (h32 : H32) (hk : flowing k) (hb : -2 < b) (hv : v.legal) (ha : a ∈ σ.ray)
    (hone : ∀ m ∈ v.atSide σ, m.1 = 0 ∨ m.1 = a) {C : ℝ≥0∞} (C1 : C ≠ ∞)
    (hS : reverseLaw (chordal k (pin σ b (low (v.atSide σ)) (high (v.atSide σ)))) =
      C • (chordal k (pin σ b (low (v.atSide σ)) (high (v.atSide σ))).check).withDensity
        fun x => ENNReal.ofReal (Gv k (pin σ b (low (v.atSide σ)) (high (v.atSide σ))) x))
    (hc : Good c) (ht : Thin σ ∅ c) (ht' : Thin σ.opp ∅ (changeEnds c)) (hac : realPt a ∉ c.trace) :
    (sample k v b σ c).map changeEnds = weight (sample k v.check b σ.opp (changeEnds c))
      fun y => Tv k (v.atSide σ) y / ((C.toReal)⁻¹ * Tv k (v.atSide σ) (changeEnds c)) := by
  have hk' := flow_ordinary hk
  have ha0 : a ≠ 0 := abs_pos.1 (ray_eq σ ha).2
  have hc' := good_changeEnds hc
  set P0 := pin σ b (low (v.atSide σ)) (high (v.atSide σ)) with hP0
  obtain ⟨hl1, hl2⟩ := low_high hv ha0 hone
  have hP0l : P0.legal := pin_legal hb hl1 hl2
  obtain ⟨p0, q0, hM⟩ := exists_mate hc ha0 hac
  have hp0 : p0.side = σ := N6_6.side_eq_of_sign (N6_6.ispec_sign hM.fst) ha
  have hq0 : q0.side = σ.opp := by rw [hM.side, hp0]
  obtain ⟨x, p, q, hF⟩ := exists_family hc σ
  let i0 : Disks σ.opp (changeEnds c) := diskOf hM.snd.1 hq0
  -- the family with the prescribed pocket at the mark
  let x' := Function.update x i0 a
  let p' := Function.update p i0 p0
  let q' := Function.update q i0 q0
  have hF' : ∀ i, Mate c (x' i) (p' i) (q' i) ∧ (p' i).side = σ ∧ (q' i).side = σ.opp ∧
      (q' i).dom = i.val := by
    intro i
    by_cases h : i = i0
    · subst h
      simp only [x', p', q', Function.update_self]
      exact ⟨hM, hp0, hq0, rfl⟩
    · simp only [x', p', q', Function.update_of_ne h]
      exact hF i
  let u : Disks σ.opp (changeEnds c) → Word :=
    fun i => if i = i0 then P0 else flat σ b (v.cum σ (reach (p' i) 1))
  have hoff : ∀ i, i ≠ i0 → realPt a ∉ (p' i).base := by
    intro i hi hb'
    have h1 := dom_of_base (hF' i).1.fst.1 hM.fst.1 hb' hM.fst.2.1
    have h2 := mates_dom (hF' i).1 hM h1
    exact hi (Subtype.ext (by rw [← (hF' i).2.2.2, h2]; rfl))
  have hu : ∀ i, (u i).legal ∧ (p' i).readsWord v (u i) b := by
    intro i
    by_cases h : i = i0
    · subst h
      simp only [u, ite_true, p', Function.update_self]
      exact ⟨hP0l, reads_pin ha0 hone hM.fst hp0⟩
    · simp only [u, h, ite_false]
      obtain ⟨h1, h2⟩ := reads_flat (b := b) (hF' i).2.1 hv
        (reach_const ha hone (hF' i).1.fst.1 (hF' i).2.1 (hoff i h))
      exact ⟨flat_legal hb h1, h2⟩
  have hrv : ∀ i, i ≠ i0 → reverseLaw (chordal k (u i)) = chordal k (u i).check := by
    intro i h
    simp only [u, h, ite_false]
    exact flat_rev h32 hk hb (hv.2 σ (reach (p' i) 1) (abs_nonneg _))
  have mG : Measurable fun z => ENNReal.ofReal (Gv k P0 z) := (measurable_Gv _ _).ennreal_ofReal
  have hrv0 : reverseLaw (chordal k (u i0)) =
      (chordal k (u i0).check).withDensity fun z => C * ENNReal.ofReal (Gv k P0 z) := by
    simp only [u, ite_true]
    rw [hS]
    exact (withDensity_smul C mG).symm
  obtain ⟨h1, h2, h3, G, hG, m1, m2, i1, i2, g1, g2, l1, l2⟩ :=
    flip_laws hk' hc hv hb ht ht' hF' hu fun i => by
      by_cases h : i = i0
      · subst h
        rw [hrv0]
        exact withDensity_absolutelyContinuous _ _
      · rw [hrv i h]
  have := countable_disks (σ := σ.opp) hc'
  have key := arms_density hG m1 m2 i1 i2 g1 g2 i0 (mG.const_mul C)
    (fun i h => by rw [l1 i, l2 i, hrv i h]) (by rw [l1 i0, l2 i0, hrv0])
  rw [key]
  refine withDensity_congr_ae ?_
  have hq0' : q' i0 = q0 := by simp only [q', Function.update_self]
  have hfin : ∀ᵐ y ∂sample k v.check b σ.opp (changeEnds c), Fine P0 ((q' i0).branch y) :=
    ae_of_ae_map (m2 i0) (by
      rw [l2 i0]
      simp only [u, ite_true]
      exact ae_fine hk' (N7_1K.legal_check hP0l) P0)
  filter_upwards [h3, hfin] with y hy hf
  rw [hq0'] at hf ⊢
  have hA := Tv_pos k (v.atSide σ) (changeEnds c)
  rw [mark_factor (k := k) (b := b) (m := low (v.atSide σ)) ha0 hone hc hM hq0 hy hf, ← hP0]
  rw [← ENNReal.ofReal_toReal C1, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
  congr 1
  rw [mul_comm (Tv k (v.atSide σ) (changeEnds c)), mul_div_mul_right _ _ hA.ne', div_inv_eq_mul,
    mul_comm]

theorem site_ray (hv : v.ordered) {m : ℝ × ℝ} (hm : m ∈ v.atSide σ) (h0 : m.1 ≠ 0) :
    m.1 ∈ σ.ray := by
  obtain ⟨h1, h2, h3, h4⟩ := hv
  obtain ⟨i, hi⟩ := List.mem_iff_get.1 hm
  cases σ
  · have h5 : m.1 ≤ 0 := by rw [← hi]; exact h2 i
    show 0 < -1 * m.1
    have := lt_of_le_of_ne h5 h0
    linarith
  · have h5 : 0 ≤ m.1 := by rw [← hi]; exact h4 i
    show 0 < 1 * m.1
    have := lt_of_le_of_ne h5 h0.symm
    linarith

/-- **The relation of the comparison step.** -/
theorem flips (h32 : H32) (hk : flowing k) (hb : -2 < b) (hv : v.legal) {v' : Word}
    (hv' : v'.legal) (hone : (v.sites σ \ {0}).Subsingleton)
    (hS : ∀ m ρ : ℝ, -2 < m → -2 < m + ρ → Rev k (pin σ b m ρ)) :
    Flips k b v σ (Tv k (v.atSide σ)) (chordal k v') := by
  have hk' := flow_ordinary hk
  have hgood := (ae_fine hk' hv' v).and (ae_fine hk' hv' (flipMarks v))
  by_cases hno : ∀ m ∈ v.atSide σ, m.1 = 0
  · refine ⟨1, one_pos, ?_⟩
    have hT : ∀ y, Tv k (v.atSide σ) y = 1 := fun y => by
      unfold Tv
      refine Finset.prod_eq_one fun i _ => ?_
      rw [ite_eq_left (hno _ (List.get_mem _ i))]
    filter_upwards [hgood] with c hc
    rw [flip_none h32 hk hb hv hno hc.1.good (hc.1.thin σ) (hc.2.changeEnds.thin σ.opp)]
    simp only [hT, weight, mul_one, div_one, ENNReal.ofReal_one]
    exact withDensity_one.symm
  · push Not at hno
    obtain ⟨m, hm, h0⟩ := hno
    have hsite : ∀ n ∈ v.atSide σ, n.1 = 0 ∨ n.1 = m.1 := fun n hn => by
      by_cases h : n.1 = 0
      · exact Or.inl h
      · exact Or.inr (hone ⟨⟨n.2, hn⟩, h⟩ ⟨⟨m.2, hm⟩, h0⟩)
    have hray : m.1 ∈ σ.ray := site_ray hv.1 hm h0
    obtain ⟨hl1, hl2⟩ := low_high hv h0 hsite
    obtain ⟨C, C0, C1, hC⟩ := hS _ _ hl1 hl2
    refine ⟨(C.toReal)⁻¹, inv_pos.2 (ENNReal.toReal_pos C0 C1), ?_⟩
    filter_upwards [hgood] with c hc
    exact flip_one h32 hk hb hv hray hsite C1 hC hc.1.good (hc.1.thin σ)
      (hc.2.changeEnds.thin σ.opp) (hc.1.marks σ m.1 ⟨m.2, hm⟩ h0)

end IGBlueprint.Lib.N6_5Fin
