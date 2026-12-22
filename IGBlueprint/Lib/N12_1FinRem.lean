import IGBlueprint.Lib.N12_1FinOne

/-!
# Node 12.1: the ends of the remaining wall

`rem_ends`: the bottom and the top of the wall that remains after a pass are the negative parts of the
bottom and of the top of the wall of the pass.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Classical NNReal ENNReal

namespace IGBlueprint.Lib.N12_1Fin

open IGBlueprint
open IGBlueprint.Lib.N7_3Fin
open IGBlueprint.Lib.N6_3 (stubSeq)
open IGBlueprint.Lib.N9_3Fin (pieceOf Cht)

variable {k : ℝ} {s : Side} {v : Wall}

/-! ### Real intervals -/

theorem interval {γ : ℝ → Sph} {a b : ℝ} (hab : a < b) (hc : ContinuousOn γ (Icc a b))
    (hi : InjOn γ (Icc a b)) (hr : ∀ t ∈ Icc a b, ∃ y : ℝ, γ t = realPt y) :
    ∃ x y : ℝ, x < y ∧ ∀ z ∈ Icc x y, ∃ t ∈ Icc a b, γ t = realPt z := by
  set w : ℝ → ℝ := fun t => (value (γ t)).re with hw
  have h1 : ∀ t ∈ Icc a b, γ t = realPt (w t) := fun t ht => by
    obtain ⟨y, e⟩ := hr t ht
    show γ t = realPt (value (γ t)).re
    rw [e]; rfl
  have h2 : ContinuousOn w (Icc a b) := fun t ht => by
    have h3 : ContinuousAt value (γ t) := by rw [h1 t ht]; exact N1_1.continuousAt_value _
    exact Complex.continuous_re.continuousAt.comp_continuousWithinAt (h3.comp_continuousWithinAt (hc t ht))
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have h4 : w a ≠ w b := fun e => hab.ne (hi ha hb (by rw [h1 a ha, h1 b hb, e]))
  refine ⟨min (w a) (w b), max (w a) (w b), min_lt_max.2 h4, fun z hz => ?_⟩
  have h5 := intermediate_value_uIcc (by rwa [uIcc_of_le hab.le]) hz
  rw [uIcc_of_le hab.le] at h5
  obtain ⟨t, ht, e⟩ := h5
  exact ⟨t, ht, by rw [h1 t ht, e]⟩

/-- No real interval near `e` lies in `A`. -/
def Thin1 (e : Sph) (A : Set Sph) : Prop :=
  ∃ U ∈ 𝓝 e, ∀ x y : ℝ, x < y → (∀ z ∈ Icc x y, realPt z ∈ U) → ∃ z ∈ Icc x y, realPt z ∉ A

theorem Thin1.near {e : Sph} {A B : Set Sph} (h : Near e A B) (hA : Thin1 e A) : Thin1 e B := by
  obtain ⟨U, hU, h1⟩ := hA
  refine ⟨U ∩ {x | x ∈ A ↔ x ∈ B}, inter_mem hU h, fun x y hxy hz => ?_⟩
  obtain ⟨z, h2, h3⟩ := h1 x y hxy fun z h => (hz z h).1
  exact ⟨z, h2, fun h4 => h3 ((hz z h2).2.2 h4)⟩

theorem thin_of (e : Sph) {A : Set Sph} (h : ∀ x y : ℝ, x < y → ∃ z ∈ Icc x y, realPt z ∉ A) : Thin1 e A :=
  ⟨univ, univ_mem, fun x y hxy _ => h x y hxy⟩

theorem thin_image {f : SphereMap} (hf : Emb f) {A : Set Sph} (hA : A ⊆ closure half)
    (h : ∀ x y : ℝ, x < y → ∃ z ∈ Icc x y, realPt z ∉ A) (x y : ℝ) (hxy : x < y) :
    ∃ z ∈ Icc x y, realPt z ∉ f '' A := by
  by_contra hn
  push Not at hn
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  set γ : ℝ → Sph := fun t => InverseOn f (closure half) (realPt t) with hγ
  have h0 : ∀ t ∈ Icc x y, γ t ∈ A ∧ f (γ t) = realPt t := fun t ht => by
    obtain ⟨q, hq, e⟩ := hn t ht
    obtain ⟨h1, h2⟩ := N14_1.inverseOn_spec (f := f) (K := closure half) ⟨q, hA hq, e⟩
    have h3 : γ t = q := hf.inj h1 (hA hq) (h2.trans e.symm)
    exact ⟨h3 ▸ hq, h2⟩
  obtain ⟨x', y', h1, h2⟩ := interval (γ := γ) hxy
    ((N14_1.continuousOn_inverseOn hK hf.cont hf.inj).comp N4_5ZE.continuous_realPt.continuousOn
      fun t ht => ⟨γ t, hA (h0 t ht).1, (h0 t ht).2⟩)
    (fun a ha b hb e => realPt_inj (by rw [← (h0 a ha).2, ← (h0 b hb).2, e])) fun t ht => by
      obtain ⟨h1, h2⟩ := h0 t ht
      rcases closed_cases (hA h1) with h3 | h3 | h3
      · exact absurd (h2 ▸ hf.up h3) (realPt_not_half t)
      · rw [h3, hf.inf] at h2; exact absurd h2.symm (OnePoint.coe_ne_infty _)
      · exact h3
  obtain ⟨z, hz, h3⟩ := h x' y' h1
  obtain ⟨t, ht, e⟩ := h2 z hz
  exact h3 (e ▸ (h0 t ht).1)

/-! ### The walk seen from the retained pocket -/

/-- The shore of the pocket which is the walk. -/
def shore (s : Side) (r : Pocket) (x : ℝ) : Sph := r.chart (realPt (s.sign * x))

section Shore

variable {A : Curve} {r : Pocket}

theorem shore_mem (h : Side1 s A r) {x : ℝ} (hx : 0 < x) : shore s r x ∈ A.openTrace := by
  rw [← N9_3Fin.S1.bank_opp h]
  exact ⟨_, ⟨s.sign * x, by show 0 < s.sign * (s.sign * x); rw [← mul_assoc, sign_sq]; linarith, rfl⟩, rfl⟩

theorem shore_cont (h : Side1 s A r) : Continuous (shore s r) :=
  h.emb.cont.comp_continuous (N4_5ZE.continuous_realPt.comp (continuous_const.mul continuous_id))
    fun _ => realPt_mem _

theorem shore_inj (h : Side1 s A r) : Function.Injective (shore s r) := fun a b e =>
  mul_left_cancel₀ (sign_ne s) (realPt_inj (h.emb.inj (realPt_mem _) (realPt_mem _) e))

theorem shore_zero (h : Side1 s A r) : Tendsto (shore s r) (𝓝[>] 0) (𝓝 (pt 0)) := by
  have h1 := ((shore_cont h).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have e : shore s r 0 = pt 0 := by unfold shore; rw [mul_zero, realPt_zero]; exact h.ends.1
  rwa [e] at h1

theorem shore_top (h : Side1 s A r) : Tendsto (shore s r) atTop (𝓝 pole) := by
  have h1 := h.emb.cont _ N17_2Chart.pole_mem
  have h2 : Tendsto (fun r : ℝ => realPt (s.sign * r)) atTop (𝓝[closure half] pole) :=
    tendsto_nhdsWithin_iff.2 ⟨real_far s, Eventually.of_forall fun r => realPt_mem _⟩
  have h3 := h1.tendsto.comp h2
  rw [h.emb.inf] at h3
  exact h3

/-- Beside a thin part of the walk no point is original. -/
theorem not_original (h : Side1 s A r) {l : Filter ℝ} {e : Sph} (hl : ∀ᶠ x in l, 0 < x)
    (ht : Tendsto (shore s r) l (𝓝 e)) (hA : Thin1 e A.trace) :
    ∀ᶠ x in l, ¬ ∀ᶠ a in 𝓝 x, shore s r a ∈ s.physicalRay := by
  obtain ⟨U, hU, h1⟩ := hA
  filter_upwards [hl, ht.eventually (interior_mem_nhds.2 hU)] with x hx hxU ho
  have h2 : ∀ᶠ a in 𝓝 x, 0 < a ∧ shore s r a ∈ s.physicalRay ∧ shore s r a ∈ U := by
    filter_upwards [lt_mem_nhds hx, ho, (shore_cont h).continuousAt.eventually
      (isOpen_interior.mem_nhds hxU)] with a h3 h4 h5 using ⟨h3, h4, interior_subset h5⟩
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 h2
  have h3 : ∀ t ∈ Icc x (x + δ / 2), 0 < t ∧ shore s r t ∈ s.physicalRay ∧ shore s r t ∈ U := fun t ht => by
    refine h2 ?_
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  obtain ⟨a, b, hab, h4⟩ := interval (γ := shore s r) (show x < x + δ / 2 by linarith)
    (shore_cont h).continuousOn (shore_inj h).injOn fun t ht => by
      obtain ⟨y, -, e⟩ := (h3 t ht).2.1; exact ⟨y, e.symm⟩
  obtain ⟨z, hz, h5⟩ := h1 a b hab fun z hz => by
    obtain ⟨t, ht, e⟩ := h4 z hz; exact e ▸ (h3 t ht).2.2
  obtain ⟨t, ht, e⟩ := h4 z hz
  have h6 := shore_mem h (h3 t ht).1
  rw [N9_3Fin.openTrace_simple h.simple] at h6
  exact h5 (e ▸ h6.1)

/-- Beside a part of the walk along the ray every point is original. -/
theorem on_ray (h : Side1 s A r) {l : Filter ℝ} {e : Sph} (hl : ∀ᶠ x in l, 0 < x)
    (ht : Tendsto (shore s r) l (𝓝 e)) (hA : Near e A.trace (alongRay s).trace) :
    ∀ᶠ x in l, shore s r x ∈ s.physicalRay := by
  filter_upwards [hl, ht.eventually hA] with x hx h1
  have h2 := shore_mem h hx
  rw [N9_3Fin.openTrace_simple h.simple] at h2
  have h3 := h1.1 h2.1
  rw [alongRay_trace] at h3
  rcases h3 with h3 | ⟨y, hy, h3⟩
  · exact absurd (.inr (h3.trans h.fin.symm)) h2.2
  · rcases (show 0 ≤ s.sign * y from hy).eq_or_lt with h4 | h4
    · refine absurd (.inl ?_) h2.2
      rw [h.walk.start, ← h3, (mul_eq_zero.1 h4.symm).resolve_left (sign_ne s), realPt_zero]
    · exact ⟨y, h4, h3⟩

end Shore

/-! ### Reading a wall at its ends -/

theorem ae_pick {q : ℝ → Prop} (h : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), q r) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∃ r ∈ Ioo a b, q r := by
  by_contra hn
  push Not at hn
  have h1 : volume.restrict (Ioi (0 : ℝ)) (Ioo a b) = 0 := measure_mono_null (fun r hr => hn r hr) h
  rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_self_of_subset_left (t := Ioi (0 : ℝ)) (fun r hr => mem_Ioi.2 (ha.trans_lt hr.1)),
    Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h1
  linarith

theorem wall_bottom {w : Wall} (hw : w.valid) {f : ℝ → ℝ} (h : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), w.val r = f r)
    {c : ℝ} (hf : ∀ᶠ r in 𝓝[>] (0 : ℝ), f r = c) : w.bottom = c := by
  have h3 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ m ∈ {m | m ∈ w.steps}, r < m.1 := by
    rw [(List.finite_toSet w.steps).eventually_all]
    exact fun m hm => nhdsWithin_le_nhds (gt_mem_nhds (((valid_iff w).1 hw).2 m hm))
  obtain ⟨b, hb, h4⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 (hf.and h3)
  obtain ⟨r, hr, h5⟩ := ae_pick h le_rfl hb
  obtain ⟨h6, h7⟩ := h4 hr
  rw [← N8_1Fin.val_zero hw, val_const hr.1.le fun m hm h' => by linarith [h7 m hm, h'.2], h5, h6]

theorem wall_top {w : Wall} {f : ℝ → ℝ} (h : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), w.val r = f r)
    {c : ℝ} (hf : ∀ᶠ r in atTop, f r = c) : w.top = c := by
  obtain ⟨b, hb, h1⟩ := val_far w
  obtain ⟨R, hR⟩ := eventually_atTop.1 hf
  obtain ⟨r, hr, h5⟩ := ae_pick h (hb.le.trans (le_max_left b R)) (lt_add_one (max b R))
  rw [← h1 r ((le_max_left _ _).trans hr.1.le), h5, hR r ((le_max_right _ _).trans hr.1.le)]

theorem near_zero {q : ℝ → Prop} (h : ∀ᶠ x in 𝓝[>] (0 : ℝ), q x) : ∀ᶠ x in 𝓝[>] (0 : ℝ), ∀ᶠ a in 𝓝 x, q a := by
  filter_upwards [eventually_eventually_nhdsWithin.2 h, self_mem_nhdsWithin] with x hx h0
  rwa [isOpen_Ioi.nhdsWithin_eq h0] at hx

theorem near_top {q : ℝ → Prop} (h : ∀ᶠ x in atTop, q x) : ∀ᶠ x : ℝ in atTop, ∀ᶠ a in 𝓝 x, q a := by
  obtain ⟨R, hR⟩ := eventually_atTop.1 h
  filter_upwards [eventually_gt_atTop R] with x hx
  exact (lt_mem_nhds hx).mono fun a ha => hR a ha.le

/-! ### The ends of the remaining wall -/

variable {p : Pass}

theorem val_small (v : Wall) (hv : v.valid) : ∀ᶠ y : Sph in 𝓝 (pt 0), v.val |(value y).re| = v.bottom := by
  obtain ⟨b, hb, h⟩ : ∃ b : ℝ, 0 < b ∧ ∀ m ∈ v.steps, b < m.1 := by
    have h3 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ m ∈ {m | m ∈ v.steps}, r < m.1 := by
      rw [(List.finite_toSet v.steps).eventually_all]
      exact fun m hm => nhdsWithin_le_nhds (gt_mem_nhds (((valid_iff v).1 hv).2 m hm))
    obtain ⟨r, h4, h5⟩ := (h3.and self_mem_nhdsWithin).exists
    exact ⟨r, h5, h4⟩
  have h1 : ContinuousAt (fun y : Sph => |(value y).re|) (pt 0) :=
    (Complex.continuous_re.continuousAt.comp (N1_1.continuousAt_value 0)).abs
  have h2 : |(value (pt 0)).re| < b := by
    rw [show value (pt 0) = 0 from rfl]; simpa using hb
  filter_upwards [h1.eventually (gt_mem_nhds h2)] with y hy
  rw [← val_const (abs_nonneg _) fun m hm h' => by linarith [h m hm, h'.2], N8_1Fin.val_zero hv]

theorem val_large (v : Wall) : ∀ᶠ y : Sph in 𝓝 pole, ∀ x : ℝ, y = realPt x → v.val |(value y).re| = v.top := by
  obtain ⟨b, hb, h⟩ := val_far v
  have h0 : IsClosed (pt '' closedBall (0 : ℂ) b) :=
    ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed
  have h1 : pole ∉ pt '' closedBall (0 : ℂ) b := by
    rintro ⟨z, -, e⟩; exact OnePoint.coe_ne_infty _ e
  filter_upwards [h0.isOpen_compl.mem_nhds h1] with y hy x hx
  refine h _ ?_
  rw [hx, show (value (realPt x)).re = x from rfl]
  by_contra hn
  refine hy ⟨((x : ℝ) : ℂ), ?_, hx.symm⟩
  rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]
  exact (not_le.1 hn).le

/-- **The ends of the remaining wall of a regular pass.** -/
theorem rem_ends (hk : ordinary p.k) (hu : p.data.valid) (hR : Regular p) {n : ℕ}
    (h1 : (p.cursor n).done = false) (h2 : (p.cursor (n + 1)).done = true)
    (ht : p.data.top ≤ 0 → Near pole p.arc.trace (alongRay p.side).trace) :
    p.remaining.bottom = min p.data.bottom 0 ∧ p.remaining.top = min p.data.top 0 := by
  obtain ⟨-, g1, g2, g3, -, -, ⟨g4, -, g5⟩, -⟩ := (end_at hk hu hR h1 h2).1
  have hS : Side1 p.side p.arc p.retained :=
    (side1_incident (s := p.side) (A := p.arc) ⟨g1.1, g1.2.2, g3⟩ g2 g1.2.1).2
  have hst := arc_start hk hu hR h1 h2
  obtain ⟨f1, f2⟩ := fst_simple hk hu hR
  have hnear : Near (pt 0) p.arc.trace (fstPiece p).trace := by
    have := (near_of_rel g2 f1 hst).2
    rwa [g1.1] at this
  have horig : ∀ x, p.exposed x = if ∀ᶠ a in 𝓝 x, shore p.side p.retained a ∈ p.side.physicalRay then
      p.data.val |(value (shore p.side p.retained x)).re| else 0 := fun x => rfl
  have hz : ∀ᶠ x : ℝ in 𝓝[>] (0 : ℝ), 0 < x := self_mem_nhdsWithin
  have e0 : fstPiece p = if (passWord p.k p.side p.data).ready then
      (sampleStage (p.k, passWord p.k p.side p.data, p.field)).path else
      pieceOf p.k p.side (p.cursor 0) := by
    split_ifs with hr
    · exact ite_eq_left hr
    · rfl
  constructor
  · refine wall_bottom g4 g5 ?_
    by_cases hb : 0 < p.data.bottom
    · have hr : (passWord p.k p.side p.data).ready := (N8_4Fin.pw_ready hk _ hu).2 hb
      have hthin : Thin1 (pt 0) p.arc.trace := by
        refine Thin1.near hnear.symm (thin_of _ ?_)
        rw [e0, ite_eq_left hr]
        exact (hR 0 rfl hr).thin
      filter_upwards [not_original hS hz (shore_zero hS) hthin] with x hx
      rw [horig, ite_eq_right hx, min_eq_right hb.le]
    · have h3 : Rel stubSeq (fstPiece p) (alongRay p.side) := fst_ray (k := p.k) (s := p.side) hk hu hb p.field
      have h4 := (near_of_rel f1 (ray_good _).1 h3).2
      rw [f2] at h4
      have h5 := on_ray hS hz (shore_zero hS) (hnear.trans h4)
      filter_upwards [near_zero h5, (shore_zero hS).eventually (val_small _ hu)] with x hx hy
      rw [horig, ite_eq_left hx, hy, min_eq_left (not_lt.1 hb)]
  · refine wall_top g5 ?_
    have hz : ∀ᶠ x : ℝ in atTop, 0 < x := eventually_gt_atTop 0
    by_cases hb : 0 < p.data.top
    · have hSt := (st_all hk hu hR n h1).1
      have hr : (p.cursor n).w.ready := by
        by_contra hr
        have h3 := last_of_done hk hu hR h1 h2
        unfold isLast at h3
        rw [ite_eq_right hr] at h3
        exact absurd (last_ray hk hSt hr h3) (not_le.2 hb)
      have hF := hR n h1 hr
      have hthin : Thin1 pole p.arc.trace := by
        refine Thin1.near (near_pole hk hu hR h1 h2).symm (thin_of _ ?_)
        have e : pieceOf p.k p.side (p.cursor n) = (sampleStage (p.k, (p.cursor n).w, (p.cursor n).h)).path :=
          ite_eq_left hr
        rw [e]
        exact thin_image hSt.trav.emb hF.walk.sub hF.thin
      filter_upwards [not_original hS hz (shore_top hS) hthin] with x hx
      rw [horig, ite_eq_right hx, min_eq_right hb.le]
    · have h5 := on_ray hS hz (shore_top hS) (ht (not_lt.1 hb))
      filter_upwards [near_top h5, h5, (shore_top hS).eventually (val_large p.data)] with x hx hx' hy
      obtain ⟨y, -, e⟩ := hx'
      rw [horig, ite_eq_left hx, hy y e.symm, min_eq_left (not_lt.1 hb)]

/-- The curves with the small stubs of a given one. -/
theorem tl_class (c₀ : Curve) : Tl stubSeq {c | Rel stubSeq c c₀} := by
  intro n
  choose g hg hgs using fun m => flt_st.fac n (n + m) (Nat.le_add_right n m)
  refine ⟨⋃ m, g m ⁻¹' {stubSeq (n + m) c₀}, MeasurableSet.iUnion fun m => hg m (measurableSet_singleton _), ?_⟩
  ext c
  simp only [mem_preimage, mem_iUnion, mem_singleton_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨m, h⟩; exact ⟨n + m, by rw [hgs, h]⟩
  · rintro ⟨m, h⟩
    exact ⟨m, by rw [← hgs]; exact flt_st.eq_of_le (Nat.le_add_left m n) h⟩

/-- **The ends of the remaining wall.** -/
theorem rem_ae (hk : ordinary k) (hv : v.valid) : ∀ᵐ h ∂(passWord k s v).field k,
    (upPass k s v h).remaining.bottom = min v.bottom 0 ∧ (upPass k s v h).remaining.top = min v.top 0 := by
  have hp : IsProbabilityMeasure ((passWord k s v).field k) := N7_1F.isProb_word k _
  have hreg := ae_regular' (P := (passWord k s v).field k) (s := s) (Y := fun _ : HField => ()) (U := fun _ => v)
    (H := id) hk (Eventually.of_forall fun _ => hv) (first hk hv)
  have hrel : ∀ᵐ h ∂(passWord k s v).field k, v.top ≤ 0 →
      Rel stubSeq (upPass k s v h).arc.rev ((alongRay s.opp).map exchange) := by
    by_cases ht : v.top ≤ 0
    · have i1 := refI_prob (s := s) hk.1 v.bottom
      have i2 := refT_prob (s := s) hk.1 v.top
      have hN := (tl_class ((alongRay s.opp).map exchange)).compl
      have hG : Tl (two stubSeq stubSeq) (univ ×ˢ {c | Rel stubSeq c ((alongRay s.opp).map exchange)}ᶜ) := fun n => by
        obtain ⟨D, hD, e⟩ := hN n
        exact ⟨univ ×ˢ D, MeasurableSet.univ.prod hD, by rw [← e]; rfl⟩
      have h0 : refT k s v.top {c | Rel stubSeq c ((alongRay s.opp).map exchange)}ᶜ = 0 := by
        unfold refT refI inChart
        rw [ite_eq_right (not_lt.2 ht), Measure.map_apply measurable_exch (hN.measurable flt_st),
          Measure.dirac_apply' _ (measurable_exch (hN.measurable flt_st))]
        refine indicator_of_notMem (fun h => ?_) _
        have h' : ¬ Rel stubSeq ((alongRay s.opp).map exchange) ((alongRay s.opp).map exchange) := h
        exact h' (Rel.refl _)
      filter_upwards [one_null hk hv hG (by rw [Measure.prod_prod, h0, mul_zero])] with h hh _
      by_contra hn
      exact hh ⟨mem_univ _, hn⟩
    · exact Eventually.of_forall fun h h1 => absurd h1 ht
  filter_upwards [hreg, hrel] with h hR hr
  obtain ⟨n, h1, h2⟩ := exists_end (p := upPass k s v h) hk hv hR
  refine rem_ends (p := upPass k s v h) hk hv hR h1 h2 fun ht => ?_
  obtain ⟨-, g1, g2, -⟩ := (end_at (p := upPass k s v h) hk hv hR h1 h2).1
  have ho := (ray_good s.opp)
  have h3 := near_of_rel (N14_1.simple_rev g2) (sc_map N9_3Fin.cht_exchange (c := alongRay s.opp) ⟨ho.1, ho.2.2.2⟩).1 (hr ht)
  rw [N31_6.start_rev, g1.2.1, N14_1.trace_rev_eq] at h3
  have h4 := near_of_rel (sc_rev (c := alongRay s) ⟨(ray_good s).1, (ray_good s).2.2.2⟩).1
    (sc_map N9_3Fin.cht_exchange (c := alongRay s.opp) ⟨ho.1, ho.2.2.2⟩).1 (by
      have := rev_ray s Emb.id
      rw [N61_1.map_id_curve] at this
      exact this)
  rw [N31_6.start_rev, (ray_good s).2.2.1, N14_1.trace_rev_eq] at h4
  exact h3.2.trans h4.2.symm

end IGBlueprint.Lib.N12_1Fin
