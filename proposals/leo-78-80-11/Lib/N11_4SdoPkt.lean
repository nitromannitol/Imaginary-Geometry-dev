import IGBlueprint.Lib.N11_4SdoRdv
import IGBlueprint.Lib.N11_4SgsOff
import IGBlueprint.Lib.N11_4SgeBes
import IGBlueprint.Lib.S2_N11_4FirstChord

/-! # Node 11.4, the end of a side: the lane and the wall of the pass

`lane_up`, `wall_up`: the first walk, in the pocket beside the middle. `lane_down`, `wall_down`: the second walk, between the first one and the middle, read from the top.
`drawn_placed`: so a point of the arrival is drawn in a lane (`DrawnV`). -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Classical NNReal

namespace IGBlueprint.Lib.N11_4Sdo
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda
open IGBlueprint.Lib.N7_3Fin
open IGBlueprint.Lib.N9_3Fin (Rim rim_cases rim_real rim_sub cht_exchange)
open IGBlueprint.Lib.N10_7Fin
open IGBlueprint.Lib.N12_2Fin (bp bp_cont bp_inj)
open IGBlueprint.Lib.N11_4Sdy (disk_val)
open IGBlueprint.Lib.N11_4Sdj (Geo Before clear_mono)

variable {A : Scheme} {Φ : Strand A} {x y a : Curve} {v : Wall} {s : Side}

theorem side_mid (hx : Middle x) (s : Side) : Side1 s.opp x (incident x s.sign) := by
  have h1 := N9_3Fin.middle_side1 hx s.opp
  rwa [N9_3Fin.opp_opp] at h1

theorem ray_rim {t : Side} {p : Sph} (h : p ∈ t.physicalRay) : p ∈ Rim t := Or.inr (Or.inr h)

/-- The chart of the pocket on its two banks. -/
theorem pch_rim (hx : Middle x) (s : Side) : pch s x '' Rim s = Rim s ∧ pch s x '' Rim s.opp = x.trace := by
  have S := side_mid hx s
  have h1 := rim_free S
  rw [N9_3Fin.opp_opp] at h1
  exact ⟨h1, side_image S⟩

theorem pch_comp (hx : Middle x) (s : Side) : IsComp (half \ ((alongRay s).trace ∪ x.trace)) (pch s x '' half) := by
  have S := side_mid hx s
  have h := first_region (M := x) s S.chord.2.2.2.1
  have e : (⋃ t : Side, ((if t = s then alongRay s else x) : Curve).trace) = (alongRay s).trace ∪ x.trace := by
    ext q
    simp only [mem_iUnion, mem_union]
    constructor
    · rintro ⟨t, ht⟩
      split_ifs at ht
      exacts [Or.inl ht, Or.inr ht]
    · rintro (h | h)
      · exact ⟨s, by rw [ite_eq_left rfl]; exact h⟩
      · exact ⟨s.opp, by rw [ite_eq_right (by cases s <;> decide)]; exact h⟩
  rw [e] at h
  exact S.image ▸ h

/-! ### The first walk -/

theorem flk_up (hi : Φ.i = true) (x y : Curve) : flk Φ x y Φ.s = alongRay Φ.s := by
  unfold flk; rw [ite_eq_left rfl, ite_eq_left hi]
theorem flk_down (hi : Φ.i = false) (x y : Curve) : flk Φ x y Φ.s = y := by
  unfold flk; rw [ite_eq_left rfl, hi]; rfl
theorem opp_ne (s : Side) : s.opp ≠ s := by cases s <;> decide

theorem flk_union (x y : Curve) : (⋃ t, (flk Φ x y t).trace) = (flk Φ x y Φ.s).trace ∪ x.trace := by
  ext q
  simp only [mem_iUnion, mem_union]
  constructor
  · rintro ⟨t, ht⟩
    by_cases h : t = Φ.s
    · exact Or.inl (h ▸ ht)
    · rw [flk_opp Φ x y h] at ht; exact Or.inr ht
  · rintro (h | h)
    · exact ⟨_, h⟩
    · exact ⟨Φ.s.opp, by rw [flk_opp Φ x y (opp_ne _)]; exact h⟩

theorem lane_up (hi : Φ.i = true) (hx : Middle x) : LaneV Φ x y (pch Φ.s x) (pch Φ.s x '' half) := by
  have S := side_mid hx Φ.s
  have ea : Φ.a = .bottom := by unfold Strand.a; rw [hi]; rfl
  have eb : Φ.b = .top := by unfold Strand.b; rw [hi]; rfl
  obtain ⟨T, hT, -⟩ := exists_disk hx Φ.s
  refine ⟨?_, hT.cht.inj, ?_, ?_, ?_, ?_, fun t => ?_⟩
  · have := (N11_4Sge.chart_ext (freeChord_of_middle hx Φ.s))
    rw [← S.image] at this
    exact this
  · have := N11_4Sge.dom_half (freeChord_of_middle hx Φ.s)
    rw [← S.image] at this
    exact this
  · rw [flk_union, flk_up hi]; exact pch_comp hx Φ.s
  · rw [ea]; exact hT.zero
  · rw [eb]; exact hT.inf.trans N17_2Ends.exchange_pt_zero.symm
  · rw [eb]
    show pch Φ.s x '' t.physicalRay ⊆ (flk Φ x y t).trace
    by_cases h : t = Φ.s
    · rw [h, flk_up hi, rim_trace, ← (pch_rim hx Φ.s).1]
      exact image_mono fun _ => ray_rim
    · rw [flk_opp Φ x y h, ← (pch_rim hx Φ.s).2, show t = Φ.s.opp by revert h; cases Φ.s <;> cases t <;> intro h <;> first | rfl | exact absurd rfl h]
      exact image_mono fun _ => ray_rim

theorem clear_b (G : Geo Φ) {R : ℝ} (hR : 0 ≤ R) (hc : Φ.p.clearEnds (Φ.D - 2 * R)) : Φ.p.clearEnds (Φ.h Φ.b - R) := by
  have : Φ.D ≤ Φ.h Φ.b := (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) G.pos.le)).trans (le_max_left _ _)
  exact clear_mono hc (by linarith)

theorem bp_ray {t : Side} {v : ℝ} (h : v ∈ t.ray) : realPt v = bp t |v| ∧ 0 < |v| := ⟨congrArg realPt (ray_eq h).1, (ray_eq h).2⟩

theorem wall_up (G : Geo Φ) (hp : Φ.p.valid) (hi : Φ.i = true) (hx : Middle x) : WallV Φ (Φ.u.inSide (incident x Φ.s.sign)) (pch Φ.s x) := by
  have es : sd Φ = Φ.s := by unfold sd; rw [hi]; rfl
  refine ⟨fun R hR hc v hv hn _ => ?_, fun R hR hc v hv _ hn => ?_⟩
  · rw [es] at hv
    obtain ⟨e, h0⟩ := bp_ray hv
    rw [e] at hn
    rw [show wv Φ = Φ.b.wallValue Φ.u by unfold wv; rw [ite_eq_left hi]]
    exact disk_val hp (clear_b G hR hc) hx Φ.s h0 hn
  · rw [es] at hv
    refine (hn ?_).elim
    rw [N10_7Fin.closure_ray, ← (pch_rim hx Φ.s).1]
    exact mem_image_of_mem _ (ray_rim ⟨v, hv, rfl⟩)

/-! ### The second walk -/

variable {u : Wall}

theorem side_bes (B : Beside s u x y a v) : Side1 s a (incident a s.opp.sign) :=
  (side1_incident ⟨B.chord.1, B.chord.2.2, B.off⟩ B.simple B.chord.2.1).2

theorem free_bes (B : Beside s u x y a v) : N7_4.FreeChord s.opp a :=
  ⟨B.simple, B.chord, disjoint_left.2 fun r hr h => disjoint_left.1 B.off (show realPt r ∈ a.trace from hr) ⟨r, h, rfl⟩⟩

theorem ex_half : exchange '' half = half := by
  have h1 : ∀ p ∈ half, exchange p ∈ half := fun p hp => cht_exchange.up hp
  refine Subset.antisymm (image_subset_iff.2 h1) fun p hp => ⟨exchange p, h1 p hp, N3_2.exchange_exchange p⟩

theorem lane_down (hi : Φ.i = false) (hx : Middle x) (B : Beside Φ.s u x y a v) :
    LaneV Φ x y (pch Φ.s x ∘ (incident a Φ.s.opp.sign).chart ∘ exchange) ((pch Φ.s x ∘ (incident a Φ.s.opp.sign).chart ∘ exchange) '' half) := by
  have S := side_bes B
  have ea : Φ.a = .top := by unfold Strand.a; rw [hi]; rfl
  have eb : Φ.b = .bottom := by unfold Strand.b; rw [hi]; rfl
  obtain ⟨T, hT, -⟩ := exists_disk hx Φ.s
  set R := incident a Φ.s.opp.sign with hR
  have fx := freeChord_of_middle hx Φ.s
  have fa := free_bes B
  have hcx : ContinuousOn (pch Φ.s x) (closure half) := hT.cht.cont
  have ty : pch Φ.s x '' a.trace = y.trace := by rw [← B.map, N19_2.trace_map_eq B.chord.2.2 hcx]
  obtain ⟨V, hV, hVh⟩ := N11_4Sge.thr_ext fx fa
  have eV : (pch Φ.s x ∘ R.chart ∘ exchange) '' half = V := hV.1.2.2.1.image_eq
  have x1 : exchange '' Rim Φ.s.opp = Rim Φ.s := exch_rim Φ.s
  have x2 : exchange '' Rim Φ.s = Rim Φ.s.opp := by have := exch_rim Φ.s.opp; rwa [N9_3Fin.opp_opp] at this
  refine ⟨eV ▸ hV, N11_4Sge.thr_inj fx fa, eV ▸ hVh, ?_, ?_, ?_, fun t => ?_⟩
  · have hB : IsComp (half \ a.trace) ((R.chart ∘ exchange) '' half) := by
      rw [image_comp, ex_half, S.image]
      have h := first_region (M := a) Φ.s.opp S.chord.2.2.2.1
      have e : half \ (⋃ t : Side, ((if t = Φ.s.opp then alongRay Φ.s.opp else a) : Curve).trace) = half \ a.trace := by
        ext q
        refine and_congr_right fun hq => not_congr ?_
        rw [mem_iUnion]
        constructor
        · rintro ⟨t, ht⟩
          split_ifs at ht
          · rw [rim_trace] at ht; exact (N11_4Sgs.rim_not_half ht hq).elim
          · exact ht
        · exact fun h => ⟨Φ.s, by rw [ite_eq_right (opp_ne _).symm]; exact h⟩
      rw [e] at h; exact h
    have hg : Extended (pch Φ.s x) half (onSphere (incident x Φ.s.sign).dom) := N11_4Sge.chart_ext fx
    have h := isComp_comp hcx (hT.cht.inj.mono subset_closure) (fun U => isOpen_image_uniform hg (N11_4Sge.dom_half fx)) (pch_comp hx Φ.s)
      (f := R.chart ∘ exchange) (fun q hq => S.emb.cht.up (cht_exchange.up hq)) hB B.chord.2.2
    rw [ty] at h
    have e : half \ ((alongRay Φ.s).trace ∪ x.trace ∪ y.trace) = half \ ⋃ t, (flk Φ x y t).trace := by
      rw [flk_union, flk_down hi]
      ext q
      refine and_congr_right fun hq => not_congr ?_
      have : q ∉ (alongRay Φ.s).trace := fun h => N11_4Sgs.rim_not_half (by rwa [rim_trace] at h) hq
      simp only [mem_union, this, false_or]
      exact or_comm
    rw [e] at h; exact h
  · rw [ea]; exact (N11_4Sge.thr_zero fx fa).trans N17_2Ends.exchange_pt_zero.symm
  · rw [eb]
    show pch Φ.s x (R.chart (exchange pole)) = pt 0
    rw [show exchange pole = pt 0 by rw [← N17_2Ends.exchange_pt_zero, N3_2.exchange_exchange], S.ends.1]; exact hT.zero
  · rw [eb]
    show (pch Φ.s x ∘ R.chart ∘ exchange) '' t.physicalRay ⊆ (flk Φ x y t.opp).trace
    rw [image_comp, image_comp]
    by_cases h : t = Φ.s
    · rw [h, flk_opp Φ x y (opp_ne _), ← (pch_rim hx Φ.s).2, ← rim_free S, ← x2]
      exact image_mono (image_mono (image_mono fun _ => ray_rim))
    · obtain rfl : t = Φ.s.opp := by revert h; cases Φ.s <;> cases t <;> intro h <;> first | rfl | exact absurd rfl h
      rw [N9_3Fin.opp_opp, flk_down hi, ← ty, ← side_image S, ← x1]
      exact image_mono (image_mono (image_mono fun _ => ray_rim))

/-- The wall of the second walk at a point, read at a point close by. -/
theorem flip_pick (B : Beside s u x y a v) {r : ℝ} (hr : 0 < r) {Q : Sph → Prop}
    (hQ : ∀ᶠ t : ℝ in 𝓝 r, Q ((pch s x ∘ (incident a s.opp.sign).chart ∘ exchange) (bp s.opp t))) :
    ∃ z : ℝ, 0 < z ∧ v.flip.val r = -(if (∀ᶠ q in 𝓝 z, (incident a s.opp.sign).chart (realPt (s.sign*q)) ∈ s.physicalRay)
      then (u.inSide (incident x s.sign)).val |(incident a s.opp.sign).atReal (s.sign*z)| else 0) ∧
      ∀ᶠ q : ℝ in 𝓝 z, 0 < q ∧ Q (pch s x ((incident a s.opp.sign).chart (bp s q))) := by
  have ex : ∀ t : ℝ, 0 < t → exchange (bp s.opp t) = bp s t⁻¹ := fun t ht => by
    show exchange (realPt (s.opp.sign * t)) = _
    rw [N13_1Fin.exch_sign ht.ne', N9_3Fin.opp_opp]; rfl
  obtain ⟨ε, hε, h1⟩ := Metric.eventually_nhds_iff_ball.1 hQ
  obtain ⟨r', hr', h2⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 (val_right v.flip r)
  have hr' : r < r' := hr'
  set b := min r' (r + ε) with hb
  have rb : r < b := lt_min hr' (by linarith)
  have b0 := hr.trans rb
  have hfin : ((fun m : ℝ × ℝ => m.1) '' {m | m ∈ v.steps}).Finite := Set.Finite.image _ (List.finite_toSet _)
  have h5 : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ (fun m : ℝ × ℝ => m.1) '' {m | m ∈ v.steps} := compl_mem_ae_iff.2 (hfin.measure_zero _)
  obtain ⟨z, hz, h3, h4⟩ := N12_1Fin.ae_pick (B.wall.and (ae_restrict_of_ae h5)) (inv_nonneg.2 b0.le) ((inv_lt_inv₀ b0 hr).2 rb)
  have z0 : 0 < z := (inv_pos.2 b0).trans hz.1
  refine ⟨z, z0, ?_, ?_⟩
  · rw [← h3, ← (h2 ⟨(lt_inv_comm₀ z0 hr).1 hz.2, ((inv_lt_comm₀ b0 z0).1 hz.1).trans_le (min_le_left _ _)⟩ : v.flip.val z⁻¹ = v.flip.val r)]
    have := flip_val' B.valid (inv_pos.2 z0) fun m hm he => h4 ⟨m, hm, he.trans (inv_inv z)⟩
    rwa [inv_inv] at this
  · filter_upwards [Ioo_mem_nhds hz.1 hz.2] with q hq
    have q0 : 0 < q := (inv_pos.2 b0).trans hq.1
    have i1 : r < q⁻¹ := (lt_inv_comm₀ q0 hr).1 hq.2
    have i2 : q⁻¹ < b := (inv_lt_comm₀ b0 q0).1 hq.1
    have := h1 q⁻¹ (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [i2.trans_le (min_le_right _ _)])
    refine ⟨q0, ?_⟩
    rw [show (pch s x ∘ (incident a s.opp.sign).chart ∘ exchange) (bp s.opp q⁻¹) = pch s x ((incident a s.opp.sign).chart (bp s q⁻¹⁻¹)) from
      congrArg (fun q => pch s x ((incident a s.opp.sign).chart q)) (ex _ (inv_pos.2 q0)), inv_inv] at this
    exact this

/-- Where the first walk is seen on the wall, it is there in the chart of the pocket too. -/
theorem on_ray (hx : Middle x) (B : Beside s u x y a v) {q : ℝ} (hq : 0 < q) (h : pch s x ((incident a s.opp.sign).chart (bp s q)) ∈ closure s.physicalRay) :
    ∃ w : ℝ, 0 < w ∧ (incident a s.opp.sign).chart (bp s q) = bp s w := by
  have S := side_bes B
  obtain ⟨T, hT, -⟩ := exists_disk hx s
  set R := incident a s.opp.sign with hR
  have h1 : R.chart (bp s q) ∈ a.trace := by
    rw [← side_image S]; exact ⟨_, rim_real (by rw [sgn]; exact hq.le), rfl⟩
  rw [N10_7Fin.closure_ray, ← (pch_rim hx s).1] at h
  obtain ⟨p, hp, e⟩ := h
  have e : R.chart (bp s q) = p := (hT.cht.inj (rim_sub _ hp) (B.chord.2.2 h1) e).symm
  rcases rim_cases hp with rfl | ⟨w, hw, rfl⟩
  · rw [← S.ends.2] at e
    exact absurd (S.emb.cht.inj (realPt_mem _) N17_2Chart.pole_mem e) (OnePoint.coe_ne_infty _)
  · refine ⟨s.sign * w, lt_of_le_of_ne hw fun h0 => ?_, by rw [e]; unfold bp; rw [← mul_assoc, sign_sq, one_mul]⟩
    rw [(mul_eq_zero.1 h0.symm).resolve_left (sign_ne s), realPt_zero, ← S.ends.1, ← realPt_zero] at e
    have := (mul_eq_zero.1 (realPt_inj (S.emb.cht.inj (realPt_mem _) (realPt_mem _) e))).resolve_left (sign_ne _)
    exact hq.ne' this

theorem wall_down (G : Geo Φ) (hp : Φ.p.valid) (hi : Φ.i = false) (hx : Middle x) (B : Beside Φ.s Φ.u x y a v) :
    WallV Φ v.flip (pch Φ.s x ∘ (incident a Φ.s.opp.sign).chart ∘ exchange) := by
  have es : sd Φ = Φ.s.opp := by unfold sd; rw [hi]; rfl
  have hc : Continuous fun t => (pch Φ.s x ∘ (incident a Φ.s.opp.sign).chart ∘ exchange) (bp Φ.s.opp t) :=
    (lane_down hi hx B).chart.2.comp_continuous (bp_cont _) fun _ => realPt_mem _
  have back : ∀ {r : ℝ} {Q : ℝ → Prop}, 0 < r → (∀ᶠ q : ℝ in 𝓝 (Φ.s.opp.sign * r), Q q) → ∀ᶠ t : ℝ in 𝓝 r, Q (Φ.s.opp.sign * t) := fun _ h =>
    ((continuous_const.mul continuous_id).continuousAt : ContinuousAt (fun t : ℝ => Φ.s.opp.sign * t) _).eventually h
  refine ⟨fun R hR hcl v' hv hn hw => ?_, fun R hR hcl v' hv _ hn => ?_⟩
  · rw [es] at hv
    obtain ⟨e, h0⟩ := bp_ray hv
    rw [e] at hn
    rw [(ray_eq hv).1] at hw
    obtain ⟨z, z0, h1, h2⟩ := flip_pick B h0 (Q := fun p => p ∈ Φ.b.near (Φ.h Φ.b - R) ∧ p ∈ closure Φ.s.physicalRay)
      ((hc.continuousAt.eventually ((N10_9Fin.isOpen_near _ _).mem_nhds hn)).and (back h0 hw))
    have h3 : ∀ᶠ q in 𝓝 z, (incident a Φ.s.opp.sign).chart (realPt (Φ.s.sign*q)) ∈ Φ.s.physicalRay := h2.mono fun q hq => by
      obtain ⟨w, hw, e1⟩ := on_ray hx B hq.1 hq.2.2
      rw [show (incident a Φ.s.opp.sign).chart (realPt (Φ.s.sign*q)) = bp Φ.s w from e1]
      exact N11_4Sdj.bp_ray hw
    obtain ⟨-, h5, h6⟩ := h2.self_of_nhds
    obtain ⟨w, hw, e1⟩ := on_ray hx B z0 h6
    rw [e1] at h5
    have e3 : |(incident a Φ.s.opp.sign).atReal (Φ.s.sign * z)| = w := by
      unfold Pocket.atReal
      rw [show (incident a Φ.s.opp.sign).chart (realPt (Φ.s.sign * z)) = bp Φ.s w from e1]
      show |((Φ.s.sign * w : ℝ) : ℂ).re| = _
      rw [Complex.ofReal_re, abs_sgn, abs_of_pos hw]
    rw [show wv Φ = -Φ.b.wallValue Φ.u by unfold wv; rw [hi]; rfl, h1, ite_eq_left h3, e3]
    exact congrArg Neg.neg (disk_val hp (clear_b G hR hcl) hx Φ.s hw h5)
  · rw [es] at hv
    obtain ⟨e, h0⟩ := bp_ray hv
    rw [e] at hn
    obtain ⟨z, z0, h1, h2⟩ := flip_pick B h0 (Q := fun p => p ∉ closure Φ.s.physicalRay)
      (hc.continuousAt.eventually (isClosed_closure.isOpen_compl.mem_nhds hn))
    rw [h1, ite_eq_right, neg_zero]
    intro h3
    refine h2.self_of_nhds.2 ?_
    rw [N10_7Fin.closure_ray, ← (pch_rim hx Φ.s).1]
    exact mem_image_of_mem _ (ray_rim h3.self_of_nhds)

/-! ### A point of the arrival -/

/-- **The stroke of a point of the arrival belongs to a pass in a lane.** -/
theorem drawn_placed (G : Geo Φ) (hp : Φ.p.valid) {w : Curve × Curve} {m : Curve} {d : ChordData} (P : PlacedW Φ x y w m d) :
    ∃ W h φ V c z b, DrawnV Φ x y (way w m) d W h φ V c z b := by
  have hx : Middle x := P.mid.1
  rcases Bool.eq_false_or_eq_true Φ.i with hi | hi
  · obtain ⟨h, c, z, b, S, T⟩ := P.drawn.up hi
    refine ⟨_, h, _, _, c, z, b, lane_up hi hx, wall_up G hp hi hx, ?_, T⟩
    rw [show sd Φ = Φ.s by unfold sd; rw [hi]; rfl]; exact S
  · obtain ⟨a, v, h, c, z, b, B, S, T⟩ := P.drawn.down hi
    refine ⟨_, h, _, _, c, z, b, lane_down hi hx B, wall_down G hp hi hx B, ?_, T⟩
    rw [show sd Φ = Φ.s.opp by unfold sd; rw [hi]; rfl]; exact S

end IGBlueprint.Lib.N11_4Sdo
