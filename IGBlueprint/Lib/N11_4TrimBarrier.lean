import IGBlueprint.Lib.N11_4TrimRegionHull
import IGBlueprint.Lib.N11_4LabelRoom
import IGBlueprint.Lib.N11_4ArcMiss
import IGBlueprint.Lib.N62_6FinGlu

/-!
# 11.4, redrawing: a path from the tip which the flanks do not cross

The reference completion of the crossing of the middle box, the crossing, and the image of the
imaginary axis under the chord together lead from the end to the goal.  Where this path is not beyond
the height `D + max a b · L + 10 L` it misses both flanks (`tw_barrier`).
-/

noncomputable section
open MeasureTheory Set Filter Topology Complex Function

namespace IGBlueprint.Lib.N11_4
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Rdm2
  IGBlueprint.Lib.N11_4Tfg

/-- Levels near an end, read in the turned coordinates. -/
theorem tw_near_iff {e : End} {d : ℝ} {z : Sph} {w : ℂ} (h : e.turn z = pt w) :
    z ∈ e.near d ↔ ‖w‖ < Real.exp (-d) := by
  change low (-d) (e.turn z) ↔ _
  rw [h]
  by_cases h0 : w = 0
  · subst h0
    rw [norm_zero]
    exact ⟨fun _ => Real.exp_pos _, fun _ => Or.inl rfl⟩
  have hw := norm_pos_iff.2 h0
  have hl : level (pt w) = Real.log ‖w‖ := rfl
  constructor
  · rintro (k | ⟨-, k⟩)
    · exact absurd (OnePoint.coe_injective k) h0
    · rw [hl] at k
      exact (Real.log_lt_iff_lt_exp hw).1 k
  · intro k
    exact Or.inr ⟨pt_ne_pole w, hl ▸ (Real.log_lt_iff_lt_exp hw).2 k⟩

theorem tw_turn_turn (e : End) (z : Sph) : e.turn (e.turn z) = z := by
  cases e
  · rw [turn_bottom]; rfl
  · rw [turn_top]; exact N3_2.exchange_exchange z

/-- A point of the half plane, turned. -/
theorem tw_turn_half (e : End) {q : Sph} (hq : q ∈ half) : ∃ w : ℂ, e.turn q = pt w ∧ 0 < w.im := by
  obtain ⟨v, hv, rfl⟩ := hq
  have hv' : 0 < v.im := hv
  have hv0 : v ≠ 0 := by
    rintro rfl
    exact lt_irrefl (0 : ℝ) hv'
  cases e
  · exact ⟨v, by rw [turn_bottom]; rfl, hv'⟩
  · refine ⟨-v⁻¹, by rw [turn_top]; exact exch_pt hv0, ?_⟩
    rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
    exact div_pos hv' (Complex.normSq_pos.2 hv0)

/-- Moving by an offset, in the turned coordinates. -/
theorem tw_turn_move (e : End) (o : ℝ) {q : Sph} {w : ℂ} (h : e.turn q = pt w) :
    e.turn (dilation (Real.exp (e.sign * o)) q) = pt ((Real.exp (-o) : ℂ) * w) := by
  rw [turn_dil, h]
  rfl

theorem tw_norm_move (o : ℝ) (w : ℂ) : ‖(Real.exp (-o) : ℂ) * w‖ = Real.exp (-o) * ‖w‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

/-- The boxes lie within `L / 2` of the base circle. -/
theorem tw_box_norm (e : End) {B : EndBox} (hB : B.valid) {L : ℝ} (hA : B.area ⊆ band 0 (L / 2))
    {q : Sph} (hq : q ∈ B.area) :
    ∃ w : ℂ, e.turn q = pt w ∧ 0 < w.im ∧ Real.exp (-(L / 2)) ≤ ‖w‖ ∧ ‖w‖ ≤ Real.exp (L / 2) := by
  have hh : q ∈ half := hB.2.2 hq
  obtain ⟨w, hw, hwi⟩ := tw_turn_half e hh
  have hw0 : w ≠ 0 := by
    rintro rfl
    exact lt_irrefl (0 : ℝ) hwi
  have hd := depth_box e hB hA hq
  have key : |Real.log ‖w‖| ≤ L / 2 := by
    obtain ⟨v, hv, rfl⟩ := hh
    have hv0 : v ≠ 0 := by
      rintro rfl
      exact lt_irrefl (0 : ℝ) hv
    have hl : level (pt v) = Real.log ‖v‖ := rfl
    rw [hl] at hd
    cases e
    · rw [turn_bottom] at hw
      have e1 : v = w := OnePoint.coe_injective hw
      have hs : End.bottom.sign = -1 := rfl
      rw [hs] at hd
      rw [← e1, abs_le]
      constructor <;> linarith [hd.1, hd.2]
    · rw [turn_top, exch_pt hv0] at hw
      have e1 : -v⁻¹ = w := OnePoint.coe_injective hw
      have hs : End.top.sign = 1 := rfl
      rw [hs] at hd
      rw [← e1, norm_neg, norm_inv, Real.log_inv, abs_neg, abs_le]
      constructor <;> linarith [hd.1, hd.2]
  have k := abs_le.1 key
  have hn := norm_pos_iff.2 hw0
  refine ⟨w, hw, hwi, ?_, ?_⟩
  · rw [← Real.exp_log hn]
    exact Real.exp_le_exp.2 k.1
  · rw [← Real.exp_log hn]
    exact Real.exp_le_exp.2 k.2

/-- A curve which follows a tube stays in its patches. -/
theorem tw_follows {T : Tube} {c : Curve} (h : T.follows c) {p : Sph} (hp : p ∈ c.trace) :
    ∃ i < T.n, p ∈ T.patch i := by
  obtain ⟨a, ⟨a0, a1, am⟩, hsub⟩ := h
  obtain ⟨t, ht, rfl⟩ := hp
  have nonneg : ∀ i, i ≤ T.n → 0 ≤ a i := by
    intro i
    induction i with
    | zero => exact fun _ => a0.ge
    | succ i ih => exact fun h => (ih (by omega)).trans (am i (by omega))
  have le_one : ∀ j i, i + j = T.n → a i ≤ 1 := by
    intro j
    induction j with
    | zero => intro i h; rw [Nat.add_zero] at h; rw [h, a1]
    | succ j ih => exact fun i h => (am i (by omega)).trans (ih (i + 1) (by omega))
  have find : ∀ m ≤ T.n, t ≤ a m → 0 < m → ∃ i < m, a i ≤ t ∧ t ≤ a (i + 1) := by
    intro m
    induction m with
    | zero => exact fun _ _ h => absurd h (lt_irrefl 0)
    | succ m ih =>
      intro hm htm _
      by_cases k : t ≤ a m ∧ 0 < m
      · obtain ⟨i, hi, h⟩ := ih (by omega) k.1 k.2
        exact ⟨i, by omega, h⟩
      refine ⟨m, by omega, ?_, htm⟩
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · rw [h0, a0]
        exact ht.1
      · exact le_of_lt (not_le.1 fun h => k ⟨h, h0⟩)
  have hn : 0 < T.n := by
    rcases Nat.eq_zero_or_pos T.n with h0 | h0
    · rw [h0, a0] at a1
      exact absurd a1 zero_ne_one
    · exact h0
  obtain ⟨i, hi, h1, h2⟩ := find T.n le_rfl (a1.symm ▸ ht.2) hn
  refine ⟨i, hi, hsub i hi ?_⟩
  rw [N15_1.trace_part c (nonneg i hi.le) (am i hi) (le_one (T.n - (i + 1)) (i + 1) (by omega))]
  exact ⟨t, ⟨h1, h2⟩, rfl⟩

/-- The closure of a physical ray misses the half plane. -/
theorem tw_ray_off (t : Side) {p : Sph} (hp : p ∈ half) : p ∉ closure t.physicalRay := by
  intro h
  obtain ⟨q, hq, x, -, rfl⟩ := mem_closure_iff.1 h half (N17_2Far.isOpen_half) hp
  obtain ⟨w, hw, e⟩ := hq
  have e' : w = (x : ℂ) := OnePoint.coe_injective e
  have hw' : 0 < w.im := hw
  rw [e', Complex.ofReal_im] at hw'
  exact lt_irrefl _ hw'

/-- The heights of the three pieces of the shields and the middle. -/
theorem tw_offsets {J : Junction} (hJ : J.OK) :
    ∃ g : ℝ, 0 ≤ g ∧ g ≤ J.L ∧ ((max J.a J.b : ℕ) : ℝ) * J.L = (J.a : ℝ) * J.L + g ∧
      (J.a : ℝ) * J.L ≤ J.L := by
  obtain ⟨ha, hb, -⟩ := hJ.small
  have hL := hJ.pos
  have h1 : J.a ≤ max J.a J.b := le_max_left _ _
  have h2 : max J.a J.b ≤ 1 := max_le ha hb
  have c1 : (J.a : ℝ) ≤ ((max J.a J.b : ℕ) : ℝ) := Nat.cast_le.2 h1
  have c2 : ((max J.a J.b : ℕ) : ℝ) ≤ 1 := by exact_mod_cast h2
  have c3 : (0 : ℝ) ≤ J.a := Nat.cast_nonneg _
  refine ⟨(((max J.a J.b : ℕ) : ℝ) - J.a) * J.L, mul_nonneg (sub_nonneg.2 c1) hL.le, ?_, by ring, ?_⟩
  · exact mul_le_of_le_one_left hL.le (by linarith)
  · exact mul_le_of_le_one_left hL.le (c1.trans c2)

/-- **The barrier**: a path from the end through the tip to the goal which misses both flanks as long
as it is not beyond the height `D₀ + max a b · L + 10 L`. -/
theorem tw_barrier {J₀ J₁ : Junction} {x : MidChord} {r₀ r₁ : Side → ℝ} {ρ : Side → Sph → ℝ}
    {N₀ : ℕ} {B₀ : ℝ} (hJ : J₀.OK) (base : x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀)
    (far : J₀.FarArc .redraw) :
    ∃ P : ℝ → Sph, ContinuousOn P (Ici 0) ∧ P 0 = J₀.e.turn (pt 0) ∧ (∀ w, 0 < w → P w ∈ half) ∧
      (∀ w, 2 ≤ w → P w = x.d.f (pt (I * ((w - 2 : ℝ) : ℂ)))) ∧
      ∀ w, 0 ≤ w → P w ∉ J₀.e.near (x.D₀ + ((max J₀.a J₀.b : ℕ) : ℝ) * J₀.L + 10 * J₀.L) →
        ∀ sd : Side, P w ∉ (x.c sd).trace := by
  have hL := hJ.pos
  obtain ⟨g, g0, gL, hg, sL⟩ := tw_offsets hJ
  have s0 : (0 : ℝ) ≤ (J₀.a : ℝ) * J₀.L := mul_nonneg (Nat.cast_nonneg _) hL.le
  set s : ℝ := (J₀.a : ℝ) * J₀.L with hs
  set h : ℝ := x.D₀ + s with hh
  have hheight : x.height₀ J₀ .redraw = h := rfl
  set F := J₀.mid J₀.i with hF
  set past := x.past J₀ .redraw with hpast
  have hfront : F.front past := base.front
  obtain ⟨ptw, pw, pK, -, -⟩ := hfront
  set xb := F.box.crossing past with hxb
  -- the box of the middle
  obtain ⟨-, -, hbox, -, harea, hvalid, -, -⟩ := box_facts hJ (κ := .redraw) trivial
  change F.box = (J₀.A.mid J₀.i).B at hbox
  change (J₀.A.mid J₀.i).B.area ⊆ band 0 (J₀.L / 2) at harea
  change N11_4R.boxValid F J₀.N J₀.H at hvalid
  have hFv : F.box.valid := hvalid.1
  have hBv : (J₀.A.mid J₀.i).B.valid := hbox ▸ hFv
  have hcross := hvalid.2.2.2.2.2.2.2.1 xb pK
  obtain ⟨xbs, xbv, -, xbt⟩ := hcross
  have xbA : xb.trace ⊆ (J₀.A.mid J₀.i).B.area := by
    rw [← hbox]
    exact xbt.trans (image_mono fun z hz => hz.1.1)
  have xbstart : xb.start ∈ xb.trace := ⟨0, unitInterval.zero_mem, rfl⟩
  have xbfin : xb.finish = past.finish := by
    have e : F.box.toW past = past := ptw.symm
    have e1 : xb = ((past.rev.through F.box.v)).rev := by
      rw [hxb]
      unfold EndBox.crossing
      rw [e]
    rw [e1]
    calc (past.rev.through F.box.v).rev.finish = (past.rev.through F.box.v).start :=
          Lib.N1_1J.part_finish _ 1 0
      _ = past.rev.run 0 := Lib.N1_1J.part_start _ _ _
      _ = past.finish := Lib.N1_1J.part_start _ 1 0
  -- the reference completion
  set y : Side → Curve := fun sd => (J₀.edge J₀.h sd).box.crossing
    (J₀.e.outward (zoomEnd J₀.e (x.D₀ + ((max J₀.a J₀.b : ℕ) : ℝ) * J₀.L) (x.c sd))) with hy
  have flank_some : ∀ sd : Side, J₀.e.wallValue (J₀.p.wall sd) ≠ 0 →
      J₀.flank .redraw sd = some (J₀.edgePiece sd) := fun sd hsd => if_pos hsd
  have flank_label : ∀ sd : Side, J₀.e.wallValue (J₀.p.wall sd) ≠ 0 →
      Uses (J₀.A.edge J₀.h sd) J₀.e
          (zoomEnd J₀.e (x.D₀ + ((max J₀.a J₀.b : ℕ) : ℝ) * J₀.L) (x.c sd)) ∧
        startIn (J₀.edgeK J₀.h sd) J₀.e (20 * J₀.L) (15 * J₀.L)
          (centralPart (J₀.A.edge J₀.h sd) J₀.e
            (zoomEnd J₀.e (x.D₀ + ((max J₀.a J₀.b : ℕ) : ℝ) * J₀.L) (x.c sd))) := by
    intro sd hsd
    have k := base.flanks₀ sd
    rw [flank_some sd hsd] at k
    exact k
  have yK : ∀ sd : Side, J₀.e.wallValue (J₀.p.wall sd) ≠ 0 → y sd ∈ (J₀.edge J₀.h sd).K := by
    intro sd hsd
    obtain ⟨u1, u2, u3⟩ := (flank_label sd hsd).1
    exact (hJ.models.edgeBox J₀.h sd hsd).crossing _ u1 u2 u3
  obtain ⟨r, -, hr, -, -, -⟩ :=
    hJ.models.routed J₀.i J₀.h J₀.j J₀.a J₀.b hJ.fits xb pK y yK
  obtain ⟨cuts, hdiv, hroom⟩ := hr.room
  have xbhalf : xb.trace ⊆ half := xbA.trans hBv.2.2
  -- the route, run from the end
  obtain ⟨ψ, hψ, -, hrun⟩ := rev_clock hr.simple
  have rev0 : r.rev.run 0 = J₀.e.turn (pt 0) := by
    calc r.rev.run 0 = r.finish := Lib.N1_1J.part_start _ 1 0
      _ = _ := hr.finish
  have rev1 : r.rev.run 1 = xb.start := by
    calc r.rev.run 1 = r.start := Lib.N1_1J.part_finish _ 1 0
      _ = _ := hr.start
  have revmem : ∀ u ∈ unitInterval, r.rev.run u ∈ r.trace := by
    intro u hu
    rw [hrun u hu]
    exact ⟨_, symm_mem (hψ.maps hu), rfl⟩
  have revhalf : ∀ u ∈ unitInterval, 0 < u → r.rev.run u ∈ half := by
    intro u hu hu0
    rcases eq_or_lt_of_le hu.2 with e | h1
    · rw [e, rev1]
      exact xbhalf xbstart
    rw [hrun u hu]
    have k1 := hψ.mono unitInterval.zero_mem hu hu0
    have k2 := hψ.mono hu unitInterval.one_mem h1
    rw [hψ.zero] at k1
    rw [hψ.one] at k2
    exact hr.inside ⟨_, ⟨by linarith, by linarith⟩, rfl⟩
  -- the path
  set lab : Sph → Sph := dilation (Real.exp (J₀.e.sign * h)) with hlab
  have labc : Continuous lab := N17_2Rev.continuous_dilation (Real.exp_pos _)
  set f : ℝ → Sph := fun w => x.d.f (pt (I * ((w - 2 : ℝ) : ℂ))) with hf
  have launch : x.d.f (pt 0) = lab xb.finish := by
    have e1 : x.d.f (pt 0) = x.P.finish := base.tip
    have e2 : past.finish = dilation (Real.exp (-(J₀.e.sign * h))) x.P.finish :=
      N62_6Fin.finish_map' (N17_2Rev.continuous_dilation (Real.exp_pos _)).continuousOn
    rw [e1, xbfin, e2, hlab, dil_cancel]
  set P : ℝ → Sph := fun w => if w ≤ 1 then lab (r.rev.run w)
    else if w ≤ 2 then lab (xb.run (w - 1)) else f w with hP
  have P1 : ∀ w, w ≤ 1 → P w = lab (r.rev.run w) := fun w hw => if_pos hw
  have P2 : ∀ w, 1 ≤ w → w ≤ 2 → P w = lab (xb.run (w - 1)) := by
    intro w h1 h2
    rcases eq_or_lt_of_le h1 with e | h1'
    · rw [← e, P1 1 le_rfl, sub_self, rev1]
      rfl
    simp only [hP, if_neg (not_le.2 h1'), if_pos h2]
  have P3 : ∀ w, 2 ≤ w → P w = f w := by
    intro w hw
    rcases eq_or_lt_of_le hw with e | hw'
    · rw [← e, P2 2 one_le_two le_rfl, show (2 : ℝ) - 1 = 1 by norm_num]
      have : f 2 = x.d.f (pt 0) := by simp [hf]
      rw [this, launch]
      rfl
    have h1 : ¬ w ≤ 1 := by linarith
    simp only [hP, if_neg h1, if_neg (not_le.2 hw')]
  have fc : ContinuousOn f (Ici 2) := by
    have hc : ContinuousOn x.d.f (closure half) := base.good.2.1.2
    refine hc.comp ?_ ?_
    · exact (OnePoint.continuous_coe.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)))).continuousOn
    · intro w hw
      have hw0 : (0 : ℝ) ≤ w - 2 := sub_nonneg.2 hw
      have him : ∀ v : ℝ, (I * (v : ℂ)).im = v := fun v => by simp
      rcases eq_or_lt_of_le hw0 with e | hpos
      · have ht : Tendsto (fun v : ℝ => pt (I * (v : ℂ))) (𝓝[>] 0) (𝓝 (pt (I * ((w - 2 : ℝ) : ℂ)))) := by
          rw [← e]
          exact ((OnePoint.continuous_coe.comp (continuous_const.mul
            Complex.continuous_ofReal)).tendsto 0).mono_left nhdsWithin_le_nhds
        refine mem_closure_of_tendsto ht ?_
        filter_upwards [self_mem_nhdsWithin] with v hv
        exact ⟨_, (show 0 < (I * (v : ℂ)).im by rw [him]; exact hv), rfl⟩
      · exact subset_closure ⟨_, (show 0 < (I * ((w - 2 : ℝ) : ℂ)).im by rw [him]; exact hpos), rfl⟩
  have Pc : ContinuousOn P (Ici 0) := by
    have c1 : ContinuousOn P (Icc 0 1) := by
      refine (labc.comp_continuousOn (N1_2.continuousOn_run r.rev)).congr fun w hw => ?_
      exact P1 w hw.2
    have c2 : ContinuousOn P (Icc 1 2) := by
      have k : ContinuousOn (fun w => lab (xb.run (w - 1))) (Icc 1 2) := by
        refine labc.comp_continuousOn ((N1_2.continuousOn_run xb).comp
          (continuous_id.sub continuous_const).continuousOn fun w hw => ?_)
        exact ⟨sub_nonneg.2 hw.1, by change w - 1 ≤ 1; linarith [hw.2]⟩
      exact k.congr fun w hw => P2 w hw.1 hw.2
    have c3 : ContinuousOn P (Ici 2) := fc.congr fun w hw => P3 w hw
    have c12 : ContinuousOn P (Icc 0 2) := by
      rw [← Icc_union_Icc_eq_Icc (zero_le_one' ℝ) one_le_two]
      exact c1.union_of_isClosed c2 isClosed_Icc isClosed_Icc
    rw [← Icc_union_Ici_eq_Ici (show (0 : ℝ) ≤ 2 by norm_num)]
    exact c12.union_of_isClosed c3 isClosed_Icc isClosed_Ici
  have region_sub : x.d.region ⊆ half \ ((⋃ t, (x.c t).trace) ∪ x.P.trace) := by
    obtain ⟨z, -, e⟩ := base.region
    rw [e]
    exact connectedComponentIn_subset _ _
  have freg : ∀ w, 2 < w → f w ∈ x.d.region := by
    intro w hw
    refine ⟨_, ⟨I * ((w - 2 : ℝ) : ℂ), ?_, rfl⟩, rfl⟩
    show 0 < (I * ((w - 2 : ℝ) : ℂ)).im
    rw [show (I * ((w - 2 : ℝ) : ℂ)).im = w - 2 by simp]
    linarith
  refine ⟨P, Pc, ?_, ?_, fun w hw => P3 w hw, ?_⟩
  · rw [P1 0 zero_le_one, rev0, hlab]
    cases J₀.e
    · rw [turn_bottom]; simp only [id_eq]; rw [dil_pt, mul_zero]
    · rw [turn_top]
      have : exchange (pt 0) = pole := N17_2Ends.exchange_pt_zero
      rw [this, dil_pole]
  · intro w hw
    rcases le_or_gt w 1 with h1 | h1
    · rw [P1 w h1]
      exact dil_half (revhalf w ⟨hw.le, h1⟩ hw)
    rcases le_or_gt w 2 with h2 | h2
    · rw [P2 w h1.le h2]
      exact dil_half (xbhalf ⟨w - 1, ⟨by linarith, by linarith⟩, rfl⟩)
    · rw [P3 w h2.le]
      exact (region_sub (freg w h2)).1
  intro w hw0 hfar sd hmem
  -- the part on the imaginary axis lies in the region
  rcases lt_or_ge 2 w with h2 | h2
  · rw [P3 w h2.le] at hmem
    exact (region_sub (freg w h2)).2 (Or.inl (mem_iUnion.2 ⟨sd, hmem⟩))
  -- the other two parts are in the coordinates of the label of the middle
  obtain ⟨q, v, hq, hPq, hv, hcase⟩ : ∃ (q : Sph) (v : ℂ), q ∈ half ∧ P w = lab q ∧
      J₀.e.turn q = pt v ∧ (q ∈ xb.trace ∨ (q ∈ r.trace ∧ Real.exp (-(g + 10 * J₀.L)) ≤ ‖v‖)) := by
    rcases le_or_gt w 1 with h1 | h1
    · have wI : w ∈ unitInterval := ⟨hw0, h1⟩
      have hPw := P1 w h1
      rcases eq_or_lt_of_le hw0 with e | hwpos
      · refine absurd (fun k => hfar k) (not_not.2 ?_)
        have e1 : J₀.e.turn (P w) = pt 0 := by
          rw [hPw, ← e, rev0, hlab, turn_dil, tw_turn_turn]
          change pt (_ * 0) = pt 0
          rw [mul_zero]
        rw [tw_near_iff e1, norm_zero]
        exact Real.exp_pos _
      have hq := revhalf w wI hwpos
      obtain ⟨v, hv, -⟩ := tw_turn_half J₀.e hq
      refine ⟨_, v, hq, hPw, hv, Or.inr ⟨revmem w wI, ?_⟩⟩
      have e1 : J₀.e.turn (P w) = pt ((Real.exp (-h) : ℂ) * v) := by
        rw [hPw]
        exact tw_turn_move J₀.e h hv
      have k := mt (tw_near_iff e1).2 hfar
      rw [tw_norm_move, not_lt, hg] at k
      have e2 : Real.exp (-(x.D₀ + (s + g) + 10 * J₀.L))
          = Real.exp (-h) * Real.exp (-(g + 10 * J₀.L)) := by
        rw [← Real.exp_add, hh]
        congr 1
        ring
      rw [e2] at k
      exact le_of_mul_le_mul_left k (Real.exp_pos _)
    · have wI : w - 1 ∈ unitInterval := ⟨by linarith, by linarith⟩
      have hmemx : xb.run (w - 1) ∈ xb.trace := ⟨_, wI, rfl⟩
      obtain ⟨v, hv, -⟩ := tw_turn_half J₀.e (xbhalf hmemx)
      exact ⟨_, v, xbhalf hmemx, P2 w h1.le h2, hv, Or.inl hmemx⟩
  rw [hPq] at hmem
  -- on the route: the patch of the longer tube
  have route : q ∈ r.trace → Real.exp (-(g + 10 * J₀.L)) ≤ ‖v‖ →
      ∃ i, i + 1 < (J₀.A.mid J₀.i).longer.n ∧ q ∈ (J₀.A.mid J₀.i).longer.patch i ∧
        ‖v‖ < Real.exp (4 * J₀.L) := by
    intro hqr hlow
    have thr := (hJ.models.midThrough J₀.i).2
    obtain ⟨i, hi, hqi⟩ : ∃ i < (J₀.A.mid J₀.i).longer.n,
        q ∈ (J₀.A.mid J₀.i).longer.patch i := by
      obtain ⟨a0, a1, am⟩ := hdiv
      have T : Tube := (J₀.A.mid J₀.i).longer
      have fol : (⟨(J₀.A.mid J₀.i).longer.n, fun i =>
          (r.part (cuts i) (cuts (i + 1))).trace⟩ : Tube).follows r :=
        ⟨cuts, ⟨a0, a1, am⟩, fun i _ => Subset.rfl⟩
      obtain ⟨i, hi, hqi⟩ := tw_follows fol hqr
      refine ⟨i, hi, hroom i hi q hqi ⟨?_, subset_closure hq⟩⟩
      change sdist q q < J₀.δ
      rw [Lib.sdist_self]
      exact hJ.models.pos
    have hcl : q ∈ closure half := subset_closure hq
    refine ⟨i, lt_of_le_of_ne hi fun e => ?_, hqi, ?_⟩
    · have en : (J₀.A.mid J₀.i).longer.n - 1 = i := by omega
      have k := thr.ends.2.2.1 (show q ∈ (J₀.A.mid J₀.i).longer.patch
        ((J₀.A.mid J₀.i).longer.n - 1) ∩ closure half by rw [en]; exact ⟨hqi, hcl⟩)
      have k' := (tw_near_iff hv).1 k
      refine absurd (hlow.trans_lt k') (not_lt.2 (Real.exp_le_exp.2 ?_))
      linarith
    · have k := (tw_near_iff hv).1 (thr.banks i hi ⟨hqi, hcl⟩)
      rwa [neg_neg] at k
  have up : ‖v‖ < Real.exp (20 * J₀.L) := by
    rcases hcase with hx | ⟨hr', hlow⟩
    · obtain ⟨w', hw', -, -, hup⟩ := tw_box_norm J₀.e hBv harea (xbA hx)
      have e : v = w' := OnePoint.coe_injective (hv.symm.trans hw')
      rw [e]
      exact hup.trans_lt (Real.exp_lt_exp.2 (by linarith))
    · obtain ⟨-, -, -, k⟩ := route hr' hlow
      exact k.trans (Real.exp_lt_exp.2 (by linarith))
  by_cases hsd : J₀.e.wallValue (J₀.p.wall sd) ≠ 0
  swap
  -- a flank without label runs along the wall
  · have k := base.flanks₀ sd
    have hn : J₀.flank .redraw sd = none := if_neg hsd
    rw [hn] at k
    have hnear : lab q ∈ J₀.e.near (x.height₀ J₀ .redraw - 20 * J₀.L) := by
      have e1 : J₀.e.turn (lab q) = pt ((Real.exp (-h) : ℂ) * v) := tw_turn_move J₀.e h hv
      rw [hheight, tw_near_iff e1, tw_norm_move,
        show -(h - 20 * J₀.L) = -h + 20 * J₀.L by ring, Real.exp_add]
      exact mul_lt_mul_of_pos_left up (Real.exp_pos _)
    exact tw_ray_off sd (dil_half hq) (k ⟨hmem, hnear⟩)
  -- a flank with a label
  obtain ⟨huse, hstart⟩ := flank_label sd hsd
  set t : ℝ := ((max J₀.a J₀.b : ℕ) : ℝ) * J₀.L with ht
  set c' := zoomEnd J₀.e (x.D₀ + t) (x.c sd) with hc'
  have m_eq : (J₀.a : ℝ) * J₀.L - t = -g := by rw [hg]; ring
  set q' : Sph := dilation (Real.exp (J₀.e.sign * (-g))) q with hq'
  have hv' : J₀.e.turn q' = pt ((Real.exp g : ℂ) * v) := by
    have k := tw_turn_move J₀.e (-g) hv
    rwa [neg_neg] at k
  have nv' : ‖(Real.exp g : ℂ) * v‖ = Real.exp g * ‖v‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have q'half : q' ∈ half := dil_half hq
  -- the same point of the flank, seen from the two labels
  have up_t : dilation (Real.exp (J₀.e.sign * t)) q' = dilation (Real.exp (J₀.e.sign * s)) q := by
    rw [hq', dil_dil, ← Real.exp_add, ← mul_add]
    congr 3
    rw [hg]
    ring
  have q'c : q' ∈ c'.trace := by
    have e : c'.trace = dilation (Real.exp (-(J₀.e.sign * (x.D₀ + t)))) '' (x.c sd).trace :=
      N30_2Trace.trace_map _ (N17_2Rev.continuous_dilation (Real.exp_pos _))
    rw [e]
    refine ⟨_, hmem, ?_⟩
    rw [hlab, hq', dil_dil, ← Real.exp_add]
    congr 3
    rw [hh, hg]
    ring
  set a' := J₀.e.outward c' with ha'
  have q'a : q' ∈ a'.trace := by
    have e : a'.trace = c'.trace := by
      rw [ha']
      unfold End.outward
      split
      · rfl
      · exact N14_1.trace_rev_eq c'
    rw [e]
    exact q'c
  have lbE := hJ.models.edgeBox J₀.h sd hsd
  have hEv : (J₀.A.edge J₀.h sd).B.valid := lbE.box ▸ lbE.valid.1
  obtain ⟨-, -, huse3⟩ := huse
  have mixed := hJ.central.mixed J₀.i J₀.h J₀.j J₀.a J₀.b hJ.fits sd hsd
  obtain ⟨x₀, hx₀, -, -⟩ := far
  change x₀ ∈ J₀.midK J₀.i at hx₀
  rcases toV_fromV_cover hEv a' q'a with htoV | hfrom
  -- before the box of the flank: the broad tube
  · have fol := huse3.2.2
    have q'rev : q' ∈ ((J₀.A.edge J₀.h sd).B.toV a').rev.trace := by
      rw [N14_1.trace_rev_eq]
      exact htoV
    obtain ⟨k, hk, hqk⟩ := tw_follows fol q'rev
    change k < (J₀.A.edge J₀.h sd).broad.n at hk
    change q' ∈ (J₀.A.edge J₀.h sd).broad.patch k at hqk
    have inT : dilation (Real.exp (J₀.e.sign * s)) q ∈ patchAt J₀.e t (J₀.A.edge J₀.h sd).broad k :=
      ⟨q', hqk, up_t⟩
    rcases hcase with hx | ⟨hr', hlow⟩
    · have ap := (hJ.models.apart J₀.i J₀.h J₀.j J₀.a J₀.b hJ.fits sd hsd).1.right
      refine ap.le_bot ⟨(show dilation (Real.exp (J₀.e.sign * s)) q ∈
        boxAt J₀.e s (J₀.A.mid J₀.i).B from ⟨q, xbA hx, rfl⟩), subset_closure ?_⟩
      exact mem_iUnion₂.2 ⟨k, hk, inT⟩
    obtain ⟨i, hi, hqi, -⟩ := route hr' hlow
    have thrE := hJ.models.edgeThrough J₀.h sd hsd
    have hk' : k + 1 < (J₀.A.edge J₀.h sd).broad.n := by
      refine lt_of_le_of_ne hk fun e => ?_
      have en : (J₀.A.edge J₀.h sd).broad.n - 1 = k := by omega
      have m := thrE.ends.2.2.1 (show q' ∈ (J₀.A.edge J₀.h sd).broad.patch
        ((J₀.A.edge J₀.h sd).broad.n - 1) ∩ closure half by
          rw [en]; exact ⟨hqk, subset_closure q'half⟩)
      have m' := (tw_near_iff hv').1 m
      rw [nv'] at m'
      have : Real.exp (-(10 * J₀.L)) ≤ Real.exp g * ‖v‖ := by
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hlow (Real.exp_pos _).le)
        rw [← Real.exp_add]
        congr 1
        ring
      refine absurd (this.trans_lt m') (not_lt.2 (Real.exp_le_exp.2 ?_))
      linarith
    have cl := (hJ.models.clear J₀.i J₀.h J₀.j J₀.a J₀.b hJ.fits sd hsd).2.1 i k hi hk'
    refine cl.le_bot ⟨⟨subset_closure ⟨q, hqi, rfl⟩, ?_⟩, subset_closure inT⟩
    intro hn
    have e1 : J₀.e.turn (dilation (Real.exp (J₀.e.sign * s)) q) = pt ((Real.exp (-s) : ℂ) * v) :=
      tw_turn_move J₀.e s hv
    have m := (tw_near_iff e1).1 hn
    rw [tw_norm_move, ← ht] at m
    have : Real.exp (-(t + 11 * J₀.L)) ≤ Real.exp (-s) * ‖v‖ := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hlow (Real.exp_pos (-s)).le)
      rw [← Real.exp_add, Real.exp_le_exp]
      linarith
    exact absurd m (not_lt.2 this)
  -- from the box of the flank on: the compact family, and then far away
  · obtain ⟨τ, τI, hτK, -, hτ⟩ := hstart
    change ((J₀.A.edge J₀.h sd).B.fromV a').part 0 τ ∈ J₀.edgeK J₀.h sd at hτK
    change ∀ u ∈ Icc τ 1,
      ((J₀.A.edge J₀.h sd).B.fromV a').run u ∉ J₀.e.near (-(15 * J₀.L)) at hτ
    set z := (J₀.A.edge J₀.h sd).B.fromV a' with hz
    obtain ⟨u, uI, eu⟩ := hfrom
    rcases le_or_gt u τ with huτ | huτ
    · have q'y : q' ∈ (z.part 0 τ).trace := by
        rw [N15_1.trace_part z le_rfl τI.1 τI.2]
        exact ⟨u, ⟨uI.1, huτ⟩, eu⟩
      obtain ⟨-, -, -, off, -, dis⟩ := mixed x₀ hx₀ _ hτK
      rcases hcase with hx | ⟨hr', hlow⟩
      · refine dis.le_bot ⟨q'y, q, xbA hx, ?_⟩
        rw [m_eq]
      obtain ⟨i, hi, hqi, -⟩ := route hr' hlow
      refine (off i (Nat.zero_le _) hi).le_bot ⟨subset_closure ⟨q, hqi, ?_⟩, q'y⟩
      rw [m_eq]
    · have k := hτ u ⟨huτ.le, uI.2⟩
      rw [eu] at k
      have m := mt (tw_near_iff hv').2 k
      rw [neg_neg, nv', not_lt] at m
      have vup : ‖v‖ < Real.exp (4 * J₀.L) := by
        rcases hcase with hx | ⟨hr', hlow⟩
        · obtain ⟨w', hw', -, -, hup⟩ := tw_box_norm J₀.e hBv harea (xbA hx)
          have e : v = w' := OnePoint.coe_injective (hv.symm.trans hw')
          rw [e]
          exact hup.trans_lt (Real.exp_lt_exp.2 (by linarith))
        · obtain ⟨-, -, -, k⟩ := route hr' hlow
          exact k
      have : Real.exp g * ‖v‖ < Real.exp (15 * J₀.L) := by
        refine lt_of_lt_of_le (mul_lt_mul_of_pos_left vup (Real.exp_pos _)) ?_
        rw [← Real.exp_add, Real.exp_le_exp]
        linarith
      exact absurd m (not_le.2 this)

end IGBlueprint.Lib.N11_4
