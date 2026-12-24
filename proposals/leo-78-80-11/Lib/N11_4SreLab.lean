import IGBlueprint.Lib.N11_4SreArm
import IGBlueprint.Lib.N11_4SraTop
import IGBlueprint.Lib.N11_4SdpTls

/-! # Node 11.4, the order for the gate `0`: the arm in the set `C`

`push_arm`: an open connected set at the launch point, continued by an arc in `C` which is moved a little into the half plane.
`mid_arc`: up to `14L` the middle misses the central arcs of the walk. `lab_arm`: the arm from the labels: the box behind the launch point and a central arc of the walk. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Sre
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4
open IGBlueprint.Lib.N11_4Sdj (oth)
open IGBlueprint.Lib.N11_4Sqg (inner outer)
open IGBlueprint.Lib.N11_4Rfl (closure_near_sub)

local notation "I" => unitInterval

/-- **An arc in `C`, moved into the half plane.** -/
theorem push_arm {C Z T W : Set Sph} {q : Sph} {y : ℝ → Sph} {r₀ r₁ : ℝ} (hr : r₀ ≤ r₁) (hy : ContinuousOn y (Icc r₀ r₁)) (hh : ∀ r ∈ Icc r₀ r₁, y r ∈ closure half)
    (hp : ∀ r ∈ Icc r₀ r₁, y r ≠ pole) (hC : ∀ r ∈ Icc r₀ r₁, y r ∈ C) {N F : Set Sph} (hN : IsOpen N) (hyN : ∀ r ∈ Icc r₀ r₁, y r ∈ N) (hW : ∀ p ∈ W, p ∈ N → p ∉ half)
    (hZ : IsClosed Z) (hyZ : ∀ r ∈ Icc r₀ r₁, y r ∉ Z) (hF : IsOpen F) (yF : y r₁ ∈ F) (oT : IsOpen T) (cT : IsPreconnected T) (Th : T ⊆ half) (TC : T ⊆ C)
    (TW : Disjoint T (W ∪ Z)) (qT : q ∈ closure T) (yT : y r₀ ∈ T) {O : Set Sph} (hO : IsOpen O) (CO : C ⊆ O) :
    ∃ M, IsPreconnected M ∧ M ⊆ O ∩ (half \ (W ∪ Z)) ∧ q ∈ closure M ∧ ∃ p ∈ M, p ∈ F := by
  have m0 : r₀ ∈ Icc r₀ r₁ := ⟨le_rfl, hr⟩
  have m1 : r₁ ∈ Icc r₀ r₁ := ⟨hr, le_rfl⟩
  have hpt : Continuous pt := OnePoint.continuous_coe
  let v : ℝ → ℂ := fun r => value (y r)
  have ev : ∀ r ∈ Icc r₀ r₁, pt (v r) = y r := fun r hr => N17_2Chart.pt_value (hp r hr)
  have cv : ContinuousOn v (Icc r₀ r₁) := N11_4Sqq.value_cont.comp hy hp
  have room : ∀ {S : Set Sph}, IsOpen S → ∀ {J : Set ℝ}, IsClosed J → J ⊆ Icc r₀ r₁ → (∀ r ∈ J, y r ∈ S) → ∃ δ > 0, ∀ r ∈ J, ∀ ε : ℝ, 0 < ε → ε < δ → pt (v r + ε * Complex.I) ∈ S := by
    intro S oS J cJ sJ hJ
    have kJ : IsCompact J := isCompact_Icc.of_isClosed_subset cJ sJ
    obtain ⟨δ, h1, h2⟩ := (kJ.image_of_continuousOn (cv.mono sJ)).exists_thickening_subset_open (oS.preimage hpt)
      (by rintro _ ⟨r, hr, rfl⟩; show pt (v r) ∈ S; rw [ev r (sJ hr)]; exact hJ r hr)
    refine ⟨δ, h1, fun r hr ε e0 e1 => h2 (Metric.mem_thickening_iff.2 ⟨v r, mem_image_of_mem _ hr, ?_⟩)⟩
    rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos e0]; exact e1
  obtain ⟨δ₁, p1, k1⟩ := room ((hO.inter hN).inter hZ.isOpen_compl) isClosed_Icc le_rfl fun r hr => ⟨⟨CO (hC r hr), hyN r hr⟩, hyZ r hr⟩
  obtain ⟨δ₂, p2, k2⟩ := room oT (isClosed_singleton (x := r₀)) (singleton_subset_iff.2 m0) fun r hr => by rw [show r = r₀ from hr]; exact yT
  obtain ⟨δ₃, p3, k3⟩ := room hF (isClosed_singleton (x := r₁)) (singleton_subset_iff.2 m1) fun r hr => by rw [show r = r₁ from hr]; exact yF
  obtain ⟨ε, e0, e1⟩ := exists_between (lt_min p1 (lt_min p2 p3))
  have e2 : ε < δ₁ := e1.trans_le (min_le_left _ _)
  have e3 : ε < δ₂ := e1.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have e4 : ε < δ₃ := e1.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have cM : IsPreconnected ((fun r => pt (v r + ε * Complex.I)) '' Icc r₀ r₁) :=
    isPreconnected_Icc.image _ (hpt.comp_continuousOn (cv.add continuousOn_const))
  refine ⟨T ∪ (fun r => pt (v r + ε * Complex.I)) '' Icc r₀ r₁, cT.union _ (k2 r₀ rfl ε e0 e3) (mem_image_of_mem _ m0) cM, ?_, closure_mono subset_union_left qT,
    _, Or.inr (mem_image_of_mem _ m1), k3 r₁ rfl ε e0 e4⟩
  rintro _ (h | ⟨r, hr, rfl⟩)
  · exact ⟨CO (TC h), Th h, disjoint_left.1 TW h⟩
  · obtain ⟨⟨h1, h2⟩, h3⟩ := k1 r hr ε e0 e2
    have h4 : pt (v r + ε * Complex.I) ∈ half := by
      refine (N11_4FrD.half_eq _).2 ?_
      have : 0 ≤ (v r).im := by
        have h5 := hh r hr
        rw [← ev r hr] at h5
        rcases N7_3Fin.closed_cases h5 with h | h | ⟨x, h⟩
        · exact ((N11_4FrD.half_eq _).1 h).le
        · exact absurd h (OnePoint.coe_ne_infty _)
        · rw [show v r = (x : ℂ) from OnePoint.coe_injective h]; simp
      simp; linarith
    exact ⟨h1, h4, fun k => k.elim (fun k => hW _ k h2 h4) h3⟩

variable {J : Junction} {s : Side}

/-- The set of the middle up to `14L` misses the central arcs of the walk. -/
theorem mid_arc (hJ : J.OK) (hs : J.e.wallValue (J.p.wall s) ≠ 0) {y : Curve} (hy : y ∈ J.edgeK J.h s) : Disjoint (N11_4Wlk.wM J) y.trace := by
  have hL := hJ.pos
  obtain ⟨l0, l1⟩ := N11_4Rfl.lag_mem hJ
  have k5 := ((hJ.central.edgeCompact J.h s hs).2 y hy).2.2.2.1
  have mx := hJ.central.mixed J.i J.h J.j J.a J.b hJ.fits s hs
  rw [disjoint_left]
  rintro q ⟨⟨x, hx⟩, h⟩ hq
  rcases h with (h | h) | ⟨⟨x', hx', h⟩, hn⟩
  · obtain ⟨k, hk, h⟩ := mem_iUnion₂.1 h
    refine disjoint_left.1 ((mx x hx y hy).2.2.1 k (Nat.zero_le _) hk) ?_ hq
    have h2 := image_closure_subset_closure_image (N17_2Rev.continuous_dilation (Real.exp_pos
      (J.e.sign * ((J.a : ℝ) * J.L - ((max J.a J.b : ℕ) : ℝ) * J.L)))) (mem_image_of_mem _ h)
    rwa [N11_4Rfl.back_shift] at h2
  · have h1 : q ∈ J.e.near (6 * J.L - N11_4Rfl.lag J) := (N11_4Rfl.shift_near J _ _).1 (closure_near_sub (by linarith) h)
    exact disjoint_left.1 k5.1 hq (subset_closure (N11_4Rdn.near_mono (by linarith) h1))
  · have hh := ((hJ.central.midCompact J.i).2 x' hx').2.1
    obtain ⟨w, w0, w1, rfl⟩ := N14_1FinTrc.half_log.1 ((N11_4Rfl.shift_half J q).1 (hh h))
    have hq1 : logPoint w ∈ J.e.near (-(20 * J.L)) := N11_4Rdn.near_mono
      (show -(20 * J.L) ≤ -(16 * J.L) - N11_4Rfl.lag J by linarith)
      ((N11_4Rfl.shift_near J _ _).1 (closure_near_sub (by linarith) hn))
    have hre : |w.re| ≤ 20 * J.L := N11_4Rfl.re_bound (b := 5 * J.L) (by linarith) hq1
      fun k => disjoint_left.1 k5.1 hq (subset_closure k)
    have := (mx x' hx' y hy).1 w ⟨⟨⟨w0.le, w1.le⟩, N11_4Wlk.moved_mem J x' h⟩, hre⟩ w ⟨⟨⟨w0.le, w1.le⟩, hq⟩, hre⟩
    rw [sub_self, norm_zero] at this
    exact absurd this (not_le.2 hJ.central.pos)

/-- An open rectangle in a box. -/
theorem rect {B : EndBox} (hB : B.valid) {a b : ℝ} (ha : -4 ≤ a) (hb : b ≤ 5) :
    IsOpen (B.F '' {z : ℂ | (a < z.re ∧ z.re < b) ∧ -1 < z.im ∧ z.im < 1}) ∧ IsPreconnected (B.F '' {z : ℂ | (a < z.re ∧ z.re < b) ∧ -1 < z.im ∧ z.im < 1}) ∧
      ∀ z : ℂ, (a < z.re ∧ z.re < b) ∧ -1 < z.im ∧ z.im < 1 → z ∈ EndBox.frame := by
  have hf : ∀ z : ℂ, (a < z.re ∧ z.re < b) ∧ -1 < z.im ∧ z.im < 1 → z ∈ EndBox.frame := fun z hz =>
    ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, abs_le.2 ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩⟩
  refine ⟨N11_4FrD.box_isOpen hB (((isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)).inter
      ((isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt Complex.continuous_im continuous_const)))
    fun z hz => ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, by linarith [hz.2.1], by linarith [hz.2.2]⟩, ?_, hf⟩
  have hc : Convex ℝ {z : ℂ | (a < z.re ∧ z.re < b) ∧ -1 < z.im ∧ z.im < 1} := by
    have e : {z : ℂ | (a < z.re ∧ z.re < b) ∧ -1 < z.im ∧ z.im < 1} = Complex.reLm ⁻¹' Ioo a b ∩ Complex.imLm ⁻¹' Ioo (-1) 1 := rfl
    rw [e]
    exact ((convex_Ioo a b).is_linear_preimage Complex.reLm.isLinear).inter ((convex_Ioo (-1 : ℝ) 1).is_linear_preimage Complex.imLm.isLinear)
  exact hc.isPreconnected.image _ (hB.1.mono hf)

/-- **The room at the launch point and the arm**, from the labels. `F` runs along the middle, `π` is the path so far, `W` the wall. -/
theorem lab_arm (hJ : J.OK) (hs : J.e.wallValue (J.p.wall s) ≠ 0) {N C W : Set Sph} (hP : Disjoint N C) (box : inner (J.edge J.h s) ⊆ C)
    (cen : ∀ c ∈ J.edgeK J.h s, c.start ∈ (J.edge J.h s).box.v → c.trace ⊆ closure half → c.run 1 ∉ J.e.near (-(20 * J.L)) → ∀ r₀ ∈ I,
      c.run r₀ ∈ inner (J.edge J.h s) → (∀ r ∈ Icc r₀ 1, c.run r ∉ outer (J.edge J.h s)) → c.run '' Icc r₀ 1 ⊆ C)
    (hU : ∃ c, Uses (J.A.edge J.h s) J.e c) {F : ℝ → Sph} (Fc : ContinuousOn F I)
    (Fh : ∀ u ∈ I, F u ∈ J.e.near (-(14 * J.L)) → F u ∈ closure (J.e.near (5 * J.L)) ∨ F u ∈ N11_4Wlk.wM J) {π : Curve}
    (πt : ∀ p ∈ π.trace, p ∈ N ∨ ∃ z ∈ EndBox.frame, z.re ≤ 2 ∧ |z.im| < 1 ∧ (J.edge J.h s).box.F z = p) {ζ : ℂ} (hζ : ζ.re = 2) (hζ' : |ζ.im| < 1)
    (eζ : (J.edge J.h s).box.F ζ = π.finish) (line : ∀ p ∈ W, p ∈ J.e.near (-(20 * J.L)) → p ∉ half) :
    (∃ Ω, IsOpen Ω ∧ π.finish ∈ Ω ∧ Ω ⊆ C ∩ half ∧ Disjoint Ω (W ∪ F '' I)) ∧
      ∀ O, IsOpen O → C ⊆ O → ∃ M, IsPreconnected M ∧ M ⊆ O ∩ (half \ (W ∪ F '' I ∪ π.trace)) ∧ π.finish ∈ closure M ∧ ∃ p ∈ M, p ∈ (oth J.e).near (10 * J.L) := by
  have hL := hJ.pos
  have hbx := hJ.models.edgeBox J.h s hs
  set B := (J.edge J.h s).box with hBd
  have hB : B.valid := hbx.valid.1
  have hval := hJ.valid.2.1 J.h s hs
  have hband : B.area ⊆ band 0 (J.L / 2) := by rw [hBd, hbx.box]; exact hval.2.1
  have ζ1 := abs_lt.1 hζ'
  have arN : B.area ⊆ J.e.near (-(11 * J.L)) := fun p hp => N11_4Rdn.near_mono (by linarith) (N11_4F.Front.band_near J.e hL (hB.2.2 hp) (hband hp))
  -- the box is off the middle and off the wall
  have arF : Disjoint B.area (F '' I) := by
    rw [disjoint_left]
    rintro p hp ⟨u, hu, e⟩
    rcases Fh u hu (by rw [e]; exact N11_4Rdn.near_mono (by linarith) (arN hp)) with h | h
    · rw [e] at h
      exact N11_4Rfl.near_bey (N11_4Rdn.near_mono (show J.L ≤ 4 * J.L by linarith) (closure_near_sub (by linarith) h)) (N11_4Rfl.band_bey (by linarith) (hband hp))
    · rw [e] at h
      have seat := N11_4Wlk.walk_seat hJ hs (N11_4Wlk.walk_way hJ hs hU.choose_spec).1
      exact disjoint_left.1 seat.area (Or.inr h) hp
  have arW : Disjoint B.area W := disjoint_left.2 fun p hp h => line p h (N11_4Rdn.near_mono (by linarith) (arN hp)) (hB.2.2 hp)
  have FF : ∀ {z w : ℂ}, z ∈ EndBox.frame → w ∈ EndBox.frame → B.F z = B.F w → z = w := fun hz hw e => hB.2.1 hz hw e
  have inn : ∀ {z : ℂ}, z ∈ EndBox.frame → 3 / 2 ≤ z.re → z.re ≤ 4 → -1 < z.im → z.im < 1 → B.F z ∈ inner (J.edge J.h s) := fun {z} hz h1 h2 h3 h4 =>
    ⟨z, ⟨hz, h1, h2, abs_le.2 ⟨by linarith, by linarith⟩⟩, rfl⟩
  obtain ⟨T1, T2, T3⟩ := rect hB (a := 2) (b := 3) (by norm_num) (by norm_num)
  obtain ⟨S1, -, S3⟩ := rect hB (a := 3 / 2) (b := 5 / 2) (by norm_num) (by norm_num)
  have πoff : ∀ p ∈ π.trace, p ∈ C → ∃ z ∈ EndBox.frame, z.re ≤ 2 ∧ |z.im| < 1 ∧ B.F z = p := fun p h1 h2 => (πt p h1).resolve_left fun k => disjoint_left.1 hP k h2
  refine ⟨⟨_, S1, ⟨ζ, ⟨⟨by rw [hζ]; norm_num, by rw [hζ]; norm_num⟩, ζ1⟩, eζ⟩, ?_, ?_⟩, fun O hO CO => ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨box (inn (S3 z hz) hz.1.1.le (by linarith [hz.1.2]) hz.2.1 hz.2.2), hB.2.2 ⟨z, S3 z hz, rfl⟩⟩
  · exact (arW.union_right arF).mono_left (image_mono S3)
  -- the central arc
  obtain ⟨y, hy, y0, y1, y2⟩ := N11_4Sra.arc_of hJ hs hU.choose_spec
  obtain ⟨-, -, -, k5, k6⟩ := (hJ.central.edgeCompact J.h s hs).2 y hy
  rw [← hbx.box] at k6
  obtain ⟨⟨u, hu, ⟨w, ⟨hw, hw4⟩, ew⟩, hstr⟩, ret⟩ := k6
  have cy := N11_3Fin.run_cont y
  obtain ⟨z₀, ⟨hz₀, hz0⟩, e0⟩ := y0
  have e0 : B.F z₀ = y.run 0 := e0
  have hz0 : z₀.re = 0 := hz0
  have hw4 : w.re = 4 := hw4
  obtain ⟨_, ⟨r₀, hr0, rfl⟩, h94⟩ := N11_4Sra.meets_line hB (N11_4Sra.run_conn y le_rfl hu.2) (by
      rintro _ ⟨v, hv, rfl⟩
      exact image_mono (fun _ h => h.1) (hstr v hv)) (x := 9 / 4) hz₀ hw
    (e0 ▸ mem_image_of_mem _ ⟨le_rfl, hu.1⟩) (ew ▸ mem_image_of_mem _ ⟨hu.1, le_rfl⟩) (by rw [hz0]; norm_num) (by rw [hw4]; norm_num)
  have r0I : r₀ ∈ I := ⟨hr0.1, hr0.2.trans hu.2⟩
  obtain ⟨z₁, ⟨hz₁, hz1⟩, e1⟩ := id h94
  have hz1 : z₁.re = 9 / 4 := hz1
  have z1i : |z₁.im| < 1 := by
    obtain ⟨z', ⟨hz', h⟩, e'⟩ := hstr r₀ hr0
    rw [FF hz₁ hz' (e1.trans e'.symm)]; exact h
  have z1j := abs_lt.1 z1i
  have rt : ∀ r ∈ Icc r₀ 1, y.run r ∉ B.F '' {z ∈ EndBox.frame | z.re ≤ 2 ∧ |z.im| ≤ 2} := fun r hr => ret r₀ r0I r ⟨r0I.1.trans hr.1, hr.2⟩ hr.1 h94
  have yC : y.run '' Icc r₀ 1 ⊆ C := cen y hy ⟨z₀, ⟨hz₀, hz0⟩, e0⟩ y1 y2 r₀ r0I (e1 ▸ inn hz₁ (by rw [hz1]; norm_num) (by rw [hz1]; norm_num) z1j.1 z1j.2) fun r hr k => by
    obtain ⟨z, ⟨hz, h1, h2⟩, e⟩ := interior_subset k
    exact rt r hr ⟨z, ⟨hz, by linarith, h2⟩, e⟩
  obtain ⟨r₁, hr1, a1, a2, a3⟩ := N11_4Avt.first_exit r0I.2 (cy.mono (Icc_subset_Icc_left r0I.1)) (N12_2Fin.near_open J.e (-(11 * J.L)))
    (arN (e1 ▸ ⟨z₁, hz₁, rfl⟩)) (N11_4Rfl.not_near_mono (by linarith) y2)
  have sub : ∀ r ∈ Icc r₀ r₁, r ∈ Icc r₀ 1 := fun r hr => ⟨hr.1, hr.2.trans hr1.2⟩
  have subI : ∀ r ∈ Icc r₀ r₁, r ∈ I := fun r hr => ⟨r0I.1.trans hr.1, hr.2.trans hr1.2⟩
  have yn : ∀ r ∈ Icc r₀ r₁, y.run r ∈ J.e.near (-(12 * J.L)) := fun r hr => by
    refine closure_near_sub (show -(12 * J.L) < -(11 * J.L) by linarith) ?_
    rcases hr.2.eq_or_lt with rfl | h
    · exact closure_mono (by rintro _ ⟨v, hv, rfl⟩; exact a2 v hv) a3
    · exact subset_closure (a2 r ⟨hr.1, h⟩)
  have y5 : ∀ r ∈ I, y.run r ∉ closure (J.e.near (5 * J.L)) := fun r hr => disjoint_left.1 k5.1 ⟨r, hr, rfl⟩
  have key := push_arm (C := C) (Z := F '' I ∪ π.trace) (T := B.F '' {z : ℂ | (2 < z.re ∧ z.re < 3) ∧ -1 < z.im ∧ z.im < 1}) (W := W) (q := π.finish) (y := y.run)
    (N := J.e.near (-(12 * J.L))) (F := (oth J.e).near (10 * J.L)) hr1.1.le (cy.mono fun r hr => subI r hr) (fun r hr => y1 ⟨r, subI r hr, rfl⟩) (fun r hr e => ?_)
    (fun r hr => yC ⟨r, sub r hr, rfl⟩) (N12_2Fin.near_open _ _) yn (fun p h1 h2 => line p h1 (N11_4Rdn.near_mono (by linarith) h2))
    ((isCompact_Icc.image_of_continuousOn Fc).isClosed.union (N4_1.isCompact_trace π).isClosed) (fun r hr k => ?_) (N12_2Fin.near_open _ _)
    (N11_4Srl.far_near (by linarith) a1) T1 T2 (fun p hp => ?_) (fun p hp => ?_) ?_ ?_ ⟨z₁, ⟨⟨by rw [hz1]; norm_num, by rw [hz1]; norm_num⟩, z1j⟩, e1⟩ hO CO
  · rwa [← union_assoc] at key
  · -- not the pole
    have h1 := yn r hr
    have h2 := y5 r (subI r hr)
    rw [e] at h1 h2
    cases he : J.e <;> rw [he] at h1 h2
    · exact N11_4Rdp.pole_far _ h1
    · exact h2 (subset_closure (Or.inl N6_3.exchange_pole))
  · rcases k with ⟨v, hv, e⟩ | k
    · rcases Fh v hv (by rw [e]; exact N11_4Rdn.near_mono (by linarith) (yn r hr)) with h | h
      · exact y5 r (subI r hr) (e ▸ h)
      · exact disjoint_left.1 (mid_arc hJ hs hy) (e ▸ h) ⟨r, subI r hr, rfl⟩
    · obtain ⟨z, hz, h1, h2, e⟩ := πoff _ k (yC ⟨r, sub r hr, rfl⟩)
      exact rt r (sub r hr) ⟨z, ⟨hz, h1, by linarith⟩, e⟩
  · obtain ⟨z, hz, rfl⟩ := hp
    exact hB.2.2 ⟨z, T3 z hz, rfl⟩
  · obtain ⟨z, hz, rfl⟩ := hp
    exact box (inn (T3 z hz) (by linarith [hz.1.1]) (by linarith [hz.1.2]) hz.2.1 hz.2.2)
  · rw [disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ (k | k | k)
    · exact disjoint_left.1 arW ⟨z, T3 z hz, rfl⟩ k
    · exact disjoint_left.1 arF ⟨z, T3 z hz, rfl⟩ k
    · obtain ⟨z', hz', h1, h2, e⟩ := πoff _ k (box (inn (T3 z hz) (by linarith [hz.1.1]) (by linarith [hz.1.2]) hz.2.1 hz.2.2))
      rw [FF hz' (T3 z hz) e] at h1
      linarith [hz.1.1]
  · -- the launch point is a limit
    rw [← eζ]
    have hζf : ζ ∈ EndBox.frame := ⟨⟨by rw [hζ]; norm_num, by rw [hζ]; norm_num⟩, by linarith⟩
    have h1 : ζ ∈ closure {z : ℂ | (2 < z.re ∧ z.re < 3) ∧ -1 < z.im ∧ z.im < 1} := by
      have h2 : Tendsto (fun t : ℝ => ζ + t) (𝓝[>] 0) (𝓝 ζ) := by
        have : Tendsto (fun t : ℝ => ζ + t) (𝓝 0) (𝓝 (ζ + (0 : ℝ))) := (continuous_const.add Complex.continuous_ofReal).tendsto 0
        rw [Complex.ofReal_zero, add_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      refine mem_closure_of_tendsto h2 ?_
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp <;> linarith [ht.1, ht.2, ζ1.1, ζ1.2]
    exact ((hB.1 ζ hζf).mono T3).mem_closure_image h1

end IGBlueprint.Lib.N11_4Sre
