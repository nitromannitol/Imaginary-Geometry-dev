import IGBlueprint.Lib.N50_2FinLas

/-!
# Node 50.2, `DetStep`: the band is determined by the walls, the depths and the two sides of the closing chord

Two hosts with the same labels and walls have the same upper and lower disk and the same common disk.
* `hull_det`: the hydrodynamic chart and the edges of a cut depend on its exterior only. The exterior of the cut of a host is the part of the half-plane
  which the chart of the lower disk sends to the common disk (`ext_img`, `inV_inj`). The depth is the edge minus the driver, so the drivers agree and
  `inD d' = inD d` (`inD_same`).
* `lift_eq`: two lifts to the cover with one common value are equal. Hence the chart `F` and the disk `C` (`fra_uniq`) and the lift of the walls
  (`lft_uniq`) are unique. The two sides of the band are simple curves with the same trace and the same ends (`band_uniq`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib
open InteractingSLE (fillH)
open IGBlueprint.Lib.N59_2Fin (wc ex continuousAt_wc exchange_eq coverDisk_ex)
open IGBlueprint.Lib.N62_7Fin (up)
open IGBlueprint.Lib.N29_5Fin (lineArc)

/-! ### The hull of a cut -/

/-- A point of the track beyond the extent of another cut with the same exterior does not exist. -/
theorem ext_le {A B : Curve} (hA : N48_2Fin.Cut A) (hB : N48_2Fin.Cut B) (e : A.halfCut.exterior 1 = B.halfCut.exterior 1) (s : Side) :
    B.halfCut.extent s 1 ≤ A.halfCut.extent s 1 := by
  have xA : ∀ s, (N48_2Fin.vp A).extent s 1 = A.halfCut.extent s 1 := (N44_2Fin.data_congr (N48_2Fin.vp_track A)).2.2.2.1
  have xB : ∀ s, (N48_2Fin.vp B).extent s 1 = B.halfCut.extent s 1 := (N44_2Fin.data_congr (N48_2Fin.vp_track B)).2.2.2.1
  rw [← xA, ← xB]
  have vA := hA.valid
  have vB := hB.valid
  have h0 := N29_4Fin.extent_nonneg vA s 1
  have hne : {r : ℝ | 0 ≤ r ∧ ((s.sign * r : ℝ) : ℂ) ∈ (N48_2Fin.vp B).track 1}.Nonempty :=
    ⟨0, le_rfl, 0, ⟨le_rfl, zero_le⟩, by rw [vB.2.1]; simp⟩
  refine csSup_le hne ?_
  rintro r ⟨hr0, v, hv, hvr⟩
  by_contra hn
  have hs : s.sign * s.sign = 1 := by cases s <;> norm_num [Side.sign]
  obtain ⟨ρ, hρ, hd⟩ := N29_4Fin.free vA (s := s) (t := 1) (y := s.sign * r) (by rw [← mul_assoc, hs, one_mul]; exact not_le.1 hn)
  -- close to this point the path is in the open half-plane
  have hO : IsOpen {t : ℝ≥0 | (N48_2Fin.vp B).η t ∈ ball ((s.sign * r : ℝ) : ℂ) ρ} := isOpen_ball.preimage vB.1
  have hvO : v ∈ {t : ℝ≥0 | (N48_2Fin.vp B).η t ∈ ball ((s.sign * r : ℝ) : ℂ) ρ} := by
    show (N48_2Fin.vp B).η v ∈ ball ((s.sign * r : ℝ) : ℂ) ρ; rw [hvr]; exact mem_ball_self hρ
  have hv0 : v ≠ 0 := fun h => by
    rw [h, vB.2.1] at hvr
    have h1 : s.sign * r = 0 := by exact_mod_cast hvr.symm
    have h2 : r = 0 := by
      have := congrArg (s.sign * ·) h1
      simpa [← mul_assoc, hs] using this
    exact hn (h2 ▸ h0)
  obtain ⟨w₀, hw₀, hw1⟩ : ({t : ℝ≥0 | (N48_2Fin.vp B).η t ∈ ball ((s.sign * r : ℝ) : ℂ) ρ} ∩ Iio v).Nonempty := by
    have hcl : v ∈ closure (Iio v) := by
      rw [closure_Iio' (show (Iio v).Nonempty from ⟨0, pos_iff_ne_zero.2 hv0⟩)]; exact mem_Iic.2 le_rfl
    exact mem_closure_iff.1 hcl _ hO hvO
  obtain ⟨w, ⟨hwb, hwv⟩, hwH⟩ := vB.2.2.2.2.inter_open_nonempty _ (hO.inter isOpen_Iio) ⟨w₀, hw₀, hw1⟩
  have h1 : (N48_2Fin.vp B).η w ∈ (N48_2Fin.vp A).exterior 1 := by
    rw [N29_4Fin.ext_eq vA]; exact ⟨hwH, disjoint_left.1 hd hwb⟩
  rw [N48_2Fin.vp_ext, e, ← N48_2Fin.vp_ext, N29_4Fin.ext_eq vB] at h1
  exact h1.2 ⟨hwH, Or.inl (subset_closure ⟨w, ⟨zero_le, (le_of_lt hwv).trans hv.2⟩, rfl⟩)⟩

/-- **The hull data of a cut are determined by its exterior.** -/
theorem hull_det {A B : Curve} (hA : N48_2Fin.Cut A) (hB : N48_2Fin.Cut B) (e : A.halfCut.exterior 1 = B.halfCut.exterior 1) :
    A.hydroChart = B.hydroChart ∧ ∀ s, A.endImage s = B.endImage s := by
  have h2 : A.halfCut.data 1 = B.halfCut.data 1 := by unfold HalfPath.data HalfPath.hydro; rw [e]
  have h3 : A.halfCut.g 1 = B.halfCut.g 1 := by unfold HalfPath.g HalfPath.f; rw [h2]
  refine ⟨by unfold Curve.hydroChart HalfPath.f; rw [h2], fun s => ?_⟩
  have h4 : A.halfCut.extent s 1 = B.halfCut.extent s 1 := le_antisymm (ext_le hB hA e.symm s) (ext_le hA hB e s)
  have h5 : ∀ x, A.halfCut.survivingImage 1 x = B.halfCut.survivingImage 1 x := fun x => by unfold HalfPath.survivingImage; rw [e, h3]
  unfold Curve.endImage HalfPath.edge; simp only [h4, h5]

variable {d d' : Host} {F F' : SphereMap} {C C' : Chamber} {Z Z' : BankPair}

/-! ### The common disk in the lower disk -/

theorem inV_inj (S : Site d) : InjOn d.inV half := fun x hx y hy e => by
  obtain ⟨a, ha, ea⟩ := exch_half hx
  obtain ⟨b, hb, eb⟩ := exch_half hy
  have key : ∀ {w : ℂ}, w ∈ H → d.V.chartAt d.u (pt w) = pt (d.V.project w + d.u) := fun {w} hw =>
    chart_cl S.walls.1.1 S.cpt _ (subset_closure ⟨w, hw, rfl⟩)
  have e1 : d.V.chartAt d.u (exchange x) = d.V.chartAt d.u (exchange y) := e
  rw [← ea, ← eb, key ha, key hb] at e1
  have e2 := S.inj ha hb (add_right_cancel (OnePoint.coe_injective e1))
  rw [e2, eb] at ea
  have := congrArg exchange ea
  rwa [N3_2.exchange_exchange, N3_2.exchange_exchange, eq_comm] at this

/-- The exterior of the hull of a host. -/
theorem ext_img (R : resolved d) : d.inV '' (pt '' (cut d).halfCut.exterior 1) = d.D ∧ pt '' (cut d).halfCut.exterior 1 ⊆ half := by
  have hh := R.2.2.2.2.2.2.2.2.2.1.1.1.2.2.1
  have hb := R.2.2.2.2.1.1.1.2.2.1
  have ht : translate (driver d : ℂ) '' half = half := by
    ext x; constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      refine ⟨w + (driver d : ℂ), ?_, rfl⟩
      show 0 < (w + (driver d : ℂ)).im
      rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact hw
    · rintro ⟨w, hw, rfl⟩
      refine ⟨pt (w - (driver d : ℂ)), ⟨_, ?_, rfl⟩, ?_⟩
      · show 0 < (w - (driver d : ℂ)).im
        rw [Complex.sub_im, Complex.ofReal_im, sub_zero]; exact hw
      · show pt (w - (driver d : ℂ) + (driver d : ℂ)) = pt w
        rw [sub_add_cancel]
  refine ⟨?_, ?_⟩
  · rw [← hh.image_eq, ← hb.image_eq]
    conv_lhs => rw [← ht]
    rw [image_image, image_image]; rfl
  · unfold HalfPath.exterior
    exact image_mono sdiff_subset

/-- The functions of a host which read the labels and the walls only. -/
theorem read_same (h : Same d d') : d'.V = d.V ∧ d'.inC = d.inC ∧ d'.inV = d.inV ∧ d'.D = d.D ∧ d'.q = d.q ∧ wal d' = wal d := by
  have hk : d'.k = d.k := congrArg dual h.K
  have hV : d'.V = d.V := by unfold Host.V; rw [hk, h.z, h.u, h.wu]
  have hC : d'.C = d.C := by unfold Host.C; rw [hk, h.z, h.u, h.wz]
  have hi : d'.inC = d.inC := by unfold Host.inC; rw [hC, h.z]
  exact ⟨hV, hi, by unfold Host.inV; rw [hV, h.u], by unfold Host.D; rw [hV, hC, h.u, h.z], by unfold Host.q; rw [hi, h.u],
    funext fun s => by unfold wal; rw [hk, h.wu]⟩

/-- **The chart of the common disk is determined.** -/
theorem inD_same (h : Same d d') (S : Site d) (S' : Site d') (R : resolved d) (R' : resolved d') : inD d' = inD d := by
  obtain ⟨-, -, hi, hD, -, -⟩ := read_same h
  obtain ⟨a1, a2⟩ := ext_img R
  obtain ⟨b1, b2⟩ := ext_img R'
  rw [hi, hD, ← a1] at b1
  have e1 := (inV_inj S).image_eq_image_iff b2 a2 |>.1 b1
  have e2 : (cut d').halfCut.exterior 1 = (cut d).halfCut.exterior 1 := OnePoint.coe_injective.image_injective e1
  obtain ⟨c1, c2⟩ := hull_det S'.bdd S.bdd e2
  have e3 : driver d' = driver d := by
    have := congrFun h.dep .left
    unfold depth at this
    rw [c2] at this
    linarith
  unfold inD toV; rw [hi, c1, e3]

/-! ### Two lifts to the cover -/

/-- **Two lifts to the cover with one common value are equal.** -/
theorem lift_eq {α : Type} [TopologicalSpace α] {A : Set α} (hA : IsPreconnected A) {f g : α → Sph} {u : ℂ} (hf : ContinuousOn f A)
    (hg : ContinuousOn g A) (hf0 : ∀ x ∈ A, f x ≠ pt 0) (hg0 : ∀ x ∈ A, g x ≠ pt 0) (he : ∀ x ∈ A, coverDisk u (f x) = coverDisk u (g x)) {a : α}
    (ha : a ∈ A) (e : f a = g a) : EqOn f g A := by
  have hP : PreconnectedSpace A := isPreconnected_iff_preconnectedSpace.1 hA
  have hc : ∀ {f : α → Sph}, ContinuousOn f A → (∀ x ∈ A, f x ≠ pt 0) → Continuous fun x : A => Complex.I * wc (f x) := fun {f} hf h0 =>
    continuous_const.mul (continuous_iff_continuousAt.2 fun x =>
      ContinuousAt.comp (g := wc) (f := fun x : A => f x) (continuousAt_wc (h0 x x.2)) (continuousOn_iff_continuous_domRestrict.1 hf).continuousAt)
  obtain ⟨n, hn⟩ := N31_6Fin.lifts_differ (hc hf hf0) (hc hg hg0) (fun x => by
    have h1 := he x x.2
    rw [coverDisk_ex u (hf0 x x.2), coverDisk_ex u (hg0 x x.2)] at h1
    have h2 : cis (2 * u.arg) ≠ 0 := fun h => by have := N34_5FinDsk.norm_cis (2 * u.arg); rw [h] at this; simp at this
    exact mul_left_cancel₀ h2 (OnePoint.coe_injective h1)) ⟨a, ha⟩
  have h0 : N31_6Fin.turn n = 0 := by
    have := hn ⟨a, ha⟩
    simp only [e] at this
    exact (left_eq_add.1 this)
  intro x hx
  have h1 := hn ⟨x, hx⟩
  rw [h0, add_zero] at h1
  rw [← N60_2Fin.up_wc (hf0 x hx), ← N60_2Fin.up_wc (hg0 x hx)]
  exact congrArg up h1

theorem cover_mem (S : Site d) {x : Sph} (hx : x ∈ closure half) : coverIn d.q x ∈ closure half := by
  by_cases h0 : x = pt 0
  · have h1 : coverIn d.q (pt 0) = pt d.q := by
      show diskToHalf d.q (coverDisk d.q (pt 0)) = _
      rw [N57_2Fin.cov_zero]; simp [diskToHalf, pt]
    rw [h0, h1]; exact subset_closure ⟨_, S.q_mem, rfl⟩
  · rw [← N60_2Fin.up_wc h0, coverIn_up]
    refine toHalf_cl S.q_mem (exp_cball ?_)
    have h1 := N48_4Fin.exch_closure hx
    rw [exchange_eq h0] at h1
    have h2 := N57_2Fin.im_cl h1
    simpa using h2

/-- Two points of the cover over one point of the plane have the same image in the disk. -/
theorem cover_eq_of (hc : d.clean) (S : Site d) {x y : Sph} (hx : x ∈ closure half) (hy : y ∈ closure half) (e : ovr d x = ovr d y) :
    coverDisk d.q x = coverDisk d.q y :=
  N36_2Fin.inj_toHalf S.q_mem (hc.2.2.2.1 (cover_mem S hx) (cover_mem S hy) e)

theorem over_target (hc : d.clean) (S : Site d) {x : Sph} (hx : x ∈ closure half) (e : ovr d x = pt d.u) : x = pt 0 := by
  by_contra h0
  have h1 := cover_eq_of hc S hx (StrongMarkov.pt_mem_closure_half' le_rfl) (e.trans (cover_target S).symm)
  rw [N57_2Fin.cov_zero, coverDisk_ex d.q h0] at h1
  exact mul_ne_zero (trn_ne d) (Complex.exp_ne_zero _) (OnePoint.coe_injective h1)

theorem Fra.maps (h : Fra d F C) : MapsTo F (closure half) (closure half) := fun _ hx =>
  closure_mono h.sub ((h.strip.1.1.1.2.2.1.mapsTo.closure_of_continuousOn h.strip.1.1.2) hx)

/-- **The common disk and its chart are unique.** -/
theorem fra_uniq (hc : d.clean) (S : Site d) (R : resolved d) (h : Fra d F C) (h' : Fra d F' C') : C' = C ∧ EqOn F' F (closure half) := by
  have e : EqOn F' F (closure half) := by
    refine lift_eq (u := d.q) N6_4Fin.half_conn.closure h'.strip.1.1.2 h.strip.1.1.2 (fun x hx => lift_ne hc S R h' hx) (fun x hx => lift_ne hc S R h hx)
      (fun _ hx => ?_) (a := pt 0) (StrongMarkov.pt_mem_closure_half' le_rfl) ?_
    · exact cover_eq_of hc S (h'.maps hx) (h.maps hx) ((h'.eq hx).trans (h.eq hx).symm)
    · rw [h'.strip.1.2.1, h.strip.1.2.1, h.enter, h'.enter]
  refine ⟨?_, e⟩
  have e1 : C'.U = C.U := by
    rw [← h'.strip.1.1.1.2.2.1.image_eq, ← h.strip.1.1.1.2.2.1.image_eq]
    exact image_congr fun x hx => e (subset_closure hx)
  have e2 : C'.enter = C.enter := h'.enter.trans h.enter.symm
  have e3 : C'.leave = C.leave := by
    rw [← h'.strip.1.2.2, ← h.strip.1.2.2]; exact e N17_2Chart.pole_mem
  cases C; cases C'; cases e1; cases e2; cases e3; rfl

/-! ### The walls -/

theorem arc_ne (f : ℝ → ℂ) (u : ℂ) {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) : translate u (expPacked (pt (lineArc f t))) ≠ pt u := by
  rcases ht.2.eq_or_lt with rfl | h
  · have h1 : expPacked (pt 1) = pole := by
      unfold expPacked
      rw [ite_eq_right (fun h => by have := OnePoint.coe_injective h; norm_num at this), ite_eq_left rfl]
    rw [N29_5Fin.lineArc_one, h1]; exact OnePoint.infty_ne_coe _
  · rw [N29_5Fin.lineArc_mid ⟨ht.1, h⟩, N34_5FinPrj.expPacked_pk]
    intro e
    have h1 := OnePoint.coe_injective e
    exact Complex.exp_ne_zero _ (add_eq_right.1 h1)

/-- **The lift of the walls is unique.** -/
theorem lft_uniq (hc : d.clean) (S : Site d) (hl : ∀ s, ContinuousOn (lineArc (wal d s).pos) (Icc 0 1)) {Φ Φ' : SphereMap} (h : Lft d C Φ)
    (h' : Lft d C Φ') (s : Side) : EqOn Φ' Φ (wallTo d s) := by
  have hz : ∀ {Φ : SphereMap}, Lft d C Φ → ∀ p ∈ wallTo d s, ovr d (Φ p) = translate d.u (expPacked p) := fun h p hp => h.eq s p hp
  rintro p ⟨y, y₁, h0, h1, h2, rfl, h3⟩
  rcases h0.eq_or_lt with rfl | h0
  · have hp : pt (lineArc (wal d s).pos 0) ∈ wallTo d s := ⟨0, y₁, le_rfl, h1, h2, rfl, h3⟩
    have e : translate d.u (expPacked (pt (lineArc (wal d s).pos 0))) = pt d.u := by
      rw [N29_5Fin.lineArc_zero, show expPacked (pt (-1)) = pt 0 from ite_eq_left rfl]
      show pt (0 + d.u) = _; rw [zero_add]
    rw [over_target hc S (h'.maps s hp) ((hz h' _ hp).trans e), over_target hc S (h.maps s hp) ((hz h _ hp).trans e)]
  · have hm : MapsTo (fun t => pt (lineArc (wal d s).pos t)) (Icc y y₁) (wallTo d s) := fun t ht => ⟨t, y₁, h0.le.trans ht.1, ht.2, h2, rfl, h3⟩
    have hcn : ContinuousOn (fun t => pt (lineArc (wal d s).pos t)) (Icc y y₁) :=
      OnePoint.continuous_coe.comp_continuousOn ((hl s).mono (Icc_subset_Icc h0.le h2))
    have hne : ∀ {Φ : SphereMap}, Lft d C Φ → ∀ t ∈ Icc y y₁, Φ (pt (lineArc (wal d s).pos t)) ≠ pt 0 := fun {Φ} h t ht e => by
      have h4 := hz h _ (hm ht)
      simp only [e] at h4
      exact arc_ne (wal d s).pos d.u ⟨h0.trans_le ht.1, ht.2.trans h2⟩ (h4.symm.trans (cover_target S))
    refine lift_eq (u := d.q) (f := fun t => Φ' (pt (lineArc (wal d s).pos t))) (g := fun t => Φ (pt (lineArc (wal d s).pos t))) isPreconnected_Icc
      ((h'.cont s).comp hcn hm) ((h.cont s).comp hcn hm) (hne h') (hne h) (fun t ht => ?_) (a := y₁) ⟨h1, le_rfl⟩ ?_ ⟨le_rfl, h1⟩
    · exact cover_eq_of hc S (h'.maps s (hm ht)) (h.maps s (hm ht)) ((hz h' _ (hm ht)).trans (hz h _ (hm ht)).symm)
    · show Φ' (pt (lineArc (wal d s).pos y₁)) = Φ (pt (lineArc (wal d s).pos y₁))
      rw [h3, h'.entry, h.entry]

/-! ### The band -/

theorem band_arc (h : BandEq d F C Z) (s : Side) : N57_2Fin.Arc0 (Z s) ∧ (Z s).finish = pole := by
  obtain ⟨h0, h1, -, -, ⟨h2, -, h3, h4⟩, -⟩ := h.bnd.shape
  refine ⟨N57_2Fin.arc_of ⟨h2, h3, h4⟩ h1 h0.2.1 s, (h2.1 s).2.2.trans h0.2.1⟩

/-- **The explicit band is unique.** -/
theorem band_uniq (hc : d.clean) (S : Site d) (hT : Tame d) (e : EqOn F' F (closure half)) (hb : bnk d' = bnk d)
    (h : BandEq d F C Z) (h' : BandEq d' F' C Z') (hw : ∀ s, wallTo d' s = wallTo d s) (hl : ∀ Φ, Lft d' C Φ → Lft d C Φ) : Z' = Z := by
  obtain ⟨Φ, k1, k2⟩ := h.tr
  obtain ⟨Φ', k1', k2'⟩ := h'.tr
  funext s
  obtain ⟨a1, a2⟩ := band_arc h s
  obtain ⟨b1, b2⟩ := band_arc h' s
  refine N9_4Fin.simple_eq b1.simple a1.simple ?_ (b1.zero.trans a1.zero.symm) (b2.trans a2.symm)
  rw [k2 s, k2' s, hw s, hb, (lft_uniq hc S hT.lin k1 (hl Φ' k1') s).image_eq]
  congr 2
  exact N60_4Fin.map_congr fun x hx => e (N48_4Fin.exch_closure (hT.bks s hx))

/-- **`DetStep`: the band is determined by the walls, the depths and the two sides of the closing chord.** -/
theorem detStep : DetStep := by
  intro d d' F F' C C' Z Z' _ hc _ S S' R R' hT h hF hF' hZ hZ'
  obtain ⟨hV, hi, -, hD, hq, hw⟩ := read_same h
  have hF2 : Fra d F' C' := by
    obtain ⟨a1, a2, a3, a4, a5⟩ := hF'
    rw [hi, hq] at a1 a2 a3
    rw [hD] at a1 a2
    rw [inD_same h S S' R R'] at a3
    exact ⟨a1, a2, a3, a4, a5⟩
  obtain ⟨rfl, e⟩ := fra_uniq hc S R hF hF2
  have hwt : ∀ s, wallTo d' s = wallTo d s := fun s => by unfold wallTo; rw [hV, hw]
  refine ⟨rfl, e, band_uniq hc S hT e h.bnk hZ hZ' hwt fun Φ k => ?_⟩
  obtain ⟨b1, b2, b3, b4, b5⟩ := k
  simp only [hwt, hV, hi, hq, h.u] at b1 b2 b3 b4 b5
  exact ⟨b1, b2, b3, b4, b5⟩

end IGBlueprint.Lib.N50_2Fin
