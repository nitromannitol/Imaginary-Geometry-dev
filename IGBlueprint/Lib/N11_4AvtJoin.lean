import IGBlueprint.Lib.N11_4AvtTop

/-!
# Node 11.4, the arrival: the tip and the end are joined within the level `4L`

From the tip along a horizontal line into the part `re < 0` of the box, from there to the outer part of a chord of the label,
along it to the line, and along a collar of the line to the end. The box part meets the slit at the tip only, the patches of the
broad tube from the second on are off the family of the slit, and the collar is chosen off the slit.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric

namespace IGBlueprint
namespace Lib.N11_4Avt

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre IGBlueprint.Lib.N11_4Arv
open IGBlueprint.Lib.N14_1FinTrcInn

local notation "I" => unitInterval

variable {J : Junction} {k : Key}

/-- The first time at which a path is not in an open set. -/
theorem first_exit {f : ℝ → Sph} {s u : ℝ} (hsu : s ≤ u) (hf : ContinuousOn f (Icc s u)) {O : Set Sph} (hO : IsOpen O)
    (hs : f s ∈ O) (hu : f u ∉ O) : ∃ t ∈ Ioc s u, f t ∉ O ∧ (∀ r ∈ Ico s t, f r ∈ O) ∧ f t ∈ closure (f '' Ico s t) := by
  have hS : IsCompact {v ∈ Icc s u | f v ∈ Oᶜ} :=
    isCompact_Icc.of_isClosed_subset (hf.preimage_isClosed_of_isClosed isClosed_Icc hO.isClosed_compl) fun v hv => hv.1
  obtain ⟨t, ⟨ht, htO⟩, hmin⟩ := hS.exists_isLeast ⟨u, ⟨hsu, le_rfl⟩, hu⟩
  have hst : s < t := ht.1.lt_of_ne fun h => htO (h ▸ hs)
  refine ⟨t, ⟨hst, ht.2⟩, htO, fun r hr => ?_, ?_⟩
  · by_contra h
    exact absurd (hmin ⟨⟨hr.1, hr.2.le.trans ht.2⟩, h⟩) (not_le.2 hr.2)
  · refine ((hf t ht).mono fun r hr => ⟨hr.1, hr.2.le.trans ht.2⟩).mem_closure_image ?_
    rw [closure_Ico hst.ne]
    exact ⟨hst.le, le_rfl⟩

/-- A curve which follows a tube: from a point of the first patch on it is in the later patches. -/
theorem follows_late {T : Tube} (hT : T.valid) {d : Curve} (h : T.follows d) :
    ∃ s ∈ I, d.run s ∈ T.patch 0 ∧ (s = 1 ∨ ∀ t ∈ Icc s 1, ∃ i, 1 ≤ i ∧ i < T.n ∧ d.run t ∈ T.patch i) := by
  obtain ⟨a, ⟨a0, a1, am⟩, hp⟩ := h
  have mono : ∀ j k, j ≤ k → k ≤ T.n → a j ≤ a k := by
    intro j k hjk
    induction hjk with
    | refl => exact fun _ => le_rfl
    | step _ ih => exact fun hk => (ih (by omega)).trans (am _ (by omega))
  have h01 : ∀ j ≤ T.n, a j ∈ unitInterval := fun j hj =>
    ⟨a0 ▸ mono 0 j (Nat.zero_le j) hj, a1 ▸ mono j _ hj le_rfl⟩
  have hin : ∀ i < T.n, ∀ t ∈ Icc (a i) (a (i + 1)), d.run t ∈ T.patch i := fun i hi t ht => hp i hi (by
    rw [N15_1.trace_part d (h01 i hi.le).1 (am i hi) (h01 (i + 1) hi).2]
    exact mem_image_of_mem _ ht)
  refine ⟨a 1, h01 1 hT.1, hin 0 hT.1 _ ⟨mono 0 1 (Nat.zero_le _) hT.1, le_rfl⟩, ?_⟩
  rcases (show 1 ≤ T.n from hT.1).eq_or_lt with h1 | h1
  · exact Or.inl (by rw [h1]; exact a1)
  refine Or.inr fun t ht => ?_
  have : ∀ m, m ≤ T.n → t ≤ a m → 1 < m → ∃ i, 1 ≤ i ∧ i < m ∧ t ∈ Icc (a i) (a (i + 1)) := by
    intro m
    induction m with
    | zero => intro _ _ h; exact absurd h (by omega)
    | succ m ih =>
      intro hm htm hm1
      rcases le_or_gt (a m) t with h | h
      · exact ⟨m, by omega, Nat.lt_succ_self m, h, htm⟩
      rcases (show 1 ≤ m by omega).eq_or_lt with rfl | hm0
      · exact absurd ht.1 (not_le.2 h)
      obtain ⟨i, h2, hi, hit⟩ := ih (by omega) h.le hm0
      exact ⟨i, h2, hi.trans (Nat.lt_succ_self m), hit⟩
  obtain ⟨i, h2, hi, hit⟩ := this _ le_rfl (a1.symm ▸ ht.2) h1
  exact ⟨i, h2, hi, hin i hi t hit⟩

/-- The patches from the second on are off the slit. -/
theorem late_off (hJ : J.OK) (hk : SlitKey J k) {i : ℕ} (hi0 : 1 ≤ i) (hi : i < (J.A.mid J.i).broad.n) {p : Sph}
    (hpi : p ∈ (J.A.mid J.i).broad.patch i) (hh : p ∈ closure half) : p ∉ k.2.trace := by
  intro hpk
  have hthr := (hJ.models.midThrough J.i).1
  obtain ⟨c', hc', hsub⟩ := hk.on_member
  obtain ⟨-, -, htube, -, hst, -⟩ := (hJ.central.midCompact J.i).2 c' hc'
  have hpc : p ∈ c'.trace := hsub hpk
  rcases Nat.lt_or_ge (i + 1) (J.A.mid J.i).broad.n with h1 | h1
  · refine disjoint_left.1 (htube i hi0 h1) (subset_closure ⟨p, hpi, ?_⟩) hpc
    rw [mul_zero, Real.exp_zero]
    exact N8_1Fin.dilation_one p
  · have h2 : i = (J.A.mid J.i).broad.n - 1 := by omega
    have h3 := hthr.ends.2.2.1 ⟨h2 ▸ hpi, hh⟩
    exact disjoint_left.1 hst.1 hpc (subset_closure (near_sub J.e (by linarith [hJ.pos]) h3))

/-- The outer part of a chord of the label, from the box to the end. -/
theorem outer_part (hJ : J.OK) {c : Curve} (hc : Uses (J.box .free).X J.e c) : ∃ d : Curve,
    (J.A.mid J.i).broad.follows d ∧ d.trace ⊆ closure half ∧ d.finish = J.e.turn (pt 0) ∧
    Disjoint d.trace ((J.box .free).F.box.F '' {z ∈ EndBox.frame | 1 / 2 ≤ z.re ∧ |z.im| ≤ 2}) := by
  have hbox := hJ.models.midBox J.i
  have hBe : (J.box .free).F.box = (J.A.mid J.i).B := hbox.box
  have hOe : (J.box .free).F.outer = (J.A.mid J.i).broad := hbox.outer
  have hB : (J.A.mid J.i).B.valid := (hJ.valid.1 J.i).1
  set B := (J.A.mid J.i).B with hBd
  set z := J.e.outward c with hz
  have hzC := N11_3Fin.run_cont z
  obtain ⟨T, σ, q, -, -⟩ := N11_3Fin.exists_cut hB z
  have hσ : σ ∈ unitInterval := ⟨q.σ_mem.1, q.σ_mem.2.trans q.T_mem.2⟩
  have hpass : B.passes z := hc.2.2.1
  have hσv : z.run σ ∈ B.v := by
    have h := hpass.2.1.2.1
    rwa [q.cross, (N11_3Fin.seg_ends hzC hσ q.T_mem).1] at h
  have h1 : (B.toV z).trace = z.run '' Icc 0 σ := by
    rw [q.toV, N11_3Fin.seg_trace hzC N11_3Fin.I0 hσ, uIcc_of_le hσ.1]
  have hfol : (J.A.mid J.i).broad.follows (B.toV z).rev := hc.2.2.2.2
  have hst : (B.toV z).rev.start ∈ B.v := by
    rw [N31_6.start_rev, q.toV, (N11_3Fin.seg_ends hzC N11_3Fin.I0 hσ).2]
    exact hσv
  refine ⟨(B.toV z).rev, hfol, ?_, ?_, ?_⟩
  · rw [N14_1.trace_rev_eq, h1]
    have h2 : z.trace = c.trace := by
      rw [hz]
      cases J.e
      · rfl
      · exact N14_1.trace_rev_eq c
    exact (image_mono (Icc_subset_Icc le_rfl hσ.2)).trans ((show z.trace ⊆ closure half by rw [h2]; exact hc.1.2.2))
  · rw [N31_6.finish_rev, q.toV, (N11_3Fin.seg_ends hzC N11_3Fin.I0 hσ).1]
    exact N11_4FrD.outward_start J.e hc.1
  · have h := (hbox.valid.2.2.2.2.2.2.2.2.2.2.2.2.1 _ (hOe ▸ hfol) (by rw [show (J.mid J.i).box = B from hBe]; exact hst)).2
    rwa [N14_1.trace_rev_eq] at h

/-- Left of the end of the crossing the slit is seen in the box only right of `0`. -/
theorem slit_in_box (hJ : J.OK) (hk : SlitKey J k) {w : ℂ} (hw : w ∈ EndBox.frame) (h1 : w.re ≤ 3 / 2) (h2 : |w.im| ≤ 2)
    (h : (J.box .free).F.box.F w ∈ k.2.trace) : 0 ≤ w.re ∧ |w.im| < 1 := by
  have hB := (box_near hJ).1
  have hz := N11_3Fin.run_cont k.2
  obtain ⟨T, σ, c, -, -⟩ := N11_3Fin.exists_cut hB k.2
  obtain ⟨t, ht, e⟩ := h
  have h3 : Crosses (J.box .free).F.box ((J.box .free).F.box.toW k.2) :=
    (hJ.models.midBox J.i).valid.2.2.2.2.2.2.2.1 _ hk.crossing
  have h4 : (J.box .free).F.box.F w ∈ ((J.box .free).F.box.toW k.2).trace := by
    rcases le_total t T with htT | htT
    · rw [c.toW, N11_3Fin.seg_trace hz N11_3Fin.I0 c.T_mem, uIcc_of_le c.T_mem.1, ← e]
      exact mem_image_of_mem _ ⟨ht.1, htT⟩
    · refine absurd ⟨w, ⟨hw, h1, h2⟩, rfl⟩ (disjoint_left.1 hk.center ?_)
      rw [c.fromW, N11_3Fin.seg_trace hz c.T_mem N11_3Fin.I1, uIcc_of_le c.T_mem.2, ← e]
      exact mem_image_of_mem _ ⟨htT, ht.2⟩
  obtain ⟨w', ⟨⟨h5, h6⟩, h7⟩, e'⟩ := h3.2.2.2 h4
  obtain rfl := hB.2.1 h5 hw e'
  exact ⟨h7.1, h6⟩

/-- **The way out of the box**: the arc has a point in the box from which one gets to the left side of the box
without meeting the slit. -/
theorem way_out {B : EndBox} (hB : B.valid) {f : ℝ → Sph} {s u : ℝ} (hsu : s ≤ u) (hf : ContinuousOn f (Icc s u))
    (hoff : ∀ t ∈ Icc s u, f t ∉ B.F '' {z ∈ EndBox.frame | 1 / 2 ≤ z.re ∧ |z.im| ≤ 2})
    (hs : f s ∈ B.F '' {z ∈ EndBox.frame | |z.im| ≤ 2}) (hu : f u ∉ half) :
    ∃ t ∈ Ico s u, ∃ z ∈ EndBox.frame, |z.im| ≤ 2 ∧ z.re < 1 / 2 ∧ (z.re ≤ -1 ∨ 1 ≤ |z.im|) ∧ B.F z = f t := by
  have hlt : ∀ t ∈ Icc s u, f t ∈ B.area → t < u := fun t ht h =>
    ht.2.lt_of_ne fun e => hu (e ▸ hB.2.2 h)
  obtain ⟨z, ⟨hz, hz2⟩, e⟩ := hs
  have hsI : s ∈ Icc s u := ⟨le_rfl, hsu⟩
  have hzr : z.re < 1 / 2 := by
    by_contra h
    exact hoff s hsI ⟨z, ⟨hz, not_lt.1 h, hz2⟩, e⟩
  by_cases hz3 : z.re ≤ -1 ∨ 1 ≤ |z.im|
  · exact ⟨s, ⟨le_rfl, hlt s hsI ⟨z, hz, e⟩⟩, z, hz, hz2, hzr, hz3, e⟩
  rw [not_or, not_le, not_le] at hz3
  set O : Set ℂ := {z : ℂ | (-1 < z.re ∧ z.re < 1 / 2) ∧ |z.im| < 1} with hO
  have hOo : IsOpen O := ((isOpen_lt continuous_const continuous_re).inter
    (isOpen_lt continuous_re continuous_const)).inter (isOpen_lt (continuous_abs.comp continuous_im) continuous_const)
  have hOi : O ⊆ ins := fun w hw => ⟨⟨by linarith [hw.1.1], by linarith [hw.1.2]⟩,
    by linarith [(abs_lt.1 hw.2).1], by linarith [(abs_lt.1 hw.2).2]⟩
  set A : Set ℂ := {z : ℂ | (-1 ≤ z.re ∧ z.re ≤ 1 / 2) ∧ |z.im| ≤ 1} with hA
  have hAf : A ⊆ EndBox.frame := fun w hw => ⟨⟨by linarith [hw.1.1], by linarith [hw.1.2]⟩, by linarith [hw.2]⟩
  have hAc : IsClosed (B.F '' A) := (N11_4FrD.box_compact hB (((isClosed_le continuous_const continuous_re).inter
    (isClosed_le continuous_re continuous_const)).inter (isClosed_le (continuous_abs.comp continuous_im) continuous_const))
    hAf).isClosed
  have hOh : B.F '' O ⊆ half := (image_mono (hOi.trans ins_sub)).trans hB.2.2
  obtain ⟨t, ht, h1, h2, h3⟩ := first_exit (O := B.F '' O) hsu hf (N11_4FrD.box_isOpen hB hOo hOi) ⟨z, ⟨⟨hz3.1, hzr⟩, hz3.2⟩, e⟩
    fun h => hu (hOh h)
  have h4 : f t ∈ B.F '' A := by
    refine closure_minimal ?_ hAc h3
    rintro _ ⟨r, hr, rfl⟩
    obtain ⟨w, hw, e2⟩ := h2 r hr
    exact ⟨w, ⟨⟨hw.1.1.le, hw.1.2.le⟩, hw.2.le⟩, e2⟩
  obtain ⟨w, hw, e1⟩ := h4
  have htI : t ∈ Icc s u := Ioc_subset_Icc_self ht
  have hwr : w.re < 1 / 2 := by
    by_contra h
    exact hoff t htI ⟨w, ⟨hAf hw, not_lt.1 h, hw.2.trans one_le_two⟩, e1⟩
  refine ⟨t, ⟨ht.1.le, hlt t htI ⟨w, hAf hw, e1⟩⟩, w, hAf hw, hw.2.trans one_le_two, hwr, ?_, e1⟩
  by_contra h
  rw [not_or, not_le, not_le] at h
  exact h1 ⟨w, ⟨⟨h.1, hwr⟩, h.2⟩, e1⟩

/-- A horizontal line in the frame, from the left side. -/
def hline (y b : ℝ) : Set ℂ := {z | (-4 ≤ z.re ∧ z.re ≤ b) ∧ z.im = y}

theorem hline_conv (y b : ℝ) : Convex ℝ (hline y b) := by
  have e : hline y b = ({z : ℂ | -4 ≤ z.re} ∩ {z | z.re ≤ b}) ∩ ({z | y ≤ z.im} ∩ {z | z.im ≤ y}) := by
    ext z
    exact ⟨fun h => ⟨h.1, h.2.ge, h.2.le⟩, fun h => ⟨h.1, le_antisymm h.2.2 h.2.1⟩⟩
  rw [e]
  exact ((convex_halfSpace_re_ge _).inter (convex_halfSpace_re_le _)).inter
    ((convex_halfSpace_im_ge _).inter (convex_halfSpace_im_le _))

/-- The left side of the box. -/
def flap : Set ℂ := {z | (-4 ≤ z.re ∧ z.re ≤ -1) ∧ -2 ≤ z.im ∧ z.im ≤ 2}

theorem flap_conv : Convex ℝ flap :=
  ((convex_halfSpace_re_ge _).inter (convex_halfSpace_re_le _)).inter
    ((convex_halfSpace_im_ge _).inter (convex_halfSpace_im_le _))

/-- **The tip and the end are joined within the level `4L`.** -/
theorem acut_join (hJ : J.OK) (hu : ∃ c, Uses (J.box .free).X J.e c) (hk : SlitKey J k) :
    ∃ C ⊆ J.e.near (-(4 * J.L)), IsConnected C ∧ k.2.start ∈ C ∧ J.e.turn (pt 0) ∈ C ∧
      C \ {k.2.start, J.e.turn (pt 0)} ⊆ (acut J k)ᶜ := by
  obtain ⟨c, hc⟩ := hu
  obtain ⟨hB, hBn⟩ := box_near hJ
  have hbox := hJ.models.midBox J.i
  have hthr := (hJ.models.midThrough J.i).1
  have hin := (hJ.models.midInner J.i).start
  rw [show (J.mid J.i).outer = (J.A.mid J.i).broad from hbox.outer] at hin
  obtain ⟨d, hfol, hdh, hdf, hdo⟩ := outer_part hJ hc
  have hdc := N11_3Fin.run_cont d
  set B := (J.box .free).F.box with hBd
  set e₀ := J.e.turn (pt 0) with he₀
  have he₀h : e₀ ∉ half := turn_line J.e
  have hd1 : d.run 1 = e₀ := hdf
  have h204 : J.e.near (-(4 * J.L)) ⊆ J.e.near (-(20 * J.L)) := near_sub J.e (by linarith [hJ.pos])
  -- the late part of the chord
  obtain ⟨s, hs, hs0, hlate⟩ := follows_late hthr.ends.1 hfol
  have hsB : d.run s ∈ B.F '' {z ∈ EndBox.frame | |z.im| ≤ 2} := hin (subset_closure hs0)
  have hsh : d.run s ∈ half := hB.2.2 ((image_mono fun z hz => hz.1) hsB)
  have hs1 : s ≠ 1 := fun h => he₀h (hd1 ▸ h ▸ hsh)
  have hlate' := hlate.resolve_left hs1
  have hsI : Icc s 1 ⊆ I := Icc_subset_Icc hs.1 le_rfl
  have hdn : ∀ t ∈ Icc s 1, d.run t ∈ J.e.near (-(4 * J.L)) ∧ d.run t ∉ k.2.trace := fun t ht => by
    obtain ⟨i, h1, h2, h3⟩ := hlate' t ht
    have h4 : d.run t ∈ closure half := hdh (mem_image_of_mem _ (hsI ht))
    exact ⟨hthr.banks i h2 ⟨h3, h4⟩, late_off hJ hk h1 h2 h3 h4⟩
  -- its first point on the line
  obtain ⟨u, hu, hu1, hu2, hu3⟩ := first_exit hs.2 (hdc.mono hsI) N1_1.isOpen_half hsh (by rw [hd1]; exact he₀h)
  have huI : Icc s u ⊆ Icc s 1 := Icc_subset_Icc le_rfl hu.2
  -- the way to the left side of the box
  obtain ⟨t, ht, ζ, hζ, hζ2, hζr, hζ3, hζe⟩ := way_out hB hu.1.le (hdc.mono (huI.trans hsI))
    (fun t ht h => disjoint_left.1 hdo (mem_image_of_mem _ (hsI (huI ht))) h) hsB hu1
  -- the tip
  obtain ⟨a, ⟨ha, ha0⟩, hae⟩ := hk.start
  have ha1 : |a.im| < 1 := by
    have h3 : Crosses B (B.toW k.2) := hbox.valid.2.2.2.2.2.2.2.1 _ hk.crossing
    obtain ⟨T, σ, q, -, -⟩ := N11_3Fin.exists_cut hB k.2
    have h4 : k.2.start ∈ (B.toW k.2).trace := by
      rw [q.toW, N11_3Fin.seg_trace (N11_3Fin.run_cont k.2) N11_3Fin.I0 q.T_mem, uIcc_of_le q.T_mem.1]
      exact mem_image_of_mem _ ⟨le_rfl, q.T_mem.1⟩
    obtain ⟨w', ⟨⟨h5, h6⟩, h7⟩, e'⟩ := h3.2.2.2 h4
    obtain rfl := hB.2.1 h5 ha (e'.trans hae.symm)
    exact h6
  -- the box part
  set X : Set ℂ := (hline a.im 0 ∪ flap) ∪ hline ζ.im ζ.re with hX
  have hXf : X ⊆ {w ∈ EndBox.frame | w.re ≤ 3 / 2 ∧ |w.im| ≤ 2} := by
    rintro w ((h | h) | h)
    · have h2 : |w.im| < 1 := by rw [h.2]; exact ha1
      exact ⟨⟨⟨h.1.1, by linarith [h.1.2]⟩, by linarith⟩, by linarith [h.1.2], by linarith⟩
    · have h2 : |w.im| ≤ 2 := abs_le.2 h.2
      exact ⟨⟨⟨h.1.1, by linarith [h.1.2]⟩, by linarith⟩, by linarith [h.1.2], h2⟩
    · have h2 : |w.im| ≤ 2 := by rw [h.2]; exact hζ2
      exact ⟨⟨⟨h.1.1, by linarith [h.1.2]⟩, by linarith⟩, by linarith [h.1.2], h2⟩
  have hXc : IsPreconnected X := by
    have m1 : (⟨-4, a.im⟩ : ℂ) ∈ hline a.im 0 := ⟨⟨le_rfl, by norm_num⟩, rfl⟩
    have m2 : (⟨-4, a.im⟩ : ℂ) ∈ flap := ⟨⟨le_rfl, by norm_num⟩, by
      have := abs_lt.1 ha1
      exact ⟨by linarith [this.1], by linarith [this.2]⟩⟩
    have m3 : (⟨-4, ζ.im⟩ : ℂ) ∈ flap := ⟨⟨le_rfl, by norm_num⟩, abs_le.1 hζ2⟩
    have m4 : (⟨-4, ζ.im⟩ : ℂ) ∈ hline ζ.im ζ.re := ⟨⟨le_rfl, hζ.1.1⟩, rfl⟩
    exact ((hline_conv _ _).isPreconnected.union _ m1 m2 flap_conv.isPreconnected).union _ (Or.inr m3) m4
      (hline_conv _ _).isPreconnected
  have hXS : ∀ w ∈ X, B.F w ∈ k.2.trace → B.F w = k.2.start := by
    intro w hw h
    obtain ⟨f1, f2, f3⟩ := hXf hw
    obtain ⟨h1, h2⟩ := slit_in_box hJ hk f1 f2 f3 h
    rcases hw with (hw | hw) | hw
    · rw [← hae]
      congr 1
      exact Complex.ext ((le_antisymm hw.1.2 h1).trans ha0.symm) hw.2
    · linarith [hw.1.2]
    · exfalso
      rcases hζ3 with h3 | h3
      · linarith [hw.1.2]
      · rw [hw.2] at h2; linarith
  have hXa : a ∈ X := Or.inl (Or.inl ⟨⟨ha.1.1, ha0.le⟩, rfl⟩)
  have hXζ : ζ ∈ X := Or.inr ⟨⟨hζ.1.1, le_rfl⟩, rfl⟩
  -- the collar of the line
  obtain ⟨Y, y1, y2, y3, y4⟩ := N11_4FrD.collar J.e (4 * J.L) (K := k.2.trace ∪ (J.e.near (-(4 * J.L)))ᶜ)
    ((slit_closed _).union (N11_4FrD.far_closed J.e _)) subset_union_right
    (fun p hp => hp.1.resolve_left fun h => hp.2 (hk.half h))
  have he₀n : e₀ ∈ J.e.near (-(4 * J.L)) := hd1 ▸ (hdn 1 ⟨hs.2, le_rfl⟩).1
  have he₀c : e₀ ∈ closure half := by
    rw [← hd1]; exact hdh (mem_image_of_mem _ ⟨zero_le_one, le_rfl⟩)
  have hY0 : e₀ ∈ closure Y := by
    rw [mem_closure_iff_frequently]
    exact ((mem_closure_iff_frequently.1 he₀c).and_eventually (y4 e₀ he₀h he₀n)).mono fun q hq => hq.2 hq.1
  have hYc : IsPreconnected (insert e₀ Y) := y1.subset_closure (subset_insert _ _)
    (insert_subset hY0 subset_closure)
  -- the arc meets the collar
  set D := d.run '' Ico s u with hD
  have hDc : IsPreconnected D := isPreconnected_Ico.image _ (hdc.mono ((Ico_subset_Icc_self.trans huI).trans hsI))
  obtain ⟨q, hqD, hqY⟩ : ∃ q ∈ D, q ∈ Y := by
    obtain ⟨q, h1, h2⟩ := ((mem_closure_iff_frequently.1 hu3).and_eventually
      (y4 _ hu1 (hdn u ⟨hu.1.le, hu.2⟩).1)).exists
    refine ⟨q, h1, h2 ?_⟩
    obtain ⟨r, hr, rfl⟩ := h1
    exact hu2 r hr
  have hc1 : IsPreconnected (B.F '' X ∪ D) :=
    (hXc.image _ (hB.1.mono fun w hw => (hXf hw).1)).union (B.F ζ) (mem_image_of_mem _ hXζ)
      (hζe ▸ mem_image_of_mem _ ht) hDc
  refine ⟨(B.F '' X ∪ D) ∪ insert e₀ Y, ?_, ⟨⟨e₀, Or.inr (mem_insert _ _)⟩,
    hc1.union q (Or.inr hqD) (Or.inr hqY) hYc⟩, Or.inl (Or.inl (hae ▸ mem_image_of_mem _ hXa)), Or.inr (mem_insert _ _), ?_⟩
  · rintro p ((⟨w, hw, rfl⟩ | ⟨r, hr, rfl⟩) | (rfl | hp))
    · exact hBn ⟨w, (hXf hw).1, rfl⟩
    · exact (hdn r (huI (Ico_subset_Icc_self hr))).1
    · exact he₀n
    · by_contra h
      exact y3 hp (Or.inr (Or.inr h))
  · rintro p ⟨hp, hpn⟩
    rw [mem_insert_iff, mem_singleton_iff, not_or] at hpn
    rw [mem_dom]
    rcases hp with (⟨w, hw, rfl⟩ | ⟨r, hr, rfl⟩) | (rfl | hp)
    · have h1 : B.F w ∈ B.area := ⟨w, (hXf hw).1, rfl⟩
      exact ⟨hB.2.2 h1, fun h => h (h204 (hBn h1)), fun h => hpn.1 (hXS w hw h)⟩
    · have h1 := hdn r (huI (Ico_subset_Icc_self hr))
      exact ⟨hu2 r hr, fun h => h (h204 h1.1), h1.2⟩
    · exact absurd rfl hpn.2
    · have h1 := y3 hp
      rw [mem_compl_iff, mem_union, mem_union, not_or, not_or] at h1
      exact ⟨not_not.1 h1.1, fun h => h (h204 (not_not.1 h1.2.2)), h1.2.1⟩

end Lib.N11_4Avt
end IGBlueprint
