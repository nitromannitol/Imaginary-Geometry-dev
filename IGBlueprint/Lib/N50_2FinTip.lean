import IGBlueprint.Lib.N50_2FinGeo

/-!
# Node 50.2: the two marked points of the common disk

`Tip`: the last time `r₁` at which the projection is at the time of the label. There the filling of the lower disk is at the point where the contour
enters the upper disk (`tip_a`), this point is not the label (`tip_ne`) and not the closing end (`a_ne_w`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N34_5Fin (wls Geo Sites)
open IGBlueprint.Lib.N36_2Fin (Sv Past Prj exists_cell isClosed_past half_mem mem_past rm rm_open rm_sub Lnk fw vis past_mono sv_anti)
open IGBlueprint.Lib.N48_4Fin (Blk Cho Door)

local notation "I" => unitInterval

/-- **The component changes only if the curve enters it.** -/
theorem sv_enter {a : Curve} {r s : ℝ} (hrs : r ≤ s) (hr : pole ∉ Past a r) (hs : pole ∉ Past a s)
    (hne : Sv (Past a r) pole ≠ Sv (Past a s) pole) : ∃ v, r < v ∧ v ≤ s ∧ a.run v ∈ Sv (Past a r) pole := by
  by_contra hcon
  push Not at hcon
  have c := exists_cell (isClosed_past a s) N1_1.pole_mem_closure_half hs
  have c' := exists_cell (isClosed_past a r) N1_1.pole_mem_closure_half hr
  refine hne (Subset.antisymm ?_ (sv_anti (isClosed_past _ _) (isClosed_past _ _) (past_mono a hrs) N1_1.pole_mem_closure_half))
  obtain ⟨N, n1, n2, n3⟩ := c.near
  obtain ⟨x, hx, hx'⟩ := mem_closure_iff.1 c'.mem_closure N n1 n2
  have hxs : x ∈ Sv (Past a s) pole := n3 ⟨hx, (c'.sub hx').1⟩
  rw [c.comp_eq hxs]
  refine c'.conn.subset_connectedComponentIn hx' fun y hy => ⟨(c'.sub hy).1, ?_⟩
  rintro ⟨v, hv, rfl⟩
  rcases le_or_gt v r with h | h
  · exact (c'.sub hy).2 ⟨v, ⟨hv.1, h⟩, rfl⟩
  · exact hcon v h hv.2 hy

/-- **The last time of the projection at the label.** -/
structure Tip (d : Host) (Q : ℝ → ℝ) (θ : I → ℝ) (s r₁ : I) : Prop where
  le : s ≤ r₁
  lt : (r₁ : ℝ) < 1
  same : Q r₁ = Q s
  max : ∀ r : I, r₁ < r → Q s < Q r
  run : (graphPath d.K (criticalPair d.K) d.v).run (Q s) = (pairedFill d.K d.v).run r₁
  off : ∀ t, d.c.through d.z < t → t < θ r₁ → d.c.η t ∉ points (d.C.window d.z)
  on : ∀ t, θ r₁ < t → ∃ x, θ r₁ < x ∧ x < t ∧ d.c.η x ∈ points (d.C.window d.z)

variable {d : Host} {Q : ℝ → ℝ} {θ : I → ℝ} {s r₁ : I}

theorem cont_c (B : Blo d Q θ) : Continuous d.c.η := by
  have h1 : Continuous fun t => (trc d.c d.u).η t + d.u := B.area.1.1.add continuous_const
  exact h1.congr fun t => sub_add_cancel _ _

theorem tip_of (B : Blo d Q θ) (C : Cfg d Q θ s) : ∃ r₁, Tip d Q θ s r₁ := by
  set A := pairedFill d.K d.v with hA
  have P := B.cho.prj
  have h1I : (1:ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  have hp : ∀ r < 1, pole ∉ Past A r := fun r hr => P.not_mem hr
  have hcl : IsCompact {r : ℝ | r ∈ I ∧ Q r = Q s} := isCompact_Icc.of_isClosed_subset
    (P.contQ.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) fun r hr => hr.1
  obtain ⟨r₀, ⟨hr₀, hQ⟩, hmax⟩ := hcl.exists_isGreatest ⟨s, s.2, rfl⟩
  have hsr : (s : ℝ) ≤ r₀ := hmax ⟨s.2, rfl⟩
  have hSv : ∀ r ∈ I, Q r = Q s → Sv (Past A r) pole = Sv (Past A s) pole := fun r hr h => (P.inj r hr s s.2).1 h
  have cs := exists_cell (isClosed_past A s) N1_1.pole_mem_closure_half (hp s C.lt)
  have hr1 : r₀ < 1 := lt_of_le_of_ne hr₀.2 fun e => by
    have h1 := hSv r₀ hr₀ hQ
    have h2 : pole ∈ Past A r₀ := ⟨1, ⟨zero_le_one, e.ge⟩, P.at_⟩
    rw [N36_2Fin.sv_empty h2] at h1
    exact not_nonempty_empty (h1 ▸ cs.nonempty)
  have hgt : ∀ r ∈ I, r₀ < r → Q s < Q r := fun r hr h => lt_of_le_of_ne (hQ ▸ P.mono hr₀ hr h.le) fun e =>
    absurd (hmax ⟨hr, e.symm⟩) (not_le.2 h)
  have hO : IsOpen (points (d.C.window d.z)) := (d.C.window d.z).isOpen
  have hcη := cont_c B
  refine ⟨⟨r₀, hr₀⟩, hsr, hr1, hQ, fun r h => hgt r r.2 h, ?_, fun t h1 h2 hm => ?_, fun t ht => ?_⟩
  · have := P.run r₀ hr₀ fun x hx y hy h1 h2 h3 => by
      have h4 := hgt y hy h2
      have h5 := P.mono hx hr₀ h1.le
      rw [h3, hQ] at h5
      exact absurd h4 (not_lt.2 h5)
    rw [this, hQ]
  · obtain ⟨r, rfl⟩ : t ∈ range θ := by
      have hoc := (isPreconnected_range B.blk.cont).ordConnected
      exact hoc.out (mem_range_self s) (mem_range_self ⟨r₀, hr₀⟩) ⟨by rw [C.th]; exact h1.le, h2.le⟩
    rw [← C.th] at h1
    have h1' := B.blk.mono.lt_iff_lt.1 h1
    have h2' := B.blk.mono.lt_iff_lt.1 h2
    have hD : Dense {x : I | A.run x ∈ half} := dense_of_exists_between fun a b hab => by
      obtain ⟨x, x1, x2, x3⟩ := B.blk.dense a b hab
      exact ⟨x, x3, x1, x2⟩
    obtain ⟨x, ⟨hx1, hx2⟩, hx3⟩ := hD.inter_open_nonempty (Ioo s ⟨r₀, hr₀⟩ ∩ (fun x => d.c.η (θ x)) ⁻¹' points (d.C.window d.z))
      (isOpen_Ioo.inter (hO.preimage (hcη.comp B.blk.cont))) ⟨r, ⟨h1', h2'⟩, hm⟩
    have h3 : A.run x ∈ Sv (Past A s) pole := (C.surv _ hx3).2 ⟨_, hx2, C.img x⟩
    have h4 : Q x = Q s := le_antisymm (hQ ▸ P.mono x.2 hr₀ (show (x:ℝ) ≤ r₀ from hx1.2.le)) (P.mono s.2 x.2 (show (s:ℝ) ≤ x from hx1.1.le))
    rw [← hSv x x.2 h4] at h3
    exact ((exists_cell (isClosed_past A x) N1_1.pole_mem_closure_half (hp x (lt_of_lt_of_le hx1.2 hr1.le))).sub h3).2 ⟨x, ⟨x.2.1, le_rfl⟩, rfl⟩
  · have hn : θ ⁻¹' Iio t ∈ 𝓝 (⟨r₀, hr₀⟩ : I) := B.blk.cont.continuousAt.preimage_mem_nhds (Iio_mem_nhds ht)
    obtain ⟨y, hy1, hy2⟩ := exists_Ico_subset_of_mem_nhds hn ⟨1, hr1⟩
    obtain ⟨r, hr3, hr4⟩ := exists_between hy1
    have hr5 : (r : ℝ) < 1 := lt_of_lt_of_le hr4 y.2.2
    have hne : Sv (Past A r₀) pole ≠ Sv (Past A r) pole := fun e => by
      have h1 := (P.inj r₀ hr₀ r r.2).2 e
      have h2 := hgt r r.2 hr3
      rw [← h1, hQ] at h2
      exact lt_irrefl _ h2
    obtain ⟨v, v1, v2, v3⟩ := sv_enter (le_of_lt hr3) (hp r₀ hr1) (hp r hr5) hne
    have hvI : v ∈ I := ⟨hr₀.1.trans v1.le, v2.trans r.2.2⟩
    rw [hSv r₀ hr₀ hQ] at v3
    obtain ⟨w, hw, e⟩ := (C.surv _ (cs.sub v3).1).1 v3
    have h6 := C.img ⟨v, hvI⟩
    have h7 : d.c.η (θ ⟨v, hvI⟩) = w := OnePoint.coe_injective (h6.symm.trans e)
    refine ⟨θ ⟨v, hvI⟩, B.blk.mono (show (⟨r₀, hr₀⟩ : I) < ⟨v, hvI⟩ from v1), ?_, h7 ▸ hw⟩
    exact hy2 ⟨show (⟨r₀, hr₀⟩ : I) ≤ ⟨v, hvI⟩ from v1.le, lt_of_le_of_lt (show (⟨v, hvI⟩ : I) ≤ r from v2) hr4⟩

/-- **The entrance of the contour in the upper disk.** -/
theorem tip_a (B : Blo d Q θ) (C : Cfg d Q θ s) (T : Tip d Q θ s r₁) {A : Curve} {g : I → I}
    (N : Lnk A d.inC (fw d.c d.z) (vis d.C d.z) g) :
    d.a = pt (d.c.η (θ r₁)) ∧ (g 0 : ℝ) = N36_2Fin.usr (θ r₁ - d.c.through d.z) := by
  set t₀ := d.c.through d.z with ht₀
  have hth : θ s = t₀ := C.th
  have h0 : 0 ≤ θ r₁ - t₀ := by rw [← hth]; exact sub_nonneg.2 (B.blk.mono.monotone T.le)
  obtain ⟨hu, hu1⟩ := N36_2Fin.usr_mem h0
  have fw_in : ∀ {u : I}, fw d.c d.z u ∈ vis d.C d.z → (u : ℝ) < 1 ∧ d.c.η (t₀ + u/(1-u)) ∈ points (d.C.window d.z) := fun {u} h => by
    unfold fw at h
    split_ifs at h with h1
    · obtain ⟨w, hw, e⟩ := h
      exact ⟨h1, OnePoint.coe_injective e ▸ hw⟩
    · obtain ⟨w, hw, e⟩ := h
      exact absurd e (OnePoint.coe_ne_infty _)
  have key : (g 0 : ℝ) = N36_2Fin.usr (θ r₁ - t₀) := by
    refine le_antisymm (le_of_forall_gt fun y hy => ?_) ?_
    · set y' := min y ((1 + N36_2Fin.usr (θ r₁ - t₀)) / 2) with hy'
      have y1 : N36_2Fin.usr (θ r₁ - t₀) < y' := lt_min hy (by linarith)
      have y2 : y' < 1 := (min_le_right _ _).trans_lt (by linarith)
      have h3 := N33_1FinHo.tm_lt y1 y2
      rw [N36_2Fin.usr_inv h0] at h3
      obtain ⟨x, x1, x2, x3⟩ := T.on (t₀ + y'/(1-y')) (by linarith)
      have hx0 : 0 ≤ x - t₀ := by linarith
      obtain ⟨hw, hw1⟩ := N36_2Fin.usr_mem hx0
      have h4 : fw d.c d.z (N36_2Fin.usr (x - t₀)) ∈ vis d.C d.z := by
        unfold fw
        rw [ite_eq_left hw1, N36_2Fin.usr_inv hx0]
        exact ⟨_, x3, by show pt (d.c.η x) = pt (d.c.η (t₀ + (x - t₀))); rw [add_sub_cancel]⟩
      obtain ⟨v, hv⟩ := N.ran ⟨_, hw⟩ h4
      have h5 : (g 0 : ℝ) ≤ N36_2Fin.usr (x - t₀) := by
        have : g 0 ≤ g v := N.mono.monotone v.2.1
        rw [hv] at this; exact this
      have hlt : N36_2Fin.usr (x - t₀) < y' := ?_
      · exact (h5.trans_lt hlt).trans_le (min_le_left _ _)
      by_contra hn
      have h6 : y'/(1-y') ≤ N36_2Fin.usr (x - t₀) / (1 - N36_2Fin.usr (x - t₀)) := by
        rcases (not_lt.1 hn).eq_or_lt with e | h
        · rw [e]
        · exact (N33_1FinHo.tm_lt h hw1).le
      rw [N36_2Fin.usr_inv hx0] at h6
      linarith
    · by_contra hn
      obtain ⟨u, hu2, hu3⟩ := mem_closure_iff.1 (N.ends 0) {u : I | (u:ℝ) < N36_2Fin.usr (θ r₁ - t₀)}
        (isOpen_lt continuous_subtype_val continuous_const) (not_le.1 hn)
      obtain ⟨h1, h2⟩ := fw_in hu3
      have h3 := N33_1FinHo.tm_lt hu2 hu1
      rw [N36_2Fin.usr_inv h0] at h3
      have h4 : 0 ≤ (u:ℝ)/(1-u) := div_nonneg u.2.1 (by linarith)
      rcases h4.eq_or_lt with e | h
      · rw [← e, add_zero, C.win] at h2
        exact rm_sub _ _ h2 ⟨t₀, le_refl t₀, rfl⟩
      · exact T.off _ (by linarith) (by linarith) h2
  refine ⟨?_, key⟩
  have h1 := N.eq 0
  rw [show A.run ((0 : I) : ℝ) = pt 0 from N.start, key] at h1
  refine h1.trans ?_
  unfold fw
  rw [ite_eq_left hu1, N36_2Fin.usr_inv h0, add_sub_cancel]

/-- The time of the closing end is a time of the traversal of the upper disk. -/
theorem end_rng (B : Blo d Q θ) (C : Cfg d Q θ s) {A : Curve} {g : I → I} (N : Lnk A d.inC (fw d.c d.z) (vis d.C d.z) g) :
    ∃ y, (g y : ℝ) = N36_2Fin.usr (θ 1 - d.c.through d.z) := by
  set t₀ := d.c.through d.z with ht₀
  have hth : θ s = t₀ := C.th
  have P := B.cho.prj
  have h01 : 0 < θ 1 - t₀ := by
    have h3 := B.blk.mono (show s < 1 from C.lt)
    linarith
  obtain ⟨hu, hu1⟩ := N36_2Fin.usr_mem h01.le
  have hcl : (⟨_, hu⟩ : I) ∈ range g := by
    have hgc : IsClosed (range g) := (isCompact_range N.cont).isClosed
    have hF : Tendsto (fun x : I => N36_2Fin.usr (θ x - t₀)) (𝓝[<] 1) (𝓝 (N36_2Fin.usr (θ 1 - t₀))) := by
      have h2 : ContinuousAt N36_2Fin.usr (θ 1 - t₀) := by
        unfold N36_2Fin.usr
        exact continuousAt_id.div (continuousAt_const.add continuousAt_id) (by show 1 + (θ 1 - t₀) ≠ 0; linarith)
      exact (h2.tendsto.comp ((B.blk.cont.sub continuous_const).tendsto 1)).mono_left nhdsWithin_le_nhds
    by_contra hn
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hgc.isOpen_compl _ hn
    have h3 := hF (ball_mem_nhds _ hε)
    obtain ⟨y, hy, hy2⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' (show (0:I) < 1 from zero_lt_one)).1 h3
    set m := max y s with hm
    have hm1 : m < 1 := max_lt hy C.lt
    have cm := exists_cell (isClosed_past (pairedFill d.K d.v) m) N1_1.pole_mem_closure_half (P.not_mem hm1)
    obtain ⟨p, hp⟩ := cm.nonempty
    have hph : p ∈ half := (cm.sub hp).1
    obtain ⟨x, hx, rfl⟩ : p ∈ (pairedFill d.K d.v).trace := B.blk.trace ▸ subset_closure hph
    have hmx : m < ⟨x, hx⟩ := by
      by_contra hn'
      exact (cm.sub hp).2 ⟨x, ⟨hx.1, show x ≤ (m:ℝ) from not_lt.1 hn'⟩, rfl⟩
    have hx1 : (⟨x, hx⟩ : I) < 1 := lt_of_le_of_ne hx.2 fun e' => by
      have e2 : x = 1 := congrArg Subtype.val e'
      rw [e2, P.at_] at hph
      obtain ⟨w, -, e3⟩ := hph
      exact OnePoint.coe_ne_infty _ e3
    have hps := sv_anti (isClosed_past _ _) (isClosed_past _ _) (past_mono (pairedFill d.K d.v) (show (s:ℝ) ≤ m from le_max_right y s))
      N1_1.pole_mem_closure_half hp
    obtain ⟨w, hw1, e1⟩ := (C.surv _ hph).1 hps
    have e2 : d.c.η (θ ⟨x, hx⟩) = w := OnePoint.coe_injective ((C.img ⟨x, hx⟩).symm.trans e1)
    have hx0 : 0 ≤ θ ⟨x, hx⟩ - t₀ := by
      rw [← hth]; exact sub_nonneg.2 (B.blk.mono.monotone ((le_max_right y s).trans hmx.le))
    obtain ⟨hv, hv1⟩ := N36_2Fin.usr_mem hx0
    have h4 : fw d.c d.z (N36_2Fin.usr (θ ⟨x, hx⟩ - t₀)) ∈ vis d.C d.z := by
      unfold fw
      rw [ite_eq_left hv1, N36_2Fin.usr_inv hx0]
      exact ⟨w, hw1, by rw [← e2]; show _ = pt (d.c.η (t₀ + _)); rw [add_sub_cancel]⟩
    obtain ⟨v, hv'⟩ := N.ran ⟨_, hv⟩ h4
    refine hb (show (⟨_, hv⟩ : I) ∈ ball _ ε from ?_) ⟨v, hv'⟩
    exact hy2 ⟨(le_max_left y s).trans_lt hmx, hx1⟩
  obtain ⟨y, hy⟩ := hcl
  exact ⟨y, congrArg Subtype.val hy⟩

/-- **The two marked points are different.** -/
theorem a_ne_w (B : Blo d Q θ) (C : Cfg d Q θ s) (T : Tip d Q θ s r₁) {A : Curve} {g : I → I} (N : Lnk A d.inC (fw d.c d.z) (vis d.C d.z) g)
    (hi : InjOn d.inC (closure half)) (h1 : A.times (pt 0) = {0}) : d.a ≠ d.w := by
  intro e
  obtain ⟨ha, hg⟩ := tip_a B C T N
  set t₀ := d.c.through d.z with ht₀
  have hth : θ s = t₀ := C.th
  have P := B.cho.prj
  have hw : d.w = pt (d.c.η (θ 1)) := by
    have := C.img 1
    rw [show (pairedFill d.K d.v).run ((1 : I) : ℝ) = pole from P.at_] at this
    exact this
  have hr1 : r₁ < 1 := T.lt
  have h01 : 0 < θ 1 - t₀ := by
    have h2 : t₀ ≤ θ r₁ := by rw [← hth]; exact B.blk.mono.monotone T.le
    have h3 := B.blk.mono hr1
    linarith
  obtain ⟨hu, hu1⟩ := N36_2Fin.usr_mem h01.le
  obtain ⟨y, hy'⟩ := end_rng B C N
  have hy : g y = ⟨_, hu⟩ := Subtype.ext hy'
  have h2 := N.eq y
  have h3 : fw d.c d.z (g y) = pt (d.c.η (θ 1)) := by
    rw [hy]; unfold fw
    rw [ite_eq_left hu1, N36_2Fin.usr_inv h01.le, add_sub_cancel]
  rw [h3, ← hw, ← e] at h2
  have h4 : A.run y = pt 0 := hi (N.trace ▸ ⟨y, y.2, rfl⟩) (N.start ▸ N.trace ▸ ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩) h2
  have h5 : (y : ℝ) ∈ A.times (pt 0) := ⟨y.2, h4⟩
  rw [h1] at h5
  have h6 : y = 0 := Subtype.ext h5
  rw [h6] at hy
  have h7 : (g 0 : ℝ) = N36_2Fin.usr (θ 1 - t₀) := congrArg Subtype.val hy
  rw [hg] at h7
  have h0 : 0 ≤ θ r₁ - t₀ := by rw [← hth]; exact sub_nonneg.2 (B.blk.mono.monotone T.le)
  have h8 := congrArg (fun x : ℝ => x / (1 - x)) h7
  simp only [N36_2Fin.usr_inv h0, N36_2Fin.usr_inv h01.le] at h8
  have := B.blk.mono hr1
  linarith

/-- **The entrance is not the label.** -/
theorem tip_ne {A : Curve} {g : I → I} (N : Lnk A d.inC (fw d.c d.z) (vis d.C d.z) g) (hK : IsCompact (closure (points d.C.dom))) : d.a ≠ pt d.z := by
  intro e
  have h0 : pt 0 ∈ closure half := N.start ▸ N.trace ▸ ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have h1 : d.a ∈ closure (vis d.C d.z) := (N.bij.mapsTo.closure_of_continuousOn N.cf) h0
  have h2 : IsCompact ((fun w => pt (Complex.exp w + d.z)) '' closure (points d.C.dom)) :=
    hK.image (OnePoint.continuous_coe.comp (Complex.continuous_exp.add continuous_const))
  have h3 : vis d.C d.z ⊆ (fun w => pt (Complex.exp w + d.z)) '' closure (points d.C.dom) := by
    rintro _ ⟨w, hw, rfl⟩
    rw [N34_5FinPrj.points_window] at hw
    obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := hw
    exact ⟨x, subset_closure hx, rfl⟩
  obtain ⟨w, -, e2⟩ := closure_minimal h3 h2.isClosed h1
  rw [e] at e2
  have e3 : Complex.exp w + d.z = d.z := OnePoint.coe_injective e2
  exact Complex.exp_ne_zero w (by linear_combination e3)

end IGBlueprint.Lib.N50_2Fin
