import IGBlueprint.Lib.N62_8FinCapB
import IGBlueprint.Lib.N62_8FinBkGate

/-!
# Node 62.8: a small cap moved by a gate chart, with the bank on the receiver near the contact

`capMoveE`: `N36_1Fin.capMove`, with `Lands` and with the bank of the cap on the receiver in a given neighbourhood of the
contact (`WallIn`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N62_8Fin

open IGBlueprint IGBlueprint.Lib.N27_5Fin IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N36_1Fin
open N6_3Nest (cdisk isCompact_cdisk halfDisk_sub_cdisk cdisk_sub_closure)

/-- `N36_1Fin.CapMove`, with `Lands` and `WallIn`. -/
def CapMoveE (k : ℝ) : Prop :=
  ∀ {O : Window} (h : Fld O) (V : Window) (a b v w : Passage) (s t u₀ v₀ x y β d : ℝ) (e : Side) (C : GateChart)
    (H' : HField) (n : ℤ) (S : Set (Curve × Fld (hCap 2))), V ≤ O → a.fresh s → b.fresh t →
    a.pos s = b.pos t → GoodLine v x → GoodLine w y → C.good O →
    coordField C.cap C.map C.arg (chi k) h = restrictField C.cap H' →
    C.carries k a s v u₀ → C.carries k b t w v₀ → b.offset + n * period k = w.offset → w.offset = -β * chi k →
    (∃ N ∈ 𝓝 s, ∃ M ∈ 𝓝 t, ∀ r ∈ N, ∀ q ∈ M, a.pos r = b.pos q → a.signed b k r q e d) →
    CapAtL k S e v w β H' u₀ v₀ → a.clearSide s e V → ∀ N' ∈ 𝓝 s,
    ∃ R : RecordCap, R.incident V a b s t e ∧ Lands R a b ∧ WallIn R a e N' ∧
      (R.segment b, R.incidentField k b (restrictField V h)) ∈ S

theorem capMoveE {k : ℝ} (hk : flowing k) : CapMoveE k := by
  intro O h V a b v w s t u₀ v₀ x y β d e C H' n S hVO fa fb hst gv gw hC hfld ca cb hoff hwo hsig hcap hcl N' hN'
  have hχ : 0 < chi k := chi_pos hk
  obtain ⟨F, hF, hFV⟩ := hcl
  obtain ⟨N₁, hN₁, M₁, hM₁, hsig⟩ := hsig
  obtain ⟨u₁, hu₁, hcap⟩ := hcap
  have hu0 : u₀ ∈ Ioo (0 : ℝ) 1 := ⟨ca.1.1, ca.1.2.1⟩
  have hv0 : v₀ ∈ Ioo (0 : ℝ) 1 := ⟨cb.1.1, cb.1.2.1⟩
  obtain ⟨τ, hτs, hτc, hτ⟩ := exists_follow ca gv.I
  obtain ⟨σ, hσt, hσc, hσ⟩ := exists_follow cb gw.I
  subst hτs
  subst hσt
  obtain ⟨N₂, hN₂, side⟩ := side_disc hF
  obtain ⟨l, r, hl, hr, hsubA, A⟩ := hτ _ (inter_mem (inter_mem (inter_mem hN₁ hN') hN₂)
    (inter_mem (hτc.eventually (gt_mem_nhds hu₁.1)) (straight_near hF)))
  obtain ⟨m, q, hm, hq, hsubB, B⟩ := hσ _ hM₁
  have hsI : s ∈ Ioo l r := ⟨hl, hr⟩
  have htI : t ∈ Ioo m q := ⟨hm, hq⟩
  have hlr := hl.trans hr
  have hmq := hm.trans hq
  have hsI' := Ioo_subset_Icc_self hsI
  have htI' := Ioo_subset_Icc_self htI
  obtain ⟨c0, -, c1, c4, c5, c2, c6, c7⟩ := id hC
  have cA : ContinuousOn a.pos (Icc l r) := by
    have h1 : ContinuousOn (fun q => C.map (v.pos (τ q))) (Icc l r) :=
      c1.continuousOn.comp (gv.cont.comp A.cont fun q hq => Ioo_subset_Ico_self (A.maps hq)) A.cap
    exact h1.congr fun q hq => (A.pos q hq).symm
  obtain ⟨ρ₁, hρ₁, side⟩ := side l r hl hr (fun q hq => (hsubA hq).1.2) cA
  obtain ⟨ρ₂, hρ₂, farA⟩ := far fa hl
  obtain ⟨ρ₃, hρ₃, farB⟩ := far fb hm
  obtain ⟨ρ₄, hρ₄, hFV⟩ := Metric.eventually_nhds_iff.1 hFV
  set P₀ := v.pos (τ s) with hP₀
  have hP : C.map P₀ = a.pos s := A.pos s hsI'
  have hP0 : P₀ ∈ points C.cap := A.cap s hsI'
  have hPw : w.pos (σ t) = P₀ := c4 (B.cap t htI') hP0 (by rw [B.pos t htI', hP, hst])
  have hCc : ContinuousAt C.map P₀ := c1.continuousOn.continuousAt (C.cap.isOpen.mem_nhds hP0)
  obtain ⟨ε₁, hε₁, hb₁⟩ := Metric.mem_nhds_iff.1 (inter_mem (C.cap.isOpen.mem_nhds hP0)
    (hCc (ball_mem_nhds (C.map P₀) (show 0 < min (min ρ₁ ρ₂) (min ρ₃ ρ₄) by positivity))))
  have τl : τ l < τ s := A.mono ⟨le_rfl, hlr.le⟩ hsI' hl
  have τr : τ s < τ r := A.mono hsI' ⟨hlr.le, le_rfl⟩ hr
  have σm : σ m < σ t := B.mono ⟨le_rfl, hmq.le⟩ htI' hm
  have σq : σ t < σ q := B.mono htI' ⟨hmq.le, le_rfl⟩ hq
  have τr1 : τ r < 1 := (A.maps ⟨hlr.le, le_rfl⟩).2
  have σq1 : σ q < 1 := (B.maps ⟨hmq.le, le_rfl⟩).2
  obtain ⟨ε₂, hε₂, farv, farv'⟩ := gate_far gv τl hu0 ⟨τr, τr1⟩
  obtain ⟨ε₃, hε₃, farw, farw'⟩ := gate_far gw σm hv0 ⟨σq, σq1⟩
  obtain ⟨R, hval, hcov, hsm, hdis, hS, hL⟩ := hcap (min ε₁ (min ε₂ ε₃)) (by positivity)
  obtain ⟨r2, hlift, ga, gb, hinc, ⟨X, Y, hre, hturn⟩, -, ⟨u, hu, gu, hdisb, flA⟩, flB, run, fin⟩ := hval
  obtain ⟨hold, hinct, -, z₁, ⟨x₁, hx₁, rfl⟩, hz₁⟩ := hcov
  obtain ⟨-, fc, fi, fd, fl, fa0, fb0, X0, Y0, hX, hY⟩ := hre
  rw [r2] at fc fi fd fl
  -- the size of the cap
  have sm : ∀ z ∈ closure (halfDisk 2), dist (R.chart.f z) P₀ < min ε₁ (min ε₂ ε₃) := fun z hz =>
    hsm ⟨z, hz, rfl⟩
  have sm1 : ∀ z ∈ closure (halfDisk 2), R.chart.f z ∈ points C.cap ∧
      dist (C.map (R.chart.f z)) (a.pos s) < min (min ρ₁ ρ₂) (min ρ₃ ρ₄) := fun z hz => by
    have h1 := hb₁ (mem_ball.2 ((sm z hz).trans_le (min_le_left _ _)))
    refine ⟨h1.1, ?_⟩
    rw [← hP]; exact h1.2
  have sm2 : ∀ z ∈ closure (halfDisk 2), dist (R.chart.f z) P₀ < ε₂ := fun z hz =>
    (sm z hz).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have sm3 : ∀ z ∈ closure (halfDisk 2), dist (R.chart.f z) (w.pos (σ t)) < ε₃ := fun z hz => by
    rw [hPw]; exact (sm z hz).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hcm : MapsTo R.chart.f (closure (halfDisk 2)) (points C.cap) := fun z hz => (sm1 z hz).1
  -- the three times
  obtain ⟨o', ho', hoo⟩ := time_of A hsI ga.1 hold (by rw [← fa0]; exact sm2 0 zero_mem_cap) farv
  obtain ⟨i', hi', hii⟩ := time_of B htI hinc.1 hinct.1 (by rw [← fb0]; exact sm3 0 zero_mem_cap) farw
  have hrun : ∀ j ∈ Icc R.incoming R.finish, w.pos j ∈ R.chart.f '' closure (halfDisk 2) := fun j hj => by
    rcases hj.2.eq_or_lt with rfl | h1
    · exact image_mono rim_cap fin
    · exact image_mono inner_cap (run j ⟨hj.1, h1⟩)
  have hfin : R.finish < σ q := by
    by_contra! h1
    obtain ⟨z, hz, hzq⟩ := hrun (σ q) ⟨hinct.1.trans σq.le, h1⟩
    exact absurd (hzq ▸ sm3 z hz) (not_lt.2 farw')
  obtain ⟨z', hz', hzz⟩ := B.lift hmq.le ⟨(σm.trans hinct.2).le, hfin.le⟩
  have htz : t < z' := (B.mono.lt_iff_lt htI' hz').1 (hzz ▸ hinct.2)
  have hzq : z' < q := (B.mono.lt_iff_lt hz' ⟨hmq.le, le_rfl⟩).1 (hzz ▸ hfin)
  have o1 : o' ∈ Ioo l r := ⟨ho'.1, ho'.2.trans_lt hr⟩
  have i1 : i' ∈ Ioo m q := ⟨hi'.1, hi'.2.trans_lt hq⟩
  have o2 := Ioo_subset_Icc_self o1
  have i2 := Ioo_subset_Icc_self i1
  have hiz : i' < z' := hi'.2.trans_lt htz
  have sIz : Icc i' z' ⊆ Icc m q := Icc_subset_Icc hi'.1.le hzq.le
  have p0 : C.map (R.chart.f 0) = a.pos o' := by rw [fa0, ← hoo]; exact A.pos o' o2
  have p0' : C.map (R.chart.f 0) = b.pos i' := by rw [fb0, ← hii]; exact B.pos i' i2
  -- the flanks
  have flA' : (fun z => C.map (R.chart.f z)) '' (Complex.ofReal '' (e.opp.ray ∩ Icc (-2) 2)) ⊆
      a.pos '' Ioc o' r := by
    have h1 := flank_short gv fc fa0 ga.1 gu.2.1 (hoo ▸ A.mono o2 ⟨hlr.le, le_rfl⟩ o1.2) τr1 flA
      (fun ⟨z, hz, hz2⟩ => absurd (hz2 ▸ sm2 z hz) (not_lt.2 farv'))
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨j, hj, hjz⟩ := h1 ⟨z, hz, rfl⟩
    obtain ⟨j', hj', rfl⟩ := A.lift hlr.le ⟨((A.mono.le_iff_le ⟨le_rfl, hlr.le⟩ o2).2 o1.1.le).trans
      (hoo ▸ hj.1.le), hj.2.le⟩
    refine ⟨j', ⟨(A.mono.lt_iff_lt o2 hj').1 (hoo ▸ hj.1), hj'.2⟩, ?_⟩
    show _ = C.map (R.chart.f z)
    rw [← hjz, A.pos j' hj']
  have flB' : (fun z => C.map (R.chart.f z)) '' (Complex.ofReal '' (e.ray ∩ Icc (-2) 2)) ⊆
      b.pos '' Ico m i' := by
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    obtain ⟨j, hj, hjz⟩ := flB ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    have h1 : σ m < j := by
      by_contra! h2
      exact absurd (hjz ▸ sm3 _ (real_mem_cap hz.2)) (not_lt.2 (farw j ⟨hj.1, h2⟩))
    obtain ⟨j', hj', rfl⟩ := B.lift hmq.le ⟨h1.le, (hj.2.le.trans hinct.1).trans σq.le⟩
    refine ⟨j', ⟨hj'.1, (B.mono.lt_iff_lt hj' i2).1 (hii ▸ hj.2)⟩, ?_⟩
    show _ = C.map (R.chart.f z)
    rw [← hjz, B.pos j' hj']
  -- the cap is off the receiver and off the incoming past
  have offA : ∀ j ∈ Icc l r, ∀ z ∈ halfDisk 2, C.map (R.chart.f z) ≠ a.pos j := fun j hj z hz he => by
    have h1 : R.chart.f z = v.pos (τ j) := c4 (hcm (half_sub hz)) (A.cap j hj) (by rw [A.pos j hj]; exact he)
    refine disjoint_left.1 hdis ⟨z, hz, rfl⟩ ⟨τ j, ⟨(A.maps hj).1.le, ?_⟩, h1.symm⟩
    exact (show τ j < u₁ from (hsubA hj).2.1).le
  have farA' : ∀ j ∈ a.I ∩ Iic r, ∀ z ∈ halfDisk 2, C.map (R.chart.f z) ≠ a.pos j := fun j hj z hz he => by
    rcases le_total j l with h1 | h1
    · have h2 := (sm1 z (half_sub hz)).2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
      rw [he] at h2
      exact absurd h2 (not_lt.2 (farA j hj.1 h1))
    · exact offA j ⟨h1, hj.2⟩ z hz he
  have offB : ∀ j ∈ b.I ∩ Iic i', ∀ z ∈ halfDisk 2, C.map (R.chart.f z) ≠ b.pos j := fun j hj z hz he => by
    rcases le_total j m with h1 | h1
    · have h2 := (sm1 z (half_sub hz)).2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      rw [he, hst] at h2
      exact absurd h2 (not_lt.2 (farB j hj.1 h1))
    · have h2 : j ∈ Icc m q := ⟨h1, hj.2.trans i2.2⟩
      have h3 : R.chart.f z = w.pos (σ j) := c4 (hcm (half_sub hz)) (B.cap j h2) (by rw [B.pos j h2]; exact he)
      exact disjoint_left.1 hdisb ⟨z, hz, rfl⟩ (Or.inr ⟨σ j, ⟨(B.maps h2).1.le,
        hii ▸ B.mono.monotoneOn h2 i2 hj.2⟩, h3.symm⟩)
  -- the chart along the two banks
  have hXA : ∀ᶠ j in 𝓝[>] o', X (τ j) ∈ e.opp.ray ∧ C.map (R.chart.f (X (τ j))) = a.pos j := by
    have h1 := A.tend_gt o1
    rw [hoo] at h1
    filter_upwards [h1.eventually hX, Ioo_mem_nhdsGT o1.2] with j hj hj'
    exact ⟨hj.1, by rw [hj.2]; exact A.pos j ⟨o1.1.le.trans hj'.1.le, hj'.2.le⟩⟩
  have tB := B.tend_lt i1
  rw [hii] at tB
  have hYB : ∀ᶠ j in 𝓝[<] i', Y (σ j) ∈ e.ray ∧ R.chart.f (Y (σ j)) = w.pos (σ j) ∧ j ∈ Ioo m i' := by
    filter_upwards [tB.eventually hY, Ioo_mem_nhdsLT i1.1] with j hj hj'
    exact ⟨hj.1, hj.2, hj'⟩
  have hYB' : ∀ᶠ j in 𝓝[<] i', C.map (R.chart.f (Y (σ j))) = b.pos j := hYB.mono fun j hj => by
    rw [hj.2.1]; exact B.pos j ⟨hj.2.2.1.le, hj.2.2.2.le.trans i2.2⟩
  -- the cap is in the window
  have hne : ∀ z ∈ halfDisk 2, (F.F (C.map (R.chart.f z))).im ≠ 0 := fun z hz h0 => by
    obtain ⟨j, hj, hjz⟩ := side _ ((sm1 z (half_sub hz)).2.trans_le ((min_le_left _ _).trans (min_le_left _ _))) h0
    exact offA j hj z hz hjz.symm
  obtain ⟨F', hF', hFF⟩ := (hsubA o2).2.2
  obtain ⟨hpair, f, hf, hfs, -⟩ := hsig o' (hsubA o2).1.1.1 i' (hsubB i2) (p0.symm.trans p0')
  have hpos : ∃ᶠ j in 𝓝[<] i', 0 < F.height e b j := by
    refine (hfs.2.and_eventually ((height_congr hf hF' hpair e).filter_mono nhdsWithin_le_nhds)).mono fun j hj => ?_
    rw [← hFF]; exact hj.2.1 hj.1
  have hcapc : ContinuousOn (fun z => C.map (R.chart.f z)) (closure (halfDisk 2)) := c1.continuousOn.comp fc hcm
  have hse : -e.sign ≠ 0 := by cases e <;> norm_num [Side.sign]
  have hsign : ∀ z ∈ halfDisk 2, 0 < -e.sign * (F.F (C.map (R.chart.f z))).im := by
    have h1 : ∀ᶠ j in 𝓝[<] i', Y (σ j) ∈ Icc (-2 : ℝ) 2 :=
      (Y0.comp tB).eventually (Icc_mem_nhds (by norm_num) (by norm_num))
    obtain ⟨j, h2, h3, h4⟩ := (hpos.and_eventually (h1.and hYB')).exists
    refine cap_side hcapc hne hse (real_mem_cap h3) ?_
    rw [h4]; exact h2
  have hmV : MapsTo (fun z => C.map (R.chart.f z)) (halfDisk 2) (points V) := fun z hz => by
    refine hFV ((sm1 z (half_sub hz)).2.trans_le ((min_le_right _ _).trans (min_le_right _ _))) ?_
    have := hsign z hz
    linarith [show -(F.F (C.map (R.chart.f z))).im * e.sign = -e.sign * (F.F (C.map (R.chart.f z))).im by ring]
  have hmh : MapsTo R.chart.f (halfDisk 2) (points C.cap) := hcm.mono_left half_sub
  refine ⟨moved R C n o' i' z', ⟨rfl, moved_arg r2 hlift fd (fi.mono half_sub) hC hmh, ?_,
    ⟨ho'.2, ⟨hi'.2, htz⟩, hst, ⟨x₁, ⟨x₁, hx₁, rfl⟩, ?_⟩⟩, ?_, ?_, ⟨fun j => X (τ j), fun j => Y (σ j), ?_, ?_⟩,
    ⟨r, A.sub ⟨hlr.le, le_rfl⟩, m, B.sub ⟨le_rfl, hmq.le⟩, hr, hi'.1, ?_, flA', flB'⟩, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact hmV hz
  · show C.map (R.chart.f x₁) = a.pos s
    rw [hz₁]; exact hP
  · exact (Icc_subset_Icc o1.1.le hr.le).trans A.sub
  · exact sIz.trans B.sub
  · refine ⟨two_pos, hcapc, fun z hz z' hz' hzz => fi hz hz' (c4 (hcm hz) (hcm hz') hzz), c1.comp fd hmh,
      moved_lift fl fc hC hcm, p0, p0', ?_, ?_, hXA, ?_⟩
    · have h1 := A.tend_gt o1
      rw [hoo] at h1
      exact X0.comp h1
    · exact Y0.comp tB
    · exact (hYB.and hYB').mono fun j hj => ⟨hj.1.1, hj.2⟩
  · show ∀ᶠ j in 𝓝[<] i', b.arg j i' - (R.chart.turn (Y (σ j)) 0 + C.turn (R.chart.f (Y (σ j))) (R.chart.f 0) +
      n * fullTurn) = e.select 0 π
    filter_upwards [tB.eventually hturn, hYB] with j h1 h2
    have h3 := B.arg j ⟨h2.2.2.1.le, h2.2.2.2.le.trans i2.2⟩ i' i2 h2.2.2.2
    rw [hii, ← hoff, period_eq_chi] at h3
    rw [h2.2.1, fb0, ← h1]
    refine mul_left_cancel₀ hχ.ne' ?_
    linear_combination h3
  · refine disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ (⟨j, hj, hjz⟩ | ⟨j, hj, hjz⟩)
    · exact farA' j hj z hz hjz.symm
    · exact offB j hj z hz hjz.symm
  · intro j hj
    have h1 : j ∈ Icc m q := sIz ⟨hj.1, hj.2.le⟩
    obtain ⟨z, hz, h2⟩ := run (σ j) ⟨hii ▸ B.mono.monotoneOn i2 h1 hj.1, hzz ▸ B.mono h1 hz' hj.2⟩
    exact ⟨z, hz, (congrArg C.map h2).trans (B.pos j h1)⟩
  · obtain ⟨z, hz, h2⟩ := fin
    exact ⟨z, hz, (congrArg C.map h2).trans (by rw [← hzz]; exact B.pos z' hz')⟩
  · obtain ⟨v₁, hv₁, M', hM', hoffL⟩ := hL
    have k1 : ∀ᶠ j in 𝓝[<] i', v₁ < σ j := by
      have h1 := B.tend_lt i1
      rw [hii] at h1
      filter_upwards [h1.eventually (mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hv₁))] with j hj using hj
    obtain ⟨m', hm', k2⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' i1.1).1 k1
    have k3 : ∀ᶠ y in 𝓝 o', τ y ∈ M' ∧ y ∈ Icc l r := by
      have h1 : ContinuousAt τ o' := A.cont.continuousAt (Icc_mem_nhds o1.1 o1.2)
      have h2 : ∀ᶠ y in 𝓝 o', τ y ∈ M' := h1 (by rw [hoo]; exact hM')
      filter_upwards [h2, Icc_mem_nhds o1.1 o1.2] with y h3 h4 using ⟨h3, h4⟩
    refine ⟨max m' m, max_lt hm' i1.1, _, k3, fun j hj y hy he => ?_⟩
    have j1 : j ∈ Icc m q := ⟨(le_max_right _ _).trans hj.1.le, hj.2.le.trans i2.2⟩
    have j2 : v₁ < σ j := k2 ⟨(le_max_left _ _).trans_lt hj.1, hj.2⟩
    have j3 : σ j < R.incoming := hii ▸ B.mono j1 i2 hj.2
    refine hoffL _ ⟨j2, j3⟩ (τ y) hy.1 (c4 (B.cap j j1) (A.cap y hy.2) ?_)
    rw [B.pos j j1, A.pos y hy.2, he]
  · refine flA'.trans (image_mono fun j hj => ?_)
    exact (hsubA ⟨o1.1.le.trans hj.1.le, hj.2⟩).1.1.2
  · rw [moved_segment r2 fc fi c4 hcm hiz (B.cont.mono sIz) (B.mono.mono sIz) hii hzz (fun j hj => B.pos j (sIz hj))
      (gw.cont.mono fun j hj => ⟨hinc.1.le.trans hj.1, hj.2.trans_lt (hfin.trans σq1)⟩) hrun,
      moved_field (r2 ▸ hlift.1.1) fd (fi.mono half_sub) hC hmh hVO hmV hfld (hoff.trans hwo)]
    exact hS

end IGBlueprint.Lib.N62_8Fin
