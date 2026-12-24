import IGBlueprint.Lib.N78_MsmInn
import IGBlueprint.Lib.N78_MscArc
import IGBlueprint.Lib.N79_1FedMrgLin
import IGBlueprint.Lib.N79_1FedMrgTwn
import IGBlueprint.Lib.N63_2FinDefs
import IGBlueprint.Lib.N62_8FinDetRdg
import IGBlueprint.Lib.N14_1LocalField

/-!
# Node 78.1, `success_merged`, `ArcStep`: the bank of the pocket is a shore

`bank_clock`: the bank of a pocket runs along the boundary line, with a monotone clock. `exists_shore`: near a point which is mapped into the half plane the bank is a
`Shore` along the line. The turn between the secants of the line and the lift of the chart is read from the field: the line has the flow line heights, and the field of the
pocket has the boundary value `𝔭.side.sign * lam k` on the bank.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N78_Msm

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_8Fin (Banked SideChart bankHeight base)
open IGBlueprint.Lib.N79_1FedMrg (Turns linePass)
open IGBlueprint.Lib.N63_2Fin (Shore)
open IGBlueprint.E3.Msc (rayPath rayPath_cont rayPath_inj rayPath_mem sign_sq)

attribute [-instance] curveTopology

variable {X : Curve} {𝔭 : Pocket} {k y : ℝ} {G : HField} {S : ℝ → ℝ → ℝ} {L : ℂ → ℂ → ℝ}

/-- The inverse of a simple path on its trace. -/
theorem lift_simple (hX : X.Simple) {γ : ℝ → Sph} (hc : ContinuousOn γ (Icc 0 1)) (h : ∀ t ∈ Icc (0:ℝ) 1, ∃ s ∈ Icc (0:ℝ) 1, γ t = X.run s) :
    ∃ s : ℝ → ℝ, ContinuousOn s (Icc 0 1) ∧ ∀ t ∈ Icc (0:ℝ) 1, s t ∈ Icc (0:ℝ) 1 ∧ γ t = X.run (s t) := by
  choose! s hs he using h
  refine ⟨s, ?_, fun t ht => ⟨hs t ht, he t ht⟩⟩
  rw [continuousOn_iff_isClosed]
  intro C hC
  refine ⟨Icc 0 1 ∩ γ ⁻¹' (X.run '' (Icc 0 1 ∩ C)), hc.preimage_isClosed_of_isClosed isClosed_Icc
    ((isCompact_Icc.inter_right hC).image (N17_2Window.continuous_run X)).isClosed, ?_⟩
  ext t
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h2, s t, ⟨hs t h2, h1⟩, (he t h2).symm⟩, h2⟩
  · rintro ⟨⟨h2, u, ⟨hu, huC⟩, e⟩, -⟩
    have : u = s t := hX hu (hs t h2) (e.trans (he t h2))
    exact ⟨show s t ∈ C from this ▸ huC, h2⟩

/-- **The clock of the bank.** -/
theorem bank_clock (hX : X.Simple) (hp : 𝔭.ofChord X) : ∃ T : ℝ → ℝ, ContinuousOn T 𝔭.side.opp.ray ∧
    StrictMonoOn (fun y => 𝔭.side.opp.sign * T y) 𝔭.side.opp.ray ∧ ∀ y ∈ 𝔭.side.opp.ray, T y ∈ Ioo (0:ℝ) 1 ∧ 𝔭.chart (realPt y) = X.run (T y) := by
  set e := 𝔭.side.opp with he
  obtain ⟨h0, h1, h2, -, hT, -⟩ := id hp
  have hcc : ContinuousOn 𝔭.chart (closure half) := hT.1.1.2
  have hi : InjOn 𝔭.chart (closure half) := hT.2
  have hE : 𝔭.chart (pt 0) = X.run 𝔭.first := hT.1.2.1
  have hF : 𝔭.chart pole = X.run 𝔭.last := hT.1.2.2
  have a0 : rayPath e 0 = pt 0 := by simp [rayPath, realPt]
  have a1 : rayPath e 1 = pole := ite_eq_right (lt_irrefl _)
  have m0 : 𝔭.first ∈ Icc (0:ℝ) 1 := ⟨h0, h1.le.trans h2⟩
  have m1 : 𝔭.last ∈ Icc (0:ℝ) 1 := ⟨h0.trans h1.le, h2⟩
  have hc : ContinuousOn (𝔭.chart ∘ rayPath e) (Icc 0 1) := hcc.comp (rayPath_cont e) fun t _ => rayPath_mem e t
  have hγi : InjOn (𝔭.chart ∘ rayPath e) (Icc 0 1) := fun s hs t ht h => rayPath_inj e hs ht (hi (rayPath_mem e s) (rayPath_mem e t) h)
  obtain ⟨s, sc, sm⟩ := lift_simple hX hc (fun t ht => by
    rcases ht.1.eq_or_lt with h | h
    · exact ⟨_, m0, by rw [← h, Function.comp_apply, a0, hE]⟩
    rcases ht.2.eq_or_lt with h' | h'
    · exact ⟨_, m1, by rw [h', Function.comp_apply, a1, hF]⟩
    have h3 : rayPath e t = realPt (e.sign * (t / (1 - t))) := ite_eq_left h'
    obtain ⟨u, hu, hu'⟩ := bank_point hp (y := e.sign * (t / (1 - t))) (by
      show 0 < e.sign * (e.sign * (t / (1 - t)))
      rw [← mul_assoc, sign_sq, one_mul]
      exact div_pos h (sub_pos.2 h'))
    exact ⟨u, ⟨hu.1.le, hu.2.le⟩, by rw [Function.comp_apply, h3, hu']⟩)
  have z0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have z1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have s0 : s 0 = 𝔭.first := hX (sm 0 z0).1 m0 (by rw [← (sm 0 z0).2, Function.comp_apply, a0, hE])
  have s1 : s 1 = 𝔭.last := hX (sm 1 z1).1 m1 (by rw [← (sm 1 z1).2, Function.comp_apply, a1, hF])
  have si : InjOn s (Icc 0 1) := fun u hu v hv h => hγi hu hv (by rw [(sm u hu).2, (sm v hv).2, h])
  have sM : StrictMonoOn s (Icc 0 1) := by
    rcases ContinuousOn.strictMonoOn_of_injOn_Icc' zero_le_one sc si with hm | hm
    · exact hm
    · have := hm z0 z1 zero_lt_one
      rw [s0, s1] at this
      exact absurd h1 this.not_gt
  set q : ℝ → ℝ := fun y => e.sign * y / (1 + e.sign * y) with hq
  have hpos : ∀ y ∈ e.ray, 0 < e.sign * y := fun y hy => hy
  have hqm : ∀ y ∈ e.ray, q y ∈ Ioo (0:ℝ) 1 := fun y hy => by
    have := hpos y hy
    exact ⟨div_pos this (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩
  have hqc : ContinuousOn q e.ray := by
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun y hy => ?_
    have := hpos y hy
    linarith
  have hqM : ∀ y ∈ e.ray, ∀ y' ∈ e.ray, e.sign * y < e.sign * y' → q y < q y' := fun y hy y' hy' h => by
    have := hpos y hy; have := hpos y' hy'
    show e.sign * y / (1 + e.sign * y) < e.sign * y' / (1 + e.sign * y')
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hqI : ∀ y ∈ e.ray, q y ∈ Icc (0:ℝ) 1 := fun y hy => Ioo_subset_Icc_self (hqm y hy)
  have hqr : ∀ y ∈ e.ray, rayPath e (q y) = realPt y := fun y hy => by
    have hx' := hpos y hy
    have h3 : e.sign * y / (1 + e.sign * y) / (1 - e.sign * y / (1 + e.sign * y)) = e.sign * y := by
      have : 1 + e.sign * y ≠ 0 := by linarith
      field_simp; ring
    show rayPath e (e.sign * y / (1 + e.sign * y)) = _
    rw [rayPath, ite_eq_left (hqm y hy).2, h3, ← mul_assoc, sign_sq, one_mul]
  refine ⟨fun y => s (q y), sc.comp hqc hqI, fun y hy y' hy' h => ?_, fun y hy => ⟨⟨?_, ?_⟩, ?_⟩⟩
  · show e.sign * s (q y) < e.sign * s (q y')
    cases h4 : e
    · have h5 := sM (hqI _ hy') (hqI _ hy) (hqM _ hy' _ hy (by rw [h4]; simp only [Side.sign]; linarith))
      simp only [Side.sign]; linarith
    · have h5 := sM (hqI _ hy) (hqI _ hy') (hqM _ hy _ hy' (by rw [h4]; simp only [Side.sign]; linarith))
      simp only [Side.sign]; linarith
  · exact (sm 0 z0).1.1.trans_lt (sM z0 (hqI y hy) (hqm y hy).1)
  · exact (sM (hqI y hy) z1 (hqm y hy).2).trans_le (sm 1 z1).1.2
  · have := (sm _ (hqI y hy)).2
    rwa [Function.comp_apply, hqr y hy] at this

/-- The chart in coordinates, up to the boundary. -/
theorem chart_cl (hX : X.Simple) (hX1 : X.run 1 = pole) (hp : 𝔭.ofChord X) : (∀ u ∈ closure H, 𝔭.chart (pt u) = pt (localCoord 𝔭.chart u)) ∧
    ContinuousOn (localCoord 𝔭.chart) (closure H) ∧ InjOn (localCoord 𝔭.chart) (closure H) := by
  set f := localCoord 𝔭.chart with hf
  have hclH : closure H = {z : ℂ | 0 ≤ z.im} := Complex.closure_setOfPred_lt_im 0
  have hfin : ∀ u ∈ closure H, 𝔭.chart (pt u) = pt (f u) := fun u hu => (N17_2Chart.pt_value (E3.Msc.chart_ne_pole hX hX1 hp hu)).symm
  have hcc : ContinuousOn 𝔭.chart (closure half) := hp.2.2.2.2.1.1.1.2
  have hci : InjOn 𝔭.chart (closure half) := hp.2.2.2.2.1.2
  have hmem : ∀ u ∈ closure H, pt u ∈ closure half := fun u hu => N4_5.pt_mem_closure_half (by rw [hclH] at hu; exact hu)
  have hfc : ContinuousOn f (closure H) := fun u hu => by
    have h1 : ContinuousWithinAt (fun u : ℂ => 𝔭.chart (pt u)) (closure H) u := (hcc _ (hmem u hu)).comp OnePoint.continuous_coe.continuousWithinAt hmem
    exact ContinuousAt.comp_continuousWithinAt (g := value) (f := fun u : ℂ => 𝔭.chart (pt u))
      (N4_5.continuousAt_value (E3.Msc.chart_ne_pole hX hX1 hp hu)) h1
  have hfi : InjOn f (closure H) := fun u hu v hv h => OnePoint.coe_injective (hci (hmem u hu) (hmem v hv) (by
    show 𝔭.chart (pt u) = 𝔭.chart (pt v)
    rw [hfin u hu, hfin v hv, h]))
  exact ⟨hfin, hfc, hfi⟩

/-- **The bank is a shore.** -/
theorem exists_shore (hk : flowing k) (hT : Turns k G X 0 S) (hX1 : X.run 1 = pole) (hp : 𝔭.ofChord X) (hy : y ∈ 𝔭.side.opp.ray)
    (hin : 𝔭.chart (realPt y) ∈ half) (hbv : boundaryValue (𝔭.inPocket k G) 𝔭.side.opp.ray (𝔭.side.sign * lam k))
    (hL : PairLift (closure H) (localCoord 𝔭.chart) L) (hdg : ∀ w ∈ H, Tendsto (L w) (𝓝[≠] w) (𝓝 (𝔭.arg w))) :
    ∃ r ω, Shore (linePass X S) 𝔭.side 𝔭.chart L y (𝔭.side.select 0 π) r ω ∧ ω 0 ∈ Ioo (0:ℝ) 1 ∧ X.run (ω 0) = 𝔭.chart (realPt y) := by
  have hχ : 0 < chi k := N43_1Fin.chi_pos hk
  obtain ⟨T, Tc, Tm, Te⟩ := bank_clock hT.simple hp
  obtain ⟨c1, c2, c3, -, c5⟩ := N4_5J.pocket_facts hp
  set e := 𝔭.side with he
  set f := localCoord 𝔭.chart with hf
  have hclH : closure H = {z : ℂ | 0 ≤ z.im} := Complex.closure_setOfPred_lt_im 0
  obtain ⟨hfin, hfc, hfi⟩ := chart_cl hT.simple hX1 hp
  -- the disc
  have hy0 : 0 < |y| := abs_pos.2 fun h => by
    have : 0 < e.opp.sign * y := hy
    rw [h, mul_zero] at this; exact lt_irrefl _ this
  set d := |y| with hd
  have hray : ∀ x ∈ Ioo (-d) d, y + x ∈ e.opp.ray := fun x hx => by
    have h1 : 0 < e.opp.sign * y := hy
    show 0 < e.opp.sign * (y + x)
    have h2 := abs_lt.2 hx
    cases h : e.opp <;> rw [h] at h1 <;> simp only [Side.sign] at h1 ⊢
    · rw [hd, abs_of_neg (by linarith)] at hx; linarith [hx.1, hx.2]
    · rw [hd, abs_of_pos (by linarith)] at hx; linarith [hx.1, hx.2]
  have hbc : ∀ z ∈ closure (halfDisk d), (y : ℂ) + z ∈ closure H := fun z hz => by
    have h1 : 0 ≤ z.im := (N27_6Fin.clHalf_sub hz).1
    rw [hclH]; show 0 ≤ ((y : ℂ) + z).im
    simpa using h1
  have hbase : base d ⊆ closure (halfDisk d) := N62_8Fin.base_sub_closure
  have hb : ∀ z ∈ base d, (y : ℂ) + z ∈ closure H := fun z hz => hbc z (hbase hz)
  have hh : ∀ z ∈ halfDisk d, (y : ℂ) + z ∈ H := fun z hz => by
    have h1 : 0 < z.im := hz.1
    show 0 < ((y : ℂ) + z).im
    simpa using h1
  have hadd : Function.Injective fun z : ℂ => (y : ℂ) + z := add_right_injective _
  have hTv : ∀ x ∈ Ioo (-d) d, f ((y : ℂ) + (x : ℝ)) = value (X.run (T (y + x))) := fun x hx => by
    rw [← (Te _ (hray x hx)).2]
    show value (𝔭.chart (pt _)) = value (𝔭.chart (pt _))
    push_cast; rfl
  have SC : SideChart (linePass X S) e (T y) d (fun z => f (y + z)) (fun z z' => L (y + z) (y + z')) (fun z => 𝔭.arg (y + z)) (fun x => T (y + x)) := by
    refine ⟨hy0, hfc.comp (by fun_prop) hb, hfi.comp hadd.injOn hb, c1.comp (by fun_prop) hh, ⟨?_, fun z hz z' hz' hzz => ?_⟩, fun z hz => ?_, by simp,
      Tc.comp (by fun_prop) hray, fun x hx x' hx' h => Tm (hray x hx) (hray x' hx') (by linarith), fun x hx => ⟨(Te _ (hray x hx)).1, hTv x hx⟩⟩
    · exact hL.1.comp (f := fun q : ℂ × ℂ => ((y : ℂ) + q.1, (y : ℂ) + q.2)) (by fun_prop) fun q hq => ⟨hb _ hq.1, hb _ hq.2.1, fun h => hq.2.2 (hadd h)⟩
    · have := hL.2 _ (hb z hz) _ (hb z' hz') (hadd.ne hzz)
      simpa [add_sub_add_left_eq_sub] using this
    · refine (hdg _ (hh z hz)).comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · exact ((continuous_const.add continuous_id).tendsto z).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with z' hz' using fun h => hz' (hadd h)
  have hTy := Te y hy
  have him : 0 < (value (X.run (T y))).im := by
    rw [← hTy.2]; obtain ⟨u, hu, hu'⟩ := hin
    rw [← hu']; exact hu
  obtain ⟨r, hr, hB⟩ := hT.banked _ hTy.1 him e d _ _ _ _ SC fun z hz => c2 (hh z hz)
  have hrd : Ioo (-r) r ⊆ Ioo (-d) d := Ioo_subset_Ioo (by linarith [hr.2]) hr.2
  -- the boundary value of the field of the pocket
  have hb2 := N62_8Fin.bv_move (x := y) (r := r) (chi k) hbv .right fun x hx => by
    have := hray (x - y) (hrd ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    rwa [add_sub_cancel] at this
  have hhr : ∀ z ∈ halfDisk r, (y : ℂ) + z ∈ H := fun z hz => hh z ⟨hz.1, ball_subset_ball hr.2 hz.2⟩
  have hpr : points (hCap r) = halfDisk r := N62_8Fin.cap_pts r
  have hcomp : coordField (hCap r) (fun z => (y : ℂ) + z) (fun _ => 0) (chi k) (𝔭.inPocket k G) =
      coordField (hCap r) (fun z => f (y + z)) (fun z => 𝔭.arg (y + z)) (chi k) G := by
    unfold Pocket.inPocket
    refine N14_1.coordField_comp_on (chi k) c1 c3 c2 c5 (by fun_prop) hadd.injOn ?_ continuousOn_const (fun z _ => rfl) (fun z _ => add_zero _) G
    rw [hpr]; exact hhr
  rw [hcomp] at hb2
  have hconst : ∀ x ∈ Ioo (-r) r, ∀ x' ∈ Ioo (-r) r, x < x' →
      bankHeight k (linePass X S) e (fun z z' => L (y + z) (y + z')) (fun x => T (y + x)) x x' = e.sign * lam k := fun x hx x' hx' h => by
    have h1 := N62_8Fin.bv_mono (hB x hx x' hx' h) (I := Ioo 0 r) (Ioo_subset_Ioo_left (by linarith [hr.1]))
    have h2 := N62_8Fin.bv_mono hb2 (I := Ioo 0 r) fun u hu => by
      show Side.right.sign * u ∈ Ioo 0 r
      simpa [Side.sign] using hu
    exact N59_2Fin.boundaryValue_unique isOpen_Ioo ⟨r / 2, by linarith [hr.1], by linarith [hr.1]⟩ h1 h2
  have px : N28_2Fin.IsPath (linePass X S) :=
    N79_1FedMrg.path_of (hT.cont.mono Ioo_subset_Ico_self) (N27_5.liftedSecants_mono Ioo_subset_Ico_self hT.secants)
  refine ⟨r, fun x => T (y + x), ⟨hr.1, ?_, fun z hz => ?_, ?_, SC.time.mono hrd, SC.mono.mono hrd, fun x hx => hTv x (hrd hx), fun x hx x' hx' h => ?_⟩, ?_, ?_⟩
  · exact hfc.comp (by fun_prop) fun z hz => hb z ⟨hz.1, hz.2.trans_le hr.2⟩
  · exact hfin _ (hb z ⟨hz.1, hz.2.trans_le hr.2⟩)
  · show (linePass X S).localArc (T (y + 0))
    rw [add_zero]; exact px.arc _ hTy.1
  · have h1 := hconst x hx x' hx' h
    unfold bankHeight at h1
    have h2 : chi k * ((linePass X S).arg (min (T (y + x)) (T (y + x'))) (max (T (y + x)) (T (y + x'))) - L (y + x) (y + x') - e.select 0 π) = 0 := by
      have h3 : (linePass X S).offset = 0 := rfl
      rw [h3] at h1; linarith
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact absurd h3 hχ.ne'
    · linarith
  · show T (y + 0) ∈ _
    rw [add_zero]; exact hTy.1
  · show X.run (T (y + 0)) = _
    rw [add_zero]; exact hTy.2.symm

end IGBlueprint.Lib.N78_Msm
