import IGBlueprint.Lib.N27_4ClearEvent
import IGBlueprint.Lib.N27_4CapAngle
import IGBlueprint.Lib.N6_3Nest
import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.N4_6PullCongr
import IGBlueprint.Lib.N27_4LocalRecGeom
import IGBlueprint.Lib.N27_4LocalRecMeas
import IGBlueprint.Lib.N27_4_CapBasics
import IGBlueprint.Lib.N27_4_IncomingMiss
import IGBlueprint.Lib.N27_4_ShoreMiss
import IGBlueprint.Lib.N27_4_ReadChart
import IGBlueprint.Lib.N27_4_RecordEnd
import IGBlueprint.Lib.N27_4_CapTurn
import IGBlueprint.Lib.N27_4_CapStop
import IGBlueprint.Lib.N27_4_ReflectedLaunch
import IGBlueprint.Lib.N27_4_ActiveRead

/-!
# Node 27.4: the landing and transition of a local record (card 46)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE
open QuantumZipper (Hbar fwdHull fwdMap fwdMapInv)
open Sec2.Assembly Exist.Param12

private theorem cast_coordField {U V W : Window} (h : U = V) (f : ℂ → ℂ) (a : ℂ → ℝ)
    (σ : ℝ) (x : Fld W) :
    cast (congrArg Fld h) (coordField U f a σ x) = coordField V f a σ x := by
  subst h
  rfl

/-- What the landing proof gives for the cap: it is valid, its chart is continuous up to radius `3`,
and the receiver up to the exit time `localRec_uEx` is a witness for the shore clause of `valid`. -/
def CapReads {δ_col : ℝ} (k : ℝ) (e : Side) {g : GatePair} {p : CorridorNestSpec g δ_col}
    (Ψ : Fld p.obsWin → Curve × Curve) (j : LocalRecSpec p) (w : Fld p.obsWin) : Prop :=
  let R := localRec_Robs Ψ j w
  let a := boundaryPassage k g.α (Ψ w).1
  let b := boundaryPassage k g.β (Ψ w).2
  R.valid e a b ∧
  ContinuousOn (localRec_Fext Ψ j w) (closure (halfDisk 3)) ∧
  Disjoint (R.chart.f '' halfDisk 2)
    (a.pos '' Icc 0 (localRec_uEx Ψ j w) ∪ b.pos '' Icc 0 R.incoming) ∧
  R.chart.f '' (Complex.ofReal '' (e.opp.ray ∩ Icc (-2) 2)) ⊆ a.pos '' Ioc R.old (localRec_uEx Ψ j w)

theorem localRec_landing_and_transition {k d δ_col : ℝ} {e : Side} {g : GatePair}
    (hk : flowing k) (hg : g.ordered k e) (hd : d = e.sign * g.height k)
    {p : CorridorNestSpec g δ_col} {Ψ : Fld p.obsWin → Curve × Curve}
    {j : LocalRecSpec p} {w : Fld p.obsWin}
    (hw : w ∈ localRec_Bobs Ψ e j) (hside : CapSide Ψ j w)
    {Q_q : Stage} {B_q : ℝ≥0 → ℝ}
    {Φ_q Φ_qInv : ℂ → ℂ} {α_q : ℂ → ℝ} {h_q : HField}
    {U_q : Set ℂ} {f₀ : ℂ → ℂ} {a₀ : ℂ → ℝ} {h_B : HField}
    (hw_eq : shift w (g.β * chi k) = coordField p.obsWin f₀ a₀ (chi k) h_B)
    (hhq_eq : ∀ (V : Window) (ψ : ℂ → ℂ) (α : ℂ → ℝ),
      MapsTo ψ (points V) H → MapsTo (Φ_qInv ∘ ψ) (points V) U_q →
      DifferentiableOn ℂ ψ (points V) → InjOn ψ (points V) → ContinuousOn α (points V) →
      coordField V ψ α (chi k) h_q =
        coordField V (Φ_qInv ∘ ψ) (fun z => α_q (ψ z) + α z) (chi k) h_B)
    (hUq_open : IsOpen U_q) (hUq_sub : U_q ⊆ H)
    (hΦq_d : DifferentiableOn ℂ Φ_q U_q) (hΦq_bij : BijOn Φ_q U_q H)
    (hΦqInv_spec : ∀ ζ ∈ H, Φ_qInv ζ ∈ U_q ∧ Φ_q (Φ_qInv ζ) = ζ)
    (hΦqInv_d : DifferentiableOn ℂ Φ_qInv H) (hΦqInv_l : Lift H Φ_qInv α_q)
    (hf₀_d : DifferentiableOn ℂ f₀ H) (hf₀_inj : InjOn f₀ H) (hf₀_H : MapsTo f₀ H H) (hf₀_l : Lift H f₀ a₀)
    -- The held pocket: `P` is `Φ_qInv` with its boundary values, `X` and `φ_y` are the two clocks.
    {P : ℂ → ℂ} {X : ℝ → ℝ} {φ_y : ℝ → ℝ≥0} {s₁ t₀ : ℝ} (hP : EqOn P Φ_qInv H)
    (hcut : N27_4HeldCut.PocketCut e.opp.sign Q_q P f₀ (fun u => value ((Ψ w).1.run u))
      (fun u => value ((Ψ w).2.run u)) X φ_y s₁ t₀)
    (hpast : ∀ u ∈ Ioc (0 : ℝ) t₀,
      value ((Ψ w).2.run u) ∉ Metric.closedBall j.D.center (j.D.rad : ℝ))
    {Rcv : Stage} (hbank : ∀ x : ℝ, 1 < e.opp.sign * x → P x ∈ Set.range Rcv.η)
    (hclear : CapClear f₀ Rcv (localRec_F Ψ j w))
    (hQ_hp : IsIntegratedSLEPath k (Word.one e.opp e.opp.sign (d / lam k - 2)).xL
      (Word.one e.opp e.opp.sign (d / lam k - 2)).xR
      (Word.one e.opp e.opp.sign (d / lam k - 2)).ρL
      (Word.one e.opp e.opp.sign (d / lam k - 2)).ρR Q_q.W
      (fun i => Q_q.toDrive.left (Word.one e.opp e.opp.sign (d / lam k - 2)) i)
      (fun i => Q_q.toDrive.right (Word.one e.opp e.opp.sign (d / lam k - 2)) i) B_q Q_q.life)
    (hΨ1_sim : (Ψ w).1.Simple) (hΨ2_sim : (Ψ w).2.Simple)
    (hΨ1_H : MapsTo (Ψ w).1.run (Ioo 0 1) half) (hΨ2_H : MapsTo (Ψ w).2.run (Ioo 0 1) half)
    (h0 : (value ((Ψ w).2.run 0)).im = 0)
    (hΨ1_fin : ∀ t ∈ Ico (0 : ℝ) 1, (Ψ w).1.run t ≠ pole) (hΨ2_fin : ∀ t ∈ Ico (0 : ℝ) 1, (Ψ w).2.run t ≠ pole)
    -- The angle clause of the cut: the secants of the incoming curve before and after it.
    (hang : N27_4HeldCut.CutAngle Q_q P f₀ α_q a₀ (fun u => value ((Ψ w).2.run u)) φ_y t₀
      (boundaryPassage k g.β (Ψ w).2).arg) :
    let w_q := Word.one e.opp e.opp.sign (d / lam k - 2)
    let N := N6_3Nest.semiNest 1
    let a := boundaryPassage k g.α (Ψ w).1
    let b := boundaryPassage k g.β (Ψ w).2
    ∃ (τ_rec : ℝ≥0) (L_tr : Launch), τ_rec = φ_y (localRec_tRec Ψ j w) ∧
      Q_q.landingEnd w_q e.opp (d / lam k - 2) τ_rec ∧
      L_tr.word = Q_q.reword w_q τ_rec ∧
      L_tr.word = Word.one e.opp 0 (d / lam k - 2) ∧
      L_tr.valid N ∧
      L_tr.wall 0 = 0 ∧
      (∀ x ∈ Ioo N.outer.l N.outer.r,
        Tendsto L_tr.arg (𝓝[points N.outer.inside] (x : ℂ)) (𝓝 0)) ∧
      DifferentiableOn ℂ (localCoord L_tr.embed) (Metric.ball 0 4) ∧
      (∀ z ∈ halfDisk 4, Φ_q (f₀ (localRec_F Ψ j w z)) ∈ (N37_3.lchart Q_q.toDrive.realDriver τ_rec).dom ∧
        localCoord L_tr.embed z = (N37_3.lchart Q_q.toDrive.realDriver τ_rec).1 (Φ_q (f₀ (localRec_F Ψ j w z)))) ∧
      (∀ z ∈ halfDisk 2, L_tr.arg z = vertDerivArgLift (deriv (localCoord L_tr.embed)) z) ∧
      CapReads k e Ψ j w ∧
      localRec_segObs Ψ e k j w =
        (L_tr.segment N (Q_q.liftedFuture τ_rec),
         cast (congrArg Fld (show N.middle.inside = hCap 2 by
           change hCap (2 * 1) = hCap 2
           norm_num)) (L_tr.localField N k (Q_q.active k h_q τ_rec))) := by
  intro w_q N a b
  have htimes := localRec_times_of_Bobs (k := k) hw hΨ1_sim hΨ2_sim hΨ1_fin hΨ2_fin
  obtain ⟨hqt, ht1, hs0, hsu, hu1, htf, htf1, -, -, -, hfar, -, hpole, hb⟩ := htimes
  have hpre : IsPreconnected (localRec_Kpre Ψ j w ∪ Restart.lowerHalf) :=
    hw.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨h, hland, hre⟩ := record_end (k := k) (d := d) hw hside hcut hpast hbank hQ_hp
    hΨ1_sim hΨ2_sim hΨ1_fin hΨ2_fin
  have htI : localRec_tRec Ψ j w ∈ Ioo t₀ 1 := ⟨h.t_mem.2.1, ht1⟩
  have hinc := incoming_miss hpre hb ht1 hΨ2_fin hpole
  have hl : ∀ z ∈ H, Φ_q (P z) = z := fun z hz => by
    rw [hP hz]; exact (hΦqInv_spec z hz).2
  have hΦ : DifferentiableOn ℂ Φ_q (P '' H) := by
    refine hΦq_d.mono ?_
    rintro _ ⟨z, hz, rfl⟩
    rw [hP hz]; exact (hΦqInv_spec z hz).1
  have hclr : ∀ z ∈ halfDisk 4, f₀ (localRec_F Ψ j w z) ∉ Set.range Rcv.η := by
    rintro z hz ⟨t, ht⟩
    exact hclear z hz t ht.symm
  obtain ⟨hAm, G, c, hEq, hpos⟩ := read_chart hpre hb hcut htI h hl hΦ hf₀_d hinc hside hclr
  have hm : -2 < d / lam k - 2 := by
    have h1 : 0 < d := by rw [hd]; exact hg.2.2
    have h2 := div_pos h1 (N4_3.lam_pos hk.1)
    linarith
  obtain ⟨α, hα, hα0r, hαv, hvalid⟩ := reflected_launch (word_one_ready e.opp hm) c.G_diff
    c.G_injOn_ball hpos c.G_zero c.G_H c.G_real c.G_mono
  have hα0 : α 0 = 0 := by simpa using hα0r 0 ⟨by norm_num, by norm_num⟩
  obtain ⟨hwl, hreal, -⟩ := cap_turn (k := k) hw h c hΨ2_sim h0 hΨ2_fin
  obtain ⟨hstop1, hstop2, hseg⟩ := cap_stop (k := k) h c htf1
    (Word.one e.opp 0 (d / lam k - 2)) α
  have hact := active_read (k := k) hw h c hα hα0 hw_eq hhq_eq hΦqInv_spec hΦqInv_d hΦqInv_l
    hf₀_d hf₀_inj hf₀_H hf₀_l hP hΨ2_sim h0 hΨ2_fin hang (Word.one e.opp 0 (d / lam k - 2))
  -- the two gate arcs
  have hposH : ∀ (γ : Curve) (θ : ℝ), MapsTo γ.run (Ioo 0 1) half → ∀ s : ℝ, s < 1 →
      MapsTo (boundaryPassage k θ γ).pos (Ioc 0 s) H := fun γ θ hγ s hs t ht => by
    obtain ⟨z, hz, he⟩ := hγ ⟨ht.1, ht.2.trans_lt hs⟩
    have h1 : (boundaryPassage k θ γ).pos t = z := by
      exact congrArg value he.symm
    rw [h1]; exact hz
  have hga : ∀ s : ℝ, 0 < s → s < 1 → a.gateArc s := fun s hs hs1 =>
    ⟨hs, hs1, (injOn_boundaryPassage_pos hΨ1_sim hΨ1_fin).mono (Icc_subset_Ico_right hs1),
      hposH _ _ hΨ1_H s hs1⟩
  have hgb : b.gateArc (localRec_tFin Ψ j w) := by
    have h1 : 0 < localRec_tFin Ψ j w :=
      lt_of_le_of_lt (le_trans j.hq_inc.1.le hqt.le) htf
    exact ⟨h1, htf1, (injOn_boundaryPassage_pos hΨ2_sim hΨ2_fin).mono
      (Icc_subset_Ico_right htf1), hposH _ _ hΨ2_H _ htf1⟩
  have hEF : localRec_Fext Ψ j w = N27_4CapBoundary.extH (localRec_F Ψ j w) :=
    localRec_Fext_eq_extH
  have h24 : halfDisk 2 ⊆ halfDisk 4 := fun z hz =>
    ⟨hz.1, ball_subset_ball (by norm_num) hz.2⟩
  have hreal4 : ∀ x : ℝ, x ∈ Icc (-2 : ℝ) 2 → x ∈ Ioo (-4 : ℝ) 4 := fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hcont : ContinuousOn (localRec_Fext Ψ j w) (closure (halfDisk 3)) := by
    rw [hEF, closure_halfDisk_eq three_pos]
    exact c.ext_cont.mono (N27_4CapBoundary.closedHalf_subset (by norm_num : (3:ℝ) < 4))
  have hdis : Disjoint ((localRec_Robs Ψ j w).chart.f '' halfDisk 2)
      (a.pos '' Icc 0 (localRec_uEx Ψ j w) ∪ b.pos '' Icc 0 (localRec_Robs Ψ j w).incoming) := by
    rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ hmem
    have hFz : localRec_Fext Ψ j w z = localRec_F Ψ j w z := if_pos hz.1
    change localRec_Fext Ψ j w z ∈ a.pos '' Icc 0 (localRec_uEx Ψ j w) ∪
      b.pos '' Icc 0 (localRec_tRec Ψ j w) at hmem
    rw [hFz] at hmem
    have huH : localRec_F Ψ j w z ∈ H := h.K_sub (c.sub (c.maps (h24 hz)))
    have hmiss := shore_miss hcut htI h huH (c.G_H (h24 hz)) (c.eq z (h24 hz))
    apply hmiss
    rcases hmem with ⟨s, hs, he⟩ | ⟨s, hs, he⟩
    · refine Or.inl ⟨s, ⟨hs.1, hs.2.trans hu1.le⟩, ?_⟩
      rw [← N74_1Full.pt_value (hΨ1_fin s ⟨hs.1, hs.2.trans_lt hu1⟩)]
      exact congrArg pt he
    · refine Or.inr ⟨s, hs, ?_⟩
      rw [← N74_1Full.pt_value (hΨ2_fin s ⟨hs.1, hs.2.trans_lt ht1⟩)]
      exact congrArg pt he
  have hfront : (localRec_Robs Ψ j w).chart.f '' (Complex.ofReal '' (e.opp.ray ∩ Icc (-2) 2)) ⊆
      a.pos '' Ioc (localRec_Robs Ψ j w).old (localRec_uEx Ψ j w) := by
    rintro _ ⟨_, ⟨x, ⟨hx, hx2⟩, rfl⟩, rfl⟩
    have hout : a.pos (localRec_uEx Ψ j w) ∉
        Metric.closedBall j.D.center ((j.D.rad : ℝ) * 7 / 8) := fun hmem => by
      have hr : 0 < (j.D.rad : ℝ) := j.hDv.1
      rw [Metric.mem_closedBall] at hmem
      linarith
    obtain ⟨u, hu, he⟩ := c.front (hreal4 x hx2) hx ⟨hsu, hu1⟩ hout
    refine ⟨u, ⟨hu.1, hu.2.le⟩, ?_⟩
    change value ((Ψ w).1.run u) = localRec_Fext Ψ j w (x : ℂ)
    rw [hEF]; exact he.symm
  have hRvalid : (localRec_Robs Ψ j w).valid e a b := by
    refine ⟨rfl, hwl, hga _ hs0 (hsu.trans hu1), hgb,
      ⟨lt_of_le_of_lt j.hq_inc.1.le hqt, htf⟩, hreal, ?_, ?_, ?_, hstop1, hstop2⟩
    · intro z hz
      change localRec_Fext Ψ j w z ∈ H
      rw [hEF]
      refine c.ext_H (N27_4CapBoundary.closedHalf_subset (by norm_num : (2:ℝ) < 4) ?_)
      rwa [closure_halfDisk_eq two_pos] at hz
    · refine ⟨localRec_uEx Ψ j w, hsu, hga _ (hs0.trans hsu) hu1, hdis, hfront⟩
    · rintro _ ⟨_, ⟨x, ⟨hx, hx2⟩, rfl⟩, rfl⟩
      have hx' : e.opp.sign * x < 0 := by
        change 0 < e.sign * x at hx
        cases e <;> simp [Side.opp, Side.sign] at hx ⊢ <;> linarith
      obtain ⟨v, hv, he⟩ := c.back (hreal4 x hx2) hx'
      refine ⟨v, ⟨h.t_mem.1.trans hv.1.le, hv.2⟩, ?_⟩
      change value ((Ψ w).2.run v) = localRec_Fext Ψ j w (x : ℂ)
      rw [hEF]; exact he.symm
  -- assembly
  have hcap : N.middle.inside = hCap 2 := by
    change hCap (2 * 1) = hCap 2
    norm_num
  refine ⟨φ_y (localRec_tRec Ψ j w),
    Launch.mk (Word.one e.opp 0 (d / lam k - 2)) (pt ∘ G ∘ value) α, rfl,
    hland, hre.symm, rfl, hvalid, ?_, ?_, c.G_diff, ?_, hαv, ⟨hRvalid, hcont, hdis, hfront⟩, ?_⟩
  · change (G 0).re = 0
    exact congrArg Complex.re c.G_zero
  · intro x hx
    change x ∈ Ioo (-(3 * 1) : ℝ) (3 * 1) at hx
    have hx4 : x ∈ Ioo (-4 : ℝ) 4 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hxb : (x : ℂ) ∈ Metric.ball (0 : ℂ) 4 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      exact hx4
    have h1 := (hα.1.continuousAt (isOpen_ball.mem_nhds hxb)).tendsto
    rw [hα0r x hx4] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  · intro z hz
    exact ⟨hAm hz, hEq hz⟩
  · have hobs := localRec_segObs_eq (k := k) (e := e) (Ψ := Ψ) j hw hRvalid
    refine hobs.2.2.2.trans (Prod.ext hseg.symm ?_)
    change coordField (hCap 2) (localRec_Robs Ψ j w).chart.f (localRec_Robs Ψ j w).arg (chi k)
      (shift w (g.β * chi k)) = _
    rw [← cast_coordField hcap]
    exact congrArg (cast (congrArg Fld hcap)) hact

end IGBlueprint.Lib.N27_4
