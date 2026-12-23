import IGBlueprint.Lib.N48_3FinCelFun

/-!
# Node 48.3, the last clause: the field off the component

`Px`: the field of the critical pair off the closure of the component. `patch_det`: it is a function of the disk, the component in the plane and the
field off this component. `px_rec`: it is read from the rays and the field off the component.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped Real Classical

namespace IGBlueprint.Lib.N48_3Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N32_1Fin hiding CodeStep
open IGBlueprint.Lib.N32_3Fin (ctr Reads gfld)
open IGBlueprint.Lib.N34_5Fin hiding rec_ac
open IGBlueprint.Lib.N36_2Fin (prj arl)
open IGBlueprint.Lib.N48_2Fin

/-- The preimage of the component `D` in the half-plane. -/
def Pq (l : Lens) (z : ℂ) (D : Set ℂ) : Set ℂ := {w | w ∈ H ∧ Iv l z w ∈ D}

section Det
variable {k : ℝ} {l : Lens} {z : ℂ} {D : Set ℂ}

theorem iv_reg (hv : l.valid) (hi : InjOn (prj l z) H) : DifferentiableOn ℂ (Iv l z) H ∧ InjOn (Iv l z) H :=
  ⟨(prj_diff hv).comp inv_diff fun _ hw => inv_H hw, hi.comp inv_inj fun _ hw => inv_H hw⟩

theorem pq_open (hv : l.valid) (hi : InjOn (prj l z) H) (hD : IsOpen D) : IsOpen (Pq l z D) :=
  (iv_reg hv hi).1.continuousOn.isOpen_inter_preimage isOpen_H hD

/-- The points off the closure of the component go off the closure of its image. -/
theorem pq_off (hv : l.valid) (hi : InjOn (prj l z) H) : MapsTo (Iv l z) (H \ closure (Pq l z D)) (closure D)ᶜ := by
  obtain ⟨hd, hj⟩ := iv_reg hv hi
  have hVo : IsOpen (H \ closure (Pq l z D)) := isOpen_H.sdiff isClosed_closure
  intro w hw hc
  have ho : IsOpen (Iv l z '' (H \ closure (Pq l z D))) := SmallGammaGeodesics.CC.isOpen_image_conf hVo (hd.mono sdiff_subset) (hj.mono sdiff_subset)
  obtain ⟨p, ⟨v, hv, hvp⟩, hp⟩ := mem_closure_iff.1 hc _ ho ⟨w, hw, rfl⟩
  exact hv.2 (subset_closure ⟨hv.1, hvp ▸ hp⟩)

/-- **The field off the component is a function of the field in the plane off its image.** -/
theorem patch_det (hk : 0 < k) (hv : l.valid) (hin' : InjOn (prj l z) H) {s s' : PlaneField}
    (h : ∀ ψ : PlaneTest, tsupport ψ ⊆ (closure D)ᶜ → s ψ = s' ψ) :
    (⟨win (H \ closure (Pq l z D)), restrictField _ (signedIn k (l.unsigned k z s))⟩ : Patch) =
      ⟨win (H \ closure (Pq l z D)), restrictField _ (signedIn k (l.unsigned k z s'))⟩ := by
  obtain ⟨hd, hi⟩ := iv_reg hv hin'
  have hin : InjOn l.project H := fun w hw v hv e => hin' hw hv (congrArg (· + z) e)
  have hal : ContinuousOn (fun ζ => -chi k * arl l ζ) H := continuousOn_const.mul (prj_lift (z := z) hv).1
  have harg : ContinuousOn (fun z : ℂ => chi k * (π - 2 * z.arg)) H := continuousOn_const.mul (continuousOn_const.sub (continuousOn_const.mul N48_2Fin.arg_cont))
  have hVo : IsOpen (H \ closure (Pq l z D)) := isOpen_H.sdiff isClosed_closure
  obtain ⟨g, hg, hgs⟩ : ∃ g : ℂ → ℝ, ContinuousOn g H ∧ ∀ T : PlaneField, signedIn k (l.unsigned k z T) = pullAdd hWin (Iv l z) g (-T) := by
    refine ⟨fun w => -(-chi k * arl l (-w⁻¹)) + chi k * (π - 2 * w.arg),
      ((hal.comp inv_diff.continuousOn fun w hw => inv_H hw).neg).add harg, fun T => ?_⟩
    show pullAdd hWin (fun z => -z⁻¹) (fun z => chi k * (π - 2 * z.arg)) (-(l.unsigned k z T)) = _
    rw [N36_2Fin.uns_eq hk hv hin, pull_neg (prj_diff hv) hin' (fun _ _ => mem_univ _) hal]
    exact N4_6FieldCompose.pullAdd_comp (U := (⊤ : Window)) (prj_diff hv) hin' (fun _ _ => mem_univ _) hal.neg inv_diff inv_inj (fun w hw => inv_H hw) harg _
  congr 1
  refine N25_2.fld_ext fun φ => ?_
  have hle : win (H \ closure (Pq l z D)) ≤ hWin := fun p hp => (hVo.interior_eq ▸ hp : p ∈ H \ closure (Pq l z D)).1
  rw [N2_3R.restrictField_apply hle, N2_3R.restrictField_apply hle, hgs, hgs]
  obtain ⟨ψ, p1, p2⟩ := N21_2Fin.exists_push (U := (⊤ : Window)) (V := hWin) hd hi (fun _ _ => mem_univ _) (asTest hWin φ)
  rw [p1.apply hd hi (fun _ _ => mem_univ _) hg, p1.apply hd hi (fun _ _ => mem_univ _) hg]
  congr 1
  show -(s ψ) = -(s' ψ)
  rw [h ψ (p2.trans ?_)]
  rintro _ ⟨w, hw, rfl⟩
  refine pq_off hv hin' ?_
  have h1 : w ∈ tsupport φ := by
    have e : (⇑(asTest hWin φ) : ℂ → ℝ) = φ := funext fun z => N4_7.asTest_apply hle φ z
    rwa [e] at hw
  exact hVo.interior_eq ▸ φ.tsupport_subset h1

end Det

variable {K : ℝ} {G : HGraph} {F : WPField (sd (dual K)).r → PlaneRay} {q : ℕ → ℂ} {L R : ℕ → PlaneField → Ray}

/-- The field off the component of the mark `q a`. -/
def Px (K : ℝ) (G : HGraph) (b : ℕ) (q : ℕ → ℂ) (L R : ℕ → PlaneField → Ray) (i m a : ℕ) (h : PlaneField) : Patch :=
  ⟨win (H \ closure (pt ⁻¹' (AA K G b q L R i m h).offCell (lq K b q L R i a h))), restrictField _ (gG K b q L R i h)⟩

/-- The law on the event of a detached mark. -/
abbrev PQ (K : ℝ) (G : HGraph) (b : ℕ) (q : ℕ → ℂ) (L R : ℕ → PlaneField → Ray) (i m a : ℕ) : Measure PlaneField :=
  (plaw (sd (dual K))).restrict (EQ K G b q L R i m a)

theorem pq_ac (b i m a : ℕ) : PQ K G b q L R i m a ≪ plaw (sd (dual K)) := Measure.restrict_le_self.absolutelyContinuous

theorem pq_ac' (b i m a : ℕ) : PQ K G b q L R i m a ≪ PE K b q L R i m :=
  (Measure.restrict_mono (fun _ h => h.1) le_rfl).absolutelyContinuous

variable (E : Env K G F q L R) (hP : Proj K G) {b i : ℕ} (hi : q i = 0) {m a : ℕ}
include E hP hi

theorem pq_cel : ∀ᵐ h ∂PQ K G b q L R i m a, h ∈ EQ K G b q L R i m a ∧ Cel K G b q L R i m a h ∧ (lE K b q L R i h).valid ∧
    InjOn (prj (lE K b q L R i h) (q i)) H := by
  filter_upwards [ae_restrict_mem₀ (eq_null E b i m a), ae_restrict_of_ae (cel_ae E hP b i hi m a), (pq_ac' b i m a).ae_le (E.pe_sc b i m)] with h h1 h2 S
  exact ⟨h1, h2 h1, S.val, S.prj_inj⟩

/-- The component in the coordinates. -/
theorem cell_pq : ∀ᵐ h ∂PQ K G b q L R i m a, pt ⁻¹' (AA K G b q L R i m h).offCell (lq K b q L R i a h) =
    Pq (lE K b q L R i h) (q i) (points (Da K G b q L R i m a h)) := by
  filter_upwards [pq_cel E hP hi] with h ⟨h1, h2, h3, h4⟩
  rw [da_eq h1]
  ext w
  have e : ∀ hw : w ∈ H, value ((lE K b q L R i h).chartAt (q i) (exchange (pt w))) = Iv (lE K b q L R i h) (q i) w := fun hw => by
    rw [exch_pt (N43_5Fin.ne_zero_of_H hw)]
    exact prj_eq h3 (inv_H hw)
  constructor
  · intro hw
    have hw' : pt w ∈ half := ((connectedComponentIn_subset _ _).trans sdiff_subset) hw
    have hwH : w ∈ H := by obtain ⟨v, hv, e⟩ := hw'; rwa [← OnePoint.coe_injective e]
    exact ⟨hwH, by rw [← e hwH]; exact (h2.iff _ hw').2 hw⟩
  · rintro ⟨hw, h5⟩
    rw [← e hw] at h5
    exact (h2.iff _ ⟨w, hw, rfl⟩).1 h5

/-- The window off the component is measurable, and so is the field. -/
theorem px_meas : AEMeasurable (Px K G b q L R i m a) (PQ K G b q L R i m a) := by
  obtain ⟨Y, _, Q, M, hQ, -, -⟩ := E.kern i m
  have hcode := (E.pe_code b i m).mono_ac (pq_ac' (K := K) (G := G) (q := q) (L := L) (R := R) b i m a)
  have hD : AEMeasurable (Da K G b q L R i m a) (PQ K G b q L R i m a) := by
    obtain ⟨a1, f, hf, hfe⟩ := da_rec E b a hQ
    exact ((hf.comp_aemeasurable a1).congr hfe).mono_ac (pq_ac b i m a)
  have hF := pq_cel E hP (b := b) hi (m := m) (a := a)
  have h1 : AEMeasurable (fun h => win (Pq (lE K b q L R i h) (q i) (points (Da K G b q L R i m a h)))) (PQ K G b q L R i m a) :=
    pre_win_ae (hF.mono fun h h => (iv_reg h.2.2.1 h.2.2.2).1.continuousOn)
      (fun w hw => prj_meas hcode (hF.mono fun h h => h.2.2.1) (q i) (inv_H hw)) hD
  have e : ∀ᵐ h ∂PQ K G b q L R i m a, win (H \ closure (pt ⁻¹' (AA K G b q L R i m h).offCell (lq K b q L R i a h))) =
      hWin ⊓ cls (win (Pq (lE K b q L R i h) (q i) (points (Da K G b q L R i m a h)))) := by
    filter_upwards [hF, cell_pq E hP (b := b) hi (m := m) (a := a)] with h h1 h2
    rw [h2]
    refine TopologicalSpace.Opens.ext ?_
    have ho := pq_open (D := points (Da K G b q L R i m a h)) h1.2.2.1 h1.2.2.2 (Da K G b q L R i m a h).isOpen
    show points (win (H \ closure (Pq _ _ _))) = H ∩ points (cls (win (Pq _ _ _)))
    rw [points_cls, show points (win (Pq _ _ _)) = _ from ho.interior_eq]
    exact (isOpen_H.sdiff isClosed_closure).interior_eq
  have hW : AEMeasurable (fun h => win (H \ closure (pt ⁻¹' (AA K G b q L R i m h).offCell (lq K b q L R i a h)))) (PQ K G b q L R i m a) := by
    have h2 : Measurable fun V : Window => hWin ⊓ cls V := N2_3.measurable_inf_window.comp (measurable_const.prodMk meas_cls)
    exact (h2.comp_aemeasurable h1).congr (e.mono fun h h => h.symm)
  have h2 := N30_4FinFld.aem_off (U := hWin) hW measurable_id (A := fun h => win (H \ closure (pt ⁻¹' (AA K G b q L R i m h).offCell (lq K b q L R i a h))))
    (ae_of_all _ fun _ => rfl) (e.mono fun h h => by rw [h]; exact inf_le_left) ((E.gg_meas b i m).mono_ac (pq_ac' b i m a))
  exact measurable_snd.comp_aemeasurable h2

variable {Y : Type} [MeasurableSpace Y] {Q : PlaneField → Y}

/-- **The field off the component is read from the rays and the field in the plane off the component.** -/
theorem px_rec (hQ : Reads (plaw (sd (dual K))) Q (rc K F q L R i m)) :
    Recovers (PQ K G b q L R i m a) (Zd K L i Q (Da K G b q L R i m a)) (Px K G b q L R i m a) := by
  have hac := pq_ac (K := K) (G := G) (q := q) (L := L) (R := R) b i m a
  have := E.prob
  have hD := da_rec (G := G) E b a hQ
  let en : Walls → N28_2Fin.RayStd × N28_2Fin.RayStd := fun w => (N28_2Fin.encR w.1, N28_2Fin.encR w.2)
  have hen : Measurable en := (N28_2Fin.measurable_encR.comp measurable_fst).prodMk (N28_2Fin.measurable_encR.comp measurable_snd)
  have hZ := (zd_meas E (i := i) hD).mono_ac hac
  have hq := zd_q E (i := i) hD
  have r2 : Recovers (PQ K G b q L R i m a) (Zd K L i Q (Da K G b q L R i m a)) fun h => en (wal L R i h) :=
    rec_ac (rec_map (N30_4Fin.Recovers.trans hq (E.wal_i hQ)) hen) hac
  have r1 : Recovers (PQ K G b q L R i m a) (Zd K L i Q (Da K G b q L R i m a)) fun h => N2_3.wcode (Da K G b q L R i m a h) :=
    rec_ac (rec_map (N30_4Fin.Recovers.trans hq hD) N2_3.measurable_wcode) hac
  have r4 : Recovers (PQ K G b q L R i m a) (Zd K L i Q (Da K G b q L R i m a)) fun h => N2_3.pcode (Zd K L i Q (Da K G b q L R i m a) h).2 :=
    ⟨hZ, fun p => N2_3.pcode p.2, N2_3.measurable_pcode.comp measurable_snd, ae_of_all _ fun _ => rfl⟩
  have r3 := N30_4Fin.Recovers.pair r2 (N30_4Fin.Recovers.pair r1 r4)
  have hX := r3
  obtain ⟨a1, g, hg, hge⟩ := hX
  have hstd : N22_1Fin.StdAe (PQ K G b q L R i m a) := by
    obtain ⟨S, x, y, c, d, h1, h2, h3⟩ := N32_3Fin.std_plaw (dual K)
    exact ⟨S, x, y, c, d, h1, h2, hac.ae_le h3⟩
  refine N30_4Fin.Recovers.trans r3 (N32_3Fin.recovers_inj N2_3.measurable_pcode N2_3.measurable_pdec N2_3.pdec_pcode hstd
    ((hg.comp_aemeasurable a1).congr hge) (px_meas E hP hi)
    (D := {h | (lE K b q L R i h).valid ∧ InjOn (prj (lE K b q L R i h) (q i)) H ∧
      pt ⁻¹' (AA K G b q L R i m h).offCell (lq K b q L R i a h) = Pq (lE K b q L R i h) (q i) (points (Da K G b q L R i m a h)) ∧
      (∀ n, (wal L R i h).1 n ∈ N22_1Fin.Good) ∧ ∀ n, (wal L R i h).2 n ∈ N22_1Fin.Good}) ?_ ?_)
  · filter_upwards [pq_cel E hP (b := b) hi (m := m) (a := a), cell_pq E hP (b := b) hi (m := m) (a := a), hac.ae_le (E.wal_good i)] with h a0 a1 a2
      using ⟨a0.2.2.1, a0.2.2.2, a1, a2⟩
  · rintro x ⟨x1, x2, x5, x3, x4⟩ y ⟨y1, y2, y5, y3, y4⟩ hxy
    obtain ⟨e1, e2⟩ := Prod.mk.inj hxy
    obtain ⟨e3, e4⟩ := Prod.mk.inj e2
    obtain ⟨e5, e6⟩ := Prod.mk.inj e1
    have hw : wal L R i x = wal L R i y := by
      refine Prod.ext ?_ ?_
      · have := congrArg N28_2Fin.decR e5
        rwa [N28_2Fin.decR_encR x3, N28_2Fin.decR_encR y3] at this
      · have := congrArg N28_2Fin.decR e6
        rwa [N28_2Fin.decR_encR x4, N28_2Fin.decR_encR y4] at this
    have hl := lE_eq (K := K) (b := b) (q := q) hw
    have hp : (Zd K L i Q (Da K G b q L R i m a) x).2 = (Zd K L i Q (Da K G b q L R i m a) y).2 := by
      rw [← N2_3.pdec_pcode (Zd K L i Q (Da K G b q L R i m a) x).2, e4, N2_3.pdec_pcode]
    have hDe : Da K G b q L R i m a x = Da K G b q L R i m a y := by
      rw [← N2_3.wdec_wcode (Da K G b q L R i m a x), e3, N2_3.wdec_wcode]
    unfold Px
    rw [x5, y5, ← hDe, ← hl]
    unfold gG N36_2Fin.Fie.rw'
    show _ = (⟨_, restrictField _ (signedIn (dual K) ((lE K b q L R i y).unsigned (dual K) (q i) (sec (dual K) L i y)))⟩ : Patch)
    rw [← hl]
    refine patch_det (N17_1Fin.dual_pos' E.pos) x1 x2 fun ψ hψ => ?_
    have h1 : tsupport ψ ⊆ points (cls (Da K G b q L R i m a x)) := by rw [points_cls]; exact hψ
    have h2 : tsupport ψ ⊆ points (cls (Da K G b q L R i m a y)) := by rw [points_cls, ← hDe]; exact hψ
    have h3 := read_plane (gfld (dual K) (L i) x) h1
    have h4 := read_plane (gfld (dual K) (L i) y) h2
    exact h3.symm.trans ((congrArg (fun p : Patch => p.read ψ) hp).trans h4)

end IGBlueprint.Lib.N48_3Fin
