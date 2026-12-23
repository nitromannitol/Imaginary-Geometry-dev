import IGBlueprint.Lib.N48_2FinRex

/-!
# Node 48.2: the field which the piece has swept

`swept_det`: the swept field is a function of the disk, the piece and the plane field outside the domain. `ex_meas`: the exterior of the piece is
measurable. `sw_meas`: the swept field is measurable. `rs_sw`: it is read from the rays and the field outside the domain.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped Real Classical
open SupercriticalConformalCovariance (IsConformalBijection)

namespace IGBlueprint.Lib.N48_2Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N32_1Fin hiding CodeStep
open IGBlueprint.Lib.N32_3Fin (ctr Good Ker Reads gfld Seen)
open IGBlueprint.Lib.N34_5Fin
open IGBlueprint.Lib.N36_2Fin (prj arl)

/-- The value of a restricted field at a test. -/
theorem read_plane {V : Window} (T : PlaneField) {φ : PlaneTest} (h : tsupport φ ⊆ points V) : (⟨V, restrictField V T⟩ : Patch).read φ = T φ := by
  refine (N30_4FinFld.read_cut le_top T φ h).trans (congrArg T (TestFunction.ext fun z => ?_))
  exact N4_7.asTest_apply (U := (⊤ : Window)) (V := (⊤ : Window)) le_top φ z

theorem inv_diff : DifferentiableOn ℂ (fun w : ℂ => -w⁻¹) H := (N43_5Fin.conf_ivt conf_id).1
theorem inv_inj : InjOn (fun w : ℂ => -w⁻¹) H := (N43_5Fin.conf_ivt conf_id).2.injOn

section Det
variable {k : ℝ} {u : ℂ} {q : ℕ → ℂ} {L R : ℕ → Ray} {c : Contour} {i m : ℕ} {l : Lens} {B : Curve} {ℓ : ℂ}

/-- The chart of the half-plane. -/
def Iv (l : Lens) (z : ℂ) (w : ℂ) : ℂ := prj l z (-w⁻¹)

/-- **The swept part goes off the closure of the domain.** -/
theorem Sc.swept_off (S : Sc k q u L R c i m l B ℓ) : MapsTo (Iv l (q i)) (H \ closure (Ex (B.byLabel ℓ))) (points (cls (win (Dm l (q i) (B.byLabel ℓ))))) := by
  set A := B.byLabel ℓ with hA
  have hd : DifferentiableOn ℂ (Iv l (q i)) H := (prj_diff S.val).comp inv_diff fun w hw => inv_H hw
  have hi : InjOn (Iv l (q i)) H := S.prj_inj.comp inv_inj fun w hw => inv_H hw
  have hE : Ex A ⊆ H := by rw [S.cut.ex]; exact sdiff_subset
  have hVo : IsOpen (H \ closure (Ex A)) := isOpen_H.sdiff isClosed_closure
  intro w hw
  rw [points_cls, show points (win (Dm l (q i) A)) = Dm l (q i) A from S.dm_open.interior_eq]
  intro hc
  have ho : IsOpen (Iv l (q i) '' (H \ closure (Ex A))) :=
    SmallGammaGeodesics.CC.isOpen_image_conf hVo (hd.mono sdiff_subset) (hi.mono sdiff_subset)
  obtain ⟨p, ⟨v, hv, hvp⟩, v', hv', hp⟩ := mem_closure_iff.1 hc _ ho ⟨w, hw, rfl⟩
  have h1 : Fc A v' ∈ Ex A := S.cut.conf.2.mapsTo hv'
  have h2 : Iv l (q i) (Fc A v') = p := by rw [← hp, S.ps_eq hv']; rfl
  have h3 := hi hv.1 (hE h1) (hvp.trans h2.symm)
  exact hv.2 (subset_closure (h3 ▸ h1))

/-- **The swept field is a function of the disk, the piece and the field outside the domain.** -/
theorem Sc.swept_det (S : Sc k q u L R c i m l B ℓ) (hk : 0 < k) {s s' : PlaneField}
    (h : ∀ ψ : PlaneTest, tsupport ψ ⊆ points (cls (win (Dm l (q i) (B.byLabel ℓ)))) → s ψ = s' ψ) :
    (B.byLabel ℓ).swept (signedIn k (l.unsigned k (q i) s)) = (B.byLabel ℓ).swept (signedIn k (l.unsigned k (q i) s')) := by
  set A := B.byLabel ℓ with hA
  have hin : InjOn l.project H := fun w hw v hv e => S.prj_inj hw hv (congrArg (· + q i) e)
  have hd : DifferentiableOn ℂ (Iv l (q i)) H := (prj_diff S.val).comp inv_diff fun w hw => inv_H hw
  have hi : InjOn (Iv l (q i)) H := S.prj_inj.comp inv_inj fun w hw => inv_H hw
  have hal : ContinuousOn (fun ζ => -chi k * arl l ζ) H := continuousOn_const.mul (prj_lift (z := q i) S.val).1
  have harg : ContinuousOn (fun z : ℂ => chi k * (π - 2 * z.arg)) H := continuousOn_const.mul (continuousOn_const.sub (continuousOn_const.mul arg_cont))
  have hVo : IsOpen (H \ closure (Ex A)) := isOpen_H.sdiff isClosed_closure
  obtain ⟨g, hg, hgs⟩ : ∃ g : ℂ → ℝ, ContinuousOn g H ∧ ∀ T : PlaneField, signedIn k (l.unsigned k (q i) T) = pullAdd hWin (Iv l (q i)) g (-T) := by
    refine ⟨fun w => -(-chi k * arl l (-w⁻¹)) + chi k * (π - 2 * w.arg),
      ((hal.comp inv_diff.continuousOn fun w hw => inv_H hw).neg).add harg, fun T => ?_⟩
    show pullAdd hWin (fun z => -z⁻¹) (fun z => chi k * (π - 2 * z.arg)) (-(l.unsigned k (q i) T)) = _
    rw [N36_2Fin.uns_eq hk S.val hin, pull_neg (prj_diff S.val) S.prj_inj (fun _ _ => mem_univ _) hal]
    exact N4_6FieldCompose.pullAdd_comp (U := (⊤ : Window)) (prj_diff S.val) S.prj_inj (fun _ _ => mem_univ _) hal.neg inv_diff inv_inj (fun w hw => inv_H hw) harg _
  show (⟨win (H \ closure (Ex A)), restrictField _ _⟩ : Patch) = ⟨win (H \ closure (Ex A)), restrictField _ _⟩
  congr 1
  refine N25_2.fld_ext fun φ => ?_
  have hle : win (H \ closure (Ex A)) ≤ hWin := fun p hp => (hVo.interior_eq ▸ hp : p ∈ H \ closure (Ex A)).1
  rw [N2_3R.restrictField_apply hle, N2_3R.restrictField_apply hle, hgs, hgs]
  obtain ⟨ψ, p1, p2⟩ := N21_2Fin.exists_push (U := (⊤ : Window)) (V := hWin) hd hi (fun _ _ => mem_univ _) (asTest hWin φ)
  rw [p1.apply hd hi (fun _ _ => mem_univ _) hg, p1.apply hd hi (fun _ _ => mem_univ _) hg]
  congr 1
  show -(s ψ) = -(s' ψ)
  rw [h ψ (p2.trans ?_)]
  rintro _ ⟨w, hw, rfl⟩
  refine S.swept_off ?_
  have h1 : w ∈ tsupport φ := by
    have e : (⇑(asTest hWin φ) : ℂ → ℝ) = φ := funext fun z => N4_7.asTest_apply hle φ z
    rwa [e] at hw
  exact hVo.interior_eq ▸ φ.tsupport_subset h1

end Det

section Meas
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {A : Ω → Curve} (hA : AEMeasurable A μ) (hc : ∀ᵐ ω ∂μ, Cut (A ω))
include hA hc

/-- **The exterior of the piece is measurable.** -/
theorem ex_meas : AEMeasurable (fun ω => win (Ex (A ω))) μ := by
  obtain ⟨B, G, hB, hG, hcG, hae⟩ := exists_good hA hc
  refine ⟨fun ω => if ω ∈ G then win (Ex (B ω)) else ⊥, N34_5FinPrj.meas_of_sub fun C hC => ?_, ?_⟩
  · have h1 := N48_3Fin.surv_meas hG (X := fun ω => N48_3Fin.tl (B ω)) (t := 1) (fun ω h => (hcG ω h).valid) (fun s _ => (N48_3Fin.meas_tl s).comp hB) hC
    have e : {ω | C ⊆ points (if ω ∈ G then win (Ex (B ω)) else ⊥)} = (G ∩ {ω | C ⊆ (N48_3Fin.tl (B ω)).exterior 1}) ∪ (Gᶜ ∩ {_ω | C ⊆ ∅}) := by
      ext ω
      change C ⊆ points (if ω ∈ G then win (Ex (B ω)) else ⊥) ↔ (ω ∈ G ∧ C ⊆ (N48_3Fin.tl (B ω)).exterior 1) ∨ (ω ∉ G ∧ C ⊆ ∅)
      by_cases hω : ω ∈ G
      · have ho : IsOpen (Ex (B ω)) := by rw [(hcG ω hω).ex]; exact (N29_4Fin.hull (hcG ω hω).valid 1).isOpen
        have e1 : points (win (Ex (B ω))) = (N48_3Fin.tl (B ω)).exterior 1 := ho.interior_eq.trans (vp_ext (B ω)).symm
        rw [ite_eq_left hω, e1]
        exact ⟨fun h => .inl ⟨hω, h⟩, fun h => h.elim (fun h => h.2) fun h => absurd hω h.1⟩
      · rw [ite_eq_right hω]
        exact ⟨fun h => .inr ⟨hω, h⟩, fun h => h.elim (fun h => absurd h.1 hω) fun h => h.2⟩
    rw [e]
    exact h1.union (hG.compl.inter (MeasurableSet.const _))
  · filter_upwards [hae] with ω h
    rw [ite_eq_left h.1, h.2]

/-- **The swept field is measurable.** -/
theorem sw_meas {g : Ω → HField} (hg : AEMeasurable g μ) : AEMeasurable (fun ω => (A ω).swept (g ω)) μ := by
  have e : ∀ ω, Cut (A ω) → win (H \ closure (Ex (A ω))) = hWin ⊓ cls (win (Ex (A ω))) := fun ω h => by
    have ho : IsOpen (Ex (A ω)) := by rw [h.ex]; exact (N29_4Fin.hull h.valid 1).isOpen
    refine TopologicalSpace.Opens.ext ?_
    show points (win (H \ closure (Ex (A ω)))) = H ∩ points (cls (win (Ex (A ω))))
    rw [points_cls, show points (win (Ex (A ω))) = Ex (A ω) from ho.interior_eq]
    exact (isOpen_H.sdiff isClosed_closure).interior_eq
  have hW : AEMeasurable (fun ω => win (H \ closure (Ex (A ω)))) μ := by
    have h1 : Measurable fun V : Window => hWin ⊓ cls V := N2_3.measurable_inf_window.comp (measurable_const.prodMk meas_cls)
    exact (h1.comp_aemeasurable (ex_meas hA hc)).congr (hc.mono fun ω h => (e ω h).symm)
  have h2 := N30_4FinFld.aem_off (U := hWin) (R := fun ω => win (H \ closure (Ex (A ω)))) hW measurable_id (A := fun ω => win (H \ closure (Ex (A ω))))
    (ae_of_all _ fun _ => rfl) (hc.mono fun ω h => by rw [e ω h]; exact inf_le_left) hg
  exact measurable_snd.comp_aemeasurable h2

end Meas

variable {K : ℝ} {G : HGraph} {F : WPField (sd (dual K)).r → PlaneRay} {q : ℕ → ℂ} {L R : ℕ → PlaneField → Ray}

/-- The swept field. -/
def Sw (K : ℝ) (G : HGraph) (b : ℕ) (q : ℕ → ℂ) (L R : ℕ → PlaneField → Ray) (i m : ℕ) (h : PlaneField) : Patch :=
  (AA K G b q L R i m h).swept (gG K b q L R i h)

namespace Env
variable (E : Env K G F q L R) {i m : ℕ} {Y : Type} [MeasurableSpace Y] {Q : PlaneField → Y}
include E

theorem gg_meas (b i m : ℕ) : AEMeasurable (gG K b q L R i) (PE K b q L R i m) := (E.given_gG b i).2.1.mono_ac (pe_ac b i m)

theorem swp_meas (b i m : ℕ) : AEMeasurable (Sw K G b q L R i m) (PE K b q L R i m) := sw_meas (E.aa_meas b i m) (E.pe_cut b i m) (E.gg_meas b i m)

variable (hQ : Reads (plaw (sd (dual K))) Q (rc K F q L R i m))
include hQ

/-- **The swept field is read from the rays and the field outside the domain.** -/
theorem rs_sw (hq : ∀ a, q a ∈ dyadicSeeds ⊤) (b : ℕ) : Recovers (PE K b q L R i m) (Zr K G b q L R i m Q) (Sw K G b q L R i m) := by
  have hac := pe_ac' (K := K) (q := q) (L := L) (R := R) b i m
  have := E.prob
  let en : Walls → N28_2Fin.RayStd × N28_2Fin.RayStd := fun w => (N28_2Fin.encR w.1, N28_2Fin.encR w.2)
  have hen : Measurable en := (N28_2Fin.measurable_encR.comp measurable_fst).prodMk (N28_2Fin.measurable_encR.comp measurable_snd)
  have hZ := (E.zr_meas hQ b).mono_ac hac
  have r2 : Recovers (PE K b q L R i m) (Zr K G b q L R i m Q) fun h => en (wal L R i h) := by
    obtain ⟨a1, f, hf, hfe⟩ := rec_ac (N30_4Fin.Recovers.trans (E.zr_q hQ b) (E.wal_i hQ)) hac
    exact ⟨a1, en ∘ f, hen.comp hf, hfe.mono fun h h1 => congrArg en h1⟩
  have r4 : Recovers (PE K b q L R i m) (Zr K G b q L R i m Q) fun h => N2_3.pcode (Zr K G b q L R i m Q h).2 :=
    ⟨hZ, fun p => N2_3.pcode p.2, N2_3.measurable_pcode.comp measurable_snd, ae_of_all _ fun _ => rfl⟩
  have r3 := N30_4Fin.Recovers.pair r2 (N30_4Fin.Recovers.pair (E.rs_aa hQ hq b) r4)
  have hX : AEMeasurable (fun h => (en (wal L R i h), AA K G b q L R i m h, N2_3.pcode (Zr K G b q L R i m Q h).2)) (PE K b q L R i m) := by
    obtain ⟨a1, g, hg, hge⟩ := r3
    exact (hg.comp_aemeasurable a1).congr hge
  have hstd : N22_1Fin.StdAe (PE K b q L R i m) := by
    obtain ⟨S, x, y, c, d, h1, h2, h3⟩ := N32_3Fin.std_plaw (dual K)
    exact ⟨S, x, y, c, d, h1, h2, hac.ae_le h3⟩
  refine N30_4Fin.Recovers.trans r3 (N32_3Fin.recovers_inj N2_3.measurable_pcode N2_3.measurable_pdec N2_3.pdec_pcode hstd hX (E.swp_meas b i m)
    (D := {h | h ∈ EE K b q L R i m ∧ Sc (dual K) q (q b) (L · h) (R · h) (ctr (dual K) h) i m (lE K b q L R i h) (cB K G b q L R i h) (lb (lE K b q L R i h) (q i) (q m)) ∧
      (∀ n, (wal L R i h).1 n ∈ N22_1Fin.Good) ∧ ∀ n, (wal L R i h).2 n ∈ N22_1Fin.Good}) ?_ ?_)
  · filter_upwards [E.pe_mem b i m, E.pe_sc b i m, hac.ae_le (E.wal_good i)] with h a0 a1 a2 using ⟨a0, a1, a2⟩
  · rintro x ⟨x1, S, x3, x4⟩ y ⟨y1, S₁, y3, y4⟩ hxy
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
    have hp : (Zr K G b q L R i m Q x).2 = (Zr K G b q L R i m Q y).2 := by
      rw [← N2_3.pdec_pcode (Zr K G b q L R i m Q x).2, e4, N2_3.pdec_pcode]
    have hD : ∀ {h : PlaneField}, h ∈ EE K b q L R i m → Dw K G b q L R i m h = win (Dm (lE K b q L R i h) (q i) (AA K G b q L R i m h)) := fun hh => ite_eq_left hh
    unfold Sw gG N36_2Fin.Fie.rw'
    rw [← e3]
    show _ = (AA K G b q L R i m x).swept (signedIn (dual K) ((lE K b q L R i y).unsigned (dual K) (q i) (sec (dual K) L i y)))
    rw [← hl]
    refine S.swept_det (N17_1Fin.dual_pos' E.pos) fun ψ hψ => ?_
    have h1 : tsupport ψ ⊆ points (cls (Dw K G b q L R i m x)) := by rw [hD x1]; exact hψ
    have h2 : tsupport ψ ⊆ points (cls (Dw K G b q L R i m y)) := by rw [hD y1, ← hl, ← e3]; exact hψ
    have h3 := read_plane (gfld (dual K) (L i) x) h1
    have h4 := read_plane (gfld (dual K) (L i) y) h2
    exact h3.symm.trans ((congrArg (fun p : Patch => p.read ψ) hp).trans h4)

end Env
end IGBlueprint.Lib.N48_2Fin
