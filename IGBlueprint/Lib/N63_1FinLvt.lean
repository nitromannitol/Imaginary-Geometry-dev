import IGBlueprint.Lib.N63_1FinLvo
import IGBlueprint.Lib.N36_2FinReaCel
import IGBlueprint.Lib.N36_2FinLaw
import IGBlueprint.Lib.N48_1FinLens

/-!
# Node 63.1: the arcs in a disk of the plane

`Gf K y s G`, `Gp K y G`: the arc `Xsw` and the chart `Psw` for the field whose outward picture is `G`. `len_fix`: in a fixed disk the stretches of
the arc follow the curves of the plane field. `cel_cvd`: the same for each disk at the walls of a point.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N63_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.StrongMarkov (GoodSt)
open IGBlueprint.Lib.N47_2Fin.Pie (cds)
open IGBlueprint.Lib.N43_1Fin (Basis ChartOk pullW)
open IGBlueprint.Lib.N36_2Fin (Fit Two dsa rwa' lawR Cel prj arl flw)
open IGBlueprint.Lib.N28_4Fin (plaw sd)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

variable {K : ℝ} {y : ℂ} {s : Side}

/-- The arc for the field with the outward picture `G`. -/
def Gf (K : ℝ) (y : ℂ) (s : Side) (G : HField) : Curve := Xsw K y s (criticalStage K (signedIn (dual K) G), signedIn (dual K) G)

/-- Its chart. -/
def Gp (K : ℝ) (y : ℂ) (G : HField) : SphereMap := Psw y (criticalStage K (signedIn (dual K) G))

theorem out_in (K : ℝ) (G : HField) : centeredOut (dual K) (signedIn (dual K) G) = G := by
  have h := N48_1Fin.rev_in K G
  unfold reverseSigned at h
  exact neg_injective h

/-- **From the critical pair to the plain field.** -/
theorem plain_ae (hK : narrow K) {P : Stage × HField → Prop} (h : ∀ᵐ p ∂coupled K (criticalPair K), P p) :
    ∀ᵐ G ∂(plainHeights K).law, P (criticalStage K (signedIn (dual K) G), signedIn (dual K) G) := by
  have h1 := N50_2Fin.crit_ae hK.1 h
  rw [← N48_1Fin.law_rev (by linarith [hK.1])] at h1
  have h2 := ae_of_ae_map (N48_1Fin.meas_revSigned K).aemeasurable h1
  rw [show Word.bare.field K = _ from (N36_2Fin.Fie.law_neg K).symm] at h2
  refine (ae_of_ae_map N34_5FinDsk.meas_neg.aemeasurable h2).mono fun G hG => ?_
  have e : reverseSigned K (-G) = signedIn (dual K) G := by rw [N48_1Fin.rev_exch, N48_1Fin.in_exch, neg_neg]
  beta_reduce at hG
  rwa [e] at hG

theorem Gp_good (hK : narrow K) : ∀ᵐ G ∂(plainHeights K).law, criticalStage K (signedIn (dual K) G) ∈ GoodSt := plain_ae hK (crit_good hK.1)

theorem Psw_maps {a : Stage} (ha : a ∈ GoodSt) : MapsTo (Psw y a) (closure half) (closure half) := by
  refine MapsTo.closure_of_continuousOn ?_ (Psw_cont ha)
  by_cases h0 : tsw y a = 0
  · have : Psw y a = id := ite_eq_left h0
    rw [this]; exact mapsTo_id _
  · rintro _ ⟨z, hz, rfl⟩
    have hc : Continuous a.toDrive.realDriver := ha.2.2.1.1.comp continuous_real_toNNReal
    have h1 : a.toDrive.realDriver 0 = 0 := by simpa [Drive.realDriver] using ha.2.2.2
    rw [Psw_pt ha h0 hz]
    exact ⟨_, Ji_map (QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull hc h1 (tsw y a).coe_nonneg (Ji_map hz)).1, rfl⟩

/-- **The arcs in a fixed disk.** -/
theorem len_fix (hK : narrow K) (hy : y ∈ H) (s : Side) {l : Lens} (hv : l.valid) (hi : InjOn l.project H) (z : ℂ) (hc : ContinuousOn (l.chartAt z) (closure half))
    {ι : Type} [Countable ι] {q : ℕ → ℂ} (hq : denseList ⊤ q) {w : ι → Window × Window} (hw : Basis (univ : Set ℂ) w) :
    ∀ᵐ G ∂(plainHeights K).law, ∀ h : PlaneField, G = l.unsigned (dual K) z h →
      Cvd (Gf K y s G) (l.chartAt z ∘ Gp K y G) (cds (dual K) s.θ q w h) := by
  have hk := dual_flow hK
  obtain ⟨V, -, C⟩ := N36_2Fin.lens_conf hv hi z
  obtain ⟨hHG, hHt, hHc, -⟩ := N43_1Fin.half_greenian
  have hne : (points V).Nonempty := by
    obtain ⟨x, hx⟩ := hHG.1
    exact ⟨_, C.bij.mapsTo hx⟩
  obtain ⟨en, hen⟩ := N43_1Fin.exists_enum_dense hq (le_top : V ≤ ⊤) hne
  have hB := C.pull_basis hw (subset_univ _)
  have f1 := N43_1Fin.ae_chart hk (N47_2Fin.Pie.planeVersion hk) C hHG hHt hHc le_rfl (N36_2Fin.plain_hrm K) s.θ hw (subset_univ _) (q := q) (e := en)
  have hbl : gffLaw hWin (plainHeights K).mean = (plainHeights K).law := rfl
  rw [hbl] at f1
  have f2 := plain_ae hK (sw_cvd hK hy s (C.pull_dense hq le_top hen) hB)
  filter_upwards [f1, f2, Gp_good hK] with G g1 g2 g3 h hG
  have hch := g1 ⊤ h le_top fun O hO1 hO2 => by
    rw [hG, N36_2Fin.uns_eq hk.1 hv hi h]
    exact N27_5FinHR.restrict_pull (subset_closure.trans hO2) C.fd C.bij.injOn (fun _ _ => mem_univ _) (continuousOn_const.mul C.acont) _
  rw [out_in] at g2
  have hmem : ∀ i : N47_2Fin.Pie.Ix (fun n => Function.invFunOn (prj l z) (points hWin) (q (en n))) (pullW (Function.invFunOn (prj l z) (points hWin)) w (points V)),
      q (en i.1.1) ∈ points (w i.1.2.1).1 := fun i => by
    have h4 := i.2
    have s1 : points (w i.1.2.1).1 ⊆ points V := (subset_closure.trans (hw.pair _).ins.2).trans (subset_closure.trans i.1.2.2)
    have h4' : Function.invFunOn (prj l z) (points hWin) (q (en i.1.1)) ∈ points (N43_1Fin.imW (Function.invFunOn (prj l z) (points hWin)) (w i.1.2.1).1) := h4
    rw [C.homeo.symm.points_imW s1] at h4'
    obtain ⟨v, hv, h5⟩ := h4'
    rwa [← C.gi (s1 hv) (hen.mem _) h5]
  have htr : ∀ i, (cds (dual K) s.θ (fun n => Function.invFunOn (prj l z) (points hWin) (q (en n)))
      (pullW (Function.invFunOn (prj l z) (points hWin)) w (points V)) G i).trace ⊆ half := fun i =>
    (hch.tr i.1.1 i.1.2 (hmem i)).trans (image_mono (hB.pair i.1.2).sub)
  refine (Cvd.push g2 (Xsw_sub _) (Psw_cont g3) (Psw_maps g3) hc fun i => (htr i).trans subset_closure).pre fun i =>
    ⟨⟨(en i.1.1, i.1.2.1), hmem i⟩, ?_⟩
  have e1 : (cds (dual K) s.θ (fun n => Function.invFunOn (prj l z) (points hWin) (q (en n)))
      (pullW (Function.invFunOn (prj l z) (points hWin)) w (points V)) G i).map (l.chartAt z) = cds (dual K) s.θ q w h ⟨(en i.1.1, i.1.2.1), hmem i⟩ := by
    refine Eq.trans (N17_2Chart.map_congr (htr i) ?_) (hch.eq i.1.1 i.1.2 (hmem i))
    rintro _ ⟨ζ, hζ, rfl⟩
    exact N34_5FinPrj.chartAt_pt hv z hζ
  rw [e1]
  exact subarc_of_prefix ⟨1, ⟨zero_le_one, le_rfl⟩, N1_1.part_zero_one _⟩

end IGBlueprint.Lib.N63_1Fin
