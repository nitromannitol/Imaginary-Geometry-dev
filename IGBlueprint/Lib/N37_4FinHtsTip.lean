import IGBlueprint.Lib.N37_4FinHtsLaw
import IGBlueprint.Lib.N37_4FinHtsGro
import IGBlueprint.Lib.N37_4FinHtsEnd
import IGBlueprint.Lib.N37_4FinHtsMat
import IGBlueprint.Lib.N37_4FinTipKer

/-!
# Node 37.4: the heights in the views at the tip

`tipHeights : TipHeights`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N25_6Fin IGBlueprint.Lib.N62_7Fin IGBlueprint.Lib.N22_1Fin
open IGBlueprint.Lib.N28_2Fin (Fine)

variable {p : Seed} {U C : Window} {q : Ray} {T : ℝ} {e : PlaneRay}

theorem StgVal.mono {s : ℝ} {W W' : Set ℂ} {u : ℂ → ℝ} (h : StgVal p e s W u) (hW : W' ⊆ W) : StgVal p e s W' u := fun θ ρ hρ hm =>
  h θ ρ hρ (hm.mono_right hW)

/-- **The heights for one sample.** -/
theorem heights_one (hp : p.good) (hk : flowing p.q) {φ : ℝ} (h : Fine U q) (hT : T ∈ Ray.inFace U q C) (hf : atFreeTip C (Bt U C q T))
    (h0 : (0 : ℂ) ∉ points C) (me : Mate U q T e) {M : Fld C} (hH : HarmonicDist M (points (Rm C (Bt U C q T))))
    (hv : ∀ s : ℚ, (s : ℝ) < T → (∀ u < (s : ℝ), e.η u ≠ e.η s) → StgVal p e s (points (Rm C (Bt U C q T))) fun z => hvalue M z + φ * p.σ)
    (hg : ∀ L ⊆ points C, IsCompact L → logBound (hvalue M) L (Bt U C q T).finiteTrace) {v : SlitView}
    (ht : v.atTip (Rm C (Bt U C q T)) (Bt U C q T)) : ∃ (L : ℂ → ℂ) (α : ℂ → ℝ), bankHeights v p φ 0 0 L α M := by
  have V := tipBk_of h me hT hf ht
  obtain ⟨s₀, t₀, La⟩ := V.ln.last T
  have hext := view_ext p V.ln V.fresh ht.1 V.tip (room_off h me hT h0 ht.1)
  refine tip_heights hp hk V La ht.1 (rm_le C _) hext (N30_2Fin.HD.mono hH ht.1.1)
    (fun s hs ha => (hv s hs (La.fresh V.ln hs.le ha)).mono ht.1.1) ?_ (K := (Bt U C q T).finiteTrace) ?_ hg
  · rw [← me.eta h le_rfl]; exact (mem_inFace.1 hT).2
  · refine disjoint_left.2 fun z hz hzc => ?_
    have h1 : z ∈ points (Rm C (Bt U C q T)) := ht.1.1 hz
    rw [points_rm] at h1
    exact h1.2 hzc

/-- **The facts on the second ray.** -/
theorem second_facts {θ : Fin 2 → ℝ} {m : ℂ → ℝ} {Q : Measure (Spc U)} (hd : (can U p θ).valid Q m) :
    ∃ m' : ℂ → ℝ, properData U m' ∧ ∀ᵐ z ∂Q, StgN p U m' (z.2.1, moveField U 0 (θ 1 * p.σ) z.2.2) ∧ N27_6Fin.Plane U z.2.1 := by
  obtain ⟨hp, hk, hu, -, -, -, -, -, -, hs, -⟩ := id hd
  have hUt := N37_2Fin.ne_top hd
  obtain ⟨hz, -, hs⟩ := hs 1
  have hs' : HasLawOn Q (fun z : Spc U => (z.2.1, moveField (around U 0) 0 (θ 1 * p.σ) z.2.2))
      (maximal p (around U 0) fun w => m (w + 0) + θ 1 * p.σ) := Eq.mp (ite_eq_right (c := U = ⊤) hUt) hs
  have hu' := N30_2Around.properData_around (θ 1 * p.σ) hu.1 hUt hu.2.1 hu.2.2.2.2 hz
  rw [N25_6Fin.around_zero] at hs' hu'
  refine ⟨_, hu', ?_⟩
  have h1 : ∀ᵐ x ∂maximal p U fun w => m (w + 0) + θ 1 * p.σ, StgN p U (fun w => m (w + 0) + θ 1 * p.σ) x := N27_6Fin.stage_nice hp hk.2 hu'
  have h2 := ae_of_ae_map measurable_fst.aemeasurable (N27_6Fin.planes p U _ hp hk.2 hu')
  rw [← hs'.2] at h1 h2
  exact (ae_of_ae_map hs'.1 h1).and (ae_of_ae_map hs'.1 h2)

/-- **`TipHeights`.** -/
theorem tipHeights : TipHeights := by
  unfold TipHeights TipFib
  refine @AeLaw.of_can _ ?_
  intro p U θ m Q hstd hd K hK
  have hQ := isProb hd
  have hp : p.good := hd.1
  have hk : flowing p.q := hd.2.1
  have hF : ∀ᵐ z ∂Q, _ := ae_of_ae_map measurable_fst.aemeasurable (ae_fibre faceStep passStep measStep fieldStep (localStep passStep) hd hK)
  have hL : ∀ᵐ z ∂Q, _ := ae_of_ae_map measurable_fst.aemeasurable (fieldStep (can U p θ) m Q hd K hK)
  obtain ⟨m', hu', hst⟩ := second_facts hd
  filter_upwards [ae_fib' hd hK, hF, hL, fibre_can hK (R := fun z => StgN p U m' (z.2.1, moveField U 0 (θ 1 * p.σ) z.2.2) ∧ N27_6Fin.Plane U z.2.1) hst,
    fibre_can hK (R := fun z => ∀ T ∈ Alive U z.2.1, ∃ e, Mate U z.2.1 T e) (ae_mates (can U p θ) m Q hd)] with z h hf hfl hst hmt
  obtain ⟨D₀, G, F⟩ := hf
  intro d hdv hni h0 S hS K' hK'
  have hC : Face U z.1 d.C := hdv.1
  have hr : ∀ C, Face U z.1 C → Measurable fun h : Fld U => restrictField C h := fun C hC => N2_3R.measurable_restrictField hC.le
  obtain ⟨M₀, hM₀⟩ := hfl.1 d.C hC
  obtain ⟨i, hok⟩ := ae_tok h F
  have hlaw : arrival d.C (K z.1) = (K z.1).map (zOf G d.C) := F.law hr hC h0
  have h0C : (0 : ℂ) ∉ points d.C := fun h1 => by
    obtain ⟨w, hw, h5⟩ := id hC
    rw [h5] at h1
    exact (connectedComponentIn_subset _ _ h1).2 h.org
  have hval := tip_vals h F hr hC hS hu' h0C (hlaw ▸ hK') (hst.mono fun y hy => hy.1) (hst.mono fun y hy => hy.2)
  have hone := tip_transfer h F hr hC h0 hS (R := fun c => ∀ M : Fld d.C, MeanAt d.C c (K' c) M →
      (∀ L ⊆ points d.C, IsCompact L → logBound (hvalue M) L c.finiteTrace) → ∀ v : SlitView, v.atTip (Rm d.C c) c →
        ∃ (L : ℂ → ℂ) (α : ℂ → ℝ), bankHeights v p (θ 1) 0 0 L α M) (by
    filter_upwards [hok, hval, hmt] with y hy h1 h2 hE M hM hg v hv
    have hT := Tt_hit hy.gd.fine hS hE
    obtain ⟨e, me⟩ := h2 _ hT.1.1
    have h3 := h1 hE M hM
    rw [hy.tip_eq hC hS hE] at hM hg hv
    exact heights_one hp hk hy.gd.fine hT.1 hT.2.2.2 h0C me (by rw [points_rm]; rw [← points_rm]; exact hM.2) (fun s hs hf => h3 s hs e me hf) hg hv)
  filter_upwards [hone, tip_grow h F hr hC h0 hS hM₀ hK'] with c h1 h2 M hM v hv
  exact h1 M hM (h2 M hM) v hv

end IGBlueprint.Lib.N37_4Fin
