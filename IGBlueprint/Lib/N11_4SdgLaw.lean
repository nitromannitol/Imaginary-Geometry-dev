import IGBlueprint.Lib.N11_4SdgCut
import IGBlueprint.Lib.N11_4SdjRec
import IGBlueprint.Lib.N11_4Rdm2Msr
import IGBlueprint.Lib.N11_4SdpKer
import IGBlueprint.Lib.N11_4RdjRoot

/-! # Node 11.4, the walk side: the law of the rest of a walk

`law_part`: from the Markov property at the gate (for the whole walk) follows the law of the rest given the pieces, on the event `Mid`. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sdg
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdn IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda
open IGBlueprint.Lib.N11_4Sdj IGBlueprint.Lib.N11_4Rdd2 IGBlueprint.Lib.N11_4Rdm2
open Strand (Based)

variable {A : Scheme} {Φ : Strand A}

/-- The path up to the gate, and the rest. -/
def thr (Φ : Strand A) (c : Curve) : Curve := c.through (gt Φ)
def aft (Φ : Strand A) (c : Curve) : Curve := c.after (c.through (gt Φ))
/-- The pieces before the gate. -/
def prs (Φ : Strand A) (c : Curve) : (Curve × Curve) × Curve := (Φ.front c, Φ.arc c)

theorem gt_closed (G : Geo Φ) (hg : Φ.V Φ.b = gt Φ) : IsClosed (gt Φ) := hg ▸ G.V_closed _
theorem meas_thr (h : IsClosed (gt Φ)) : Measurable (thr Φ) := N37_3.measurable_through h
theorem meas_aft (h : IsClosed (gt Φ)) : Measurable (aft Φ) := meas_rest measurable_id h
theorem meas_prs (G : Geo Φ) : Measurable (prs Φ) := ((meas_cross G).prodMk (meas_out G)).prodMk (meas_arc G)
theorem meas_way : Measurable fun z : (Curve × Curve) × Curve => way z.1 z.2 :=
  CurveMeas.measurable_join.comp ((CurveMeas.measurable_join.comp (measurable_fst.snd.prodMk measurable_fst.fst)).prodMk measurable_snd)
theorem meas_hit (h : IsClosed (gt Φ)) : MeasurableSet (Hit Φ) := (meas_finish h).preimage (meas_thr h)

/-- **The law of the rest given the pieces.** -/
theorem law_part (G : Geo Φ) (hg : Φ.V Φ.b = gt Φ) (hh : ht Φ = Φ.h Φ.b) (he : Φ.J₁.e = Φ.b) (hb : Boxed Φ.i Φ.b Φ.u) {x y : Curve}
    (aS : Ana {c | Φ.Mid y c}) (off : ∀ᵐ c ∂Φ.run x y, Φ.Mid y c → Disjoint (Φ.path c).trace (Φ.V Φ.b))
    {K' : Kernel Curve Curve} [IsFiniteKernel K'] {K'' : Kernel ((Curve × Curve) × Curve) Curve} [IsFiniteKernel K'']
    (hK : ∀ z, K'' z = K' (way z.1 z.2))
    (H : ((Φ.run x y).restrict (Hit Φ ∩ Fol Φ)).map (fun c => (thr Φ c, aft Φ c)) = (((Φ.run x y).restrict (Hit Φ)).map (thr Φ)) ⊗ₘ K') :
    Φ.law₂ x y = Φ.law₁ x y ⊗ₘ K'' := by
  have hc := gt_closed G hg
  have mt := meas_thr hc
  have ma := meas_aft hc
  have mp := meas_prs G
  have mH := meas_hit hc
  set μ := Φ.run x y with hμ
  set N := (μ.restrict (Hit Φ)).map (thr Φ) with hN
  obtain ⟨S, mS, eS⟩ := (ana_null aS N).exists_measurable_superset_ae_eq.imp fun _ h => h.2
  set M := thr Φ ⁻¹' S ∩ Hit Φ with hM
  have mM : MeasurableSet M := (mt mS).inter mH
  have k1 : ∀ᵐ c ∂μ, c ∈ Hit Φ → (thr Φ c ∈ S ↔ Φ.Mid y (thr Φ c)) := by
    refine (ae_restrict_iff' mH).1 ?_
    exact ae_of_ae_map mt.aemeasurable (eS.mono fun c h => Iff.of_eq h)
  have k2 : ({c | Φ.Mid y c} : Set Curve) =ᵐ[μ] M := by
    filter_upwards [k1, off] with c h1 h2
    refine propext ⟨fun h => ?_, fun h => (thr_mid G hg h.2 ((h1 h.2).1 h.1)).1⟩
    obtain ⟨a1, -, -, a4⟩ := cut_mid G hg h (h2 h)
    exact ⟨(h1 a1).2 a4, a1⟩
  have k3 : ({c | Φ.Arr y c} : Set Curve) =ᵐ[μ] (M ∩ Fol Φ : Set Curve) := by
    filter_upwards [k1, k2] with c h1 h2
    have h2 : Φ.Mid y c ↔ c ∈ M := Iff.of_eq h2
    refine propext ((arr_iff he hh hb).trans ⟨fun h => ?_, fun h => ?_⟩)
    · have h3 := h2.1 h.1
      have h4 := (thr_mid G hg h3.2 ((h1 h3.2).1 h3.1)).2.2.2.2
      exact ⟨h3, show Φ.F₁.F.outer.follows (zoomEnd _ _ (c.after (c.through (gt Φ)))) by rw [h4]; exact h.2⟩
    · have h4 := (thr_mid G hg h.1.2 ((h1 h.1.2).1 h.1.1)).2.2.2.2
      have h5 : Φ.F₁.F.outer.follows (zoomEnd Φ.J₁.e (ht Φ) (c.after (c.through (gt Φ)))) := h.2
      rw [h4] at h5
      exact ⟨h2.2 h.1, h5⟩
  have k4 : ∀ᵐ c ∂μ.restrict M, prs Φ c = prs Φ (thr Φ c) ∧ thr Φ c = way (prs Φ c).1 (prs Φ c).2 ∧ Φ.tail c = aft Φ c := by
    refine (ae_restrict_iff' mM).2 (k1.mono fun c h1 h => ?_)
    obtain ⟨-, a2, a3, a4, a5⟩ := thr_mid G hg h.2 ((h1 h.2).1 h.1)
    exact ⟨Prod.ext a2.symm a3.symm, a4, a5.symm⟩
  have e1 : N.restrict S = (μ.restrict M).map (thr Φ) := by
    rw [hN, Measure.restrict_map mt mS, Measure.restrict_restrict (mt mS)]
  have l1 : Φ.law₁ x y = (N.restrict S).map (prs Φ) := by
    rw [e1, Measure.map_map mp mt]
    show (μ.restrict {c | Φ.Mid y c}).map (prs Φ) = _
    rw [Measure.restrict_congr_set k2]
    exact Measure.map_congr (k4.mono fun c h => h.1)
  have mg : Measurable fun c => (thr Φ c, aft Φ c) := mt.prodMk ma
  have l2 : Φ.law₂ x y = (N.restrict S ⊗ₘ K').map (Prod.map (prs Φ) id) := by
    have e2 : N.restrict S ⊗ₘ K' = (μ.restrict (M ∩ Fol Φ)).map fun c => (thr Φ c, aft Φ c) := by
      rw [IGBlueprint.Lib.N11_4Protected.compProd_restrict_fst _ _ mS, ← H, Measure.restrict_map mg (mS.prod .univ), Measure.restrict_restrict (mg (mS.prod .univ))]
      congr 2
      ext c
      simp only [hM, mem_inter_iff, mem_preimage, mem_prod, mem_univ, and_true, and_assoc]
    rw [e2, Measure.map_map (mp.prodMap measurable_id) mg]
    show (μ.restrict {c | Φ.Arr y c}).map Φ.pieces = _
    rw [Measure.restrict_congr_set k3]
    refine Measure.map_congr ((ae_restrict_of_ae_restrict_of_subset inter_subset_left k4).mono fun c h => ?_)
    exact Prod.ext h.1 h.2.2
  have e3 : N.restrict S ⊗ₘ K' = N.restrict S ⊗ₘ (K''.comap (prs Φ) mp) := by
    refine Measure.compProd_congr ?_
    have h : ∀ᵐ P ∂N.restrict S, P = way (prs Φ P).1 (prs Φ P).2 := by
      rw [e1]
      refine (ae_map_iff mt.aemeasurable (measurableSet_eq_fun measurable_id (meas_way.comp mp))).2 (k4.mono fun c h => ?_)
      show thr Φ c = way (prs Φ (thr Φ c)).1 (prs Φ (thr Φ c)).2
      rw [← h.1]; exact h.2.1
    refine h.mono fun P hP => ?_
    show K' P = K'' (prs Φ P)
    rw [hK, ← hP]
  rw [l2, l1, e3]
  exact (N11_4Sdp.prod_push _ _ _ mp measurable_id fun q => by rw [Measure.map_id]; rfl).symm

end IGBlueprint.Lib.N11_4Sdg
