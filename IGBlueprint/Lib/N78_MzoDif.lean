import IGBlueprint.Lib.N78_MzgTop
import IGBlueprint.Lib.N78_MzoLoc

/-!
# Node 78.1, `cx_mass`: `FarStep`, the densities of the record and of one line

`ray_diff`: along a ray of the record the density of the record has the boundary values of the density of this ray alone. `path_same`: the same along `X`, in maps which avoid the record and `X`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mzo

open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Mva IGBlueprint.Lib.N78_Mxf IGBlueprint.Lib.N78_Mzg IGBlueprint.Lib.N78_Mzd
open IGBlueprint.Lib.N78_Mvc (OnWide)
open IGBlueprint.Lib.N78_Mct (SetRec setRec_trace)
open IGBlueprint.Lib.N78_Myr (text_rec rec_kern cut_open)

attribute [-instance] IGBlueprint.curveTopology

/-- **Along a ray of the record** the density of the record has the boundary values of the density of the ray. -/
theorem ray_diff {p : PairParameters} (hp : p.good) {j σ : Bool} {zm zh : ℂ} (hm : zm ∈ H) (hh : zh ∈ H) {Cn : HField → Curve} (hCn : Continued' p j σ zm zh Cn)
    {S : Stop} (hS : S.good) {g : Three × Curve → ℂ → ℝ} (hg : RecValued p j σ zm zh Cn S g) {z : ℂ} {θ : ℝ} (f : Three × Curve → Ray) (hf : Measurable f)
    (hfS : ∀ h, f (record p j σ zm zh Cn S h) = seedLine p.q (movingWord p j) z θ h)
    (hsub : ∀ y, (N62_2Fin.curveOf z (f y)).finiteTrace ⊆ cutSet zm zh y) {gL : Ray → ℂ → ℝ}
    (R₁ : Rec ((movingWord p j).field p.q) (seedLine p.q (movingWord p j) z θ) (fun γ => (N62_2Fin.curveOf z γ).finiteTrace) gL) :
    ∀ᵐ h ∂(movingWord p j).field p.q, ∀ φ a, IsChart (recSet zm zh (record p j σ zm zh Cn S h)) φ a → ∀ s t : ℝ, ContinuousOn φ (H ∪ bar s t) →
      (∀ x ∈ Ioo s t, φ (x : ℂ) ∈ (N62_2Fin.curveOf z (seedLine p.q (movingWord p j) z θ h)).finiteTrace) → ∀ x ∈ Ioo s t,
        Tendsto (fun u => g (record p j σ zm zh Cn S h) (φ u) - gL (seedLine p.q (movingWord p j) z θ h) (φ u)) (𝓝[H] (x : ℂ)) (𝓝 0) := by
  set w := movingWord p j with hw
  have hgff := N78_Mco.gff_word p.q w
  have hP : IsProbabilityMeasure (w.field p.q) := hgff.1
  have hmn := N43_5Fin.mean_word p.q w
  obtain ⟨L, hL, hLe, k₂⟩ := rec_kern N78_Mys.repStep hp hm hh hCn hS hg
  have hte := text_rec (S := S) (Cn := Cn) (j := j) (σ := σ) hp hm hh
  have k₁ := R₁.kern
  have hfL : ∀ᵐ h ∂w.field p.q, f (L h) = seedLine p.q w z θ h := by filter_upwards [hLe] with h a; rw [a]; exact hfS h
  have s₁ : readSigma (w.field p.q) (seedLine p.q w z θ) ≤ readSigma (w.field p.q) L := N26_1Fin.readSigma_mono hf hfL
  have odd₁ := N43_5Fin.oddStep (w.field p.q) (w.mean p.q) _ _ _ _ _ _ hmn hgff k₁ k₂ s₁ (by
    filter_upwards [R₁.thin, hfL] with h a b
    exact ⟨b ▸ hsub (L h), a.2⟩)
  filter_upwards [hLe, hte, hfL, odd₁, R₁.harm, R₁.int, hg.1.1, N78_Mys.repStep p hp j σ zm zh hm hh Cn hCn S hS g hg] with h a b c o₁ f₂ f₃ f₅ f₆
  have hset : cutSet zm zh (L h) = recSet zm zh (record p j σ zm zh Cn S h) := by rw [a, ← b.2.1]
  have hTr : regular hWin (g (L h)) = regular hWin (g (record p j σ zm zh Cn S h)) := by rw [a]
  have hs : (N62_2Fin.curveOf z (seedLine p.q w z θ h)).finiteTrace ⊆ recSet zm zh (record p j σ zm zh Cn S h) := by rw [← hset, ← c]; exact hsub _
  simp only [hset, hTr] at o₁
  have hRo : IsOpen (H \ recSet zm zh (record p j σ zm zh Cn S h)) := by rw [← hset]; exact cut_open zm zh _
  intro φ α hch s t hc hrun x hx
  obtain ⟨z₀, hz₀, hd, hi, him, la⟩ := hch
  have hφR : MapsTo φ H (H \ recSet zm zh (record p j σ zm zh Cn S h)) := fun u hu => connectedComponentIn_subset _ _ (him ▸ mem_image_of_mem φ hu)
  have hmp : N78_Mvq.Mp φ s t := ⟨hd, hi, hc⟩
  exact N78_Myy.bank_lim hmp hRo (sdiff_subset_sdiff_right hs) sdiff_subset (fun u hu => ⟨(hφR hu).1, fun h' => (hφR hu).2 (hs h')⟩) (fun y hy h' => h'.2 (hrun y hy)) hx
    (by filter_upwards [self_mem_nhdsWithin] with u hu using hφR hu) f₂ f₅ (fun φ _ => N25_2.regular_apply f₃ φ) (fun φ _ => f₆ φ) o₁

/-- **Along `X`** the density of the record has the boundary values of the density of `X`. -/
theorem path_same {p : PairParameters} (hp : p.good) {j σ : Bool} {zm zh : ℂ} (hm : zm ∈ H) (hh : zh ∈ H) {Cn : HField → Curve} (hCn : Continued' p j σ zm zh Cn)
    {S : Stop} (hS : S.good) {g : Three × Curve → ℂ → ℝ} (hg : RecValued p j σ zm zh Cn S g) {gX : Curve → ℂ → ℝ}
    (R₀ : Rec ((movingWord p j).field p.q) (graphPath p.q (movingWord p j)) Curve.finiteTrace gX) :
    ∀ᵐ h ∂(movingWord p j).field p.q, N78_Myu.Joined (graphPath p.q (movingWord p j) h) (seedCurve p.q (movingWord p j) zm 0 h) →
      IsOpen (H \ recSet zm zh (record p j σ zm zh Cn S h)) ∧
      SameAt (H \ (recSet zm zh (record p j σ zm zh Cn S h) ∪ (graphPath p.q (movingWord p j) h).finiteTrace)) (recSet zm zh (record p j σ zm zh Cn S h))
        (graphPath p.q (movingWord p j) h).finiteTrace (g (record p j σ zm zh Cn S h)) (gX (graphPath p.q (movingWord p j) h)) := by
  set w := movingWord p j with hw
  have hq := hp.1
  have hl : w.legal := N78_Moc.moving_legal hp j
  have hrd : w.ready := N78_Mst.moving_ready p hp j
  have hgff := N78_Mco.gff_word p.q w
  have hP : IsProbabilityMeasure (w.field p.q) := hgff.1
  have hmn := N43_5Fin.mean_word p.q w
  obtain ⟨L, hL, hLe, k₂⟩ := rec_kern N78_Mys.repStep hp hm hh hCn hS hg
  have hte := text_rec (S := S) (Cn := Cn) (j := j) (σ := σ) hp hm hh
  have k₁ := R₀.kern
  obtain ⟨M, hM, k⟩ := N43_5Fin.joinStep (w.field p.q) (w.mean p.q) _ _ _ _ _ _ hmn hgff k₂ k₁
  have s₂ : readSigma (w.field p.q) L ≤ readSigma (w.field p.q) fun h => ((L h, graphPath p.q w h), M h) :=
    N26_1Fin.readSigma_mono (f := fun y => y.1.1) (measurable_fst.comp measurable_fst) (ae_of_all _ fun _ => rfl)
  have s₁ : readSigma (w.field p.q) (graphPath p.q w) ≤ readSigma (w.field p.q) fun h => ((L h, graphPath p.q w h), M h) :=
    N26_1Fin.readSigma_mono (f := fun y => y.1.2) (measurable_snd.comp measurable_fst) (ae_of_all _ fun _ => rfl)
  have odd₁ := N43_5Fin.oddStep (w.field p.q) (w.mean p.q) _ _ _ _ _ M hmn hgff k₁ k s₁ (R₀.thin.mono fun h a => ⟨subset_union_right, a.2⟩)
  let B : Set (Three × Curve) := {y | (y.1.2.1.trace ∩ (N62_2Fin.curveOf zm y.1.1).trace).Nonempty}
  have hB : MeasurableSet B := N78_Mxu.meet_meas (SetRec.comp setRec_trace (measurable_fst.comp (measurable_snd.comp measurable_fst)))
    (SetRec.comp setRec_trace ((N62_2Fin.measurable_curveOf zm).comp (measurable_fst.comp measurable_fst)))
  have hA : MeasurableSet[readSigma (w.field p.q) L] (L ⁻¹' B) := N42_1Fin.observed_le_readSigma hL _ ⟨B, hB, rfl⟩
  have eL := N78_Mco.seedCurve_eq (w := w) (θ := 0) hq hm
  have endL := N78_Mys.ae_seed (θ := 0) (w := w) hq hm
  have endH := N78_Mys.ae_seed (θ := turn p j σ) (w := w) hq hh
  have hatt : ∀ᵐ h ∂w.field p.q, h ∈ L ⁻¹' B → IsConnected ((pt '' (H \ cutSet zm zh (L h)))ᶜ) := by
    filter_upwards [hLe, hte, eL, endL, endH] with h a b c d e hhB
    have h1 : ((L h).1.2.1.trace ∩ (N62_2Fin.curveOf zm (L h).1.1).trace).Nonempty := hhB
    rw [a] at h1 ⊢
    rw [← b.2.1]
    refine attached_rec d.2 e.2 ?_ ?_
    · have c' : N62_2Fin.curveOf zm (record p j σ zm zh Cn S h).1.1 = Ray.limitPath hWin zm (record p j σ zm zh Cn S h).1.1 := c
      rwa [c'] at h1
    · show ((S.head (graphPath p.q w h)).through _).start = pt 0
      rw [N78_Mct.start_through, N78_Myr.head_rule b.2.2.2, N78_Mxu.prefix_start (N78_Mxu.head_prefix (N78_Myr.rule_valid hS) _), b.2.2.2]
  have odd₂ := odd_on (w.field p.q) (w.mean p.q) _ _ _ _ _ M hgff k₂ k s₂ (ae_of_all _ fun h => subset_union_left) hA hatt
  filter_upwards [hLe, hte, eL, odd₁, odd₂, k.harm, R₀.harm, R₀.int, hg.1.1, N78_Mys.repStep p hp j σ zm zh hm hh Cn hCn S hS g hg, N79_1PosSta.ae_graph hq hrd, hCn.2.1]
    with h a b c o₁ o₂ f₁ f₂ f₃ f₅ f₆ v hmer hJ
  have hhB : h ∈ L ⁻¹' B := by
    show ((L h).1.2.1.trace ∩ (N62_2Fin.curveOf zm (L h).1.1).trace).Nonempty
    rw [a]
    have c' : N62_2Fin.curveOf zm (record p j σ zm zh Cn S h).1.1 = seedCurve p.q w zm 0 h := c
    rw [c']
    exact cont_meets v.1 hJ hmer
  have o₂' := o₂ hhB
  have hset : cutSet zm zh (L h) = recSet zm zh (record p j σ zm zh Cn S h) := by rw [a, ← b.2.1]
  have hTr : regular hWin (g (L h)) = regular hWin (g (record p j σ zm zh Cn S h)) := by rw [a]
  simp only [hset, hTr] at o₁ o₂' f₁
  have hRo : IsOpen (H \ recSet zm zh (record p j σ zm zh Cn S h)) := by rw [← hset]; exact cut_open zm zh _
  have hSo : IsOpen (H \ (graphPath p.q w h).finiteTrace) := QuantumZipper.isOpen_H.sdiff (ChartChoice.isClosed_finiteTrace _)
  exact ⟨hRo, same_at hRo hSo f₅ f₂ (fun φ _ => f₆ φ) (fun φ _ => N25_2.regular_apply f₃ φ) f₁ o₂' o₁⟩

end IGBlueprint.Lib.N78_Mzo
