import IGBlueprint.Arrivals
import IGBlueprint.Capacity
import IGBlueprint.Lib.N27_3_TrialMerge
import IGBlueprint.Lib.N27_3_ReadLabels
import IGBlueprint.Lib.N27_3_PairEvent

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

/-- Short helper pieces, given a countable cover of the receiver's cursors and
the extension of a matched pair up to the end of the interval. -/
theorem helpers {k : ℝ} (ht : ShrinkingTrials k) (pair :
    ∀ {Ω : Type} [MeasurableSpace Ω] (b : Background) (P : Measure Ω)
      (z : Fin 2 → ℂ) (θ : Fin 2 → ℝ) (h : Ω → Fld b.U) (γ : Ω → Fin 2 → Ray),
      OrdinaryFamily b k P z θ h γ →
      ∀ᵐ x ∂P, let a := fun i => Passage.ray b.U (z i) (γ x i) k (θ i);
        (∀ T s t, (a 0).firstAt (a 1) T s t → (a 0).rule (a 1) k s t) ∧
        ∀ s t, (a 0).freshAt (a 1) s t → (a 0).matchedIn (a 1) k s t →
          (a 0).matchedOut (a 1) k s t)
    {Ω : Type} [MeasurableSpace Ω] (b : Background) (P : Measure Ω)
    (z : ℕ → ℂ) (θ : ℝ) (h : Ω → Fld b.U) (γ : Ω → ℕ → Ray)
    (hf : OrdinaryFamily b k P z (fun _ => θ) h γ)
    (hd : denseList b.U (fun i : ℕ => z (i+1)))
    (hb :
    ∃ (T : ℕ → Ω → ℝ) (s : ℕ → ℝ) (K : ℕ → ℝ × Ray → Set ℂ) (p : ℕ → ℝ × Ray → ℂ),
    let R := fun j => Ray.markedRecord (around b.U (z 0)) (fun x => γ x 0) (T j)
    (∀ j, Ray.individual (around b.U (z 0)) P (fun x => γ x 0) (T j)) ∧
    (∀ j, AEMeasurable (R j) P) ∧ (∀ j x, IsClosed (K j x)) ∧
    (∀ j A, IsCompact A → MeasurableSet {x | A ⊆ (K j x)ᶜ}) ∧ (∀ j, Measurable (p j)) ∧
    ∀ᵐ x ∂P, let a := Passage.ray b.U (z 0) (γ x 0) k θ;
      ∀ r u v, r < u → u < v → (r < v ∧ Icc r v ⊆ a.I ∧ ∀ y ∈ Icc r v, a.fresh y) →
        ∀ O ∈ 𝓝 (a.pos r), ∃ j,
          K j (R j x) = a.earlier (T j x) ∧ p j (R j x) = a.pos (s j) ∧
          s j ∈ Ioo r u ∧ s j < T j x ∧ v ≤ T j x ∧
          a.isolatedIn (a.I ∩ Iic (T j x)) (s j) ∧
          a.pos (s j) ∈ points b.U ∧ a.pos (s j) ≠ z 0 ∧ O ∈ 𝓝 (a.pos (s j)) ∧
          (∃ F : Flattening, F.straight a (s j)) ∧
          a.earlier v ⊆ insert (z 0) (a.pos '' (a.I ∩ Iic v)))
    (he :
    ∀ᵐ x ∂P, let a := fun i => Passage.ray b.U (z i) (γ x i) k θ;
      ∀ m : ℕ, m ≠ 0 → ∀ s t v, (s < v ∧ Icc s v ⊆ (a 0).I ∧ ∀ y ∈ Icc s v, (a 0).fresh y) → t ∈ (a m).I →
      (a m).fresh t → (a 0).pos s = (a m).pos t →
      Disjoint ((a m).pos '' ((a m).I ∩ Iio t)) ((a 0).earlier v) →
      (a 0).matchedOut (a m) k s t →
      (∀ u w, (a 0).freshAt (a m) u w → (a 0).matchedIn (a m) k u w →
        (a 0).matchedOut (a m) k u w) →
      ∃ w ∈ (a m).I, t < w ∧ (a 0).agreesOn (a m) k s v t w ∧ (t < w ∧ Icc t w ⊆ (a m).I ∧ ∀ y ∈ Icc t w, (a m).fresh y)) :
    ∀ᵐ x ∂P, let a := fun i => Passage.ray b.U (z i) (γ x i) k θ;
      ∀ r u v, r < u → u < v → (r < v ∧ Icc r v ⊆ (a 0).I ∧ ∀ y ∈ Icc r v, (a 0).fresh y) →
        ∀ O ∈ 𝓝 ((a 0).pos r), ∃ i : ℕ, i ≠ 0 ∧
        ∃ s ∈ Ioo r u, ∃ t ∈ (a i).I, ∃ w ∈ (a i).I, t < w ∧ (a i).earlier t ⊆ O ∧
          (a 0).agreesOn (a i) k s v t w ∧ (t < w ∧ Icc t w ⊆ (a i).I ∧ ∀ y ∈ Icc t w, (a i).fresh y) ∧
          Disjoint ((a i).pos '' ((a i).I ∩ Iio t)) ((a 0).earlier v) := by
  obtain ⟨T, s, K, p, hT, hRm, hKc, hKu, hpm, hcov⟩ := hb
  have hread := fun j : ℕ =>
    read_labels (hRm j) (hKc j) (hKu j) (hpm j) (z := z) (U := b.U) hd (s j)
  choose i hrec hfind using hread
  have hpair := all_pairs pair hf
  have hr : ∀ᵐ x ∂P, let a := fun m => Passage.ray b.U (z m) (γ x m) k θ;
      ∀ m : ℕ, m ≠ 0 → ∀ T s t, (a 0).firstAt (a m) T s t → (a 0).rule (a m) k s t := by
    filter_upwards [hpair] with x hx
    intro a m hm
    exact (hx m hm).1
  have hm := merge_label (ι := ℕ × (ℕ × ℕ)) ht hf (fun q => T q.1) (fun q _ => s q.1)
    (fun q => i q.1 q.2) (fun q => hT q.1) (fun q => hrec q.1 q.2) hr
  filter_upwards [hm, hpair, hcov, he] with x hxm hxp hxc hxe
  intro a r u v hru huv hfresh O hO
  obtain ⟨j, hK, hp, hsru, hsT, hvT, hiso, hmem, hne, hOs, hF, hc⟩ :=
    hxc r u v hru huv hfresh O hO
  obtain ⟨l, hinj, hnz, happ⟩ := hfind j x _ _ hK hp hiso hsT hmem hF
  obtain ⟨m, hm0, q, hq, t, htI, hfr, hpos, hsub, hdis, hout⟩ :=
    hxm (j, l) .left hsT hiso hne hinj hnz happ r u v hsru hvT hc O hOs
  have hqv : q < v := hq.2.trans huv
  have hsubI : Icc q v ⊆ Icc r v := Icc_subset_Icc_left hq.1.le
  have hfq : q < v ∧ Icc q v ⊆ (a 0).I ∧ ∀ y ∈ Icc q v, (a 0).fresh y :=
    ⟨hqv, hsubI.trans hfresh.2.1, fun y hy => hfresh.2.2 y (hsubI hy)⟩
  obtain ⟨w, hwI, htw, hag, hfw⟩ :=
    hxe m hm0 q t v hfq htI hfr hpos hdis hout (hxp m hm0).2
  exact ⟨m, hm0, q, hq, t, htI, w, hwI, htw, hsub, hag, hfw, hdis⟩

end IGBlueprint.Lib.N27_3
