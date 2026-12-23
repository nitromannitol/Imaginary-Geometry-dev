import IGBlueprint.Lib.N7_4FinPC
import IGBlueprint.Lib.N3_2FullBranch
import IGBlueprint.Lib.N14_1Pocket

/-!
# Node 7.4: one order of exposure for constant words

`one_order`: a conditional law which reads the second line in the pockets of the first one, for constant
words with a first line that misses the side of the second, is the law of a chord mapped by the chart
of the only pocket on this side.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N7_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_2Fin
open IGBlueprint.Lib.N7_3Fin (Emb Side1 sign_opp sign_ne)

variable {k : ℝ} {s : Side} {w : Word}

/-- **Almost every chord of a legal word above the threshold on `s` is good.** -/
theorem ae_gd (hk : ordinary k) (hw : w.legal) (h : ∀ r, 0 ≤ r → avoid k ≤ w.cum s r) :
    ∀ᵐ c ∂chordal k w, N5_3Fin.Good c ∧ Line c ∧ c ∈ Gd s := by
  filter_upwards [N5_3Fin.legal_good hk hw, ae_line' hk (N5_2.ready_of_legal hw),
    N14_1.ae_avoid_full_of_threshold hk hw s h] with c h1 h2 h3
  refine ⟨h1, h2, h1.2.2.1, h1.1, disjoint_left.2 ?_⟩
  rintro _ hp ⟨x, hx, rfl⟩
  exact disjoint_left.1 h3 hp hx

/-- A path pasted in the only pocket is the image of its branch. -/
theorem pasted_eq {c y : Curve} {q : Pocket} (hq : Side1 s.opp c q) (hy : Pasted c y s) :
    (q.branch y).map q.chart = y := by
  have h0 : c.run 0 = pt 0 := hq.walk.start
  have h1 : c.run 1 = pole := hq.fin
  have hoff : Disjoint c.realTrace q.side.ray := by
    have := hq.off
    rwa [← hq.side] at this
  exact N14_1.map_branch hq.chord (N14_1.first_last hq.simple h0 h1 hq.chord hoff) h0 h1 hy.2.1
    hy.1.1 hy.1.2.1 (hy.2.2.2.1 q hq.chord (pk_side hq))

/-- **One order of exposure.** -/
theorem one_order (hk : ordinary k) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Ω → Curve} {G : Ω → Curve × HField} {σ : Side} {u v : Word} {t b : ℝ} (hu : u.legal)
    (hur : Raywise u) (hF : P.map F = chordal k u) (hvr : Raywise v)
    (hc : v.cum σ 0 = u.cum σ 0 + σ.sign * (t / lam k)) (hb : b = -2 - σ.sign * (t / lam k)) (hb2 : -2 < b)
    (hv2 : -2 < v.cum σ 0) (hav : avoid k ≤ u.cum σ 0) (h : Conditional P F G (ReadsSecond k σ v b)) :
    ∃ K : Kernel Curve Curve, IsMarkovKernel K ∧
      P.map (fun ω => (F ω, (G ω).1)) = chordal k u ⊗ₘ K ∧
      ∀ᵐ c ∂chordal k u, N5_3Fin.Good c ∧ Line c ∧ c ∈ Gd σ ∧
        (wdOf k (fun y => (pk σ c).pocketHeights u k y + t) 0).legal ∧
        K c = (chordal k (wdOf k (fun y => (pk σ c).pocketHeights u k y + t) 0)).map
          fun A => A.map (pk σ c).chart := by
  obtain ⟨K₀, hG, hae⟩ := h
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have : Nonempty HField := ⟨0⟩
  obtain ⟨K₁, hM, hK₁⟩ := N7_3Fin.exists_kernel_of_given hG
  have hpF : IsProbabilityMeasure (P.map F) := (Measure.isProbabilityMeasure_map_iff hG.1).2 inferInstance
  have hK : IsMarkovKernel (K₁.map Prod.fst) := Kernel.IsMarkovKernel.map _ measurable_fst
  have hG1 : AEMeasurable (fun ω => (G ω).1) P := measurable_fst.comp_aemeasurable hG.2.1
  refine ⟨K₁.map Prod.fst, hK, ?_, ?_⟩
  · rw [← hF]
    refine Measure.ext_prod fun {A B} hA hB => ?_
    rw [Measure.map_apply_of_aemeasurable (hG.1.prodMk hG1) (hA.prod hB), Measure.compProd_apply_prod hA hB]
    have h1 := hG.2.2.2.2 A (Prod.fst ⁻¹' B) hA (measurable_fst hB)
    have h2 : (fun ω => (F ω, (G ω).1)) ⁻¹' (A ×ˢ B) = {ω | F ω ∈ A ∧ G ω ∈ Prod.fst ⁻¹' B} := rfl
    rw [h2, h1, Measure.restrict_map_of_aemeasurable hG.1 hA,
      lintegral_map' ((K₁.map Prod.fst).measurable_coe hB).aemeasurable hG.1.restrict]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [ae_of_ae_map hG.1 hK₁] with ω hω
    rw [hω, Kernel.map_apply' _ measurable_fst _ hB]
  · rw [hF] at hae hK₁
    filter_upwards [hae, hK₁, ae_gd (s := σ) hk hu fun r hr => by rw [hur σ r hr]; exact hav]
      with c h1 h2 ⟨hgc, hL, hg⟩
    have hq := side1_pk hL hg
    have hqs := pk_side hq
    obtain ⟨-, hpaste, hbr, -⟩ := h1.1
    obtain ⟨v', ⟨hvo, hv3, hv4⟩, hm, hlaw⟩ := hbr _ hq.chord hqs
    have hcum := fun r (hr : 0 ≤ r) => cum_pocket hk.1 hu.1 hur hq.chord t hr
    simp only [hqs] at hcum hv3 hv4
    have h5 : ∀ r, 0 ≤ r → v'.cum σ r = v.cum σ 0 := by
      have h6 : ∀ r, 0 < r → v'.cum σ r = v.cum σ 0 := fun r hr => by
        have h7 : σ.sign * r ∈ σ.ray := by
          show 0 < σ.sign * (σ.sign * r)
          rw [← mul_assoc, N7_3Fin.sign_sq, one_mul]; exact hr
        have h8 := hv4 _ h7
        have h9 : |σ.sign * r| = r := by
          rw [abs_mul, show |σ.sign| = 1 by cases σ <;> simp [Side.sign], one_mul, abs_of_pos hr]
        rw [h9] at h8
        rw [h8]
        unfold Pocket.read
        rw [hqs]
        exact hvr σ _ (abs_nonneg _)
      intro r hr
      obtain ⟨z, h7, h8⟩ := ((N7_3Fin.cum_right_cont hvo σ r).and self_mem_nhdsWithin).exists
      rw [← h7]
      exact h6 z (lt_of_le_of_lt hr h8)
    set v₂ := wdOf k (fun y => (pk σ c).pocketHeights u k y + t) 0 with hv₂
    have h6 : ∀ d r, 0 ≤ r → v'.cum d r = v₂.cum d r := by
      intro d r hr
      by_cases hd : d = σ
      · rw [hd, h5 r hr, (hcum r hr).1, hc]
      · have hd' : d = σ.opp := by cases d <;> cases σ <;> first | rfl | exact absurd rfl hd
        rw [hd', hv3 r hr, (hcum r hr).2, hb]
    have hlo : v₂.legal := by
      refine ⟨wdOf_ordered _ _ _, fun d r hr => ?_⟩
      rw [← h6 d r hr]
      by_cases hd : d = σ
      · rw [hd, h5 r hr]; exact hv2
      · have hd' : d = σ.opp := by cases d <;> cases σ <;> first | rfl | exact absurd rfl hd
        rw [hd', hv3 r hr]; exact hb2
    refine ⟨hgc, hL, hg, hlo, ?_⟩
    rw [← N14_1.chordal_eq_of_cum hk.1 hvo hlo.1 h6, ← hlaw, Kernel.map_apply _ measurable_fst, ← h2]
    have h7 : AEMeasurable (fun A : Curve => A.map (pk σ c).chart) (((K₀ c).map Prod.fst).map (pk σ c).branch) := by
      rw [hlaw, N14_1.chordal_eq_of_cum hk.1 hvo hlo.1 h6]
      exact N17_2Chart.aemeasurable_map isClosed_closure.isCompact hq.emb.cont
        ((N5_3Fin.legal_good hk hlo).mono fun A hA => hA.2.2.2)
    rw [AEMeasurable.map_map_of_aemeasurable h7 hm]
    refine Eq.trans Measure.map_id.symm (Measure.map_congr ?_)
    filter_upwards [hpaste] with y hy
    exact (pasted_eq hq hy).symm

end IGBlueprint.Lib.N7_4Fin
